module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_3$", arXiv:2401.07509, https://arxiv.org/abs/2401.07509.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Foundations for Discrete Analogues of the Appell Function `F₃`

This module defines the complex rising factorial (Pochhammer symbol), the classical Appell
function `F₃`, the Humbert confluent hypergeometric functions `Ξ₁` and `Ξ₂`, the Kampé de Fériet
double hypergeometric function, the one-variable discrete hypergeometric function `₁ℱ₀`, and the
two discrete analogues `ℱ₃⁽¹⁾` and `ℱ₃⁽²⁾` (together with their discrete Humbert degenerations
`Ξ₁⁽¹⁾`, `Ξ₂⁽¹⁾`, `Ξ₁⁽²⁾`, `Ξ₂⁽²⁾`) introduced by Dwivedi and Sahai (`arXiv:2401.07509`,
2024-01-15).

We prove the core Pochhammer identities (including the Gauss multiplication formula
`(-t)_{m k} = k^{m k} ∏_{i < k} ((-t + i) / k)_m`), establish the exact convergence and termination
theory for `ℱ₃⁽¹⁾` and `ℱ₃⁽²⁾` alongside explicit divergence witnesses for the non-terminating
`k₁ ≥ 1` regime, and verify the classical and Kampé de Fériet specializations at `k₁, k₂ ∈ {0, 1}`
and `k ∈ {0, 1}`.

## Main declarations

* `Papers.arxiv_2401_07509.poch`: rising factorial `(a)_n = (ascPochhammer ℂ n).eval a`, with
  `poch_def`, `poch_zero`, `poch_one`, `poch_succ_right`, `poch_succ_left`, `poch_add`,
  `poch_mul_eq_prod`, and `poch_eq_Gamma_div`.
* `Papers.arxiv_2401_07509.NonPosIntFree`: predicate `∀ n : ℕ, c + n ≠ 0` avoiding poles of
  `(c)_{m+n}`.
* `appellF3`, `humbertXi1`, `humbertXi2`, `kampeDeFeriet`, `discrete1F0`: classical and auxiliary
  hypergeometric series (in `namespace Papers.arxiv_2401_07509`).
* `discreteF3First`, `discreteF3Second`, `discreteXi1First`, `discreteXi2First`,
  `discreteXi1Second`, `discreteXi2Second`: the two discrete analogues of `F₃` and their discrete
  Humbert degenerations.
* `discreteF3First_zero_zero`, `discreteF3First_one_zero`, `discreteF3First_zero_one`,
  `discreteF3First_one_one`, `discreteF3Second_zero`, `discreteF3Second_one`,
  `discreteF3Second_one_ne_kampeDeFeriet_pos`: specializations to `F₃` and Kampé de Fériet
  functions, plus disproof of the omitted minus signs in eq. (6.2).
* `discreteF3First_eq_sum_of_nat`, `discreteF3Second_eq_sum_of_nat`, `summable_appellF3Term`,
  `summable_discreteF3FirstTerm_zero_zero`, `summable_discreteF3FirstTerm_of_nat`,
  `summable_discreteF3SecondTerm_of_nat`, `not_summable_discreteF3FirstTerm_one_zero`,
  `not_summable_discreteF3SecondTerm_one`: finite-sum reduction for terminating discrete
  parameters, absolute convergence of `F₃` on `‖x‖ < 1, ‖y‖ < 1`, and sharp divergence
  counterexamples when `k₁ ≥ 1` (or `k ≥ 1`) with non-terminating parameters.

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15):
  - Section 1, eqs. (1.1)–(1.6): `appellF3`, `humbertXi1`,
    `humbertXi2`, `discreteF3First`, `discreteF3Second`, `poch_mul_eq_prod`.
  - Section 2, eqs. (2.1)–(2.5): `kampeDeFeriet`, `discreteF3First_zero_zero`,
    `discreteF3First_one_zero`, `discreteF3First_zero_one`, `discreteF3First_one_one`.
  - Section 2, convergence discussion (eqs. (2.6)–(2.8)): `summable_appellF3Term`,
    `summable_discreteF3FirstTerm_zero_zero`, `summable_discreteF3FirstTerm_of_nat`,
    `not_summable_discreteF3FirstTerm_one_zero`.
  - Section 2, discrete Humbert definitions (eqs. (2.23)–(2.24)): `discreteXi1First`,
    `discreteXi2First`.
  - Section 6, eqs. (6.1)–(6.4): `discreteF3Second_zero`, `discreteF3Second_one`,
    `discreteF3Second_one_ne_kampeDeFeriet_pos`, `discreteXi1Second`, `discreteXi2Second`,
    `summable_discreteF3SecondTerm_of_nat`, `not_summable_discreteF3SecondTerm_one`.

## Formalization Notes

* Section 2 (eqs. (2.6)–(2.8)) claims absolute convergence of `ℱ₃⁽¹⁾` for all `k₁, k₂ ∈ ℕ`,
  `t₁, t₂ ∈ ℂ`, and `|x| < 1`, `|y| < 1`. In fact, even for `k₁ = 1, k₂ = 0`, the `n = 0`
  subseries is `₃F₂(a₁, b₁, -t₁; c; -x)` (three numerator rising factorials against two
  denominator factorials `m! (c)_m`), whose general term grows like `m! · |x|^m` and diverges for
  every `x ≠ 0` unless the series terminates (proved in
  `not_summable_discreteF3FirstTerm_one_zero` and `not_summable_discreteF3SecondTerm_one`).
  Absolute convergence holds for `k₁ = k₂ = 0` (`|x|, |y| < 1`) and in the terminating discrete
  regimes (e.g., `t₁, t₂ ∈ ℕ` with `k₁, k₂ ≥ 1`, or nonpositive-integer upper parameters).
* Section 6 (eq. (6.2)) omits the minus signs on `x` and `y` in the Kampé de Fériet specialization
  of `ℱ₃⁽²⁾` at `k = 1` (disproved in `discreteF3Second_one_ne_kampeDeFeriet_pos` and repaired in
  `discreteF3Second_one`).
-/

@[expose] public section

noncomputable section

open scoped Nat BigOperators Topology
open Filter Finset Polynomial

namespace Papers.arxiv_2401_07509

/-! ### 1. Rising Factorial (Pochhammer Symbol) API -/

/-- The complex rising factorial (ascending Pochhammer symbol) `(a)_n = ∏_{j < n} (a + j)`. -/
def poch (a : ℂ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval a

/-- Definitional unfolding of `poch`. -/
theorem poch_def (a : ℂ) (n : ℕ) : poch a n = (ascPochhammer ℂ n).eval a := rfl

@[simp, grind =]
theorem poch_zero (a : ℂ) : poch a 0 = 1 := by
  simp [poch_def]

@[simp, grind =]
theorem poch_one (a : ℂ) : poch a 1 = a := by
  simp [poch_def]

theorem poch_succ_right (a : ℂ) (n : ℕ) : poch a (n + 1) = poch a n * (a + n) := by
  simp [poch_def, ascPochhammer_succ_eval]

theorem poch_succ_left (a : ℂ) (n : ℕ) : poch a (n + 1) = a * poch (a + 1) n := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [poch_def, ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp [poch_def]

theorem poch_eq_prod_range (a : ℂ) (n : ℕ) :
    poch a n = ∏ j ∈ Finset.range n, (a + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [poch_succ_right, ih, Finset.prod_range_succ]

theorem poch_add (a : ℂ) (m n : ℕ) : poch a (m + n) = poch a m * poch (a + m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, poch_succ_right, ih, poch_succ_right, mul_assoc]
    congr 1; push_cast; ring

theorem poch_add_comm (a : ℂ) (m n : ℕ) : poch a (m + n) = poch a n * poch (a + n) m := by
  rw [Nat.add_comm, poch_add]

theorem poch_ne_zero_iff (a : ℂ) (n : ℕ) :
    poch a n ≠ 0 ↔ ∀ j : ℕ, j < n → a + j ≠ 0 := by
  rw [poch_eq_prod_range, Finset.prod_ne_zero_iff]
  simp [Finset.mem_range]

/-- Non-resonance condition: `c` is not a non-positive integer (`c + n ≠ 0` for all `n : ℕ`). -/
def NonPosIntFree (c : ℂ) : Prop :=
  ∀ n : ℕ, c + n ≠ 0

theorem nonPosIntFree_def (c : ℂ) : NonPosIntFree c ↔ ∀ n : ℕ, c + n ≠ 0 := Iff.rfl

theorem NonPosIntFree.poch_ne_zero {c : ℂ} (hc : NonPosIntFree c) (n : ℕ) :
    poch c n ≠ 0 :=
  (poch_ne_zero_iff c n).mpr fun j _ ↦ hc j

theorem NonPosIntFree.add_nat {c : ℂ} (hc : NonPosIntFree c) (r : ℕ) :
    NonPosIntFree (c + r) := fun n ↦ by
  have h := hc (r + n)
  push_cast at h
  simpa [add_assoc] using h

theorem NonPosIntFree.add_one {c : ℂ} (hc : NonPosIntFree c) : NonPosIntFree (c + 1) := by
  simpa using hc.add_nat 1

theorem NonPosIntFree.ne_zero {c : ℂ} (hc : NonPosIntFree c) : c ≠ 0 := by
  simpa using hc 0

theorem nonPosIntFree_of_re_pos {c : ℂ} (hc : 0 < c.re) : NonPosIntFree c := by
  intro n h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem NonPosIntFree.of_sub_nat {c : ℂ} {r : ℕ} (hc : NonPosIntFree (c - (r : ℂ)))
    {s : ℕ} (hs : s ≤ r) : NonPosIntFree (c - (s : ℂ)) := by
  have heq : c - (s : ℂ) = (c - (r : ℂ)) + ((r - s : ℕ) : ℂ) := by
    rw [Nat.cast_sub hs]
    ring
  rw [heq]
  exact hc.add_nat (r - s)

theorem poch_neg_nat_eq_zero_of_lt {N n : ℕ} (h : N < n) : poch (-(N : ℂ)) n = 0 := by
  rw [poch_eq_prod_range]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr h) ?_
  ring

theorem poch_neg_nat_mul_eq_zero {N k m : ℕ} (h : N < m * k) :
    poch (-(N : ℂ)) (m * k) = 0 :=
  poch_neg_nat_eq_zero_of_lt h

theorem poch_nat_one (n : ℕ) : poch (1 : ℂ) n = (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [poch_succ_right, ih, Nat.factorial_succ]
    push_cast
    ring

theorem poch_neg_eq_neg_one_pow_mul_poch_sub (a : ℂ) (n : ℕ) :
    poch (-a) n = (-1 : ℂ) ^ n * poch (a - n + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [poch_succ_right, ih, pow_succ, poch_succ_left]
    have h1 : a - ((n + 1 : ℕ) : ℂ) + 1 + 1 = a - (n : ℂ) + 1 := by push_cast; ring
    rw [h1]
    have h2 : (-a + (n : ℂ)) = -(a - ((n + 1 : ℕ) : ℂ) + 1) := by push_cast; ring
    rw [h2]
    ring

theorem poch_one_sub_eq_neg_one_pow_mul_poch (a : ℂ) (n : ℕ) :
    poch (1 - a) n = (-1 : ℂ) ^ n * poch (a - n) n := by
  have h := poch_neg_eq_neg_one_pow_mul_poch_sub (a - 1) n
  have h1 : -(a - 1) = 1 - a := by ring
  have h2 : a - 1 - (n : ℂ) + 1 = a - (n : ℂ) := by ring
  rw [h1, h2] at h
  exact h

/-- Gauss's Pochhammer multiplication identity: for `k ≠ 0`,
`(a)_{m k} = k^{m k} ∏_{i = 0}^{k - 1} ((a + i) / k)_m`. -/
theorem poch_mul_eq_prod (a : ℂ) (m k : ℕ) (hk : k ≠ 0) :
    poch a (m * k) = (k : ℂ) ^ (m * k) * ∏ i ∈ Finset.range k, poch ((a + i) / k) m := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (m + 1) * k = m * k + k := by ring
    rw [hstep, poch_add, ih]
    have hprod : ∏ i ∈ Finset.range k, poch ((a + i) / k) (m + 1) =
        (∏ i ∈ Finset.range k, poch ((a + i) / k) m) *
          ∏ i ∈ Finset.range k, ((a + i) / k + m) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [poch_succ_right]
    rw [hprod]
    have hfac : (k : ℂ) ^ k * ∏ i ∈ Finset.range k, ((a + i) / k + m) =
        poch (a + (m * k : ℕ)) k := by
      rw [poch_eq_prod_range, show (k : ℂ) ^ k = ∏ _i ∈ Finset.range k, (k : ℂ) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hkC]
      push_cast
      ring
    rw [pow_add]
    calc
      (k : ℂ) ^ (m * k) * (∏ i ∈ Finset.range k, poch ((a + i) / k) m) *
          poch (a + ((m * k : ℕ) : ℂ)) k
          = (k : ℂ) ^ (m * k) * (∏ i ∈ Finset.range k, poch ((a + i) / k) m) *
              ((k : ℂ) ^ k * ∏ i ∈ Finset.range k, ((a + i) / k + m)) := by rw [hfac]
      _ = (k : ℂ) ^ (m * k) * (k : ℂ) ^ k *
            ((∏ i ∈ Finset.range k, poch ((a + i) / k) m) *
              ∏ i ∈ Finset.range k, ((a + i) / k + m)) := by ring

/-- Gamma ratio form of the Pochhammer symbol: `poch a n = Γ(a + n) / Γ(a)` when `a ∉ -ℕ`. -/
theorem poch_eq_Gamma_div {a : ℂ} (ha : NonPosIntFree a) (n : ℕ) :
    poch a n = Complex.Gamma (a + n) / Complex.Gamma a := by
  have hΓ : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero fun k ↦ by
    intro h
    exact ha k (by linear_combination h)
  induction n with
  | zero => simp [div_self hΓ]
  | succ n ih =>
    rw [poch_succ_right, ih, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one (a + n) (ha n)]
    ring

/-! ### 2. Classical Appell, Humbert, Kampé de Fériet, and Discrete `F₃` Series -/

/-- The `(m, n)` term of the classical Appell hypergeometric function `F₃`. -/
def appellF3Term (a₁ a₂ b₁ b₂ c x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
    x ^ p.1 * y ^ p.2

theorem appellF3Term_def (a₁ a₂ b₁ b₂ c x y : ℂ) (p : ℕ × ℕ) :
    appellF3Term a₁ a₂ b₁ b₂ c x y p =
      poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 /
        (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
      x ^ p.1 * y ^ p.2 := rfl

/-- The classical Appell function `F₃(a₁, a₂, b₁, b₂; c; x, y)`. -/
def appellF3 (a₁ a₂ b₁ b₂ c x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, appellF3Term a₁ a₂ b₁ b₂ c x y p

theorem appellF3_def (a₁ a₂ b₁ b₂ c x y : ℂ) :
    appellF3 a₁ a₂ b₁ b₂ c x y = ∑' p : ℕ × ℕ, appellF3Term a₁ a₂ b₁ b₂ c x y p := rfl

/-- The `(m, n)` term of the classical Humbert confluent hypergeometric function `Ξ₁`. -/
def humbertXi1Term (a₁ a₂ b₁ c x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
    x ^ p.1 * y ^ p.2

theorem humbertXi1Term_def (a₁ a₂ b₁ c x y : ℂ) (p : ℕ × ℕ) :
    humbertXi1Term a₁ a₂ b₁ c x y p =
      poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 /
        (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
      x ^ p.1 * y ^ p.2 := rfl

/-- The classical Humbert function `Ξ₁(a₁, a₂, b₁; c; x, y)`. -/
def humbertXi1 (a₁ a₂ b₁ c x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, humbertXi1Term a₁ a₂ b₁ c x y p

theorem humbertXi1_def (a₁ a₂ b₁ c x y : ℂ) :
    humbertXi1 a₁ a₂ b₁ c x y = ∑' p : ℕ × ℕ, humbertXi1Term a₁ a₂ b₁ c x y p := rfl

/-- The `(m, n)` term of the classical Humbert confluent hypergeometric function `Ξ₂`. -/
def humbertXi2Term (a₁ b₁ c x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  poch a₁ p.1 * poch b₁ p.1 /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
    x ^ p.1 * y ^ p.2

theorem humbertXi2Term_def (a₁ b₁ c x y : ℂ) (p : ℕ × ℕ) :
    humbertXi2Term a₁ b₁ c x y p =
      poch a₁ p.1 * poch b₁ p.1 /
        (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
      x ^ p.1 * y ^ p.2 := rfl

/-- The classical Humbert function `Ξ₂(a₁, b₁; c; x, y)`. -/
def humbertXi2 (a₁ b₁ c x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, humbertXi2Term a₁ b₁ c x y p

theorem humbertXi2_def (a₁ b₁ c x y : ℂ) :
    humbertXi2 a₁ b₁ c x y = ∑' p : ℕ × ℕ, humbertXi2Term a₁ b₁ c x y p := rfl

/-- The `(m, n)` term of the Kampé de Fériet double hypergeometric function. -/
def kampeDeFerietTerm (A B C D E F : List ℂ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((A.map fun a ↦ poch a (p.1 + p.2)).prod *
      (B.map fun b ↦ poch b p.1).prod *
      (C.map fun c ↦ poch c p.2).prod) /
    ((D.map fun d ↦ poch d (p.1 + p.2)).prod *
      (E.map fun e ↦ poch e p.1).prod *
      (F.map fun f ↦ poch f p.2).prod) *
    (x ^ p.1 * y ^ p.2 / ((p.1 ! : ℂ) * (p.2 ! : ℂ)))

theorem kampeDeFerietTerm_def (A B C D E F : List ℂ) (x y : ℂ) (p : ℕ × ℕ) :
    kampeDeFerietTerm A B C D E F x y p =
      ((A.map fun a ↦ poch a (p.1 + p.2)).prod *
          (B.map fun b ↦ poch b p.1).prod *
          (C.map fun c ↦ poch c p.2).prod) /
        ((D.map fun d ↦ poch d (p.1 + p.2)).prod *
          (E.map fun e ↦ poch e p.1).prod *
          (F.map fun f ↦ poch f p.2).prod) *
        (x ^ p.1 * y ^ p.2 / ((p.1 ! : ℂ) * (p.2 ! : ℂ))) := rfl

/-- The Kampé de Fériet double hypergeometric function
`F^{l₁ : l'₁, l''₁}_{l₂ : l'₂, l''₂}(A : B, C ; D : E, F ; x, y)`. -/
def kampeDeFeriet (A B C D E F : List ℂ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, kampeDeFerietTerm A B C D E F x y p

theorem kampeDeFeriet_def (A B C D E F : List ℂ) (x y : ℂ) :
    kampeDeFeriet A B C D E F x y =
      ∑' p : ℕ × ℕ, kampeDeFerietTerm A B C D E F x y p := rfl

/-- The `m`-th term of the one-variable discrete hypergeometric function `₁ℱ₀(a; -; t, k, x)`. -/
def discrete1F0Term (a t : ℂ) (k : ℕ) (x : ℂ) (m : ℕ) : ℂ :=
  poch a m * (-1 : ℂ) ^ (m * k) * poch (-t) (m * k) / (m ! : ℂ) * x ^ m

theorem discrete1F0Term_def (a t : ℂ) (k : ℕ) (x : ℂ) (m : ℕ) :
    discrete1F0Term a t k x m =
      poch a m * (-1 : ℂ) ^ (m * k) * poch (-t) (m * k) / (m ! : ℂ) * x ^ m := rfl

/-- The one-variable discrete hypergeometric function `₁ℱ₀(a; -; t, k, x)`. -/
def discrete1F0 (a t : ℂ) (k : ℕ) (x : ℂ) : ℂ :=
  ∑' m : ℕ, discrete1F0Term a t k x m

theorem discrete1F0_def (a t : ℂ) (k : ℕ) (x : ℂ) :
    discrete1F0 a t k x = ∑' m : ℕ, discrete1F0Term a t k x m := rfl

/-- The `(m, n)` term of the first discrete Appell function `ℱ₃⁽¹⁾`. -/
def discreteF3FirstTerm (a₁ a₂ b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
      (-1 : ℂ) ^ (p.1 * k₁) * poch (-t₁) (p.1 * k₁) *
      (-1 : ℂ) ^ (p.2 * k₂) * poch (-t₂) (p.2 * k₂) /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
    x ^ p.1 * y ^ p.2

theorem discreteF3FirstTerm_def
    (a₁ a₂ b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteF3FirstTerm a₁ a₂ b₁ b₂ c t₁ t₂ k₁ k₂ x y p =
      poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * poch (-t₁) (p.1 * k₁) *
          (-1 : ℂ) ^ (p.2 * k₂) * poch (-t₂) (p.2 * k₂) /
          (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
        x ^ p.1 * y ^ p.2 := rfl

/-- The first discrete analogue `ℱ₃⁽¹⁾(a₁, a₂, b₁, b₂; c; t₁, t₂, k₁, k₂, x, y)` of the Appell
function `F₃`. -/
def discreteF3First (a₁ a₂ b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteF3FirstTerm a₁ a₂ b₁ b₂ c t₁ t₂ k₁ k₂ x y p

theorem discreteF3First_def (a₁ a₂ b₁ b₂ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ, discreteF3FirstTerm a₁ a₂ b₁ b₂ c t₁ t₂ k₁ k₂ x y p := rfl

/-- The `(m, n)` term of the second discrete Appell function `ℱ₃⁽²⁾`. -/
def discreteF3SecondTerm (a₁ a₂ b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
      (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-t) ((p.1 + p.2) * k) /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
    x ^ p.1 * y ^ p.2

theorem discreteF3SecondTerm_def (a₁ a₂ b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteF3SecondTerm a₁ a₂ b₁ b₂ c t k x y p =
      poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-t) ((p.1 + p.2) * k) /
          (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
        x ^ p.1 * y ^ p.2 := rfl

/-- The second discrete analogue `ℱ₃⁽²⁾(a₁, a₂, b₁, b₂; c; t, k, x, y)` of the Appell function
`F₃`. -/
def discreteF3Second (a₁ a₂ b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteF3SecondTerm a₁ a₂ b₁ b₂ c t k x y p

theorem discreteF3Second_def (a₁ a₂ b₁ b₂ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteF3Second a₁ a₂ b₁ b₂ c t k x y =
      ∑' p : ℕ × ℕ, discreteF3SecondTerm a₁ a₂ b₁ b₂ c t k x y p := rfl

/-- The `(m, n)` term of the first discrete Humbert function `Ξ₁⁽¹⁾`. -/
def discreteXi1FirstTerm (a₁ a₂ b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 *
      (-1 : ℂ) ^ (p.1 * k₁) * poch (-t₁) (p.1 * k₁) *
      (-1 : ℂ) ^ (p.2 * k₂) * poch (-t₂) (p.2 * k₂) /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
    x ^ p.1 * y ^ p.2

theorem discreteXi1FirstTerm_def
    (a₁ a₂ b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteXi1FirstTerm a₁ a₂ b₁ c t₁ t₂ k₁ k₂ x y p =
      poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 *
          (-1 : ℂ) ^ (p.1 * k₁) * poch (-t₁) (p.1 * k₁) *
          (-1 : ℂ) ^ (p.2 * k₂) * poch (-t₂) (p.2 * k₂) /
          (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
        x ^ p.1 * y ^ p.2 := rfl

/-- The first discrete Humbert function `Ξ₁⁽¹⁾(a₁, a₂, b₁; c; t₁, t₂, k₁, k₂, x, y)`. -/
def discreteXi1First (a₁ a₂ b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteXi1FirstTerm a₁ a₂ b₁ c t₁ t₂ k₁ k₂ x y p

theorem discreteXi1First_def (a₁ a₂ b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteXi1First a₁ a₂ b₁ c t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ, discreteXi1FirstTerm a₁ a₂ b₁ c t₁ t₂ k₁ k₂ x y p := rfl

/-- The `(m, n)` term of the first discrete Humbert function `Ξ₂⁽¹⁾`. -/
def discreteXi2FirstTerm (a₁ b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  poch a₁ p.1 * poch b₁ p.1 *
      (-1 : ℂ) ^ (p.1 * k₁) * poch (-t₁) (p.1 * k₁) *
      (-1 : ℂ) ^ (p.2 * k₂) * poch (-t₂) (p.2 * k₂) /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
    x ^ p.1 * y ^ p.2

theorem discreteXi2FirstTerm_def
    (a₁ b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteXi2FirstTerm a₁ b₁ c t₁ t₂ k₁ k₂ x y p =
      poch a₁ p.1 * poch b₁ p.1 *
          (-1 : ℂ) ^ (p.1 * k₁) * poch (-t₁) (p.1 * k₁) *
          (-1 : ℂ) ^ (p.2 * k₂) * poch (-t₂) (p.2 * k₂) /
          (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
        x ^ p.1 * y ^ p.2 := rfl

/-- The first discrete Humbert function `Ξ₂⁽¹⁾(a₁, b₁; c; t₁, t₂, k₁, k₂, x, y)`. -/
def discreteXi2First (a₁ b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteXi2FirstTerm a₁ b₁ c t₁ t₂ k₁ k₂ x y p

theorem discreteXi2First_def (a₁ b₁ c t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteXi2First a₁ b₁ c t₁ t₂ k₁ k₂ x y =
      ∑' p : ℕ × ℕ, discreteXi2FirstTerm a₁ b₁ c t₁ t₂ k₁ k₂ x y p := rfl

/-- The `(m, n)` term of the second discrete Humbert function `Ξ₁⁽²⁾`. -/
def discreteXi1SecondTerm (a₁ a₂ b₁ c t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 *
      (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-t) ((p.1 + p.2) * k) /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
    x ^ p.1 * y ^ p.2

theorem discreteXi1SecondTerm_def
    (a₁ a₂ b₁ c t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteXi1SecondTerm a₁ a₂ b₁ c t k x y p =
      poch a₁ p.1 * poch a₂ p.2 * poch b₁ p.1 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-t) ((p.1 + p.2) * k) /
          (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
        x ^ p.1 * y ^ p.2 := rfl

/-- The second discrete Humbert function `Ξ₁⁽²⁾(a₁, a₂, b₁; c; t, k, x, y)`. -/
def discreteXi1Second (a₁ a₂ b₁ c t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteXi1SecondTerm a₁ a₂ b₁ c t k x y p

theorem discreteXi1Second_def (a₁ a₂ b₁ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteXi1Second a₁ a₂ b₁ c t k x y =
      ∑' p : ℕ × ℕ, discreteXi1SecondTerm a₁ a₂ b₁ c t k x y p := rfl

/-- The `(m, n)` term of the second discrete Humbert function `Ξ₂⁽²⁾`. -/
def discreteXi2SecondTerm (a₁ b₁ c t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) : ℂ :=
  poch a₁ p.1 * poch b₁ p.1 *
      (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-t) ((p.1 + p.2) * k) /
      (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
    x ^ p.1 * y ^ p.2

theorem discreteXi2SecondTerm_def
    (a₁ b₁ c t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteXi2SecondTerm a₁ b₁ c t k x y p =
      poch a₁ p.1 * poch b₁ p.1 *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * poch (-t) ((p.1 + p.2) * k) /
          (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) *
        x ^ p.1 * y ^ p.2 := rfl

/-- The second discrete Humbert function `Ξ₂⁽²⁾(a₁, b₁; c; t, k, x, y)`. -/
def discreteXi2Second (a₁ b₁ c t : ℂ) (k : ℕ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, discreteXi2SecondTerm a₁ b₁ c t k x y p

theorem discreteXi2Second_def (a₁ b₁ c t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteXi2Second a₁ b₁ c t k x y =
      ∑' p : ℕ × ℕ, discreteXi2SecondTerm a₁ b₁ c t k x y p := rfl

/-! ### 3. Specializations to `F₃` and Kampé de Fériet Functions -/

/-- For `k₁ = k₂ = 0`, `ℱ₃⁽¹⁾` reduces to the classical Appell function `F₃`. -/
theorem discreteF3First_zero_zero (a₁ a₂ b₁ b₂ c t₁ t₂ x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c t₁ t₂ 0 0 x y = appellF3 a₁ a₂ b₁ b₂ c x y := by
  simp [discreteF3First_def, appellF3_def, discreteF3FirstTerm, appellF3Term]

/-- For `k₁ = 1, k₂ = 0`, `ℱ₃⁽¹⁾` reduces to the Kampé de Fériet function
`F^{0:3,2}_{1:0,0}(- : a₁, b₁, -t₁; a₂, b₂; c : - ; - ; -x, y)`. -/
theorem discreteF3First_one_zero (a₁ a₂ b₁ b₂ c t₁ t₂ x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c t₁ t₂ 1 0 x y =
      kampeDeFeriet [] [a₁, b₁, -t₁] [a₂, b₂] [c] [] [] (-x) y := by
  rw [discreteF3First_def, kampeDeFeriet_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [discreteF3FirstTerm, kampeDeFerietTerm, List.map_nil, List.prod_nil,
    List.map_cons, List.prod_cons, mul_one, one_mul, mul_zero, pow_zero, poch_zero]
  rw [show (-x : ℂ) ^ m = (-1 : ℂ) ^ m * x ^ m by rw [neg_eq_neg_one_mul, mul_pow]]
  ring

/-- For `k₁ = 0, k₂ = 1`, `ℱ₃⁽¹⁾` reduces to the Kampé de Fériet function
`F^{0:2,3}_{1:0,0}(- : a₁, b₁; a₂, b₂, -t₂; c : - ; - ; x, -y)`. -/
theorem discreteF3First_zero_one (a₁ a₂ b₁ b₂ c t₁ t₂ x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c t₁ t₂ 0 1 x y =
      kampeDeFeriet [] [a₁, b₁] [a₂, b₂, -t₂] [c] [] [] x (-y) := by
  rw [discreteF3First_def, kampeDeFeriet_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [discreteF3FirstTerm, kampeDeFerietTerm, List.map_nil, List.prod_nil,
    List.map_cons, List.prod_cons, mul_one, one_mul, mul_zero, pow_zero, poch_zero]
  rw [show (-y : ℂ) ^ n = (-1 : ℂ) ^ n * y ^ n by rw [neg_eq_neg_one_mul, mul_pow]]
  ring

/-- For `k₁ = k₂ = 1`, `ℱ₃⁽¹⁾` reduces to the Kampé de Fériet function
`F^{0:3,3}_{1:0,0}(- : a₁, b₁, -t₁; a₂, b₂, -t₂; c : - ; - ; -x, -y)`. -/
theorem discreteF3First_one_one (a₁ a₂ b₁ b₂ c t₁ t₂ x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c t₁ t₂ 1 1 x y =
      kampeDeFeriet [] [a₁, b₁, -t₁] [a₂, b₂, -t₂] [c] [] [] (-x) (-y) := by
  rw [discreteF3First_def, kampeDeFeriet_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [discreteF3FirstTerm, kampeDeFerietTerm, List.map_nil, List.prod_nil,
    List.map_cons, List.prod_cons, mul_one, one_mul]
  rw [show (-x : ℂ) ^ m = (-1 : ℂ) ^ m * x ^ m by rw [neg_eq_neg_one_mul, mul_pow],
      show (-y : ℂ) ^ n = (-1 : ℂ) ^ n * y ^ n by rw [neg_eq_neg_one_mul, mul_pow]]
  ring

/-- For `k = 0`, `ℱ₃⁽²⁾` reduces to the classical Appell function `F₃`. -/
theorem discreteF3Second_zero (a₁ a₂ b₁ b₂ c t x y : ℂ) :
    discreteF3Second a₁ a₂ b₁ b₂ c t 0 x y = appellF3 a₁ a₂ b₁ b₂ c x y := by
  simp [discreteF3Second_def, appellF3_def, discreteF3SecondTerm, appellF3Term]

/-- For `k = 1`, `ℱ₃⁽²⁾` reduces to the Kampé de Fériet function
`F^{1:2,2}_{1:0,0}(-t : a₁, b₁; a₂, b₂; c : - ; - ; -x, -y)` (with signs `-x` and `-y`). -/
theorem discreteF3Second_one (a₁ a₂ b₁ b₂ c t x y : ℂ) :
    discreteF3Second a₁ a₂ b₁ b₂ c t 1 x y =
      kampeDeFeriet [-t] [a₁, b₁] [a₂, b₂] [c] [] [] (-x) (-y) := by
  rw [discreteF3Second_def, kampeDeFeriet_def]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  simp only [discreteF3SecondTerm, kampeDeFerietTerm, List.map_nil, List.prod_nil,
    List.map_cons, List.prod_cons, mul_one]
  rw [show (-x : ℂ) ^ m = (-1 : ℂ) ^ m * x ^ m by rw [neg_eq_neg_one_mul, mul_pow],
      show (-y : ℂ) ^ n = (-1 : ℂ) ^ n * y ^ n by rw [neg_eq_neg_one_mul, mul_pow],
      pow_add]
  ring

/-- Counterexample showing that replacing `(-x, -y)` by `(+x, +y)` in the `k = 1`
Kampé de Fériet specialization of `ℱ₃⁽²⁾` fails: at `a₁ = a₂ = b₁ = b₂ = c = 1`, `t = 1`,
`x = 1/2`, `y = 0`, `ℱ₃⁽²⁾ = 3/2` while
`F^{1:2,2}_{1:0,0}(-1 : 1, 1; 1, 1; 1 : - ; - ; 1/2, 0) = 1/2`. -/
theorem discreteF3Second_one_ne_kampeDeFeriet_pos :
    discreteF3Second 1 1 1 1 1 1 1 (1 / 2 : ℂ) 0 ≠
      kampeDeFeriet [-1] [1, 1] [1, 1] [1] [] [] (1 / 2 : ℂ) 0 := by
  have h1 : discreteF3Second 1 1 1 1 1 1 1 (1 / 2 : ℂ) 0 = 3 / 2 := by
    rw [discreteF3Second_def]
    have hsupp : ∀ p : ℕ × ℕ, p ∉ ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)) →
        discreteF3SecondTerm 1 1 1 1 1 1 1 (1 / 2 : ℂ) 0 p = 0 := by
      rintro ⟨m, n⟩ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hp
      by_cases hn : n = 0
      · subst hn
        have hm2 : 2 ≤ m := by omega
        simp only [discreteF3SecondTerm, add_zero, mul_one]
        have h0 : poch (-1 : ℂ) m = 0 := by
          have := poch_neg_nat_eq_zero_of_lt (N := 1) (n := m) (by omega)
          simpa using this
        simp [h0]
      · simp [discreteF3SecondTerm, zero_pow hn]
    rw [tsum_eq_sum hsupp]
    simp [discreteF3SecondTerm]
    norm_num
  have h2 : kampeDeFeriet [-1] [1, 1] [1, 1] [1] [] [] (1 / 2 : ℂ) 0 = 1 / 2 := by
    rw [kampeDeFeriet_def]
    have hsupp : ∀ p : ℕ × ℕ, p ∉ ({(0, 0), (1, 0)} : Finset (ℕ × ℕ)) →
        kampeDeFerietTerm [-1] [1, 1] [1, 1] [1] [] [] (1 / 2 : ℂ) 0 p = 0 := by
      rintro ⟨m, n⟩ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hp
      by_cases hn : n = 0
      · subst hn
        have hm2 : 2 ≤ m := by omega
        simp only [kampeDeFerietTerm, add_zero, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil]
        have h0 : poch (-1 : ℂ) m = 0 := by
          have := poch_neg_nat_eq_zero_of_lt (N := 1) (n := m) (by omega)
          simpa using this
        simp [h0]
      · simp [kampeDeFerietTerm, zero_pow hn]
    rw [tsum_eq_sum hsupp]
    simp [kampeDeFerietTerm]
    norm_num
  rw [h1, h2]
  norm_num

/-! ### 4. Termination and Finite-Sum Reductions -/

/-- When `t₁ = N₁ : ℕ` and `t₂ = N₂ : ℕ` with `k₁ ≥ 1, k₂ ≥ 1`, every term of `ℱ₃⁽¹⁾` outside
`range (N₁ + 1) ×ˢ range (N₂ + 1)` vanishes. -/
theorem discreteF3FirstTerm_eq_zero_of_nat_of_not_mem
    (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ)
    {p : ℕ × ℕ} (hp : p ∉ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)) :
    discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p = 0 := by
  rcases p with ⟨m, n⟩
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with hm | hn
  · have hlt : N₁ < m * k₁ := by nlinarith [Nat.pos_of_ne_zero hk₁]
    simp [discreteF3FirstTerm, poch_neg_nat_mul_eq_zero hlt]
  · have hlt : N₂ < n * k₂ := by nlinarith [Nat.pos_of_ne_zero hk₂]
    simp [discreteF3FirstTerm, poch_neg_nat_mul_eq_zero hlt]

/-- For `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, and `k₁, k₂ ≠ 0`, `ℱ₃⁽¹⁾` is a finite polynomial sum. -/
theorem discreteF3First_eq_sum_of_nat
    (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  rw [discreteF3First_def]
  exact tsum_eq_sum fun p hp ↦
    discreteF3FirstTerm_eq_zero_of_nat_of_not_mem a₁ a₂ b₁ b₂ c N₁ N₂ k₁ k₂ hk₁ hk₂ x y hp

/-- Absolute summability of `ℱ₃⁽¹⁾` in the terminating discrete regime `t₁ = N₁ : ℕ, t₂ = N₂ : ℕ`,
`k₁, k₂ ≠ 0` (valid for all `x, y ∈ ℂ`). -/
theorem summable_discreteF3FirstTerm_of_nat
    (a₁ a₂ b₁ b₂ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    Summable (discreteF3FirstTerm a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y) :=
  summable_of_ne_finset_zero (s := Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)) fun _ hp ↦
    discreteF3FirstTerm_eq_zero_of_nat_of_not_mem a₁ a₂ b₁ b₂ c N₁ N₂ k₁ k₂ hk₁ hk₂ x y hp

/-- When `t = N : ℕ` and `k ≠ 0`, every term of `ℱ₃⁽²⁾` outside `range (N + 1) ×ˢ range (N + 1)`
vanishes. -/
theorem discreteF3SecondTerm_eq_zero_of_nat_of_not_mem
    (a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ)
    {p : ℕ × ℕ} (hp : p ∉ Finset.range (N + 1) ×ˢ Finset.range (N + 1)) :
    discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p = 0 := by
  rcases p with ⟨m, n⟩
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  have hlt : N < (m + n) * k := by
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
    rcases hp with hm | hn <;> nlinarith
  simp [discreteF3SecondTerm, poch_neg_nat_mul_eq_zero hlt]

/-- For `t = N : ℕ` and `k ≠ 0`, `ℱ₃⁽²⁾` is a finite polynomial sum. -/
theorem discreteF3Second_eq_sum_of_nat
    (a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    discreteF3Second a₁ a₂ b₁ b₂ c (N : ℂ) k x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y p := by
  rw [discreteF3Second_def]
  exact tsum_eq_sum fun p hp ↦
    discreteF3SecondTerm_eq_zero_of_nat_of_not_mem a₁ a₂ b₁ b₂ c N k hk x y hp

/-- Absolute summability of `ℱ₃⁽²⁾` in the terminating discrete regime `t = N : ℕ`, `k ≠ 0`. -/
theorem summable_discreteF3SecondTerm_of_nat
    (a₁ a₂ b₁ b₂ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    Summable (discreteF3SecondTerm a₁ a₂ b₁ b₂ c (N : ℂ) k x y) :=
  summable_of_ne_finset_zero (s := Finset.range (N + 1) ×ˢ Finset.range (N + 1)) fun _ hp ↦
    discreteF3SecondTerm_eq_zero_of_nat_of_not_mem a₁ a₂ b₁ b₂ c N k hk x y hp

/-- Finite-sum reduction for `₁ℱ₀` when `t = N : ℕ` and `k ≠ 0`. -/
theorem discrete1F0_eq_sum_of_nat (a : ℂ) (N k : ℕ) (hk : k ≠ 0) (x : ℂ) :
    discrete1F0 a (N : ℂ) k x = ∑ m ∈ Finset.range (N + 1), discrete1F0Term a (N : ℂ) k x m := by
  rw [discrete1F0_def]
  refine tsum_eq_sum fun m hm ↦ ?_
  simp only [Finset.mem_range, not_lt] at hm
  have hlt : N < m * k := by nlinarith [Nat.pos_of_ne_zero hk]
  simp [discrete1F0Term, poch_neg_nat_mul_eq_zero hlt]

/-- Finite-sum reduction for `Ξ₁⁽¹⁾` when `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`. -/
theorem discreteXi1First_eq_sum_of_nat
    (a₁ a₂ b₁ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    discreteXi1First a₁ a₂ b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        discreteXi1FirstTerm a₁ a₂ b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  rw [discreteXi1First_def]
  refine tsum_eq_sum fun ⟨m, n⟩ hp ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with hm | hn
  · have hlt : N₁ < m * k₁ := by nlinarith [Nat.pos_of_ne_zero hk₁]
    simp [discreteXi1FirstTerm, poch_neg_nat_mul_eq_zero hlt]
  · have hlt : N₂ < n * k₂ := by nlinarith [Nat.pos_of_ne_zero hk₂]
    simp [discreteXi1FirstTerm, poch_neg_nat_mul_eq_zero hlt]

/-- Finite-sum reduction for `Ξ₂⁽¹⁾` when `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`. -/
theorem discreteXi2First_eq_sum_of_nat
    (a₁ b₁ c : ℂ) (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (x y : ℂ) :
    discreteXi2First a₁ b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        discreteXi2FirstTerm a₁ b₁ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p := by
  rw [discreteXi2First_def]
  refine tsum_eq_sum fun ⟨m, n⟩ hp ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with hm | hn
  · have hlt : N₁ < m * k₁ := by nlinarith [Nat.pos_of_ne_zero hk₁]
    simp [discreteXi2FirstTerm, poch_neg_nat_mul_eq_zero hlt]
  · have hlt : N₂ < n * k₂ := by nlinarith [Nat.pos_of_ne_zero hk₂]
    simp [discreteXi2FirstTerm, poch_neg_nat_mul_eq_zero hlt]

/-- Finite-sum reduction for `Ξ₁⁽²⁾` when `t = N : ℕ`, `k ≠ 0`. -/
theorem discreteXi1Second_eq_sum_of_nat
    (a₁ a₂ b₁ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    discreteXi1Second a₁ a₂ b₁ c (N : ℂ) k x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        discreteXi1SecondTerm a₁ a₂ b₁ c (N : ℂ) k x y p := by
  rw [discreteXi1Second_def]
  refine tsum_eq_sum fun ⟨m, n⟩ hp ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  have hlt : N < (m + n) * k := by
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
    rcases hp with hm | hn <;> nlinarith
  simp [discreteXi1SecondTerm, poch_neg_nat_mul_eq_zero hlt]

/-- Finite-sum reduction for `Ξ₂⁽²⁾` when `t = N : ℕ`, `k ≠ 0`. -/
theorem discreteXi2Second_eq_sum_of_nat
    (a₁ b₁ c : ℂ) (N k : ℕ) (hk : k ≠ 0) (x y : ℂ) :
    discreteXi2Second a₁ b₁ c (N : ℂ) k x y =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        discreteXi2SecondTerm a₁ b₁ c (N : ℂ) k x y p := by
  rw [discreteXi2Second_def]
  refine tsum_eq_sum fun ⟨m, n⟩ hp ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  have hlt : N < (m + n) * k := by
    have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
    rcases hp with hm | hn <;> nlinarith
  simp [discreteXi2SecondTerm, poch_neg_nat_mul_eq_zero hlt]

/-! ### 5. Convergence of `F₃` and Sharp Divergence Witnesses for `k₁ ≥ 1` / `k ≥ 1` -/

/-- Upper bound `‖(a)_n‖ ≤ ∏_{j < n} (‖a‖ + j)`. -/
theorem norm_poch_le_prod (a : ℂ) (n : ℕ) :
    ‖poch a n‖ ≤ ∏ j ∈ Finset.range n, (‖a‖ + (j : ℝ)) := by
  rw [poch_eq_prod_range, norm_prod]
  gcongr with j _
  calc
    ‖a + (j : ℂ)‖ ≤ ‖a‖ + ‖(j : ℂ)‖ := norm_add_le _ _
    _ = ‖a‖ + (j : ℝ) := by simp

/-- Polynomial-in-`n` upper bound `‖(a)_n‖ / n! ≤ (n + ⌈‖a‖⌉₊) ^ ⌈‖a‖⌉₊`. -/
theorem norm_poch_div_factorial_le (a : ℂ) (n : ℕ) :
    ‖poch a n‖ / (n ! : ℝ) ≤ ((n + ⌈‖a‖⌉₊ : ℕ) : ℝ) ^ ⌈‖a‖⌉₊ := by
  set M := ⌈‖a‖⌉₊
  have haM : ‖a‖ ≤ (M : ℝ) := Nat.le_ceil ‖a‖
  have h1 : ∏ j ∈ Finset.range n, (‖a‖ + (j : ℝ)) ≤
      ∏ j ∈ Finset.range n, ((M + 1 + j : ℕ) : ℝ) := by
    gcongr with j _
    push_cast
    linarith
  have hprod_eq : ∀ k : ℕ, (∏ j ∈ Finset.range k, ((M + 1 + j : ℕ) : ℝ)) * (M ! : ℝ) =
      ((M + k)! : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ih,
        show M + (k + 1) = (M + k) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
  have h2 : ((M + n)! : ℝ) ≤ (n ! : ℝ) * ((n + M : ℕ) : ℝ) ^ M := by
    have hnat : ∀ K : ℕ, (K + n)! ≤ n ! * (n + K) ^ K := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [show K + 1 + n = (K + n) + 1 by omega, Nat.factorial_succ, pow_succ]
        have hstep : (K + n)! ≤ n ! * (n + (K + 1)) ^ K :=
          ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) K))
        calc
          (K + n + 1) * (K + n)! ≤ (n + (K + 1)) * (n ! * (n + (K + 1)) ^ K) :=
            Nat.mul_le_mul (by omega) hstep
          _ = n ! * ((n + (K + 1)) ^ K * (n + (K + 1))) := by ring
    exact_mod_cast hnat M
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hMfac_ge : (1 : ℝ) ≤ (M ! : ℝ) := by exact_mod_cast Nat.factorial_pos M
  rw [div_le_iff₀ hfac_pos]
  calc
    ‖poch a n‖ ≤ ∏ j ∈ Finset.range n, (‖a‖ + (j : ℝ)) := norm_poch_le_prod a n
    _ ≤ ∏ j ∈ Finset.range n, ((M + 1 + j : ℕ) : ℝ) := h1
    _ ≤ (∏ j ∈ Finset.range n, ((M + 1 + j : ℕ) : ℝ)) * (M ! : ℝ) :=
      le_mul_of_one_le_right (Finset.prod_nonneg fun _ _ ↦ by positivity) hMfac_ge
    _ = ((M + n)! : ℝ) := hprod_eq n
    _ ≤ (n ! : ℝ) * ((n + M : ℕ) : ℝ) ^ M := h2
    _ = ((n + M : ℕ) : ℝ) ^ M * (n ! : ℝ) := mul_comm _ _

/-- Polynomial upper bound for `n! / ‖(c)_n‖` when `c ∉ -ℕ`. -/
theorem factorial_div_norm_poch_le {c : ℂ} (hc : NonPosIntFree c) :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧ ∀ n : ℕ, (n ! : ℝ) / ‖poch c n‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ M := by
  set M := ⌈‖c‖⌉₊ + 1
  have hM : ∀ j : ℕ, M ≤ j → ((j - M + 1 : ℕ) : ℝ) ≤ ‖c + (j : ℂ)‖ := by
    intro j hj
    have h1 : ‖(j : ℂ)‖ - ‖c‖ ≤ ‖c + (j : ℂ)‖ := by
      have := norm_sub_norm_le (j : ℂ) (-c)
      simpa [sub_neg_eq_add, add_comm] using this
    have hcM : ‖c‖ ≤ (M - 1 : ℕ) := by
      simpa [M] using Nat.le_ceil ‖c‖
    have hsub : ((j - M + 1 : ℕ) : ℝ) ≤ (j : ℝ) - ‖c‖ := by
      have hjM : (j - M + 1 : ℕ) + (M - 1 : ℕ) = j := by omega
      have hcast : ((j - M + 1 : ℕ) : ℝ) + ((M - 1 : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast hjM
      linarith
    have hnormj : ‖(j : ℂ)‖ = (j : ℝ) := by simp
    linarith
  have hpoch_pos : ∀ n : ℕ, 0 < ‖poch c n‖ := fun n ↦ norm_pos_iff.mpr (hc.poch_ne_zero n)
  set K₀ : ℝ := ∑ k ∈ Finset.range (M + 1), (k ! : ℝ) / ‖poch c k‖ + 1
  have hK₀_pos : 0 < K₀ := by
    have : 0 ≤ ∑ k ∈ Finset.range (M + 1), (k ! : ℝ) / ‖poch c k‖ :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    linarith
  have hC_pos : 0 < max K₀ ((M ! : ℝ) / ‖poch c M‖) := lt_of_lt_of_le hK₀_pos (le_max_left _ _)
  refine ⟨max K₀ ((M ! : ℝ) / ‖poch c M‖), M, hC_pos, fun n ↦ ?_⟩
  by_cases hn : n ≤ M
  · have hmem : n ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hle_sum : (n ! : ℝ) / ‖poch c n‖ ≤ K₀ := by
      have h1 : (n ! : ℝ) / ‖poch c n‖ ≤
          ∑ k ∈ Finset.range (M + 1), (k ! : ℝ) / ‖poch c k‖ :=
        Finset.single_le_sum (fun k _ ↦ div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) hmem
      linarith
    have hpow_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ M :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)
    calc
      (n ! : ℝ) / ‖poch c n‖ ≤ K₀ := hle_sum
      _ ≤ max K₀ ((M ! : ℝ) / ‖poch c M‖) := le_max_left _ _
      _ ≤ max K₀ ((M ! : ℝ) / ‖poch c M‖) * ((n + 1 : ℕ) : ℝ) ^ M :=
        le_mul_of_one_le_right hC_pos.le hpow_ge
  · push Not at hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    have hpoch_split : ‖poch c (M + d)‖ = ‖poch c M‖ * ‖poch (c + M) d‖ := by
      rw [poch_add, norm_mul]
    have hfac_eq : ∀ k : ℕ, (k ! : ℝ) = ∏ i ∈ Finset.range k, ((i + 1 : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
        push_cast; ring
    have htail : (d ! : ℝ) ≤ ‖poch (c + M) d‖ := by
      rw [poch_eq_prod_range, norm_prod, hfac_eq d]
      gcongr with i _
      have hi := hM (M + i) (Nat.le_add_right M i)
      have hsub : M + i - M + 1 = i + 1 := by omega
      rw [hsub] at hi
      have hadd : c + ((M + i : ℕ) : ℂ) = c + (M : ℂ) + (i : ℂ) := by push_cast; ring
      rw [← hadd]
      exact hi
    have hratio_fac : ((M + d)! : ℝ) ≤ (d ! : ℝ) * ((M + d + 1 : ℕ) : ℝ) ^ M := by
      have hnat : ∀ K : ℕ, (K + d)! ≤ d ! * (K + d + 1) ^ K := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [show K + 1 + d = (K + d) + 1 by omega, Nat.factorial_succ, pow_succ]
          have hstep : (K + d)! ≤ d ! * (K + 1 + d + 1) ^ K :=
            ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) K))
          calc
            (K + d + 1) * (K + d)! ≤ (K + 1 + d + 1) * (d ! * (K + 1 + d + 1) ^ K) :=
              Nat.mul_le_mul (by omega) hstep
            _ = d ! * ((K + 1 + d + 1) ^ K * (K + 1 + d + 1)) := by ring
            _ = d ! * ((K + d + 1 + 1) ^ K * (K + d + 1 + 1)) := by
              rw [show K + 1 + d + 1 = K + d + 1 + 1 by omega]
      exact_mod_cast hnat M
    have hMfac_ge : (1 : ℝ) ≤ (M ! : ℝ) := by exact_mod_cast Nat.factorial_pos M
    have hd_pos : (0 : ℝ) < (d ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have htail_pos : 0 < ‖poch (c + M) d‖ := lt_of_lt_of_le hd_pos htail
    rw [hpoch_split]
    calc
      ((M + d)! : ℝ) / (‖poch c M‖ * ‖poch (c + M) d‖)
          ≤ ((d ! : ℝ) * ((M + d + 1 : ℕ) : ℝ) ^ M) / (‖poch c M‖ * (d ! : ℝ)) := by
        refine div_le_div₀ (by positivity) hratio_fac (mul_pos (hpoch_pos M) hd_pos) ?_
        exact mul_le_mul_of_nonneg_left htail (hpoch_pos M).le
      _ = (1 / ‖poch c M‖) * ((M + d + 1 : ℕ) : ℝ) ^ M := by
        field_simp [hd_pos.ne', (hpoch_pos M).ne']
      _ ≤ ((M ! : ℝ) / ‖poch c M‖) * ((M + d + 1 : ℕ) : ℝ) ^ M := by
        gcongr
      _ ≤ max K₀ ((M ! : ℝ) / ‖poch c M‖) * ((M + d + 1 : ℕ) : ℝ) ^ M := by
        gcongr
        exact le_max_right _ _

/-- Polynomial-times-geometric summability on `ℕ`. -/
theorem summable_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ M * r ^ n) := by
  by_cases hr : r = 0
  · subst hr
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    let q : ℝ := (1 + r) / 2
    have hq_pos : 0 < q := by dsimp [q]; linarith
    have hq_lt1 : q < 1 := by dsimp [q]; linarith
    have hrq_lt1 : r / q < 1 := by rw [div_lt_one hq_pos]; dsimp [q]; linarith
    have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ M * (r / q) ^ n) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt M
        (one_lt_inv_iff₀.mpr ⟨div_pos hr_pos hq_pos, hrq_lt1⟩)
      have h2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ M / ((r / q)⁻¹) ^ (n + 1))
          atTop (𝓝 0) := h1.comp (tendsto_add_atTop_nat 1)
      have h3 : Tendsto (fun n : ℕ ↦ ((r / q)⁻¹) * (((n + 1 : ℕ) : ℝ) ^ M / ((r / q)⁻¹) ^ (n + 1)))
          atTop (𝓝 (((r / q)⁻¹) * 0)) := h2.const_mul _
      rw [mul_zero] at h3
      refine h3.congr fun n ↦ ?_
      have hne : (r / q) ≠ 0 := (div_pos hr_pos hq_pos).ne'
      rw [pow_succ, inv_pow]
      field_simp [hne]
    have hev : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) ^ M * (r / q) ^ n ≤ 1 :=
      (tendsto_order.mp hlim).2 1 zero_lt_one |>.mono fun _ h ↦ h.le
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine (summable_geometric_of_lt_one hq_pos.le hq_lt1).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    have hstep := hN n hn
    calc
      ((n + 1 : ℕ) : ℝ) ^ M * r ^ n
          = (((n + 1 : ℕ) : ℝ) ^ M * (r / q) ^ n) * q ^ n := by
        rw [div_pow]; field_simp [hq_pos.ne']
      _ ≤ 1 * q ^ n := mul_le_mul_of_nonneg_right hstep (pow_nonneg hq_pos.le n)
      _ = q ^ n := one_mul _

private lemma nat_add_pow_le (n K : ℕ) :
    ((n + K : ℕ) : ℝ) ^ K ≤ ((K + 1 : ℕ) : ℝ) ^ K * ((n + 1 : ℕ) : ℝ) ^ K := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ K
  have h : n + K ≤ (K + 1) * (n + 1) := by nlinarith
  exact_mod_cast h

/-- Absolute summability of the classical Appell function `F₃(a₁, a₂, b₁, b₂; c; x, y)` on the
open unit bidisk `‖x‖ < 1, ‖y‖ < 1` whenever `c ∉ -ℕ`. -/
theorem summable_appellF3Term
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hc : NonPosIntFree c) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable (appellF3Term a₁ a₂ b₁ b₂ c x y) := by
  rw [← summable_norm_iff]
  obtain ⟨Cc, Mc, hCc_pos, hCc⟩ := factorial_div_norm_poch_le hc
  set Ma₁ := ⌈‖a₁‖⌉₊
  set Ma₂ := ⌈‖a₂‖⌉₊
  set Mb₁ := ⌈‖b₁‖⌉₊
  set Mb₂ := ⌈‖b₂‖⌉₊
  set P₁ := Ma₁ + Mb₁ + Mc
  set P₂ := Ma₂ + Mb₂ + Mc
  set C₀ : ℝ := Cc *
    ((Ma₁ + 1 : ℕ) : ℝ) ^ Ma₁ * ((Mb₁ + 1 : ℕ) : ℝ) ^ Mb₁ *
    ((Ma₂ + 1 : ℕ) : ℝ) ^ Ma₂ * ((Mb₂ + 1 : ℕ) : ℝ) ^ Mb₂
  have hsum1 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ P₁ * ‖x‖ ^ m) :=
    summable_pow_mul_geom (norm_nonneg x) hx P₁
  have hsum2 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ P₂ * ‖y‖ ^ n) :=
    summable_pow_mul_geom (norm_nonneg y) hy P₂
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦
      C₀ * ((((p.1 + 1 : ℕ) : ℝ) ^ P₁ * ‖x‖ ^ p.1) *
            (((p.2 + 1 : ℕ) : ℝ) ^ P₂ * ‖y‖ ^ p.2))) :=
    (hsum1.mul_of_nonneg hsum2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left C₀
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨m, n⟩ ↦ ?_) hprod_sum
  have hm_fac : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hn_fac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmn_fac : (m ! : ℝ) * (n ! : ℝ) ≤ ((m + n)! : ℝ) := by
    have h := Nat.factorial_mul_factorial_dvd_factorial_add m n
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (m + n)) h
  have hpoch_c : (0 : ℝ) < ‖poch c (m + n)‖ := norm_pos_iff.mpr (hc.poch_ne_zero (m + n))
  have hterm_eq : ‖appellF3Term a₁ a₂ b₁ b₂ c x y (m, n)‖ =
      (‖poch a₁ m‖ / (m ! : ℝ)) * (‖poch b₁ m‖ / (m ! : ℝ)) *
      (‖poch a₂ n‖ / (n ! : ℝ)) * (‖poch b₂ n‖ / (n ! : ℝ)) *
      (((m ! : ℝ) * (n ! : ℝ)) / ‖poch c (m + n)‖) *
      ‖x‖ ^ m * ‖y‖ ^ n := by
    simp only [appellF3Term, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    field_simp [hm_fac.ne', hn_fac.ne', hpoch_c.ne']
  have hmn_poly : ((m + n + 1 : ℕ) : ℝ) ^ Mc ≤
      ((m + 1 : ℕ) : ℝ) ^ Mc * ((n + 1 : ℕ) : ℝ) ^ Mc := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ Mc
    have h : m + n + 1 ≤ (m + 1) * (n + 1) := by nlinarith
    exact_mod_cast h
  have hba₁ : ‖poch a₁ m‖ / (m ! : ℝ) ≤
      ((Ma₁ + 1 : ℕ) : ℝ) ^ Ma₁ * ((m + 1 : ℕ) : ℝ) ^ Ma₁ :=
    (norm_poch_div_factorial_le a₁ m).trans (nat_add_pow_le m Ma₁)
  have hbb₁ : ‖poch b₁ m‖ / (m ! : ℝ) ≤
      ((Mb₁ + 1 : ℕ) : ℝ) ^ Mb₁ * ((m + 1 : ℕ) : ℝ) ^ Mb₁ :=
    (norm_poch_div_factorial_le b₁ m).trans (nat_add_pow_le m Mb₁)
  have hba₂ : ‖poch a₂ n‖ / (n ! : ℝ) ≤
      ((Ma₂ + 1 : ℕ) : ℝ) ^ Ma₂ * ((n + 1 : ℕ) : ℝ) ^ Ma₂ :=
    (norm_poch_div_factorial_le a₂ n).trans (nat_add_pow_le n Ma₂)
  have hbb₂ : ‖poch b₂ n‖ / (n ! : ℝ) ≤
      ((Mb₂ + 1 : ℕ) : ℝ) ^ Mb₂ * ((n + 1 : ℕ) : ℝ) ^ Mb₂ :=
    (norm_poch_div_factorial_le b₂ n).trans (nat_add_pow_le n Mb₂)
  have hbc : ((m ! : ℝ) * (n ! : ℝ)) / ‖poch c (m + n)‖ ≤
      Cc * ((m + 1 : ℕ) : ℝ) ^ Mc * ((n + 1 : ℕ) : ℝ) ^ Mc := by
    calc
      ((m ! : ℝ) * (n ! : ℝ)) / ‖poch c (m + n)‖
          ≤ ((m + n)! : ℝ) / ‖poch c (m + n)‖ := div_le_div_of_nonneg_right hmn_fac hpoch_c.le
      _ ≤ Cc * ((m + n + 1 : ℕ) : ℝ) ^ Mc := hCc (m + n)
      _ ≤ Cc * (((m + 1 : ℕ) : ℝ) ^ Mc * ((n + 1 : ℕ) : ℝ) ^ Mc) :=
        mul_le_mul_of_nonneg_left hmn_poly hCc_pos.le
      _ = Cc * ((m + 1 : ℕ) : ℝ) ^ Mc * ((n + 1 : ℕ) : ℝ) ^ Mc := by ring
  rw [hterm_eq]
  have hcomb :
      (‖poch a₁ m‖ / (m ! : ℝ)) * (‖poch b₁ m‖ / (m ! : ℝ)) *
        (‖poch a₂ n‖ / (n ! : ℝ)) * (‖poch b₂ n‖ / (n ! : ℝ)) *
        (((m ! : ℝ) * (n ! : ℝ)) / ‖poch c (m + n)‖) *
        ‖x‖ ^ m * ‖y‖ ^ n ≤
      (((Ma₁ + 1 : ℕ) : ℝ) ^ Ma₁ * ((m + 1 : ℕ) : ℝ) ^ Ma₁) *
        (((Mb₁ + 1 : ℕ) : ℝ) ^ Mb₁ * ((m + 1 : ℕ) : ℝ) ^ Mb₁) *
        (((Ma₂ + 1 : ℕ) : ℝ) ^ Ma₂ * ((n + 1 : ℕ) : ℝ) ^ Ma₂) *
        (((Mb₂ + 1 : ℕ) : ℝ) ^ Mb₂ * ((n + 1 : ℕ) : ℝ) ^ Mb₂) *
        (Cc * ((m + 1 : ℕ) : ℝ) ^ Mc * ((n + 1 : ℕ) : ℝ) ^ Mc) *
        ‖x‖ ^ m * ‖y‖ ^ n := by
    gcongr
  refine hcomb.trans_eq ?_
  simp only [C₀, P₁, P₂, pow_add]
  ring

/-- Absolute summability of `ℱ₃⁽¹⁾` at `k₁ = k₂ = 0` on `‖x‖ < 1, ‖y‖ < 1`. -/
theorem summable_discreteF3FirstTerm_zero_zero
    {a₁ a₂ b₁ b₂ c t₁ t₂ x y : ℂ} (hc : NonPosIntFree c) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable (discreteF3FirstTerm a₁ a₂ b₁ b₂ c t₁ t₂ 0 0 x y) := by
  have h : discreteF3FirstTerm a₁ a₂ b₁ b₂ c t₁ t₂ 0 0 x y = appellF3Term a₁ a₂ b₁ b₂ c x y := by
    ext ⟨m, n⟩
    simp [discreteF3FirstTerm, appellF3Term]
  rw [h]
  exact summable_appellF3Term hc hx hy

private lemma one_le_factorial_mul_half_pow (m : ℕ) (hm : 4 ≤ m) :
    (1 : ℝ) ≤ (m ! : ℝ) * (1 / 2 : ℝ) ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => norm_num [Nat.factorial]
  | succ d ih =>
    rw [show 4 + (d + 1) = (4 + d) + 1 by omega, Nat.factorial_succ, pow_succ]
    have hfactor : (1 : ℝ) ≤ ((4 + d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (((4 + d)! : ℝ) * (1 / 2 : ℝ) ^ (4 + d)) * (((4 + d + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) :=
        mul_le_mul ih hfactor zero_le_one (by positivity)
      _ = ((4 + d + 1 : ℕ) : ℝ) * ((4 + d)! : ℝ) * ((1 / 2 : ℝ) ^ (4 + d) * (1 / 2 : ℝ)) := by
        ring
      _ = (((4 + d + 1) * (4 + d)! : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (4 + d) * (1 / 2 : ℝ)) := by
        push_cast; ring

private lemma not_summable_of_slice_ge_factorial_half
    {f : ℕ × ℕ → ℂ} (hnorm : ∀ m : ℕ, ‖f (m, 0)‖ = (m ! : ℝ) * (1 / 2 : ℝ) ^ m) :
    ¬ Summable f := by
  intro hsum
  have hslice : Summable (fun m : ℕ ↦ f (m, 0)) :=
    hsum.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hto0 : Tendsto (fun m : ℕ ↦ ‖f (m, 0)‖) atTop (𝓝 0) := by
    have h := hslice.tendsto_cofinite_zero.norm
    rwa [Nat.cofinite_eq_atTop, norm_zero] at h
  have hlt1 : ∀ᶠ m : ℕ in atTop, ‖f (m, 0)‖ < 1 := (tendsto_order.mp hto0).2 1 zero_lt_one
  rw [Filter.eventually_atTop] at hlt1
  obtain ⟨N, hN⟩ := hlt1
  have h1 := hN (max N 4) (le_max_left _ _)
  rw [hnorm] at h1
  linarith [one_le_factorial_mul_half_pow (max N 4) (le_max_right _ _)]

private lemma norm_discreteF3FirstTerm_witness (t₂ : ℂ) (k₂ : ℕ) (y : ℂ) (m : ℕ) :
    ‖discreteF3FirstTerm 1 1 1 1 1 (-1) t₂ 1 k₂ (1 / 2 : ℂ) y (m, 0)‖ =
      (m ! : ℝ) * (1 / 2 : ℝ) ^ m := by
  simp only [discreteF3FirstTerm, add_zero, mul_one, zero_mul, pow_zero, poch_zero,
    neg_neg, poch_nat_one, Nat.factorial_zero, Nat.cast_one, norm_mul, norm_div,
    norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [h2]
  field_simp [hfac]

/-- Sharp divergence counterexample for `ℱ₃⁽¹⁾` in the non-terminating `k₁ ≥ 1` regime: at
`a₁ = a₂ = b₁ = b₂ = c = 1`, `t₁ = -1`, `t₂ = 0`, `k₁ = 1`, `k₂ = 0`, `x = 1/2`, `y = 0` (which
satisfy `Re c = 1 ∉ {0, -1, …}`, `k₁, k₂ ∈ ℕ`, `|x| = 1/2 < 1`, `|y| = 0 < 1`), the `(m, 0)`-th
term has norm `m! * (1/2)^m → ∞`, so the double series is not summable. -/
theorem not_summable_discreteF3FirstTerm_one_zero :
    ¬ Summable (discreteF3FirstTerm 1 1 1 1 1 (-1) 0 1 0 (1 / 2 : ℂ) 0) :=
  not_summable_of_slice_ge_factorial_half (norm_discreteF3FirstTerm_witness 0 0 0)

/-- Sharp divergence counterexample for `ℱ₃⁽¹⁾` with all parameters nonzero (`k₁ = k₂ = 1`,
`t₁ = t₂ = -1`, `x = y = 1/2`, `a₁ = a₂ = b₁ = b₂ = c = 1`). -/
theorem not_summable_discreteF3FirstTerm_one_one :
    ¬ Summable (discreteF3FirstTerm 1 1 1 1 1 (-1) (-1) 1 1 (1 / 2 : ℂ) (1 / 2 : ℂ)) :=
  not_summable_of_slice_ge_factorial_half (norm_discreteF3FirstTerm_witness (-1) 1 (1 / 2))

/-- Sharp divergence counterexample for `ℱ₃⁽²⁾` when `k = 1`, `t = -1`, `a₁ = a₂ = b₁ = b₂ = c = 1`,
`x = 1/2`, `y = 0`: the `(m, 0)`-th term has norm `m! * (1/2)^m → ∞`, so `ℱ₃⁽²⁾` is NOT summable
on the unit bidisk for non-terminating parameters. -/
theorem not_summable_discreteF3SecondTerm_one :
    ¬ Summable (discreteF3SecondTerm 1 1 1 1 1 (-1) 1 (1 / 2 : ℂ) 0) := by
  refine not_summable_of_slice_ge_factorial_half fun m ↦ ?_
  have hsame : discreteF3SecondTerm 1 1 1 1 1 (-1) 1 (1 / 2 : ℂ) 0 (m, 0) =
      discreteF3FirstTerm 1 1 1 1 1 (-1) 0 1 0 (1 / 2 : ℂ) 0 (m, 0) := by
    simp [discreteF3SecondTerm, discreteF3FirstTerm]
  rw [hsame, norm_discreteF3FirstTerm_witness]

/-- Sharp divergence counterexample for `ℱ₃⁽²⁾` with both `x = 1/2` and `y = 1/2` nonzero. -/
theorem not_summable_discreteF3SecondTerm_one_nonzero :
    ¬ Summable (discreteF3SecondTerm 1 1 1 1 1 (-1) 1 (1 / 2 : ℂ) (1 / 2 : ℂ)) := by
  refine not_summable_of_slice_ge_factorial_half fun m ↦ ?_
  have hsame : discreteF3SecondTerm 1 1 1 1 1 (-1) 1 (1 / 2 : ℂ) (1 / 2 : ℂ) (m, 0) =
      discreteF3FirstTerm 1 1 1 1 1 (-1) 0 1 0 (1 / 2 : ℂ) 0 (m, 0) := by
    simp [discreteF3SecondTerm, discreteF3FirstTerm]
  rw [hsame, norm_discreteF3FirstTerm_witness]

end Papers.arxiv_2401_07509
