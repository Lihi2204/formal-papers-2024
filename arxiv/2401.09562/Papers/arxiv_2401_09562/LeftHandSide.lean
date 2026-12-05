module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maxim L. Yattselev,
"On an identity by Ercolani, Lega, and Tippings", arXiv:2401.09562 (v1),
https://arxiv.org/abs/2401.09562. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import PaperLib.Combinatorics.Enumerative.Stirling
import PaperLib.Data.Nat.DoubleFactorial

/-!
# Hypergeometric Left-Hand Side and Falling-Factorial Expansion (`arXiv:2401.09562v1`)

This module formalizes the left-hand side of the Ercolani--Lega--Tippings hypergeometric identity
studied by Yattselev (`arXiv:2401.09562v1`). We define the combinatorial coefficient table
`Nat.yattselevL` ($L(i, j)$) and its associated falling-factorial polynomial
`Polynomial.yattselevLPoly` ($L_j(x) = \sum_{i=0}^j L(i, j) (x)^{\underline{i}}$), establish its
rising-Pochhammer expansion via Lah numbers and its rational hypergeometric sum representation,
prove polynomial truncation of `ordinaryHypergeometric` (`₂F₁`) at negative natural first
parameters, and evaluate the left-hand side of the main identity as $2^N L_j(N)$.

## Main declarations

* `Nat.yattselevL`, `Nat.yattselevL_def`, `Nat.yattselevL_zero_left`,
  `Nat.factorial_mul_yattselevL_zero`, `Nat.yattselevL_zero_eq_two_pow_mul_doubleFactorial`,
  `Nat.yattselevL_eq_zero_of_lt`, `Nat.yattselevL_self`, `Nat.yattselevL_of_pos`,
  `Nat.factorial_mul_yattselevL`, `Nat.cast_yattselevL_zero`, `Nat.cast_yattselevL_of_pos`:
  the coefficient table $L(i, j)$, its cleared-denominator factorial identities, marginal values
  $L(0, j) = 2^j (2j - 1)!!$ and $L(j, j) = 1$, and characteristic-zero division casts.
* `Polynomial.yattselevLPoly`, `Polynomial.yattselevLPoly_def`, `Polynomial.eval_yattselevLPoly`,
  `Polynomial.yattselevLPoly_map`, `Polynomial.yattselevLPoly_eq_sum_ascPochhammer`,
  `Polynomial.eval_yattselevLPoly_eq_sum_ascPochhammer`,
  `Polynomial.eval_yattselevLPoly_eq_ascPochhammer_mul_sum`: the polynomial $L_j(x)$ in the falling
  Pochhammer basis, its rising Pochhammer expansion via Lah's transition formula, and its rational
  hypergeometric sum representation away from rising-factorial poles.
* `ordinaryHypergeometric_neg_natCast_eq_sum`,
  `mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly`,
  `Real.mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly`: polynomial truncation of
  `₂F₁ (-j) b c z` to `Finset.range (j + 1)` and evaluation of
  $j!\, 2^N \binom{N + j - 1}{j} \, {}_2F_1(-j, -2j; -N - j + 1; -1) = 2^N L_j(N)$.

## Source correspondence

* `identity.tex` (`arXiv:2401.09562v1`), lines 83--95
  (Theorem 1 / Eq. (1)) and lines 151--181 (Lemma 3 and its proof, plus line 187 for the
  marginal $L(0, j) = 2^j (2j - 1)!!$ and $L(j, j) = 1$):
  * Lines 153--155 & 187: `Nat.yattselevL`, `Nat.yattselevL_zero_left`,
    `Nat.factorial_mul_yattselevL_zero`, `Nat.yattselevL_zero_eq_two_pow_mul_doubleFactorial`,
    `Nat.yattselevL_self`, `Nat.yattselevL_of_pos`, `Nat.factorial_mul_yattselevL`,
    `Nat.cast_yattselevL_zero`, `Nat.cast_yattselevL_of_pos`.
  * Lines 152 & 160--180: `Polynomial.yattselevLPoly`,
    `Polynomial.yattselevLPoly_eq_sum_ascPochhammer`,
    `Polynomial.eval_yattselevLPoly_eq_sum_ascPochhammer`,
    `Polynomial.eval_yattselevLPoly_eq_ascPochhammer_mul_sum`.
  * Lines 151--162: `ordinaryHypergeometric_neg_natCast_eq_sum`,
    `mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly`,
    `Real.mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly`.
-/

@[expose] public section

open Polynomial
open scoped Nat

namespace Papers.arxiv_2401_09562

/-! ### Combinatorial coefficients $L(i, j)$ -/

namespace Nat

/-- Combinatorial coefficients $L(i, j) \in \mathbb{N}$ of the falling-factorial expansion of the
hypergeometric polynomial $L_j(x)$, given by $L(0, j) = (2j)! / j!$ and
$L(i, j) = (j! / i!) \sum_{k=i}^j \binom{2j}{j + k} \binom{k - 1}{i - 1}$ for $i \ge 1$ (vanishing
for $j < i$). -/
def yattselevL : ℕ → ℕ → ℕ
  | 0, j => (2 * j)! / j !
  | i + 1, j =>
    (j ! / (i + 1)!) * ∑ k ∈ Finset.Icc (i + 1) j, (2 * j).choose (j + k) * (k - 1).choose i

/-- Pattern-matching unfolding identity for `Nat.yattselevL`. -/
theorem yattselevL_def (i j : ℕ) :
    yattselevL i j =
      match i with
      | 0 => (2 * j)! / j !
      | i + 1 =>
        (j ! / (i + 1)!) *
          ∑ k ∈ Finset.Icc (i + 1) j, (2 * j).choose (j + k) * (k - 1).choose i := by
  cases i <;> rfl

/-- Zero-row formula $L(0, j) = (2j)! / j!$. -/
theorem yattselevL_zero_left (j : ℕ) : yattselevL 0 j = (2 * j)! / j ! :=
  rfl

/-- Cleared-denominator zero-row identity $j!\, L(0, j) = (2j)!$ for all $j \in \mathbb{N}$. -/
theorem factorial_mul_yattselevL_zero (j : ℕ) : j ! * yattselevL 0 j = (2 * j)! :=
  Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (by omega))

/-- Double-factorial evaluation $L(0, j) = 2^j (2j - 1)!!$ for all $j \in \mathbb{N}$. -/
theorem yattselevL_zero_eq_two_pow_mul_doubleFactorial (j : ℕ) :
    yattselevL 0 j = 2 ^ j * (2 * j - 1)‼ := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos j)
  rw [factorial_mul_yattselevL_zero, Nat.factorial_two_mul]
  ring

/-- `Nat.yattselevL i j` vanishes whenever $j < i$. -/
theorem yattselevL_eq_zero_of_lt {i j : ℕ} (h : j < i) : yattselevL i j = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    rw [yattselevL, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty, mul_zero]

/-- Main-diagonal evaluation $L(j, j) = 1$ for all $j \in \mathbb{N}$. -/
@[simp, grind =]
theorem yattselevL_self (j : ℕ) : yattselevL j j = 1 := by
  cases j with
  | zero => simp [yattselevL_zero_left]
  | succ i =>
    rw [yattselevL, Nat.div_self (Nat.factorial_pos (i + 1)), one_mul, Finset.Icc_self,
      Finset.sum_singleton, show i + 1 + (i + 1) = 2 * (i + 1) by omega, Nat.choose_self,
      Nat.add_sub_cancel, Nat.choose_self, mul_one]

/-- Positive-row formula
$L(i, j) = (j! / i!) \sum_{k=i}^j \binom{2j}{j + k} \binom{k - 1}{i - 1}$ for $1 \le i$. -/
theorem yattselevL_of_pos {i j : ℕ} (hi : 1 ≤ i) :
    yattselevL i j =
      (j ! / i !) * ∑ k ∈ Finset.Icc i j, (2 * j).choose (j + k) * (k - 1).choose (i - 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

/-- Cleared-denominator positive-row identity
$i!\, L(i, j) = j! \sum_{k=i}^j \binom{2j}{j + k} \binom{k - 1}{i - 1}$ for $1 \le i \le j$. -/
theorem factorial_mul_yattselevL {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    i ! * yattselevL i j =
      j ! * ∑ k ∈ Finset.Icc i j, (2 * j).choose (j + k) * (k - 1).choose (i - 1) := by
  rw [yattselevL_of_pos hi, ← mul_assoc, Nat.mul_div_cancel' (Nat.factorial_dvd_factorial hij)]

/-- Characteristic-zero division-semiring cast formula $(L(0, j) : \mathbb{K}) = (2j)! / j!$. -/
theorem cast_yattselevL_zero (𝕂 : Type*) [DivisionSemiring 𝕂] [CharZero 𝕂] (j : ℕ) :
    (yattselevL 0 j : 𝕂) = ((2 * j)! : 𝕂) / (j ! : 𝕂) := by
  have hne : (j ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [eq_div_iff hne, ← Nat.cast_mul, mul_comm, factorial_mul_yattselevL_zero]

/-- Characteristic-zero division-semiring cast formula
$(L(i, j) : \mathbb{K}) = (j! / i!) \sum_{k=i}^j \binom{2j}{j + k} \binom{k - 1}{i - 1}$ for all
$1 \le i$ and $j \in \mathbb{N}$. -/
theorem cast_yattselevL_of_pos (𝕂 : Type*) [DivisionSemiring 𝕂] [CharZero 𝕂] {i j : ℕ}
    (hi : 1 ≤ i) :
    (yattselevL i j : 𝕂) =
      ((j ! : 𝕂) / (i ! : 𝕂)) *
        ∑ k ∈ Finset.Icc i j, ((2 * j).choose (j + k) : 𝕂) * ((k - 1).choose (i - 1) : 𝕂) := by
  rcases le_or_gt i j with hij | hji
  · have hdiv : ((j ! / i ! : ℕ) : 𝕂) = (j ! : 𝕂) / (i ! : 𝕂) := by
      have hne : (i ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      rw [eq_div_iff hne, ← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial hij)]
    rw [yattselevL_of_pos hi]
    push_cast
    rw [hdiv]
  · rw [yattselevL_eq_zero_of_lt hji, Nat.cast_zero, Finset.Icc_eq_empty_of_lt hji,
      Finset.sum_empty, mul_zero]

private lemma choose_mul_div_factorial_mul_factorial {j k : ℕ} (hk : k ≤ j) :
    j.choose k * ((2 * j)! / (j + k)!) * k ! = j ! * (2 * j).choose (j + k) := by
  have hpos : 0 < (j - k)! * (j + k)! :=
    mul_pos (Nat.factorial_pos (j - k)) (Nat.factorial_pos (j + k))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 : j.choose k * k ! * (j - k)! = j ! :=
    Nat.choose_mul_factorial_mul_factorial hk
  have h2 : ((2 * j)! / (j + k)!) * (j + k)! = (2 * j)! :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))
  have h3 : (2 * j).choose (j + k) * (j + k)! * (j - k)! = (2 * j)! := by
    have hsub : j - k = 2 * j - (j + k) := by omega
    rw [hsub]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  calc
    j.choose k * ((2 * j)! / (j + k)!) * k ! * ((j - k)! * (j + k)!)
        = (j.choose k * k ! * (j - k)!) * (((2 * j)! / (j + k)!) * (j + k)!) := by ring
    _ = j ! * (2 * j)! := by rw [h1, h2]
    _ = j ! * ((2 * j).choose (j + k) * (j + k)! * (j - k)!) := by rw [h3]
    _ = j ! * (2 * j).choose (j + k) * ((j - k)! * (j + k)!) := by ring

private lemma yattselevL_eq_sum_lahNumber {i j : ℕ} (hij : i ≤ j) :
    yattselevL i j =
      ∑ k ∈ Finset.range (j + 1),
        j.choose k * ((2 * j)! / (j + k)!) * Nat.lahNumber k i := by
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
  · rw [Finset.sum_range_succ']
    simp [yattselevL_zero_left]
  · apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos i)
    rw [factorial_mul_yattselevL hi hij, Finset.mul_sum, Finset.mul_sum]
    symm
    have hsub : Finset.Icc i j ⊆ Finset.range (j + 1) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hlah : i ! * Nat.lahNumber k i = k ! * (k - 1).choose (i - 1) :=
        Nat.factorial_mul_lahNumber (by omega) hi
      calc
        i ! * (j.choose k * ((2 * j)! / (j + k)!) * Nat.lahNumber k i)
            = (j.choose k * ((2 * j)! / (j + k)!) * k !) * (k - 1).choose (i - 1) := by
          calc
            i ! * (j.choose k * ((2 * j)! / (j + k)!) * Nat.lahNumber k i)
                = j.choose k * ((2 * j)! / (j + k)!) * (i ! * Nat.lahNumber k i) := by ring
            _ = (j.choose k * ((2 * j)! / (j + k)!) * k !) * (k - 1).choose (i - 1) := by
              rw [hlah]; ring
        _ = j ! * ((2 * j).choose (j + k) * (k - 1).choose (i - 1)) := by
          rw [choose_mul_div_factorial_mul_factorial hk.2, mul_assoc]
    · intro k hk hnot
      have hki : k < i := by
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc, not_and_or] at hnot
        omega
      rw [Nat.lahNumber_eq_zero_of_lt hki, mul_zero, mul_zero]

end Nat

/-! ### Falling-factorial polynomial $L_j(x)$ and Pochhammer expansions -/

namespace Polynomial

/-- The polynomial $L_j(X) = \sum_{i=0}^j L(i, j) X^{\underline{i}} \in R[X]$ over any ring $R$. -/
noncomputable def yattselevLPoly (R : Type*) [Ring R] (j : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (j + 1), (Nat.yattselevL i j : R) • descPochhammer R i

/-- Definitional expansion of `Polynomial.yattselevLPoly` in the falling Pochhammer basis. -/
theorem yattselevLPoly_def (R : Type*) [Ring R] (j : ℕ) :
    yattselevLPoly R j =
      ∑ i ∈ Finset.range (j + 1), (Nat.yattselevL i j : R) • descPochhammer R i :=
  rfl

/-- Pointwise evaluation of `Polynomial.yattselevLPoly` over any ring $R$. -/
@[simp, grind =]
theorem eval_yattselevLPoly (R : Type*) [Ring R] (j : ℕ) (x : R) :
    (yattselevLPoly R j).eval x =
      ∑ i ∈ Finset.range (j + 1), (Nat.yattselevL i j : R) * (descPochhammer R i).eval x := by
  rw [yattselevLPoly_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_C_mul, C_eq_natCast, eval_natCast_mul]

/-- Mapping `Polynomial.yattselevLPoly` along a ring homomorphism $f : R \to+* S$. -/
@[simp]
theorem yattselevLPoly_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (j : ℕ) :
    (yattselevLPoly R j).map f = yattselevLPoly S j := by
  rw [yattselevLPoly_def, yattselevLPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_C_mul, smul_eq_C_mul, Polynomial.map_mul, map_C, map_natCast, descPochhammer_map]

/-- Rising-Pochhammer expansion
$L_j(X) = \sum_{k=0}^j \binom{j}{k} \frac{(2j)!}{(j + k)!} X^{\overline{k}}$ in $R[X]$ over any
ring $R$. -/
theorem yattselevLPoly_eq_sum_ascPochhammer (R : Type*) [Ring R] (j : ℕ) :
    yattselevLPoly R j =
      ∑ k ∈ Finset.range (j + 1),
        (↑(j.choose k * ((2 * j)! / (j + k)!)) : R) • ascPochhammer R k := by
  symm
  calc
    ∑ k ∈ Finset.range (j + 1),
        (↑(j.choose k * ((2 * j)! / (j + k)!)) : R) • ascPochhammer R k
      = ∑ k ∈ Finset.range (j + 1),
          (↑(j.choose k * ((2 * j)! / (j + k)!)) : R) •
            ∑ i ∈ Finset.range (j + 1), (Nat.lahNumber k i : R) • descPochhammer R i := by
        refine Finset.sum_congr rfl fun k hk ↦ congrArg (_ • ·) ?_
        rw [ascPochhammer_eq_sum_lahNumber_descPochhammer R k]
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
          fun i _ hni ↦ ?_
        have hki : k < i := by simp only [Finset.mem_range, not_lt] at hni; omega
        rw [Nat.lahNumber_eq_zero_of_lt hki, Nat.cast_zero, zero_smul]
    _ = ∑ i ∈ Finset.range (j + 1),
          (∑ k ∈ Finset.range (j + 1),
            (↑(j.choose k * ((2 * j)! / (j + k)!)) : R) * (Nat.lahNumber k i : R)) •
            descPochhammer R i := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = yattselevLPoly R j := by
        rw [yattselevLPoly_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Nat.yattselevL_eq_sum_lahNumber hij]
        push_cast
        rfl

/-- Evaluation of `Polynomial.yattselevLPoly` in the rising-Pochhammer basis over any
characteristic-zero field $\mathbb{K}$:
$L_j(x) = \sum_{k=0}^j \binom{j}{k} \frac{(2j)!}{(j + k)!} (x)^{\overline{k}}$. -/
theorem eval_yattselevLPoly_eq_sum_ascPochhammer (𝕂 : Type*) [Field 𝕂] [CharZero 𝕂]
    (j : ℕ) (x : 𝕂) :
    (yattselevLPoly 𝕂 j).eval x =
      ∑ k ∈ Finset.range (j + 1),
        (j.choose k : 𝕂) * (((2 * j)! : 𝕂) / ((j + k)! : 𝕂)) * (ascPochhammer 𝕂 k).eval x := by
  have h := congrArg (Polynomial.eval x) (yattselevLPoly_eq_sum_ascPochhammer 𝕂 j)
  rw [h, eval_finsetSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hdvd : (j + k)! ∣ (2 * j)! := Nat.factorial_dvd_factorial (by omega)
  have hne : ((j + k)! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + k))
  have hdiv : (((2 * j)! / (j + k)! : ℕ) : 𝕂) = ((2 * j)! : 𝕂) / ((j + k)! : 𝕂) := by
    rw [eq_div_iff hne, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  rw [smul_eq_C_mul, eval_mul, eval_C, Nat.cast_mul, hdiv]

private lemma ascPochhammer_eval_split {𝕂 : Type*} [CommRing 𝕂] {j k : ℕ} (hk : k ≤ j) (x : 𝕂) :
    (ascPochhammer 𝕂 j).eval x =
      (ascPochhammer 𝕂 (j - k)).eval x * (ascPochhammer 𝕂 k).eval (x + ((j - k : ℕ) : 𝕂)) := by
  have hmul := congrArg (Polynomial.eval x) (ascPochhammer_mul 𝕂 (j - k) k)
  rw [Nat.sub_add_cancel hk] at hmul
  simpa [eval_mul, eval_comp] using hmul.symm

private lemma ascPochhammer_eval_shift_ne_zero {𝕂 : Type*} [Field 𝕂] {j k : ℕ} (hk : k ≤ j)
    {x : 𝕂} (hx : ∀ m < j, x + (m : 𝕂) ≠ 0) :
    (ascPochhammer 𝕂 k).eval (x + ((j - k : ℕ) : 𝕂)) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨r, hrk, hr⟩
  have hlt : (j - k) + r < j := by omega
  apply hx ((j - k) + r) hlt
  push_cast
  linear_combination hr

/-- Rational hypergeometric sum representation
$L_j(x) = (x)^{\overline{j}} \sum_{k=0}^j
\frac{(-j)^{\overline{k}} (-2j)^{\overline{k}}}{(-x - j + 1)^{\overline{k}}} \frac{(-1)^k}{k!}$
over any characteristic-zero field $\mathbb{K}$ whenever $x + m \ne 0$ for all $m < j$. -/
theorem eval_yattselevLPoly_eq_ascPochhammer_mul_sum {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (j : ℕ)
    {x : 𝕂} (hx : ∀ m < j, x + (m : 𝕂) ≠ 0) :
    (yattselevLPoly 𝕂 j).eval x =
      (ascPochhammer 𝕂 j).eval x *
        ∑ k ∈ Finset.range (j + 1),
          ((ascPochhammer 𝕂 k).eval (-(j : 𝕂)) * (ascPochhammer 𝕂 k).eval (-(2 * (j : 𝕂))) /
              (ascPochhammer 𝕂 k).eval (-x - (j : 𝕂) + 1)) *
            ((-1 : 𝕂) ^ k / (k ! : 𝕂)) := by
  rw [eval_yattselevLPoly_eq_sum_ascPochhammer, ← Finset.sum_range_reflect _ (j + 1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : j + 1 - 1 - k = j - k := by omega
  rw [hsub]
  have hneg_j : (ascPochhammer 𝕂 k).eval (-(j : 𝕂)) =
      (-1 : 𝕂) ^ k * (j.descFactorial k : 𝕂) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hneg_2j : (ascPochhammer 𝕂 k).eval (-(2 * (j : 𝕂))) =
      (-1 : 𝕂) ^ k * ((2 * j).descFactorial k : 𝕂) := by
    rw [show (2 * (j : 𝕂)) = ((2 * j : ℕ) : 𝕂) by push_cast; ring,
      ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hneg_x : (ascPochhammer 𝕂 k).eval (-x - (j : 𝕂) + 1) =
      (-1 : 𝕂) ^ k * (ascPochhammer 𝕂 k).eval (x + ((j - k : ℕ) : 𝕂)) := by
    have harg : -x - (j : 𝕂) + 1 = -(x + (j : 𝕂) - 1) := by ring
    have hshift : x + (j : 𝕂) - 1 - (k : 𝕂) + 1 = x + ((j - k : ℕ) : 𝕂) := by
      rw [Nat.cast_sub hkj]
      ring
    rw [harg, ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer,
      hshift]
  have hsplit := ascPochhammer_eval_split hkj x
  have hsh_ne := ascPochhammer_eval_shift_ne_zero hkj hx
  have hpow_ne : (-1 : 𝕂) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
  have hkf_ne : (k ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hjdf : (j.descFactorial k : 𝕂) = (k ! : 𝕂) * (j.choose (j - k) : 𝕂) := by
    rw [Nat.choose_symm hkj]
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose j k
  have h2jdf : ((2 * j).descFactorial k : 𝕂) = ((2 * j)! : 𝕂) / ((j + (j - k))! : 𝕂) := by
    have h2jk_ne : ((j + (j - k))! : 𝕂) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + (j - k)))
    rw [eq_div_iff h2jk_ne, ← Nat.cast_mul]
    congr 1
    have hidx : j + (j - k) = 2 * j - k := by omega
    rw [hidx, Nat.descFactorial_eq_factorial_mul_choose,
      mul_comm k ! ((2 * j).choose k)]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hsign : (-1 : 𝕂) ^ k * (-1 : 𝕂) ^ k = 1 := by
    rw [← mul_pow]
    simp
  rw [hsplit, hneg_j, hneg_2j, hneg_x, hjdf, h2jdf]
  have hden_ne : (-1 : 𝕂) ^ k * (ascPochhammer 𝕂 k).eval (x + ((j - k : ℕ) : 𝕂)) ≠ 0 :=
    mul_ne_zero hpow_ne hsh_ne
  field_simp [hsh_ne, hpow_ne, hkf_ne, hden_ne]
  linear_combination (j.choose (j - k) : 𝕂) * (((2 * j)! : 𝕂) / ((j + (j - k))! : 𝕂)) *
    (ascPochhammer 𝕂 (j - k)).eval x * hsign.symm

end Polynomial

/-! ### Polynomial truncation of `₂F₁` and left-hand-side evaluation -/

/-- Over any characteristic-zero topological field $\mathbb{K}$, when the first parameter of
`ordinaryHypergeometric` (`₂F₁`) is a nonpositive integer $-(j : \mathbb{K})$ ($j \in \mathbb{N}$),
its infinite series truncates to the finite sum over $k \in \{0, \dots, j\}$. -/
theorem ordinaryHypergeometric_neg_natCast_eq_sum
    {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] [TopologicalSpace 𝕂] [IsTopologicalRing 𝕂]
    (j : ℕ) (b c z : 𝕂) :
    ₂F₁ (-(j : 𝕂)) b c z =
      ∑ k ∈ Finset.range (j + 1),
        ((ascPochhammer 𝕂 k).eval (-(j : 𝕂)) * (ascPochhammer 𝕂 k).eval b /
            (ascPochhammer 𝕂 k).eval c) *
          (z ^ k / (k ! : 𝕂)) := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  rw [tsum_eq_sum (s := Finset.range (j + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul]
    simp only [div_eq_mul_inv]
    ring
  · intro k hk
    have hjk : j < k := by
      rw [Finset.mem_range, not_lt] at hk
      omega
    rw [ascPochhammer_eval_neg_natCast_of_lt hjk]
    simp

/-- Over any characteristic-zero topological field $\mathbb{K}$ and for any $N > 0$ and
$j \in \mathbb{N}$,
$j!\, 2^N \binom{N + j - 1}{j} \, {}_2F_1(-j, -2j; -N - j + 1; -1) = 2^N L_j(N)$. -/
theorem mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly
    {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] [TopologicalSpace 𝕂] [IsTopologicalRing 𝕂]
    {N j : ℕ} (hN : 0 < N) :
    (j ! : 𝕂) * (2 : 𝕂) ^ N * ((N + j - 1).choose j : 𝕂) *
        ₂F₁ (-(j : 𝕂)) (-(2 * (j : 𝕂))) (-(N : 𝕂) - (j : 𝕂) + 1) (-1 : 𝕂) =
      (2 : 𝕂) ^ N * (Polynomial.yattselevLPoly 𝕂 j).eval (N : 𝕂) := by
  have hasc : (j ! : 𝕂) * ((N + j - 1).choose j : 𝕂) = (ascPochhammer 𝕂 j).eval (N : 𝕂) := by
    rw [ascPochhammer_nat_eq_natCast_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
  have hx : ∀ m < j, (N : 𝕂) + (m : 𝕂) ≠ 0 := fun m _ ↦ by
    exact_mod_cast (Nat.add_pos_left hN m).ne'
  rw [ordinaryHypergeometric_neg_natCast_eq_sum,
    Polynomial.eval_yattselevLPoly_eq_ascPochhammer_mul_sum j hx]
  calc
    (j ! : 𝕂) * (2 : 𝕂) ^ N * ((N + j - 1).choose j : 𝕂) *
        ∑ k ∈ Finset.range (j + 1),
          ((ascPochhammer 𝕂 k).eval (-(j : 𝕂)) * (ascPochhammer 𝕂 k).eval (-(2 * (j : 𝕂))) /
              (ascPochhammer 𝕂 k).eval (-(N : 𝕂) - (j : 𝕂) + 1)) *
            ((-1 : 𝕂) ^ k / (k ! : 𝕂))
      = (2 : 𝕂) ^ N * (((j ! : 𝕂) * ((N + j - 1).choose j : 𝕂)) *
          ∑ k ∈ Finset.range (j + 1),
            ((ascPochhammer 𝕂 k).eval (-(j : 𝕂)) * (ascPochhammer 𝕂 k).eval (-(2 * (j : 𝕂))) /
                (ascPochhammer 𝕂 k).eval (-(N : 𝕂) - (j : 𝕂) + 1)) *
              ((-1 : 𝕂) ^ k / (k ! : 𝕂))) := by ring
    _ = (2 : 𝕂) ^ N * ((ascPochhammer 𝕂 j).eval (N : 𝕂) *
          ∑ k ∈ Finset.range (j + 1),
            ((ascPochhammer 𝕂 k).eval (-(j : 𝕂)) * (ascPochhammer 𝕂 k).eval (-(2 * (j : 𝕂))) /
                (ascPochhammer 𝕂 k).eval (-(N : 𝕂) - (j : 𝕂) + 1)) *
              ((-1 : 𝕂) ^ k / (k ! : 𝕂))) := by rw [hasc]

namespace Real

/-- Real evaluation of the hypergeometric left-hand side for positive integer $N > 0$ and any
$j \in \mathbb{N}$:
$j!\, 2^N \binom{N + j - 1}{j} \, {}_2F_1(-j, -2j; -N - j + 1; -1) = 2^N L_j(N)$. -/
theorem mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly
    {N j : ℕ} (hN : 0 < N) :
    (j ! : ℝ) * (2 : ℝ) ^ N * ((N + j - 1).choose j : ℝ) *
        ₂F₁ (-(j : ℝ)) (-(2 * (j : ℝ))) (-(N : ℝ) - (j : ℝ) + 1) (-1 : ℝ) =
      (2 : ℝ) ^ N * (Polynomial.yattselevLPoly ℝ j).eval (N : ℝ) :=
  Papers.arxiv_2401_09562.mul_choose_ordinaryHypergeometric_eq_two_pow_yattselevLPoly hN

end Real

end Papers.arxiv_2401_09562
