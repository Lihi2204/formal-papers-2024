module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "New formulas involving
   Bernoulli and Stirling numbers of both kinds", arXiv:2410.05207,
   https://arxiv.org/abs/2410.05207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05207.Preliminaries

/-!
# Reciprocal Formulas Involving Bernoulli and Stirling Numbers of Both Kinds

This module formalizes the reciprocal and first-kind summation identities in Section 2 of Bakir
Farhi, *New Formulas Involving Bernoulli and Stirling Numbers of Both Kinds* (`arXiv:2410.05207`),
under standard Lean axioms: the falling-factorial expansion of $B_n(X)$ and expression of $B_n$
via $B_k^*$, Stirling sequence inversion over arbitrary rings and inverse formulas for $B_n^*$ and
$X^{\underline{n}}$, the Quaintance–Gould–Cereceda mixed Stirling sums and unbounded series
evaluations, and the shifted-denominator formula for $\sum_{k=0}^n (-1)^k \frac{k!}{k + r} S(n, k)$
with its specializations at $r = 1, 2, 3$.

## Main declarations

- **Falling-factorial expansion of $B_n(X)$ and expression of $B_n$ via $B_k^*$**:
  `bernoulli_eq_add_sum_stirlingSecond_descPochhammer`,
  `map_bernoulli_eq_add_sum_stirlingSecond_descPochhammer`,
  `aeval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer`,
  `eval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer`,
  `complex_aeval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer`,
  `bernoulli_eq_neg_sum_stirlingSecond_mul_bernoulliSecond`,
  `algebraMap_bernoulli_eq_neg_sum_stirlingSecond_mul_bernoulliSecond`.
- **Stirling sequence inversion and reciprocal formulas for $B_n^*$ and $X^{\underline{n}}$**:
  `stirling_seq_inversion_iff`, `complex_stirling_seq_inversion_iff`,
  `bernoulliSecond_eq_neg_sum_signedStirlingFirst_mul_bernoulli`,
  `algebraMap_bernoulliSecond_eq_neg_sum_signedStirlingFirst_mul_bernoulli`,
  `descPochhammer_eq_bernoulliSecond_add_sum_signedStirlingFirst_bernoulli`,
  `map_descPochhammer_eq_bernoulliSecond_add_sum`,
  `aeval_descPochhammer_eq_bernoulliSecond_add_sum`,
  `eval_descPochhammer_eq_bernoulliSecond_add_sum`,
  `complex_eval_descPochhammer_eq_bernoulliSecond_add_sum`.
- **Mixed Stirling sums for first-kind Bernoulli numbers**:
  `sum_Icc_stirlingSecond_pred_mul_signedStirlingFirst_div`,
  `summable_pos_stirlingSecond_pred_mul_signedStirlingFirst_div`,
  `hasSum_pos_stirlingSecond_pred_mul_signedStirlingFirst_div`,
  `tsum_pos_stirlingSecond_pred_mul_signedStirlingFirst_div`,
  `bernoulli_eq_sum_neg_one_pow_factorial_div_succ_mul_stirlingSecond`,
  `sum_Icc_stirlingSecond_mul_signedStirlingFirst_div`,
  `sum_Icc_stirlingSecond_mul_signedStirlingFirst_div_of_ne`,
  `sum_Icc_stirlingSecond_mul_signedStirlingFirst_div_succ`.
- **Shifted-denominator Stirling sums of the second kind and specializations**:
  `sum_neg_one_pow_factorial_div_add_mul_stirlingSecond`,
  `sum_neg_one_pow_factorial_div_add_mul_stirlingSecond_stirlingFirst`,
  `sum_neg_one_pow_factorial_div_add_one_mul_stirlingSecond`,
  `sum_neg_one_pow_factorial_div_add_two_mul_stirlingSecond`,
  `sum_neg_one_pow_factorial_div_add_three_mul_stirlingSecond`.

## Source correspondence

Source file: `main.tex`, Section 2 (`\label{sec2}`, lines 178–333
and 441–495):

- `\label{t1}` (lines 182–203): `bernoulli_eq_add_sum_stirlingSecond_descPochhammer`,
  `map_bernoulli_eq_add_sum_stirlingSecond_descPochhammer`,
  `aeval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer`,
  `eval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer`,
  `complex_aeval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer`
- `\label{c1}` (lines 207–216): `bernoulli_eq_neg_sum_stirlingSecond_mul_bernoulliSecond`,
  `algebraMap_bernoulli_eq_neg_sum_stirlingSecond_mul_bernoulliSecond`
- `\label{l1}` (lines 220–230): `stirling_seq_inversion_iff`, `complex_stirling_seq_inversion_iff`
- `\label{t2}` (lines 234–247): `bernoulliSecond_eq_neg_sum_signedStirlingFirst_mul_bernoulli`,
  `algebraMap_bernoulliSecond_eq_neg_sum_signedStirlingFirst_mul_bernoulli`
- `\label{t3}` (lines 249–262):
  `descPochhammer_eq_bernoulliSecond_add_sum_signedStirlingFirst_bernoulli`,
  `map_descPochhammer_eq_bernoulliSecond_add_sum`,
  `aeval_descPochhammer_eq_bernoulliSecond_add_sum`,
  `eval_descPochhammer_eq_bernoulliSecond_add_sum`,
  `complex_eval_descPochhammer_eq_bernoulliSecond_add_sum`
- `\label{c2}` + Remark (lines 266–297):
  `sum_Icc_stirlingSecond_pred_mul_signedStirlingFirst_div`,
  `summable_pos_stirlingSecond_pred_mul_signedStirlingFirst_div`,
  `hasSum_pos_stirlingSecond_pred_mul_signedStirlingFirst_div`,
  `tsum_pos_stirlingSecond_pred_mul_signedStirlingFirst_div`
- `\label{c3}` (lines 301–310): `bernoulli_eq_sum_neg_one_pow_factorial_div_succ_mul_stirlingSecond`
- `\label{c4}` (lines 314–332): `sum_Icc_stirlingSecond_mul_signedStirlingFirst_div`,
  `sum_Icc_stirlingSecond_mul_signedStirlingFirst_div_of_ne`,
  `sum_Icc_stirlingSecond_mul_signedStirlingFirst_div_succ`
- `\label{t5}` + Examples (`\label{eq21}`, lines 443–494):
  `sum_neg_one_pow_factorial_div_add_mul_stirlingSecond`,
  `sum_neg_one_pow_factorial_div_add_mul_stirlingSecond_stirlingFirst`,
  `sum_neg_one_pow_factorial_div_add_one_mul_stirlingSecond`,
  `sum_neg_one_pow_factorial_div_add_two_mul_stirlingSecond`,
  `sum_neg_one_pow_factorial_div_add_three_mul_stirlingSecond`

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial PaperLib
open scoped Polynomial

namespace Papers.arxiv_2410_05207

/-! ### 1. Falling-factorial expansion of $B_n(X)$ and expression of $B_n$ via $B_k^*$ -/

private lemma eval_zero_descPochhammer_of_one_le {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (descPochhammer R k).eval 0 = 0 := by
  cases k with
  | zero => omega
  | succ j => simp [descPochhammer_succ_left]

private lemma sum_Icc_one_succ_eq_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = ∑ j ∈ Finset.range (m + 1), f (j + 1) := by
  symm
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro i _ j _ hij; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- Falling-factorial basis expansion of the $n$-th Bernoulli polynomial in $\mathbb{Q}[X]$:
$B_n(X) = B_n + \sum_{k=1}^n \frac{n}{k} S(n - 1, k - 1) X^{\underline{k}}$ for all
$n \in \mathbb{N}$. -/
theorem bernoulli_eq_add_sum_stirlingSecond_descPochhammer (n : ℕ) :
    Polynomial.bernoulli n =
      C (_root_.bernoulli n) +
        ∑ k ∈ Finset.Icc 1 n,
          C ((n : ℚ) / (k : ℚ) * (Nat.stirlingSecond (n - 1) (k - 1) : ℚ)) *
            descPochhammer ℚ k := by
  cases n with
  | zero => simp
  | succ m =>
    let R_poly : ℚ[X] :=
      ∑ k ∈ Finset.Icc 1 (m + 1),
        C (((m + 1 : ℕ) : ℚ) / (k : ℚ) * (Nat.stirlingSecond m (k - 1) : ℚ)) *
          descPochhammer ℚ k
    have hR_reindex :
        R_poly =
          ∑ j ∈ Finset.range (m + 1),
            (((m + 1 : ℕ) : ℚ) * (Nat.stirlingSecond m j : ℚ)) •
              (C (1 / ((j : ℚ) + 1)) * descPochhammer ℚ (j + 1)) := by
      dsimp only [R_poly]
      rw [sum_Icc_one_succ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_sub_cancel, smul_eq_C_mul, ← mul_assoc, ← C_mul]
      congr 2; push_cast; ring
    have hfwd : Polynomial.fwdDiffLinearMap (Polynomial.bernoulli (m + 1)) =
        Polynomial.fwdDiffLinearMap R_poly := by
      rw [hR_reindex, map_sum]
      have hsum :
          ∑ j ∈ Finset.range (m + 1),
              Polynomial.fwdDiffLinearMap
                ((((m + 1 : ℕ) : ℚ) * (Nat.stirlingSecond m j : ℚ)) •
                  (C (1 / ((j : ℚ) + 1)) * descPochhammer ℚ (j + 1))) =
            ((m + 1 : ℕ) : ℚ) •
              ∑ j ∈ Finset.range (m + 1),
                C (Nat.stirlingSecond m j : ℚ) * descPochhammer ℚ j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdiv :
            Polynomial.fwdDiffLinearMap (C (1 / ((j : ℚ) + 1)) * descPochhammer ℚ (j + 1)) =
              descPochhammer ℚ j :=
          fwdDiff_descPochhammer_div_succ j
        rw [LinearMap.map_smul, hdiv, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← C_mul]
      rw [hsum, ← X_pow_eq_sum_stirlingSecond_mul_descPochhammer m, fwdDiff_bernoulli (m + 1),
        Nat.add_sub_cancel]
    obtain ⟨c, hc⟩ := fwdDiffLinearMap_eq_fwdDiffLinearMap_iff.mp hfwd
    have hR_zero : R_poly.eval 0 = 0 := by
      dsimp only [R_poly]
      rw [eval_finsetSum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [eval_mul, eval_zero_descPochhammer_of_one_le (Finset.mem_Icc.mp hk).1, mul_zero]
    have hc_eq : _root_.bernoulli (m + 1) = c := by
      have heval := congrArg (Polynomial.eval 0) hc
      rw [bernoulli_eval_zero_eq, eval_add, hR_zero, zero_add, eval_C] at heval
      exact heval
    rw [Nat.add_sub_cancel, hc, ← hc_eq, add_comm]

/-- Falling-factorial expansion of the mapped Bernoulli polynomial in $R[X]$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem map_bernoulli_eq_add_sum_stirlingSecond_descPochhammer {R : Type*} [CommRing R]
    [Algebra ℚ R] (n : ℕ) :
    (Polynomial.bernoulli n).map (algebraMap ℚ R) =
      C (algebraMap ℚ R (_root_.bernoulli n)) +
        ∑ k ∈ Finset.Icc 1 n,
          C (algebraMap ℚ R ((n : ℚ) / (k : ℚ) * (Nat.stirlingSecond (n - 1) (k - 1) : ℚ))) *
            descPochhammer R k := by
  have h := congrArg (Polynomial.map (algebraMap ℚ R))
    (bernoulli_eq_add_sum_stirlingSecond_descPochhammer n)
  simpa only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    descPochhammer_map] using h

/-- Algebra-evaluation form of the falling-factorial expansion of $B_n(X)$ at any element $x \in R$
of a commutative $\mathbb{Q}$-algebra $R$. -/
theorem aeval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer {R : Type*} [CommRing R]
    [Algebra ℚ R] (n : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.bernoulli n) =
      algebraMap ℚ R (_root_.bernoulli n) +
        ∑ k ∈ Finset.Icc 1 n,
          algebraMap ℚ R ((n : ℚ) / (k : ℚ) * (Nat.stirlingSecond (n - 1) (k - 1) : ℚ)) *
            (descPochhammer R k).eval x := by
  rw [← Polynomial.eval_map_algebraMap, map_bernoulli_eq_add_sum_stirlingSecond_descPochhammer]
  simp only [eval_add, eval_C, eval_finsetSum, eval_mul]

/-- Pointwise rational evaluation of $B_n(x)$ in the falling-factorial basis for
$x \in \mathbb{Q}$. -/
theorem eval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer (n : ℕ) (x : ℚ) :
    (Polynomial.bernoulli n).eval x =
      _root_.bernoulli n +
        ∑ k ∈ Finset.Icc 1 n,
          (n : ℚ) / (k : ℚ) * (Nat.stirlingSecond (n - 1) (k - 1) : ℚ) *
            (descPochhammer ℚ k).eval x := by
  simpa using aeval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer n x

/-- Complex evaluation $B_n(z) = B_n + \sum_{k=1}^n \frac{n}{k} S(n - 1, k - 1) z^{\underline{k}}$
for all $n \in \mathbb{N}$ and $z \in \mathbb{C}$. -/
theorem complex_aeval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer (n : ℕ) (z : ℂ) :
    Polynomial.aeval z (Polynomial.bernoulli n) =
      (_root_.bernoulli n : ℂ) +
        ∑ k ∈ Finset.Icc 1 n,
          ((n : ℂ) / (k : ℂ) * (Nat.stirlingSecond (n - 1) (k - 1) : ℂ)) *
            (descPochhammer ℂ k).eval z := by
  simpa using aeval_bernoulli_eq_add_sum_stirlingSecond_descPochhammer n z

/-- Expression of the $n$-th Bernoulli number of the first kind in terms of Bernoulli and Stirling
numbers of the second kind:
$B_n = -\sum_{k=1}^n \frac{n}{k} S(n - 1, k - 1) B_k^*$ for all $n \ge 1$. -/
theorem bernoulli_eq_neg_sum_stirlingSecond_mul_bernoulliSecond {n : ℕ} (hn : 1 ≤ n) :
    _root_.bernoulli n =
      - ∑ k ∈ Finset.Icc 1 n,
          (n : ℚ) / (k : ℚ) * (Nat.stirlingSecond (n - 1) (k - 1) : ℚ) * bernoulliSecond k := by
  have hant := congrArg (fun P : ℚ[X] ↦ (Polynomial.antiderivLinearMap P).eval 1)
    (bernoulli_eq_add_sum_stirlingSecond_descPochhammer n)
  rw [map_add, map_sum, eval_add, eval_finsetSum,
    Polynomial.antiderivLinearMap_apply (Polynomial.bernoulli n),
    eval_one_antideriv_bernoulli hn] at hant
  have hconst : (Polynomial.antiderivLinearMap (C (_root_.bernoulli n))).eval 1 =
      _root_.bernoulli n := by
    have hC : (C (_root_.bernoulli n) : ℚ[X]) = (_root_.bernoulli n) • (X : ℚ[X]) ^ 0 := by
      simp [Algebra.smul_def]
    rw [hC, LinearMap.map_smul, Polynomial.antiderivLinearMap_apply, Polynomial.antideriv_X_pow]
    simp
  have hsum :
      ∑ k ∈ Finset.Icc 1 n,
          (Polynomial.antiderivLinearMap
            (C ((n : ℚ) / (k : ℚ) * (Nat.stirlingSecond (n - 1) (k - 1) : ℚ)) *
              descPochhammer ℚ k)).eval 1 =
        ∑ k ∈ Finset.Icc 1 n,
          (n : ℚ) / (k : ℚ) * (Nat.stirlingSecond (n - 1) (k - 1) : ℚ) * bernoulliSecond k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_eq_C_mul, LinearMap.map_smul, Polynomial.antiderivLinearMap_apply, eval_smul,
      smul_eq_mul, ← bernoulliSecond_eq_antideriv_descPochhammer]
  rw [hconst, hsum] at hant
  linarith

/-- Image of $B_n = -\sum_{k=1}^n \frac{n}{k} S(n - 1, k - 1) B_k^*$ in any commutative
$\mathbb{Q}$-algebra $R$ for $n \ge 1$. -/
theorem algebraMap_bernoulli_eq_neg_sum_stirlingSecond_mul_bernoulliSecond {R : Type*}
    [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    algebraMap ℚ R (_root_.bernoulli n) =
      - ∑ k ∈ Finset.Icc 1 n,
          algebraMap ℚ R ((n : ℚ) / (k : ℚ) * (Nat.stirlingSecond (n - 1) (k - 1) : ℚ)) *
            algebraMap ℚ R (bernoulliSecond k) := by
  have h := congrArg (algebraMap ℚ R) (bernoulli_eq_neg_sum_stirlingSecond_mul_bernoulliSecond hn)
  simpa only [map_neg, map_sum, map_mul] using h

/-! ### 2. Stirling sequence inversion and inverse formulas for $B_n^*$ and $X^{\underline{n}}$ -/

private lemma lowerTriangular_int_seq_transfer {R : Type*} [Ring R] (A B : ℕ → ℕ → ℤ)
    (hB0 : ∀ {n k : ℕ}, n < k → B n k = 0)
    (horth : ∀ {n m : ℕ}, m ≤ n →
      ∑ i ∈ Finset.Icc m n, A n i * B i m = if n = m then 1 else 0)
    (u v : ℕ → R)
    (hu : ∀ n : ℕ, u n = ∑ k ∈ Finset.range (n + 1), (B n k : R) * v k) :
    ∀ n : ℕ, v n = ∑ k ∈ Finset.range (n + 1), (A n k : R) * u k := by
  intro n
  have hexpand :
      ∑ k ∈ Finset.range (n + 1), (A n k : R) * u k =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          ((A n k * B k j : ℤ) : R) * v j := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hu k, Finset.mul_sum]
    have hsub :
        ∑ j ∈ Finset.range (k + 1), (A n k : R) * ((B k j : R) * v j) =
          ∑ j ∈ Finset.range (n + 1), (A n k : R) * ((B k j : R) * v j) := by
      refine Finset.sum_subset (Finset.range_mono (by rw [Finset.mem_range] at hk; omega)) ?_
      intro j _ hjk
      rw [hB0 (by rw [Finset.mem_range] at hjk; omega), Int.cast_zero, zero_mul, mul_zero]
    rw [hsub]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, ← Int.cast_mul]
  rw [hexpand, Finset.sum_comm]
  have hsum :
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          ((A n k * B k j : ℤ) : R) * v j =
        ∑ j ∈ Finset.range (n + 1), (if n = j then (1 : R) else 0) * v j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_mul, ← Int.cast_sum]
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hIcc :
        ∑ k ∈ Finset.range (n + 1), A n k * B k j = ∑ k ∈ Finset.Icc j n, A n k * B k j := by
      symm
      refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
        (by rw [Finset.mem_Icc] at hk; omega)) fun k hk hkj ↦ ?_
      rw [hB0 (by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hkj; omega), mul_zero]
    rw [hIcc, horth hjn]
    split_ifs <;> simp
  rw [hsum]
  simp [Finset.mem_range]

/-- Stirling sequence inversion over an arbitrary ring $R$: for any two sequences
$u, v : \mathbb{N} \to R$, $u_n = \sum_{k=0}^n s(n, k) v_k$ holds for all $n \in \mathbb{N}$ if
and only if $v_n = \sum_{k=0}^n S(n, k) u_k$ holds for all $n \in \mathbb{N}$. -/
theorem stirling_seq_inversion_iff {R : Type*} [Ring R] (u v : ℕ → R) :
    (∀ n : ℕ, u n = ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : R) * v k) ↔
      (∀ n : ℕ, v n = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * u k) := by
  constructor
  · intro hu
    have h := lowerTriangular_int_seq_transfer
      (fun n k ↦ (Nat.stirlingSecond n k : ℤ)) Nat.signedStirlingFirst
      (fun hlt ↦ Nat.signedStirlingFirst_eq_zero_of_lt hlt)
      (fun hmn ↦ sum_Icc_stirlingSecond_mul_signedStirlingFirst hmn) u v hu
    simpa only [Int.cast_natCast] using h
  · intro hv
    refine lowerTriangular_int_seq_transfer
      Nat.signedStirlingFirst (fun n k ↦ (Nat.stirlingSecond n k : ℤ))
      (fun hlt ↦ by rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero])
      (fun hmn ↦ sum_Icc_signedStirlingFirst_mul_stirlingSecond hmn) v u ?_
    simpa only [Int.cast_natCast] using hv

/-- Complex-sequence Stirling inversion equivalence: for two complex sequences
$(u_n)_{n \in \mathbb{N}}$ and $(v_n)_{n \in \mathbb{N}}$, the relations
$u_n = \sum_{k=0}^n s(n, k) v_k$ ($\forall n \in \mathbb{N}$) and
$v_n = \sum_{k=0}^n S(n, k) u_k$ ($\forall n \in \mathbb{N}$) are equivalent. -/
theorem complex_stirling_seq_inversion_iff (u v : ℕ → ℂ) :
    (∀ n : ℕ, u n = ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : ℂ) * v k) ↔
      (∀ n : ℕ, v n = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℂ) * u k) :=
  stirling_seq_inversion_iff u v

/-- Expression of the $n$-th Bernoulli number of the second kind in terms of Bernoulli and Stirling
numbers of the first kind:
$B_n^* = -\sum_{k=1}^n \frac{n}{k} s(n - 1, k - 1) B_k$ for all $n \ge 1$. -/
theorem bernoulliSecond_eq_neg_sum_signedStirlingFirst_mul_bernoulli {n : ℕ} (hn : 1 ≤ n) :
    bernoulliSecond n =
      - ∑ k ∈ Finset.Icc 1 n,
          (n : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst (n - 1) (k - 1) : ℚ) *
            _root_.bernoulli k := by
  let u : ℕ → ℚ := fun m ↦ -(bernoulliSecond (m + 1) / ((m : ℚ) + 1))
  let v : ℕ → ℚ := fun m ↦ _root_.bernoulli (m + 1) / ((m : ℚ) + 1)
  have hv : ∀ m : ℕ, v m = ∑ j ∈ Finset.range (m + 1), (Nat.stirlingSecond m j : ℚ) * u j := by
    intro m
    have hc1 := bernoulli_eq_neg_sum_stirlingSecond_mul_bernoulliSecond (Nat.le_add_left 1 m)
    rw [Nat.add_sub_cancel, sum_Icc_one_succ_eq_sum_range] at hc1
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    dsimp only [u, v]
    rw [hc1, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    field_simp [hm1]
  have hu := (stirling_seq_inversion_iff u v).mpr hv
  cases n with
  | zero => omega
  | succ m =>
    have hum := hu m
    dsimp only [u, v] at hum
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, sum_Icc_one_succ_eq_sum_range]
    have hmul :
        bernoulliSecond (m + 1) =
          -(((m : ℚ) + 1) *
            ∑ j ∈ Finset.range (m + 1),
              (Nat.signedStirlingFirst m j : ℚ) * (_root_.bernoulli (j + 1) / ((j : ℚ) + 1))) := by
      have h1 := congrArg (fun x : ℚ ↦ -(((m : ℚ) + 1) * x)) hum
      have hlhs : -(((m : ℚ) + 1) * -(bernoulliSecond (m + 1) / ((m : ℚ) + 1))) =
          bernoulliSecond (m + 1) := by field_simp [hm1]
      rwa [hlhs] at h1
    rw [hmul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]; ring

/-- Image of $B_n^* = -\sum_{k=1}^n \frac{n}{k} s(n - 1, k - 1) B_k$ in any commutative
$\mathbb{Q}$-algebra $R$ for $n \ge 1$. -/
theorem algebraMap_bernoulliSecond_eq_neg_sum_signedStirlingFirst_mul_bernoulli {R : Type*}
    [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    algebraMap ℚ R (bernoulliSecond n) =
      - ∑ k ∈ Finset.Icc 1 n,
          algebraMap ℚ R ((n : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst (n - 1) (k - 1) : ℚ)) *
            algebraMap ℚ R (_root_.bernoulli k) := by
  have h := congrArg (algebraMap ℚ R)
    (bernoulliSecond_eq_neg_sum_signedStirlingFirst_mul_bernoulli hn)
  simpa only [map_neg, map_sum, map_mul] using h

/-- Expansion of the falling factorial polynomial $X^{\underline{n}}$ in the basis of Bernoulli
polynomials in $\mathbb{Q}[X]$:
$X^{\underline{n}} = B_n^* + \sum_{k=1}^n \frac{n}{k} s(n - 1, k - 1) B_k(X)$ for all
$n \in \mathbb{N}$. -/
theorem descPochhammer_eq_bernoulliSecond_add_sum_signedStirlingFirst_bernoulli (n : ℕ) :
    descPochhammer ℚ n =
      C (bernoulliSecond n) +
        ∑ k ∈ Finset.Icc 1 n,
          C ((n : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst (n - 1) (k - 1) : ℚ)) *
            Polynomial.bernoulli k := by
  cases n with
  | zero => simp
  | succ m =>
    let u : ℕ → ℚ[X] := fun j ↦ C (1 / ((j : ℚ) + 1)) * descPochhammer ℚ (j + 1)
    let v : ℕ → ℚ[X] := fun j ↦
      C (1 / ((j : ℚ) + 1)) * (Polynomial.bernoulli (j + 1) - C (_root_.bernoulli (j + 1)))
    have hv : ∀ j : ℕ, v j = ∑ i ∈ Finset.range (j + 1), (Nat.stirlingSecond j i : ℚ[X]) * u i := by
      intro j
      have ht1 := bernoulli_eq_add_sum_stirlingSecond_descPochhammer (j + 1)
      rw [Nat.add_sub_cancel, sum_Icc_one_succ_eq_sum_range] at ht1
      have hsub :
          Polynomial.bernoulli (j + 1) - C (_root_.bernoulli (j + 1)) =
            ∑ i ∈ Finset.range (j + 1),
              C (((j + 1 : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ) * (Nat.stirlingSecond j i : ℚ)) *
                descPochhammer ℚ (i + 1) := by
        rw [ht1, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.add_sub_cancel]
      dsimp only [u, v]
      rw [hsub, Finset.mul_sum]
      have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← C_eq_natCast, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_add, Nat.cast_one]
      congr 2; field_simp [hj1]
    have hum := (stirling_seq_inversion_iff u v).mpr hv m
    dsimp only [u, v] at hum
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hpoch :
        descPochhammer ℚ (m + 1) =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            C (((m + 1 : ℕ) : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst m (k - 1) : ℚ)) *
              (Polynomial.bernoulli k - C (_root_.bernoulli k)) := by
      have hmul := congrArg (fun P : ℚ[X] ↦ C ((m : ℚ) + 1) * P) hum
      have hlhs : C ((m : ℚ) + 1) * (C (1 / ((m : ℚ) + 1)) * descPochhammer ℚ (m + 1)) =
          descPochhammer ℚ (m + 1) := by
        rw [← mul_assoc, ← C_mul, mul_one_div_cancel hm1, map_one, one_mul]
      rw [hlhs, Finset.mul_sum] at hmul
      rw [sum_Icc_one_succ_eq_sum_range, hmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.add_sub_cancel, ← C_eq_intCast, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
      congr 2; push_cast; ring
    rw [Nat.add_sub_cancel, hpoch]
    have hsplit :
        ∑ k ∈ Finset.Icc 1 (m + 1),
            C (((m + 1 : ℕ) : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst m (k - 1) : ℚ)) *
              (Polynomial.bernoulli k - C (_root_.bernoulli k)) =
          (∑ k ∈ Finset.Icc 1 (m + 1),
              C (((m + 1 : ℕ) : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst m (k - 1) : ℚ)) *
                Polynomial.bernoulli k) -
            C (∑ k ∈ Finset.Icc 1 (m + 1),
                ((m + 1 : ℕ) : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst m (k - 1) : ℚ) *
                  _root_.bernoulli k) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_sub, ← C_mul]
    have ht2 := bernoulliSecond_eq_neg_sum_signedStirlingFirst_mul_bernoulli (Nat.le_add_left 1 m)
    rw [Nat.add_sub_cancel] at ht2
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 (m + 1),
            ((m + 1 : ℕ) : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst m (k - 1) : ℚ) *
              _root_.bernoulli k = -bernoulliSecond (m + 1) := by linarith
    rw [hsplit, hsum_eq, map_neg, sub_neg_eq_add, add_comm]

/-- Expansion of `descPochhammer R n` in mapped Bernoulli polynomials in $R[X]$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem map_descPochhammer_eq_bernoulliSecond_add_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    descPochhammer R n =
      C (algebraMap ℚ R (bernoulliSecond n)) +
        ∑ k ∈ Finset.Icc 1 n,
          C (algebraMap ℚ R ((n : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst (n - 1) (k - 1) : ℚ))) *
            (Polynomial.bernoulli k).map (algebraMap ℚ R) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ R))
    (descPochhammer_eq_bernoulliSecond_add_sum_signedStirlingFirst_bernoulli n)
  simpa only [descPochhammer_map, Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_mul] using h

/-- Pointwise evaluation of $x^{\underline{n}}$ in terms of Bernoulli polynomial evaluations
$B_k(x)$ over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem aeval_descPochhammer_eq_bernoulliSecond_add_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    (descPochhammer R n).eval x =
      algebraMap ℚ R (bernoulliSecond n) +
        ∑ k ∈ Finset.Icc 1 n,
          algebraMap ℚ R ((n : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst (n - 1) (k - 1) : ℚ)) *
            Polynomial.aeval x (Polynomial.bernoulli k) := by
  have h := congrArg (Polynomial.eval x) (map_descPochhammer_eq_bernoulliSecond_add_sum (R := R) n)
  simpa only [eval_add, eval_C, eval_finsetSum, eval_mul, Polynomial.eval_map_algebraMap] using h

/-- Pointwise rational evaluation of $x^{\underline{n}}$ in terms of $B_n^*$ and $B_k(x)$ for
$x \in \mathbb{Q}$. -/
theorem eval_descPochhammer_eq_bernoulliSecond_add_sum (n : ℕ) (x : ℚ) :
    (descPochhammer ℚ n).eval x =
      bernoulliSecond n +
        ∑ k ∈ Finset.Icc 1 n,
          (n : ℚ) / (k : ℚ) * (Nat.signedStirlingFirst (n - 1) (k - 1) : ℚ) *
            (Polynomial.bernoulli k).eval x := by
  simpa using aeval_descPochhammer_eq_bernoulliSecond_add_sum n x

/-- Complex evaluation $z^{\underline{n}} = B_n^* + \sum_{k=1}^n \frac{n}{k} s(n - 1, k - 1) B_k(z)$
for all $n \in \mathbb{N}$ and $z \in \mathbb{C}$. -/
theorem complex_eval_descPochhammer_eq_bernoulliSecond_add_sum (n : ℕ) (z : ℂ) :
    (descPochhammer ℂ n).eval z =
      (bernoulliSecond n : ℂ) +
        ∑ k ∈ Finset.Icc 1 n,
          ((n : ℂ) / (k : ℂ) * (Nat.signedStirlingFirst (n - 1) (k - 1) : ℂ)) *
            Polynomial.aeval z (Polynomial.bernoulli k) := by
  simpa using aeval_descPochhammer_eq_bernoulliSecond_add_sum n z

/-! ### 3. Mixed Stirling sums for Bernoulli numbers of the first kind -/

/-- Closed form for the mixed Stirling sum with shifted second-kind index:
$\sum_{k \le i \le n} \frac{S(n - 1, i - 1) s(i, k)}{i} = \frac{1}{n} \binom{n}{k} B_{n - k}$
for all $n, k \in \mathbb{N}$ with $1 \le k \le n$. -/
theorem sum_Icc_stirlingSecond_pred_mul_signedStirlingFirst_div {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n,
        (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) * (Nat.signedStirlingFirst i k : ℚ) / (i : ℚ) =
      (1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * _root_.bernoulli (n - k) := by
  have hn : 1 ≤ n := le_trans hk hkn
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hcoeff := congrArg (fun P : ℚ[X] ↦ P.coeff k)
    (bernoulli_eq_add_sum_stirlingSecond_descPochhammer n)
  have hlhs : (Polynomial.bernoulli n).coeff k =
      (n.choose k : ℚ) * _root_.bernoulli (n - k) := by
    rw [bernoulli_eq_sum_choose_bernoulli_mul_X_pow n, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))]
  have hrhs :
      (C (_root_.bernoulli n) +
          ∑ i ∈ Finset.Icc 1 n,
            C ((n : ℚ) / (i : ℚ) * (Nat.stirlingSecond (n - 1) (i - 1) : ℚ)) *
              descPochhammer ℚ i).coeff k =
        (n : ℚ) * ∑ i ∈ Finset.Icc k n,
          (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) *
            (Nat.signedStirlingFirst i k : ℚ) / (i : ℚ) := by
    rw [coeff_add, coeff_C, ite_eq_right hk0, zero_add, finsetSum_coeff]
    have hrestrict :
        ∑ i ∈ Finset.Icc 1 n,
            (C ((n : ℚ) / (i : ℚ) * (Nat.stirlingSecond (n - 1) (i - 1) : ℚ)) *
              descPochhammer ℚ i).coeff k =
          ∑ i ∈ Finset.Icc k n,
            (C ((n : ℚ) / (i : ℚ) * (Nat.stirlingSecond (n - 1) (i - 1) : ℚ)) *
              descPochhammer ℚ i).coeff k := by
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_Icc.mpr
        ⟨le_trans hk (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩) fun i hi hik ↦ ?_
      rw [coeff_C_mul, coeff_descPochhammer,
        Nat.signedStirlingFirst_eq_zero_of_lt (by rw [Finset.mem_Icc] at hi hik; omega),
        Int.cast_zero, mul_zero]
    rw [hrestrict, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_C_mul, coeff_descPochhammer]; ring
  rw [hlhs, hrhs] at hcoeff
  calc
    ∑ i ∈ Finset.Icc k n,
        (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) * (Nat.signedStirlingFirst i k : ℚ) / (i : ℚ)
        = (1 : ℚ) / (n : ℚ) * ((n : ℚ) * ∑ i ∈ Finset.Icc k n,
            (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) *
              (Nat.signedStirlingFirst i k : ℚ) / (i : ℚ)) := by field_simp [hn0]
    _ = (1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * _root_.bernoulli (n - k) := by
          rw [← hcoeff, mul_assoc]

/-- Summability over positive integers $\{i \in \mathbb{N} \mid 1 \le i\}$ of
$i \mapsto \frac{S(n - 1, i - 1) s(i, k)}{i}$ for all $n, k \in \mathbb{N}$. -/
theorem summable_pos_stirlingSecond_pred_mul_signedStirlingFirst_div (n k : ℕ) :
    Summable (fun i : {i : ℕ // 1 ≤ i} ↦
      (Nat.stirlingSecond (n - 1) (i.1 - 1) : ℚ) *
        (Nat.signedStirlingFirst i.1 k : ℚ) / (i.1 : ℚ)) := by
  refine summable_of_ne_finset_zero (s := (Finset.Icc 1 (n + 1)).subtype (fun i ↦ 1 ≤ i))
    fun j hj ↦ ?_
  have hgt : n - 1 < j.1 - 1 := by
    have hj1 := j.2; rw [Finset.mem_subtype, Finset.mem_Icc] at hj; omega
  rw [Nat.stirlingSecond_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, zero_div]

/-- Unbounded series evaluation over positive integers $i \ge 1$:
$\sum_{i \ge 1} \frac{S(n - 1, i - 1) s(i, k)}{i} = \frac{1}{n} \binom{n}{k} B_{n - k}$ for all
$1 \le k \le n$. -/
theorem tsum_pos_stirlingSecond_pred_mul_signedStirlingFirst_div {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    (∑' i : {i : ℕ // 1 ≤ i},
        (Nat.stirlingSecond (n - 1) (i.1 - 1) : ℚ) *
          (Nat.signedStirlingFirst i.1 k : ℚ) / (i.1 : ℚ)) =
      (1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * _root_.bernoulli (n - k) := by
  rw [tsum_eq_sum (s := (Finset.Icc k n).subtype (fun i ↦ 1 ≤ i))]
  · exact (Finset.sum_subtype_of_mem
        (fun i : ℕ ↦ (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) *
          (Nat.signedStirlingFirst i k : ℚ) / (i : ℚ))
        (fun _ hi ↦ le_trans hk (Finset.mem_Icc.mp hi).1)).trans
      (sum_Icc_stirlingSecond_pred_mul_signedStirlingFirst_div hk hkn)
  · intro j hj; rw [Finset.mem_subtype] at hj
    by_cases hjk : j.1 < k
    · rw [Nat.signedStirlingFirst_eq_zero_of_lt hjk, Int.cast_zero, mul_zero, zero_div]
    · have hnj : n - 1 < j.1 - 1 := by rw [Finset.mem_Icc] at hj; omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hnj, Nat.cast_zero, zero_mul, zero_div]

/-- `HasSum` formulation over $\{i \in \mathbb{N} \mid 1 \le i\}$ of
$\sum_{i \ge 1} \frac{S(n - 1, i - 1) s(i, k)}{i} = \frac{1}{n} \binom{n}{k} B_{n - k}$ for all
$1 \le k \le n$. -/
theorem hasSum_pos_stirlingSecond_pred_mul_signedStirlingFirst_div {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    HasSum
      (fun i : {i : ℕ // 1 ≤ i} ↦
        (Nat.stirlingSecond (n - 1) (i.1 - 1) : ℚ) *
          (Nat.signedStirlingFirst i.1 k : ℚ) / (i.1 : ℚ))
      ((1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * _root_.bernoulli (n - k)) := by
  rw [← tsum_pos_stirlingSecond_pred_mul_signedStirlingFirst_div hk hkn]
  exact (summable_pos_stirlingSecond_pred_mul_signedStirlingFirst_div n k).hasSum

/-- Classical representation of the $n$-th Bernoulli number in terms of Stirling numbers of the
second kind:
$B_n = \sum_{i=0}^n (-1)^i \frac{i!}{i + 1} S(n, i)$ for all $n \in \mathbb{N}$. -/
theorem bernoulli_eq_sum_neg_one_pow_factorial_div_succ_mul_stirlingSecond (n : ℕ) :
    _root_.bernoulli n =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ i * ((i.factorial : ℚ) / ((i : ℚ) + 1)) * (Nat.stirlingSecond n i : ℚ) := by
  have hc2 := sum_Icc_stirlingSecond_pred_mul_signedStirlingFirst_div
    (n := n + 1) (k := 1) le_rfl (Nat.le_add_left 1 n)
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hrhs :
      (1 : ℚ) / ((n + 1 : ℕ) : ℚ) * ((n + 1).choose 1 : ℚ) * _root_.bernoulli (n + 1 - 1) =
        _root_.bernoulli n := by
    rw [Nat.choose_one_right, Nat.add_sub_cancel]; field_simp [hn1]
  rw [hrhs, Nat.add_sub_cancel, sum_Icc_one_succ_eq_sum_range] at hc2
  rw [← hc2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.add_sub_cancel, Nat.signedStirlingFirst_one_right, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_add, Nat.cast_one]; ring

/-- Closed form for the unshifted mixed Stirling sum:
$\sum_{k \le i \le n} \frac{S(n, i) s(i, k)}{i} = \frac{1}{n} \binom{n}{k} B_{n - k} +
\delta_{n - 1, k}$ for all $n, k \in \mathbb{N}$ with $1 \le k \le n$. -/
theorem sum_Icc_stirlingSecond_mul_signedStirlingFirst_div {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc k n,
        (Nat.stirlingSecond n i : ℚ) * (Nat.signedStirlingFirst i k : ℚ) / (i : ℚ) =
      (1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * _root_.bernoulli (n - k) +
        if n - 1 = k then 1 else 0 := by
  have hn : 1 ≤ n := le_trans hk hkn
  have hsplit :
      ∑ i ∈ Finset.Icc k n,
          (Nat.stirlingSecond n i : ℚ) * (Nat.signedStirlingFirst i k : ℚ) / (i : ℚ) =
        (∑ i ∈ Finset.Icc k n,
            (Nat.stirlingSecond (n - 1) (i - 1) : ℚ) *
              (Nat.signedStirlingFirst i k : ℚ) / (i : ℚ)) +
          ∑ i ∈ Finset.Icc k n,
            (Nat.stirlingSecond (n - 1) i : ℚ) * (Nat.signedStirlingFirst i k : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := le_trans hk (Finset.mem_Icc.mp hi).1
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hi1)
    rw [stirlingSecond_recurrence hn hi1, Nat.cast_add, Nat.cast_mul]; field_simp [hi0]
  rw [hsplit, sum_Icc_stirlingSecond_pred_mul_signedStirlingFirst_div hk hkn]
  congr 1
  rcases eq_or_lt_of_le hkn with rfl | hkn_lt
  · have hne : k - 1 ≠ k := by omega
    rw [Finset.Icc_self, Finset.sum_singleton,
      Nat.stirlingSecond_eq_zero_of_lt (by omega : k - 1 < k), Nat.cast_zero, zero_mul,
      ite_eq_right hne]
  · have hk_pred : k ≤ n - 1 := by omega
    have hrestrict :
        ∑ i ∈ Finset.Icc k n,
            (Nat.stirlingSecond (n - 1) i : ℚ) * (Nat.signedStirlingFirst i k : ℚ) =
          ∑ i ∈ Finset.Icc k (n - 1),
            (Nat.stirlingSecond (n - 1) i : ℚ) * (Nat.signedStirlingFirst i k : ℚ) := by
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩) fun i hi hin ↦ ?_
      rw [Nat.stirlingSecond_eq_zero_of_lt (by rw [Finset.mem_Icc] at hi hin; omega),
        Nat.cast_zero, zero_mul]
    have horth := congrArg (Int.cast (R := ℚ))
      (sum_Icc_stirlingSecond_mul_signedStirlingFirst hk_pred)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at horth
    rw [hrestrict, horth]; split_ifs <;> simp

/-- Away from $n - 1 = k$, the Kronecker delta vanishes and
$\sum_{k \le i \le n} \frac{S(n, i) s(i, k)}{i} = \frac{1}{n} \binom{n}{k} B_{n - k}$. -/
theorem sum_Icc_stirlingSecond_mul_signedStirlingFirst_div_of_ne {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (hne : n - 1 ≠ k) :
    ∑ i ∈ Finset.Icc k n,
        (Nat.stirlingSecond n i : ℚ) * (Nat.signedStirlingFirst i k : ℚ) / (i : ℚ) =
      (1 : ℚ) / (n : ℚ) * (n.choose k : ℚ) * _root_.bernoulli (n - k) := by
  rw [sum_Icc_stirlingSecond_mul_signedStirlingFirst_div hk hkn, ite_eq_right hne, add_zero]

/-- Subdiagonal specialization $n = k + 1$ ($k \ge 1$) of the unshifted mixed Stirling sum, where
the Kronecker delta contributes $1$ and $B_1 = -\frac{1}{2}$ yields $\frac{1}{2}$. -/
theorem sum_Icc_stirlingSecond_mul_signedStirlingFirst_div_succ {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc k (k + 1),
        (Nat.stirlingSecond (k + 1) i : ℚ) * (Nat.signedStirlingFirst i k : ℚ) / (i : ℚ) =
      1 / 2 := by
  rw [sum_Icc_stirlingSecond_mul_signedStirlingFirst_div hk (Nat.le_add_right k 1)]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, ite_eq_left rfl, Nat.choose_succ_self_right,
    show k + 1 - k = 1 by omega, _root_.bernoulli_one]
  field_simp [hk1]; ring

/-! ### 4. Shifted-denominator sums of Stirling numbers of the second kind -/

private lemma descPochhammer_comp_X_add_self_eq_ascPochhammer_comp (m : ℕ) :
    (descPochhammer ℚ m).comp (X + C (m : ℚ)) = (ascPochhammer ℚ m).comp (X + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp, X_comp, one_comp]
    have hshift : X + C ((m + 1 : ℕ) : ℚ) - 1 = X + C (m : ℚ) := by
      rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
    rw [hshift, ih, ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp,
      Nat.cast_add, Nat.cast_one, map_add, map_one, C_eq_natCast]; ring

private lemma descPochhammer_add_comp_X_add (m k : ℕ) :
    (descPochhammer ℚ (k + m)).comp (X + C (m : ℚ)) =
      (descPochhammer ℚ m).comp (X + C (m : ℚ)) * descPochhammer ℚ k := by
  have hmul := congrArg (fun P : ℚ[X] ↦ P.comp (X + C (m : ℚ)))
    (descPochhammer_mul_comp_sub (R := ℚ) m k)
  simpa only [Nat.add_comm m k, mul_comp, comp_assoc, sub_comp, X_comp, C_comp,
    add_sub_cancel_right, comp_X] using hmul.symm

private lemma descPochhammer_add_succ_comp_X_add (m k : ℕ) :
    (descPochhammer ℚ (k + m + 1)).comp (X + C (m : ℚ)) =
      X * ((descPochhammer ℚ m).comp (X + C (m : ℚ)) * (descPochhammer ℚ k).comp (X - 1)) := by
  have hmul := descPochhammer_mul_comp_sub (R := ℚ) (m + 1) k
  rw [show m + 1 + k = k + m + 1 by omega, descPochhammer_succ_right] at hmul
  have hcomp := congrArg (fun P : ℚ[X] ↦ P.comp (X + C (m : ℚ))) hmul.symm
  simp only [mul_comp, sub_comp, X_comp, natCast_comp, comp_assoc, C_comp] at hcomp
  have h1 : X + C (m : ℚ) - (m : ℚ[X]) = X := by rw [C_eq_natCast]; ring
  have h2 : X + C (m : ℚ) - C ((m + 1 : ℕ) : ℚ) = X - 1 := by
    rw [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  rw [hcomp, h1, h2]; ring

private lemma fwdDiffLinearMap_comp_X_add_C (P : ℚ[X]) (c : ℚ) :
    Polynomial.fwdDiffLinearMap (P.comp (X + C c)) =
      (Polynomial.fwdDiffLinearMap P).comp (X + C c) := by
  rw [Polynomial.fwdDiffLinearMap_apply, Polynomial.fwdDiffLinearMap_apply, sub_comp, comp_assoc,
    comp_assoc, add_comp, X_comp, C_comp, add_comp, X_comp, one_comp]
  congr 2; ring

/-- General closed form for shifted-denominator sums involving Stirling numbers of the second kind:
for all $r \ge 1$ and $n \in \mathbb{N}$,
$\sum_{k=0}^n (-1)^k \frac{k!}{k + r} S(n, k) =
\frac{1}{(r - 1)!} \sum_{k=0}^{r - 1} |s(r, k + 1)| B_{n + k}$. -/
theorem sum_neg_one_pow_factorial_div_add_mul_stirlingSecond {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * ((k.factorial : ℚ) / ((k : ℚ) + (r : ℚ))) * (Nat.stirlingSecond n k : ℚ) =
      (1 : ℚ) / ((r - 1).factorial : ℚ) *
        ∑ k ∈ Finset.range r, |(Nat.signedStirlingFirst r (k + 1) : ℚ)| *
          _root_.bernoulli (n + k) := by
  cases r with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel]
    have hpoly_base :
        ∑ k ∈ Finset.range (n + 1),
            C (Nat.stirlingSecond n k : ℚ) * (descPochhammer ℚ (k + m)).comp (X + C (m : ℚ)) =
          ∑ k ∈ Finset.range (m + 1),
            C |(Nat.signedStirlingFirst (m + 1) (k + 1) : ℚ)| * (X : ℚ[X]) ^ (n + k) := by
      have hasc := ascPochhammer_pred_comp_X_add_one_eq_sum_abs (R := ℚ) (Nat.le_add_left 1 m)
      rw [Nat.add_sub_cancel] at hasc
      calc
        ∑ k ∈ Finset.range (n + 1),
            C (Nat.stirlingSecond n k : ℚ) * (descPochhammer ℚ (k + m)).comp (X + C (m : ℚ))
            = (descPochhammer ℚ m).comp (X + C (m : ℚ)) *
                ∑ k ∈ Finset.range (n + 1),
                  C (Nat.stirlingSecond n k : ℚ) * descPochhammer ℚ k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [descPochhammer_add_comp_X_add]; ring
        _ = (ascPochhammer ℚ m).comp (X + 1) * (X : ℚ[X]) ^ n := by
              rw [descPochhammer_comp_X_add_self_eq_ascPochhammer_comp,
                ← X_pow_eq_sum_stirlingSecond_mul_descPochhammer]
        _ = ∑ k ∈ Finset.range (m + 1),
              C |(Nat.signedStirlingFirst (m + 1) (k + 1) : ℚ)| * (X : ℚ[X]) ^ (n + k) := by
              rw [hasc, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, ← pow_add, Nat.add_comm k n]
    let Q_poly : ℚ[X] :=
      ∑ k ∈ Finset.range (n + 1),
        C ((Nat.stirlingSecond n k : ℚ) / ((k : ℚ) + ((m + 1 : ℕ) : ℚ))) *
          ((descPochhammer ℚ m).comp (X + C (m : ℚ)) * (descPochhammer ℚ k).comp (X - 1))
    let L_poly : ℚ[X] :=
      ∑ k ∈ Finset.range (n + 1),
        C ((Nat.stirlingSecond n k : ℚ) / ((k : ℚ) + ((m + 1 : ℕ) : ℚ))) *
          (descPochhammer ℚ (k + m + 1)).comp (X + C (m : ℚ))
    let R_poly : ℚ[X] :=
      ∑ k ∈ Finset.range (m + 1),
        C (|(Nat.signedStirlingFirst (m + 1) (k + 1) : ℚ)| / ((n + k + 1 : ℕ) : ℚ)) *
          (Polynomial.bernoulli (n + k + 1) - C (_root_.bernoulli (n + k + 1)))
    have hL_eq_XQ : L_poly = X * Q_poly := by
      dsimp only [L_poly, Q_poly]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [descPochhammer_add_succ_comp_X_add]; ring
    have hfwd : Polynomial.fwdDiffLinearMap L_poly = Polynomial.fwdDiffLinearMap R_poly := by
      have hL_fwd :
          Polynomial.fwdDiffLinearMap L_poly =
            ∑ k ∈ Finset.range (n + 1),
              C (Nat.stirlingSecond n k : ℚ) * (descPochhammer ℚ (k + m)).comp (X + C (m : ℚ)) := by
        dsimp only [L_poly]; rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkm1 : ((k : ℚ) + ((m + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
        rw [← smul_eq_C_mul, LinearMap.map_smul, fwdDiffLinearMap_comp_X_add_C,
          fwdDiff_descPochhammer_succ (k + m), smul_comp, smul_smul, smul_eq_C_mul]
        congr 2; push_cast; field_simp [hkm1]; ring
      have hR_fwd :
          Polynomial.fwdDiffLinearMap R_poly =
            ∑ k ∈ Finset.range (m + 1),
              C |(Nat.signedStirlingFirst (m + 1) (k + 1) : ℚ)| * (X : ℚ[X]) ^ (n + k) := by
        dsimp only [R_poly]; rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnk1 : ((n + k : ℚ) + 1) ≠ 0 := by positivity
        rw [mul_sub, map_sub, ← C_mul, Polynomial.fwdDiffLinearMap_C, sub_zero, ← smul_eq_C_mul,
          LinearMap.map_smul, fwdDiff_bernoulli (n + k + 1), Nat.add_sub_cancel, smul_smul,
          smul_eq_C_mul]
        congr 2; push_cast; field_simp [hnk1]
      rw [hL_fwd, hR_fwd, hpoly_base]
    obtain ⟨c, hc⟩ := fwdDiffLinearMap_eq_fwdDiffLinearMap_iff.mp hfwd
    have hL0 : L_poly.eval 0 = 0 := by rw [hL_eq_XQ, eval_mul, eval_X, zero_mul]
    have hR0 : R_poly.eval 0 = 0 := by
      dsimp only [R_poly]; rw [eval_finsetSum]
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      simp only [eval_mul, eval_sub, bernoulli_eval_zero_eq, eval_C, sub_self, mul_zero]
    have hc0 : c = 0 := by
      have hev := congrArg (Polynomial.eval 0) hc
      rw [hL0, eval_add, hR0, zero_add, eval_C] at hev; exact hev.symm
    have hLR : L_poly = R_poly := by rw [hc, hc0, map_zero, add_zero]
    have hderiv := congrArg (fun P : ℚ[X] ↦ (Polynomial.derivative P).eval 0) hLR
    have hL_deriv :
        (Polynomial.derivative L_poly).eval 0 =
          (m.factorial : ℚ) * ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ k * ((k.factorial : ℚ) / ((k : ℚ) + ((m + 1 : ℕ) : ℚ))) *
              (Nat.stirlingSecond n k : ℚ) := by
      rw [hL_eq_XQ, derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul,
        add_zero]
      dsimp only [Q_poly]; rw [eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [eval_mul, eval_C, eval_comp, eval_add, eval_sub, eval_X, eval_one, zero_add,
        zero_sub]
      rw [descPochhammer_eval_self, descPochhammer_eval_neg_one]; ring
    have hR_deriv :
        (Polynomial.derivative R_poly).eval 0 =
          ∑ k ∈ Finset.range (m + 1),
            |(Nat.signedStirlingFirst (m + 1) (k + 1) : ℚ)| * _root_.bernoulli (n + k) := by
      dsimp only [R_poly]; rw [derivative_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnk1 : ((n + k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [derivative_C_mul, derivative_sub, derivative_C, sub_zero,
        derivative_bernoulli_eq (n + k + 1), Nat.add_sub_cancel, eval_mul, eval_C, eval_smul,
        bernoulli_eval_zero_eq, smul_eq_mul]
      field_simp [hnk1]
    rw [hL_deriv, hR_deriv] at hderiv
    have hm_fac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    exact ((eq_div_iff hm_fac).mpr (by rw [mul_comm, hderiv])).trans (by ring)

/-- Unsigned Stirling-first-kind formulation of the shifted-denominator sum:
$\sum_{k=0}^n (-1)^k \frac{k!}{k + r} S(n, k) =
\frac{1}{(r - 1)!} \sum_{k=0}^{r - 1} \left[\begin{smallmatrix} r \\ k + 1 \end{smallmatrix}\right]
B_{n + k}$ for all $r \ge 1$ and $n \in \mathbb{N}$. -/
theorem sum_neg_one_pow_factorial_div_add_mul_stirlingSecond_stirlingFirst {r : ℕ} (hr : 1 ≤ r)
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * ((k.factorial : ℚ) / ((k : ℚ) + (r : ℚ))) * (Nat.stirlingSecond n k : ℚ) =
      (1 : ℚ) / ((r - 1).factorial : ℚ) *
        ∑ k ∈ Finset.range r, (Nat.stirlingFirst r (k + 1) : ℚ) * _root_.bernoulli (n + k) := by
  rw [sum_neg_one_pow_factorial_div_add_mul_stirlingSecond hr n]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_cast_signedStirlingFirst]

/-- Specialization $r = 1$ of the shifted-denominator Stirling sum, recovering
$\sum_{k=0}^n (-1)^k \frac{k!}{k + 1} S(n, k) = B_n$ for all $n \in \mathbb{N}$. -/
theorem sum_neg_one_pow_factorial_div_add_one_mul_stirlingSecond (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * ((k.factorial : ℚ) / ((k : ℚ) + 1)) * (Nat.stirlingSecond n k : ℚ) =
      _root_.bernoulli n := by
  simpa [Finset.sum_range_one, abs_cast_signedStirlingFirst, Nat.stirlingFirst_self] using
    sum_neg_one_pow_factorial_div_add_mul_stirlingSecond (r := 1) le_rfl n

/-- Specialization $r = 2$ of the shifted-denominator Stirling sum:
$\sum_{k=0}^n (-1)^k \frac{k!}{k + 2} S(n, k) = B_n + B_{n + 1}$ for all $n \in \mathbb{N}$. -/
theorem sum_neg_one_pow_factorial_div_add_two_mul_stirlingSecond (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * ((k.factorial : ℚ) / ((k : ℚ) + 2)) * (Nat.stirlingSecond n k : ℚ) =
      _root_.bernoulli n + _root_.bernoulli (n + 1) := by
  have h := sum_neg_one_pow_factorial_div_add_mul_stirlingSecond_stirlingFirst (r := 2)
    (by omega) n
  norm_num [Finset.sum_range_succ, Nat.stirlingFirst] at h ⊢; linarith

/-- Specialization $r = 3$ of the shifted-denominator Stirling sum:
$\sum_{k=0}^n (-1)^k \frac{k!}{k + 3} S(n, k) = B_n + \frac{3}{2} B_{n + 1} +
\frac{1}{2} B_{n + 2}$ for all $n \in \mathbb{N}$. -/
theorem sum_neg_one_pow_factorial_div_add_three_mul_stirlingSecond (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * ((k.factorial : ℚ) / ((k : ℚ) + 3)) * (Nat.stirlingSecond n k : ℚ) =
      _root_.bernoulli n + (3 / 2 : ℚ) * _root_.bernoulli (n + 1) +
        (1 / 2 : ℚ) * _root_.bernoulli (n + 2) := by
  have h := sum_neg_one_pow_factorial_div_add_mul_stirlingSecond_stirlingFirst (r := 3)
    (by omega) n
  norm_num [Finset.sum_range_succ, Nat.stirlingFirst] at h ⊢; linarith

end Papers.arxiv_2410_05207
