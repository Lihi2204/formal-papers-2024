module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v1),
   https://arxiv.org/abs/2410.07922v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.BinetFormula
public import Papers.arxiv_2410_07922.CompanionMatrix
public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import PaperLib.Algebra.MvPolynomial.DicksonTwo
public import Mathlib.RingTheory.Polynomial.Dickson

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Basis Binet Formulas, Generating Functions, Multinomial Sums, and Dickson Polynomials

This module formalizes Proposition 7.1 and Sections 9.1--9.3 of S. R. Mane, *Solutions for
$k$-generalized Fibonacci numbers using Fuss-Catalan numbers* (`arXiv:2410.07922v1`):

* **Section 7 (Proposition 7.1)**: Explicit Binet-style root sums for every Fibonacci basis
  sequence $B_{k, k-m}(n)$ (`1 ≤ m ≤ k`) on both $\mathbb{Z}$ (`basisFibSeqInt_eq_sum_zpow`) and
  $\mathbb{N}$ (`basisFibSeq_eq_sum_zpow`), together with arbitrary initial-value solutions
  (`fibRecurrence_eq_sum_zpow`).
* **Sections 9.1–9.3 (Generating functions, multinomial sums, and Dickson polynomials)**:
  Rational generating functions for `basisGenSeq` and `fibSeq` via
  `LinearRecurrence.denomPoly` and `LinearRecurrence.numeratorPoly`, power-series multinomial
  expansion (`coeff_inv_denomPoly_eq_multinomial`, `basisGenSeq_last_eq_multinomial`,
  `fibSeq_eq_multinomial`), multivariable Dickson polynomials of the second kind
  (`multiDicksonTwo`, bridged to `MvPolynomial.dicksonTwo`), their specialization at $k = 2$ to
  `Polynomial.dickson 2` and `Polynomial.Chebyshev.S`, companion-matrix spectral bridges
  (`isRoot_charpoly_maneCompanion_fibRecurrence`), and linear-combination expressions for
  companion-matrix entries.

## Main declarations

* `Papers.arxiv_2410_07922.basisFibSeqInt_eq_sum_zpow`,
  `Papers.arxiv_2410_07922.basisFibSeq_eq_sum_zpow`,
  `Papers.arxiv_2410_07922.prop71_summand_one_eq`,
  `Papers.arxiv_2410_07922.basisFibSeqInt_eq_sum_zpow_one`,
  `Papers.arxiv_2410_07922.basisFibSeq_eq_sum_zpow_one`,
  `Papers.arxiv_2410_07922.fibRecurrence_eq_sum_zpow`: Proposition 7.1 and general initial tuples.
* `Papers.arxiv_2410_07922.denomPoly_genRecurrence`,
  `Papers.arxiv_2410_07922.numeratorPoly_basisGenSeq_last`,
  `Papers.arxiv_2410_07922.mk_basisGenSeq_last_eq_X_pow_mul_inv`,
  `Papers.arxiv_2410_07922.basisGenSeq_last_eq_multinomial`,
  `Papers.arxiv_2410_07922.fibSeq_eq_multinomial`,
  `Papers.arxiv_2410_07922.isRoot_charpoly_maneCompanion_fibRecurrence`: generating functions,
  multinomial sums, and companion-matrix eigenvalues.
* `Papers.arxiv_2410_07922.multiDicksonTwo`,
  `Papers.arxiv_2410_07922.eval_multiDicksonTwo_eq_maneCompanion_pow`,
  `Papers.arxiv_2410_07922.eval_pair_multiDicksonTwo_eq_dickson_two`,
  `Papers.arxiv_2410_07922.maneCompanion_pow_entry_eq_sum_multiDicksonTwo`,
  `Papers.arxiv_2410_07922.maneCompanion_pow_entry_eq_dicksonTwo_all`: multivariable
  Dickson polynomials of the second kind.

## Source correspondence

* Proposition 7.1 (`\label{eq:Fnk_basis_sum_roots}`, Remark for $m = 1$, eq. (7.8)):
  `basisFibSeqInt_eq_sum_zpow`, `basisFibSeq_eq_sum_zpow`, `prop71_summand_one_eq`,
  `basisFibSeqInt_eq_sum_zpow_one`, `basisFibSeq_eq_sum_zpow_one`, `fibRecurrence_eq_sum_zpow`
* `\label{eq:Fnk_multsum}` (Section 9.2, eq. (9.1)): `denomPoly_mul_mk_fibSeq`,
  `fibSeq_eq_multinomial`
* `\label{eq:gen_multsum}` & Remark 9.1 (Section 9.3): `denomPoly_genRecurrence`,
  `mk_basisGenSeq_last_eq_X_pow_mul_inv`, `coeff_numeratorPoly_genRecurrence`,
  `basisGenSeq_last_eq_multinomial`, `multiDicksonTwo`,
  `eval_multiDicksonTwo_eq_maneCompanion_pow`, `eval_pair_multiDicksonTwo_eq_dickson_two`,
  `maneCompanion_pow_entry_eq_sum_multiDicksonTwo`, `maneCompanion_pow_entry_eq_dicksonTwo_all`

## Formalization Notes

None.
-/

public section

open Finset Polynomial
open scoped Nat PowerSeries

namespace Papers.arxiv_2410_07922

/-! ### 1. Proposition 7.1: Binet-style formula for Fibonacci basis sequences -/

section Proposition71

private lemma trinomial_inv_pow_add_one {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (fibRoot k j ^ ((k + 1 : ℕ) : ℤ))⁻¹ = 2 * (fibRoot k j)⁻¹ - 1 := by
  have hz_ne : fibRoot k j ≠ 0 := fibRoot_ne_zero hk j
  have htr : (trinomialPoly k ℂ).eval (fibRoot k j) = 0 := by
    rw [← X_sub_one_mul_auxPoly, Polynomial.eval_mul]
    exact mul_eq_zero_of_right _ (isRoot_fibRoot_auxPoly hk j)
  rw [trinomialPoly_def] at htr
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at htr
  rw [zpow_natCast]
  apply inv_eq_of_mul_eq_one_right
  have hpow : fibRoot k j ^ (k + 1) * (fibRoot k j)⁻¹ = fibRoot k j ^ k := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hz_ne, mul_one]
  calc
    fibRoot k j ^ (k + 1) * (2 * (fibRoot k j)⁻¹ - 1)
        = 2 * (fibRoot k j ^ (k + 1) * (fibRoot k j)⁻¹) - fibRoot k j ^ (k + 1) := by ring
    _ = 2 * fibRoot k j ^ k - fibRoot k j ^ (k + 1) := by rw [hpow]
    _ = 1 := by linear_combination -htr

private lemma prop71_geom_factor {k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (j : Fin k) :
    (fibRoot k j - 1) *
        ∑ s ∈ Finset.range (k - m + 1), fibRoot k j ^ (-(s : ℤ) - 1) =
      fibRoot k j ^ m - 2 * fibRoot k j ^ (m - 1) + 1 := by
  set ζ := fibRoot k j
  have hz_ne : ζ ≠ 0 := fibRoot_ne_zero hk j
  have hterm (s : ℕ) : ζ ^ (-(s : ℤ) - 1) = ζ⁻¹ * (ζ⁻¹) ^ s := by
    rw [sub_eq_add_neg, zpow_add₀ hz_ne, zpow_neg_one, zpow_neg, zpow_natCast, inv_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hmul : (ζ - 1) * ζ⁻¹ = 1 - ζ⁻¹ := by field_simp [hz_ne]
  rw [← mul_assoc, hmul, one_sub_mul_sum_pow_eq]
  · have hpow_km : (ζ⁻¹) ^ (k - m + 1) = ζ ^ m * (ζ ^ ((k + 1 : ℕ) : ℤ))⁻¹ := by
      rw [inv_pow, ← zpow_natCast ζ (k - m + 1), ← zpow_neg, ← zpow_natCast ζ m,
        zpow_natCast ζ (k + 1), ← zpow_natCast ζ (k + 1), ← zpow_neg, ← zpow_add₀ hz_ne]
      congr 1
      omega
    rw [hpow_km, trinomial_inv_pow_add_one hk j]
    have hm_eq : ζ ^ m * ζ⁻¹ = ζ ^ (m - 1) := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hm1, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hz_ne, mul_one]
    linear_combination -2 * hm_eq
where
  one_sub_mul_sum_pow_eq (r : ℂ) (N : ℕ) :
      (1 - r) * ∑ s ∈ Finset.range N, r ^ s = 1 - r ^ N := by
    rw [mul_comm]
    exact geom_sum_mul_neg r N

/-- **Proposition 7.1** on `ℤ` (`\label{eq:Fnk_basis_sum_roots}` of `arXiv:2410.07922v1`):
for $k \ge 2$, $1 \le m \le k$, and every integer $n \in \mathbb{Z}$,
$B_{k,k-m}(n) = \sum_{j=0}^{k-1} \frac{\zeta_j^m - 2\zeta_j^{m-1} + 1}{(k+1)\zeta_j - 2k}
\zeta_j^{n - k + 1}$. -/
theorem basisFibSeqInt_eq_sum_zpow {k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k) (n : ℤ) :
    basisFibSeqInt k ℂ (by omega) ⟨k - m, by omega⟩ n =
      ∑ j : Fin k,
        ((fibRoot k j ^ m - 2 * fibRoot k j ^ (m - 1) + 1) /
          ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
          fibRoot k j ^ (n - (k : ℤ) + 1) := by
  rw [basisFibSeqInt_eq_sum_fibSeqInt k ℂ (by omega) ⟨k - m, by omega⟩ n]
  simp_rw [fibSeqInt_eq_sum_zpow hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hz_ne : fibRoot k j ≠ 0 := fibRoot_ne_zero hk j
  have hsplit (s : ℕ) :
      fibRoot k j ^ (n - (s : ℤ) - 1 - (k : ℤ) + 1) =
        fibRoot k j ^ (n - (k : ℤ) + 1) * fibRoot k j ^ (-(s : ℤ) - 1) := by
    rw [← zpow_add₀ hz_ne]
    congr 1
    ring
  have hsum :
      ∑ s ∈ Finset.range (k - m + 1),
          ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
            fibRoot k j ^ (n - (s : ℤ) - 1 - (k : ℤ) + 1) =
        ((fibRoot k j ^ (n - (k : ℤ) + 1)) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
          ((fibRoot k j - 1) * ∑ s ∈ Finset.range (k - m + 1), fibRoot k j ^ (-(s : ℤ) - 1)) := by
    simp_rw [hsplit, ← Finset.mul_sum]
    ring
  rw [hsum, prop71_geom_factor hk hm1 hmk j]
  ring

/-- **Proposition 7.1** on `ℕ` (`\label{eq:Fnk_basis_sum_roots}` of `arXiv:2410.07922v1`):
valid for all `n : ℕ`, $1 \le m \le k$, and $k \ge 2$. -/
theorem basisFibSeq_eq_sum_zpow {k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k) (n : ℕ) :
    basisFibSeq k ℂ ⟨k - m, by omega⟩ n =
      ∑ j : Fin k,
        ((fibRoot k j ^ m - 2 * fibRoot k j ^ (m - 1) + 1) /
          ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
          fibRoot k j ^ ((n : ℤ) - (k : ℤ) + 1) := by
  rw [← basisFibSeqInt_natCast k ℂ (by omega) ⟨k - m, by omega⟩ n]
  exact basisFibSeqInt_eq_sum_zpow hk hm1 hmk n

/-- For $m = 1$, each summand of Proposition 7.1 agrees with
the corresponding summand of eq. (4.6) (`fibSeqInt_eq_sum_zpow`) for every $n \in \mathbb{Z}$. -/
theorem prop71_summand_one_eq {k : ℕ} (j : Fin k) (n : ℤ) :
    ((fibRoot k j ^ 1 - 2 * fibRoot k j ^ (1 - 1) + 1) /
        ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
        fibRoot k j ^ (n - (k : ℤ) + 1) =
      ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
        fibRoot k j ^ (n - (k : ℤ) + 1) := by
  simp only [pow_one, Nat.sub_self, pow_zero, mul_one]
  ring_nf

/-- Verification on `ℤ` that the $m = 1$ case of Proposition 7.1 (`basisFibSeqInt_eq_sum_zpow`)
recovers eq. (4.6) (`fibSeqInt_eq_sum_zpow`, Remark after Prop. 7.1 in `arXiv:2410.07922v1`),
valid for all integers including $n < 0$. -/
theorem basisFibSeqInt_eq_sum_zpow_one {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (∑ j : Fin k,
      ((fibRoot k j ^ 1 - 2 * fibRoot k j ^ (1 - 1) + 1) /
        ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
        fibRoot k j ^ (n - (k : ℤ) + 1)) =
      ∑ j : Fin k,
        ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
          fibRoot k j ^ (n - (k : ℤ) + 1) ∧
      basisFibSeqInt k ℂ (Nat.lt_of_lt_of_le Nat.zero_lt_two hk)
          ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) Nat.zero_lt_one⟩ n =
        fibSeqInt k ℂ n := by
  refine ⟨Finset.sum_congr rfl fun j _ ↦ prop71_summand_one_eq j n, ?_⟩
  exact basisFibSeqInt_last_eq_fibSeqInt k ℂ (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) n

/-- Verification on `ℕ` that the $m = 1$ case of Proposition 7.1 (`basisFibSeq_eq_sum_zpow`)
recovers eq. (4.6) (`fibSeq_eq_sum_zpow`, Remark after Prop. 7.1 in `arXiv:2410.07922v1`). -/
theorem basisFibSeq_eq_sum_zpow_one {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (∑ j : Fin k,
      ((fibRoot k j ^ 1 - 2 * fibRoot k j ^ (1 - 1) + 1) /
        ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
        fibRoot k j ^ ((n : ℤ) - (k : ℤ) + 1)) =
      ∑ j : Fin k,
        ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
          fibRoot k j ^ ((n : ℤ) - (k : ℤ) + 1) ∧
      basisFibSeq k ℂ
          ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) Nat.zero_lt_one⟩ n =
        fibSeq k ℂ n := by
  refine ⟨Finset.sum_congr rfl fun j _ ↦ prop71_summand_one_eq j n, ?_⟩
  exact congrFun (basisFibSeq_last_eq_fibSeq (Nat.lt_of_lt_of_le Nat.zero_lt_two hk) ℂ) n

/-- Explicit Binet formula for any solution of `fibRecurrence k ℂ` with arbitrary initial $k$-tuple
$\gamma$ (Section 7, eq. (7.8) combined with Proposition 7.1). -/
theorem fibRecurrence_eq_sum_zpow {k : ℕ} (hk : 2 ≤ k) {u : ℕ → ℂ}
    (hu : (fibRecurrence k ℂ).IsSolution u) (γ : Fin k → ℂ)
    (hinit : ∀ j : Fin k, u j = γ j) (n : ℕ) :
    u n =
      ∑ i : Fin k,
        γ i *
          ∑ j : Fin k,
            ((fibRoot k j ^ (k - i.1) - 2 * fibRoot k j ^ (k - i.1 - 1) + 1) /
              ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
              fibRoot k j ^ ((n : ℤ) - (k : ℤ) + 1) := by
  rw [fibRecurrence_eq_sum_basisFibSeq hu γ hinit n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := i.isLt
  have hsub : k - (k - i.1) = i.1 := by omega
  have harg : (⟨k - (k - i.1), by omega⟩ : Fin k) = i := Fin.ext hsub
  have hb := basisFibSeq_eq_sum_zpow (m := k - i.1) hk (by omega) (by omega) n
  rw [harg] at hb
  rw [hb]

end Proposition71

/-! ### 2. Generating functions and multinomial sums -/

section GeneratingFunctionsAndMultinomial

/-- Explicit denominator polynomial of `genRecurrence β`:
$1 - \sum_{j=0}^{k-1} \beta_j X^{j + 1}$. -/
theorem denomPoly_genRecurrence {k : ℕ} {R : Type*} [CommRing R] (β : Fin k → R) :
    (genRecurrence β).denomPoly =
      1 - ∑ j : Fin k, Polynomial.C (β j) * Polynomial.X ^ (j.1 + 1) := by
  rw [LinearRecurrence.denomPoly_def]
  change 1 - ∑ i : Fin k, Polynomial.monomial (k - i.1) (β i.rev) = _
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  have hi := i.isLt
  rw [Fin.revPerm_apply, Fin.val_rev, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 2
  omega

/-- Explicit denominator polynomial of `fibRecurrence k R`: $1 - \sum_{j=0}^{k-1} X^{j + 1}$. -/
theorem denomPoly_fibRecurrence (k : ℕ) (R : Type*) [CommRing R] :
    (fibRecurrence k R).denomPoly = 1 - ∑ j : Fin k, Polynomial.X ^ (j.1 + 1) := by
  rw [← genRecurrence_one_eq_fibRecurrence, denomPoly_genRecurrence]
  simp

private lemma coeff_coe_denomPoly_mul_mk {k : ℕ} {R : Type*} [CommRing R]
    (β : Fin k → R) (u : ℕ → R) (m : ℕ) :
    PowerSeries.coeff m (((genRecurrence β).denomPoly : R⟦X⟧) * PowerSeries.mk u) =
      u m - ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 + 1 ≤ m),
        β j * u (m - (j.1 + 1)) := by
  have hcoe : ((genRecurrence β).denomPoly : R⟦X⟧) =
      1 - ∑ j : Fin k, PowerSeries.C (β j) * PowerSeries.X ^ (j.1 + 1) := by
    rw [denomPoly_genRecurrence, Polynomial.coe_sub, Polynomial.coe_one,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
  rw [hcoe, sub_mul, one_mul, Finset.sum_mul, map_sub, PowerSeries.coeff_mk, map_sum]
  congr 1
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun j : Fin k ↦ j.1 + 1 ≤ m) Finset.univ)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j.1 + 1 ≤ m := (Finset.mem_filter.mp hj).2
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    conv_lhs =>
      rhs; rw [← Nat.sub_add_cancel hle, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
  · intro j _ hj_not
    have hlt : m < j.1 + 1 := Nat.lt_of_not_ge fun h ↦
      hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega),
      mul_zero]

/-- For `k > 0`, the numerator polynomial associated to the last basis sequence $W_{k-1}$
is $X^{k-1}$. -/
theorem numeratorPoly_basisGenSeq_last {k : ℕ} (hk : 0 < k) {R : Type*} [CommRing R]
    (β : Fin k → R) :
    (genRecurrence β).numeratorPoly (basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) =
      Polynomial.X ^ (k - 1) := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  ext m
  by_cases hm : m < k
  · rw [(genRecurrence β).coeff_numeratorPoly_of_lt _ (by rw [genRecurrence_order]; exact hm),
      coeff_coe_denomPoly_mul_mk β _ m, Polynomial.coeff_X_pow]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 + 1 ≤ m),
            β j * basisGenSeq β last (m - (j.1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjle : j.1 + 1 ≤ m := (Finset.mem_filter.mp hj).2
      have hne : (⟨m - (j.1 + 1), by omega⟩ : Fin k) ≠ last := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [last] at hv; omega
      have hinit := basisGenSeq_init β last ⟨m - (j.1 + 1), by omega⟩
      dsimp only at hinit
      rw [hinit, ite_eq_right hne, mul_zero]
    rw [hzero, sub_zero]
    have hinit := basisGenSeq_init β last ⟨m, hm⟩
    dsimp only at hinit
    rw [hinit]
    congr 1
    rw [Fin.ext_iff]
  · have hle : (genRecurrence β).order ≤ m := by rw [genRecurrence_order]; omega
    rw [(genRecurrence β).coeff_numeratorPoly_of_le _ hle, Polynomial.coeff_X_pow,
      ite_eq_right (by omega)]

/-- Explicit rational generating-function identity for the last basis sequence $W_{k-1}$
(`\label{sec:more_gen}`, eq. (9.3) of `arXiv:2410.07922v1`):
$(1 - \sum_{r=1}^k \beta_r z^r) \sum_{n=0}^\infty W_{k-1}(n) z^n = z^{k-1}$. -/
theorem denomPoly_mul_mk_basisGenSeq_last {k : ℕ} (hk : 0 < k) {R : Type*} [CommRing R]
    (β : Fin k → R) :
    ((genRecurrence β).denomPoly : R⟦X⟧) *
        PowerSeries.mk (basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) =
      PowerSeries.X ^ (k - 1) := by
  have hsol := ((genRecurrence β).isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)).mp (basisGenSeq_isSolution β _)
  rwa [numeratorPoly_basisGenSeq_last hk β, Polynomial.coe_pow, Polynomial.coe_X] at hsol

/-- Explicit generating function of $W_{k-1}$:
$\sum_{n=0}^\infty W_{k-1}(n) z^n = z^{k-1} (1 - \sum_{r=1}^k \beta_r z^r)^{-1}$. -/
theorem mk_basisGenSeq_last_eq_X_pow_mul_inv {k : ℕ} (hk : 0 < k) {R : Type*} [CommRing R]
    (β : Fin k → R) :
    PowerSeries.mk (basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) =
      (PowerSeries.X : R⟦X⟧) ^ (k - 1) * ↑((genRecurrence β).isUnit_coe_denomPoly.unit⁻¹) := by
  have h := (genRecurrence β).mk_eq_coe_numeratorPoly_mul_inv (basisGenSeq_isSolution β
    ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
  rwa [numeratorPoly_basisGenSeq_last hk β, Polynomial.coe_pow, Polynomial.coe_X] at h

/-- Shifted generating function identity:
$(1 - \sum_{r=1}^k \beta_r z^r) \sum_{n=0}^\infty W_{k-1}(n + k - 1) z^n = 1$. -/
theorem mk_basisGenSeq_last_shift_mul_denomPoly {k : ℕ} (hk : 0 < k) {R : Type*} [CommRing R]
    (β : Fin k → R) :
    ((genRecurrence β).denomPoly : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (n + k - 1)) =
      1 := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hmk : PowerSeries.mk (basisGenSeq β last) =
      PowerSeries.X ^ (k - 1) * PowerSeries.mk (fun n ↦ basisGenSeq β last (n + k - 1)) := by
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · rw [PowerSeries.coeff_mk, show m - (k - 1) + k - 1 = m by omega]
    · have hne : (⟨m, by omega⟩ : Fin k) ≠ last := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [last] at hv; omega
      have hinit := basisGenSeq_init β last ⟨m, by omega⟩
      dsimp only at hinit
      rw [hinit, ite_eq_right hne]
  have hden := denomPoly_mul_mk_basisGenSeq_last hk β
  change ((genRecurrence β).denomPoly : R⟦X⟧) * PowerSeries.mk (basisGenSeq β last) = _ at hden
  rw [hmk, mul_left_comm] at hden
  conv_rhs at hden => rw [← mul_one ((PowerSeries.X : R⟦X⟧) ^ (k - 1))]
  exact PowerSeries.X_pow_mul_cancel hden

/-- Shifted generating function equals the power-series inverse of `(genRecurrence β).denomPoly`. -/
theorem mk_basisGenSeq_last_shift_eq_inv {k : ℕ} (hk : 0 < k) {R : Type*} [CommRing R]
    (β : Fin k → R) :
    PowerSeries.mk (fun n ↦ basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (n + k - 1)) =
      ↑((genRecurrence β).isUnit_coe_denomPoly.unit⁻¹) := by
  have h := mk_basisGenSeq_last_shift_mul_denomPoly hk β
  have hinv : ↑((genRecurrence β).isUnit_coe_denomPoly.unit⁻¹) *
      ((genRecurrence β).denomPoly : R⟦X⟧) = 1 := by
    have hu := Units.inv_mul (genRecurrence β).isUnit_coe_denomPoly.unit
    rwa [IsUnit.unit_spec] at hu
  calc
    PowerSeries.mk (fun n ↦ basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (n + k - 1))
        = 1 * PowerSeries.mk
            (fun n ↦ basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (n + k - 1)) :=
          (one_mul _).symm
    _ = (↑((genRecurrence β).isUnit_coe_denomPoly.unit⁻¹) *
          ((genRecurrence β).denomPoly : R⟦X⟧)) *
          PowerSeries.mk
            (fun n ↦ basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (n + k - 1)) := by
          rw [hinv]
    _ = ↑((genRecurrence β).isUnit_coe_denomPoly.unit⁻¹) * 1 := by rw [mul_assoc, h]
    _ = ↑((genRecurrence β).isUnit_coe_denomPoly.unit⁻¹) := mul_one _

/-- Generating function for `fibSeq k R` (`\label{sec:mult_sum}`, eq. (9.2) of
`arXiv:2410.07922v1`): $(1 - z - \dots - z^k) \sum_{n=0}^\infty F_k(n) z^n = z^{k-1}$. -/
theorem denomPoly_mul_mk_fibSeq {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] :
    ((fibRecurrence k R).denomPoly : R⟦X⟧) * PowerSeries.mk (fibSeq k R) =
      PowerSeries.X ^ (k - 1) := by
  rw [← basisFibSeq_last_eq_fibSeq hk R, ← basisGenSeq_one_eq_basisFibSeq]
  have h := denomPoly_mul_mk_basisGenSeq_last hk (fun _ : Fin k ↦ (1 : R))
  simp_rw [genRecurrence_one_eq_fibRecurrence] at h
  exact h

/-- Rational generating function for `fibSeq k R`:
$\sum_{n=0}^\infty F_k(n) z^n = z^{k-1} (1 - z - \dots - z^k)^{-1}$. -/
theorem mk_fibSeq_eq_X_pow_mul_inv {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] :
    PowerSeries.mk (fibSeq k R) =
      (PowerSeries.X : R⟦X⟧) ^ (k - 1) * ↑((fibRecurrence k R).isUnit_coe_denomPoly.unit⁻¹) := by
  rw [← basisFibSeq_last_eq_fibSeq hk R, ← basisGenSeq_one_eq_basisFibSeq]
  have h := mk_basisGenSeq_last_eq_X_pow_mul_inv hk (fun _ : Fin k ↦ (1 : R))
  simp_rw [genRecurrence_one_eq_fibRecurrence] at h
  exact h

/-- Explicit Levesque-type numerator coefficients for arbitrary initial conditions `γ`
(Remark 9.1 of `arXiv:2410.07922v1`): for `m < k`, the `m`-th coefficient of
`(genRecurrence β).numeratorPoly (genSeq β γ)` is
$\gamma_m - \sum_{j + 1 \le m} \beta_{j + 1} \gamma_{m - j - 1}$. -/
theorem coeff_numeratorPoly_genRecurrence {k : ℕ} {R : Type*} [CommRing R]
    (β γ : Fin k → R) {m : ℕ} (hm : m < k) :
    ((genRecurrence β).numeratorPoly (genSeq β γ)).coeff m =
      γ ⟨m, hm⟩ - ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 + 1 ≤ m),
        β j * γ ⟨m - (j.1 + 1), by omega⟩ := by
  rw [(genRecurrence β).coeff_numeratorPoly_of_lt _ (by rw [genRecurrence_order]; exact hm),
    coeff_coe_denomPoly_mul_mk β _ m]
  have hinit (r : Fin k) : genSeq β γ r.1 = γ r := by
    rw [genSeq_def]
    exact (genRecurrence β).mkSol_eq_init γ r
  rw [hinit ⟨m, hm⟩]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j.1 + 1 ≤ m := (Finset.mem_filter.mp hj).2
  rw [hinit ⟨m - (j.1 + 1), by omega⟩]

/-- Rational generating-function formula for `genSeq β γ` (Remark 9.1 of `arXiv:2410.07922v1`). -/
theorem mk_genSeq_eq_numeratorPoly_mul_inv {k : ℕ} {R : Type*} [CommRing R]
    (β γ : Fin k → R) :
    PowerSeries.mk (genSeq β γ) =
      ((genRecurrence β).numeratorPoly (genSeq β γ) : R⟦X⟧) *
        ↑((genRecurrence β).isUnit_coe_denomPoly.unit⁻¹) := by
  rw [genSeq_def]
  exact (genRecurrence β).mk_eq_coe_numeratorPoly_mul_inv ((genRecurrence β).is_sol_mkSol γ)

/-- Coefficient of $z^n$ in the $m$-th power $(\sum_{r=0}^{k-1} \beta_r z^{r+1})^m$, matching the
multinomial expansion of the generating-function denominator. -/
theorem coeff_sum_C_mul_X_pow {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) (m n : ℕ) :
    PowerSeries.coeff n ((∑ r : Fin k, PowerSeries.C (β r) * PowerSeries.X ^ (r.1 + 1)) ^ m) =
      ∑ a ∈ (weightedTuples k n).filter (fun a ↦ ∑ r : Fin k, a r = m),
        (Nat.multinomial Finset.univ a : R) * ∏ r : Fin k, β r ^ a r := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  have hterm (a : Fin k → ℕ) :
      (Nat.multinomial Finset.univ a : R⟦X⟧) *
          ∏ r : Fin k, (PowerSeries.C (β r) * PowerSeries.X ^ (r.1 + 1)) ^ a r =
        PowerSeries.C ((Nat.multinomial Finset.univ a : R) * ∏ r : Fin k, β r ^ a r) *
          PowerSeries.X ^ (∑ r : Fin k, (r.1 + 1) * a r) := by
    rw [← map_natCast (PowerSeries.C : R →+* R⟦X⟧)]
    simp only [mul_pow, ← map_pow PowerSeries.C, ← pow_mul, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, ← map_prod PowerSeries.C]
    rw [← mul_assoc, ← map_mul PowerSeries.C]
  simp_rw [hterm, map_sum, PowerSeries.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun a ↦ a) (fun a ↦ a) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_piAntidiag, mem_weightedTuples, Finset.mem_univ,
      implies_true, and_true] at ha ⊢
    exact ⟨ha.2.symm, ha.1⟩
  · simp only [Finset.mem_filter, Finset.mem_piAntidiag, mem_weightedTuples, Finset.mem_univ,
      implies_true, and_true] at ha ⊢
    exact ⟨ha.2, ha.1.symm⟩

/-- Multinomial expansion for the last basis sequence $W_{k-1}$ (`\label{eq:gen_multsum}`,
eq. (9.4) of `arXiv:2410.07922v1`): for $k > 0$ and all $n \in \mathbb{N}$,
$W_{k-1}(n + k - 1) = \sum_{i_1 + 2 i_2 + \dots + k i_k = n}
\binom{i_1 + \dots + i_k}{i_1, \dots, i_k} \beta_1^{i_1} \dots \beta_k^{i_k}$. -/
theorem basisGenSeq_last_eq_multinomial {k : ℕ} (hk : 0 < k) {R : Type*} [CommSemiring R]
    (β : Fin k → R) (n : ℕ) :
    basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (n + k - 1) =
      ∑ a ∈ weightedTuples k n,
        (Nat.multinomial Finset.univ a : R) * ∏ r : Fin k, β r ^ a r := by
  have h1 := maneCompanion_pow_entry_eq_basisGenSeq β n ⟨0, hk⟩ ⟨0, hk⟩
  simp only [Nat.sub_zero] at h1
  rw [← h1, maneCompanion_pow_zero_zero_eq_multinomial hk β n]

/-- Coefficient of $z^n$ in the inverse generating function
`(genRecurrence β).denomPoly⁻¹` equals the multinomial sum over `weightedTuples k n`. -/
theorem coeff_inv_denomPoly_eq_multinomial {k : ℕ} (hk : 0 < k) {R : Type*} [CommRing R]
    (β : Fin k → R) (n : ℕ) :
    PowerSeries.coeff n (↑((genRecurrence β).isUnit_coe_denomPoly.unit⁻¹) : R⟦X⟧) =
      ∑ a ∈ weightedTuples k n,
        (Nat.multinomial Finset.univ a : R) * ∏ r : Fin k, β r ^ a r := by
  rw [← mk_basisGenSeq_last_shift_eq_inv hk β, PowerSeries.coeff_mk]
  exact basisGenSeq_last_eq_multinomial hk β n

/-- Multinomial sum formula for the $k$-generalized Fibonacci numbers (`\label{eq:Fnk_multsum}`,
eq. (9.1) of `arXiv:2410.07922v1`): for $k > 0$ and all $n \in \mathbb{N}$,
$F_k(n + k - 1) = \sum_{i_1 + 2 i_2 + \dots + k i_k = n}
\binom{i_1 + \dots + i_k}{i_1, \dots, i_k}$. -/
theorem fibSeq_eq_multinomial {k : ℕ} (hk : 0 < k) (R : Type*) [CommSemiring R] (n : ℕ) :
    fibSeq k R (n + k - 1) = ∑ a ∈ weightedTuples k n, (Nat.multinomial Finset.univ a : R) := by
  rw [← basisFibSeq_last_eq_fibSeq hk R, ← basisGenSeq_one_eq_basisFibSeq]
  simpa using basisGenSeq_last_eq_multinomial hk (fun _ : Fin k ↦ (1 : R)) n

/-- Every Fuss-Catalan root `fibRoot k j` is a root of the characteristic polynomial of the
Fibonacci companion matrix `maneCompanion (fun _ : Fin k ↦ (1 : ℂ))` for $k \ge 2$
(Section 8, lines 756--759 of `arXiv:2410.07922v1`). -/
theorem isRoot_charpoly_maneCompanion_fibRecurrence {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (maneCompanion (fun _ : Fin k ↦ (1 : ℂ))).charpoly.IsRoot (fibRoot k j) := by
  rw [charpoly_maneCompanion, genRecurrence_one_eq_fibRecurrence]
  exact isRoot_fibRoot_auxPoly hk j

end GeneratingFunctionsAndMultinomial

/-! ### 3. Multivariable Dickson polynomials of the second kind -/

section MultivariableDickson

/-- The degree-`n` multivariable Dickson polynomial of the second kind in `k` variables
(`arXiv:2410.07922v1`, Section 9.3 and Chen--Louck eq. (5.2)):
$\sum_{i_1 + 2 i_2 + \dots + k i_k = n}
\binom{i_1 + \dots + i_k}{i_1, \dots, i_k} x_1^{i_1} \dots x_k^{i_k}$,
bridged to `MvPolynomial.dicksonTwo`. -/
public noncomputable abbrev multiDicksonTwo (k n : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin k) R :=
  MvPolynomial.dicksonTwo k n R

/-- Definitional unfolding of `multiDicksonTwo`. -/
theorem multiDicksonTwo_def (k n : ℕ) (R : Type*) [CommSemiring R] :
    multiDicksonTwo k n R =
      ∑ a ∈ weightedTuples k n,
        (Nat.multinomial Finset.univ a : MvPolynomial (Fin k) R) *
          ∏ r : Fin k, MvPolynomial.X r ^ a r :=
  MvPolynomial.dicksonTwo_def k n R

/-- Evaluation of `multiDicksonTwo k n R` at `β : Fin k → R`. -/
theorem eval_multiDicksonTwo {k : ℕ} {R : Type*} [CommSemiring R] (n : ℕ) (β : Fin k → R) :
    MvPolynomial.eval β (multiDicksonTwo k n R) =
      ∑ a ∈ weightedTuples k n, (Nat.multinomial Finset.univ a : R) * ∏ r : Fin k, β r ^ a r :=
  MvPolynomial.eval_dicksonTwo k n β

/-- Evaluation of `multiDicksonTwo k n R` at `β` equals the last basis sequence
$W_{k-1}(n + k - 1)$. -/
theorem eval_multiDicksonTwo_eq_basisGenSeq_last {k : ℕ} (hk : 0 < k) {R : Type*} [CommSemiring R]
    (β : Fin k → R) (n : ℕ) :
    MvPolynomial.eval β (multiDicksonTwo k n R) =
      basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (n + k - 1) := by
  rw [eval_multiDicksonTwo, basisGenSeq_last_eq_multinomial hk β n]

/-- Evaluation of `multiDicksonTwo k n R` at `β` equals the `(0, 0)` entry $c_{1,1}^{(n)}$ of
`maneCompanion β ^ n` (Section 9.3, line 864 of `arXiv:2410.07922v1`). -/
theorem eval_multiDicksonTwo_eq_maneCompanion_pow {k : ℕ} (hk : 0 < k) {R : Type*} [CommSemiring R]
    (β : Fin k → R) (n : ℕ) :
    MvPolynomial.eval β (multiDicksonTwo k n R) =
      (maneCompanion β ^ n) ⟨0, hk⟩ ⟨0, hk⟩ := by
  rw [eval_multiDicksonTwo, maneCompanion_pow_zero_zero_eq_multinomial hk β n]

/-- At $k = 2$, `multiDicksonTwo 2 n R` evaluated at `![t, -a]` agrees with Mathlib's univariate
Dickson polynomial of the second kind `(Polynomial.dickson 2 a n).eval t`
(Section 9.3, line 862 of `arXiv:2410.07922v1`). -/
theorem eval_pair_multiDicksonTwo_eq_dickson_two {R : Type*} [CommRing R] (t a : R) (n : ℕ) :
    MvPolynomial.eval ![t, -a] (multiDicksonTwo 2 n R) = (Polynomial.dickson 2 a n).eval t :=
  MvPolynomial.eval_pair_dicksonTwo_eq_dickson_two t a n

/-- At $k = 2$ and `a = 1`, `multiDicksonTwo 2 n R` evaluated at `![t, -1]` equals the Chebyshev
polynomial of the second kind `(Polynomial.Chebyshev.S R n).eval t`
(Section 9.3, line 862 of `arXiv:2410.07922v1`). -/
theorem eval_pair_one_neg_one_multiDicksonTwo_eq_chebyshev_S {R : Type*} [CommRing R]
    (t : R) (n : ℕ) :
    MvPolynomial.eval ![t, (-1 : R)] (multiDicksonTwo 2 n R) =
      (Polynomial.Chebyshev.S R n).eval t :=
  MvPolynomial.eval_pair_one_neg_one_dicksonTwo_eq_chebyshev_S t n

/-- Companion-matrix entries above the shifted diagonal (`i.1 < n + j.1`, `1 ≤ n`) are linear
combinations of multivariable Dickson polynomials `multiDicksonTwo`
(Section 9.3, line 866 of `arXiv:2410.07922v1`). -/
theorem maneCompanion_pow_entry_eq_sum_multiDicksonTwo {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) {n : ℕ} (hn : 1 ≤ n) {i j : Fin k} (hij : i.1 < n + j.1) :
    (maneCompanion β ^ n) i j =
      ∑ s : Fin (min (k - 1 - j.1) (n - 1) + 1),
        β ⟨j.1 + s.1, by have := s.isLt; have := j.isLt; omega⟩ *
          if i.1 ≤ n - s.1 - 1 then
            MvPolynomial.eval β (multiDicksonTwo k (n - s.1 - 1 - i.1) R)
          else 0 := by
  rw [maneCompanion_pow_entry_ident β hn hij]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [maneCompanion_pow_entry_col_zero]
  split_ifs with his
  · rw [eval_multiDicksonTwo_eq_maneCompanion_pow i.pos β]
  · rfl

/-- Full-matrix Dickson polynomial expansion for all entries `(i, j)` of `maneCompanion β ^ n`
when `1 ≤ n`, including the lower-diagonal entries `n + j.1 ≤ i.1`
(Section 9.3, line 866 of `arXiv:2410.07922v1`). -/
theorem maneCompanion_pow_entry_eq_dicksonTwo_all {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) {n : ℕ} (hn : 1 ≤ n) (i j : Fin k) :
    (maneCompanion β ^ n) i j =
      if n + j.1 < i.1 then 0
      else if n + j.1 = i.1 then MvPolynomial.eval β (multiDicksonTwo k 0 R)
      else ∑ s : Fin (min (k - 1 - j.1) (n - 1) + 1),
        β ⟨j.1 + s.1, by have := s.isLt; have := j.isLt; omega⟩ *
          if i.1 ≤ n - s.1 - 1 then
            MvPolynomial.eval β (multiDicksonTwo k (n - s.1 - 1 - i.1) R)
          else 0 := by
  split_ifs with hlt heq
  · rw [maneCompanion_pow_entry_eq_sum_col_zero_add β hn i j,
      ite_eq_right_iff.mpr (by omega), zero_add]
    exact Finset.sum_eq_zero fun s _ ↦ by
      rw [maneCompanion_pow_entry_col_zero, ite_eq_right_iff.mpr (by omega), mul_zero]
  · rw [maneCompanion_pow_entry_eq_sum_col_zero_add β hn i j,
      ite_eq_left_iff.mpr fun h ↦ absurd heq h]
    have hzero :
        ∑ s : Fin (min (k - 1 - j.1) (n - 1) + 1),
          β ⟨j.1 + s.1, by have := s.isLt; have := j.isLt; omega⟩ *
            (maneCompanion β ^ (n - s.1 - 1)) i ⟨0, i.pos⟩ = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        rw [maneCompanion_pow_entry_col_zero, ite_eq_right_iff.mpr (by omega), mul_zero]
    rw [hzero, add_zero, multiDicksonTwo, MvPolynomial.dicksonTwo_zero, map_one]
  · rw [maneCompanion_pow_entry_eq_sum_col_zero_add β hn i j,
      ite_eq_right_iff.mpr (by omega), zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [maneCompanion_pow_entry_col_zero]
    split_ifs with his
    · rw [eval_multiDicksonTwo_eq_maneCompanion_pow i.pos β]
    · rfl

end MultivariableDickson

end Papers.arxiv_2410_07922
