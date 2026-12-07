module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v4),
   https://arxiv.org/abs/2410.07922v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.RootProperties
public import PaperLib.NumberTheory.FibonacciPolynomial.Multistep
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Lagrange

/-!
# Vandermonde System and Binet Formula for $k$-Generalized Fibonacci Numbers

This module formalizes Section 4 of S. R. Mane, *Solutions for $k$-generalized
Fibonacci numbers using Fuss-Catalan numbers* (`arXiv:2410.07922v4`):

* Nonvanishing of every Fuss-Catalan root $\zeta_j \notin \{0, 1\}$, nonvanishing of the derivative
  factor $(k+1)\zeta_j - 2k$, and two dual evaluations of $B_k'(\zeta_j)$ for $k \ge 2$.
* Explicit Binet coefficients `binetCoeff k j` ($c_j$), equivalence with the Lagrange-Vandermonde
  product formula $c_j = \prod_{s \ne j} (\zeta_j - \zeta_s)^{-1}$,
  positivity and reality of the principal coefficient $c_0 > 0$, and conjugate symmetry
  $\overline{c_j} = c_{k - j}$ for $1 \le j < k$.
* Nonsingularity of the Vandermonde matrix `Matrix.vandermonde (fibRoot k)`, exact solution
  `(Matrix.vandermonde (fibRoot k))ᵀ *ᵥ binetCoeff k = (fun i ↦ fibSeq k ℂ i)` of the linear
  system, and uniqueness of the coefficient vector.
* Closed-form Binet expressions for both the one-sided sequence
  `fibSeq k ℂ n` ($n \in \mathbb{N}$) and the two-sided backward extension `fibSeqInt k ℂ n`
  ($n \in \mathbb{Z}$, Remark 4.1).
* The Dresden–Du sequence `dresdenDuFib` ($F_n^{(k)}$), the index-shift identity
  $F_k(n) = F_{n - k + 2}^{(k)}$ for $n \in \mathbb{N}$ (Remark 4.2), and Dresden–Du's Binet
  formula for $n \ge 1$.

## Main declarations

* `Papers.arxiv_2410_07922.fibRoot_ne_zero`,
  `Papers.arxiv_2410_07922.fibRoot_ne_one`,
  `Papers.arxiv_2410_07922.k_add_one_mul_fibRoot_sub_two_k_ne_zero`,
  `Papers.arxiv_2410_07922.derivative_trinomialPoly_eval_fibRoot`: nonvanishing and derivative
  identities for $B_k(x)$ at $\zeta_j$.
* `Papers.arxiv_2410_07922.binetCoeff`,
  `Papers.arxiv_2410_07922.binetCoeff_eq_inv_prod`,
  `Papers.arxiv_2410_07922.binetCoeff_eq_div_derivative`,
  `Papers.arxiv_2410_07922.binetCoeff_ne_zero`,
  `Papers.arxiv_2410_07922.binetCoeff_zero_pos`,
  `Papers.arxiv_2410_07922.conj_binetCoeff`: Binet coefficients and properties.
* `Papers.arxiv_2410_07922.det_vandermonde_fibRoot_ne_zero`,
  `Papers.arxiv_2410_07922.vandermonde_transpose_mulVec_binetCoeff`,
  `Papers.arxiv_2410_07922.eq_binetCoeff_of_vandermonde_transpose_mulVec`: Vandermonde linear
  system and uniqueness.
* `Papers.arxiv_2410_07922.fibSeq_eq_sum_binetCoeff`,
  `Papers.arxiv_2410_07922.fibSeq_eq_sum_zpow`,
  `Papers.arxiv_2410_07922.fibSeqInt_eq_sum_binetCoeff`,
  `Papers.arxiv_2410_07922.fibSeqInt_eq_sum_zpow`: Binet formulas on $\mathbb{N}$ and
  $\mathbb{Z}$.
* `Papers.arxiv_2410_07922.dresdenDuFib`,
  `Papers.arxiv_2410_07922.fibSeq_eq_dresdenDuFib`,
  `Papers.arxiv_2410_07922.dresdenDuFib_eq_sum_zpow`: Dresden–Du sequence bridge.

## Source correspondence

* `\label{sec:vdm}`, `\label{eq:vdm_eqns}`: `det_vandermonde_fibRoot_ne_zero`,
  `vandermonde_transpose_mulVec_binetCoeff`, `eq_binetCoeff_of_vandermonde_transpose_mulVec`
* `\label{eq:sol_cell}`: `derivative_trinomialPoly_eval_fibRoot`, `binetCoeff`,
  `binetCoeff_eq_inv_prod`, `binetCoeff_eq_div_derivative`, `binetCoeff_zero_pos`, `conj_binetCoeff`
* `\label{eq:sol_Fnk}`: `fibSeq_eq_sum_binetCoeff`, `fibSeq_eq_sum_zpow`
* Remark 4.1: `fibSeqInt_eq_sum_binetCoeff`, `fibSeqInt_eq_sum_zpow`
* Remark 4.2: `dresdenDuFib`, `fibSeq_eq_dresdenDuFib`,
  `dresdenDuFib_eq_sum_zpow`

## Formalization Notes

In Remark 4.2 of `arXiv:2410.07922v4`, the identity $F_k(n) = F_{n - k + 2}^{(k)}$ comparing Mane's
sequence `fibSeq` with the Dresden–Du sequence `dresdenDuFib` holds for all nonnegative integers
`n : ℕ` ($n \ge 0$). Under Remark 4.1's backward extension `fibSeqInt` to negative integers
$n < 0$, the equality does not continue to hold: for every $k \ge 2$, `fibSeqInt k ℤ (-1) = 1`,
whereas `dresdenDuFib k ℤ ((-1 : ℤ) - k + 2) = 0` by the Dresden–Du initial convention
$F_m^{(k)} = 0$ for $m < 1$ (proved in `fibSeqInt_neg_one_ne_dresdenDuFib`).
-/

public section

namespace Papers.arxiv_2410_07922

open Finset Polynomial
open scoped Matrix

/-! ### 1. Nonvanishing roots and derivative evaluation of $B_k(x)$ -/

section RootDerivative

private lemma isRoot_fibRoot_trinomialPoly {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (trinomialPoly k ℂ).IsRoot (fibRoot k j) := by
  rw [Polynomial.IsRoot.def, ← X_sub_one_mul_auxPoly, Polynomial.eval_mul]
  exact mul_eq_zero_of_right _ (isRoot_fibRoot_auxPoly hk j)

/-- Every Fuss-Catalan root $\zeta_j$ of $A_k(x)$ ($k \ge 2$) is nonzero. -/
theorem fibRoot_ne_zero {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    fibRoot k j ≠ 0 := by
  intro hz
  have htr := isRoot_fibRoot_trinomialPoly hk j
  rw [hz, Polynomial.IsRoot.def, trinomialPoly_def] at htr
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at htr
  rw [zero_pow (by omega), zero_pow (by omega)] at htr
  norm_num at htr

/-- Every Fuss-Catalan root $\zeta_j$ of $A_k(x)$ ($k \ge 2$) is distinct from $1$. -/
theorem fibRoot_ne_one {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    fibRoot k j ≠ 1 := by
  intro h1
  have hroot := isRoot_fibRoot_auxPoly hk j
  rw [Polynomial.IsRoot.def, h1] at hroot
  exact eval_one_auxPoly_ne_zero hk ℂ hroot

/-- The linear derivative factor $(k + 1)\zeta_j - 2k$ is nonzero for every $k \ge 2$ and
$j \in \mathrm{Fin}\,k$. -/
theorem k_add_one_mul_fibRoot_sub_two_k_ne_zero {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    ((k + 1 : ℂ) * fibRoot k j - 2 * k) ≠ 0 := by
  have hderiv := not_isRoot_derivative_trinomialPoly_of_isRoot hk
    (isRoot_fibRoot_trinomialPoly hk j)
  rw [Polynomial.IsRoot.def, derivative_trinomialPoly (by omega : 1 ≤ k) ℂ] at hderiv
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_natCast,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_pow] at hderiv
  push_cast at hderiv
  exact left_ne_zero_of_mul hderiv

/-- Dual evaluations of $B_k'(\zeta_j)$ for $k \ge 2$ and $j \in \mathrm{Fin}\,k$:
$B_k'(\zeta_j) = ((k + 1)\zeta_j - 2k)\zeta_j^{k - 1} =
  (\zeta_j - 1)\prod_{s \ne j}(\zeta_j - \zeta_s)$. -/
theorem derivative_trinomialPoly_eval_fibRoot {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (Polynomial.derivative (trinomialPoly k ℂ)).eval (fibRoot k j) =
        ((k + 1 : ℂ) * fibRoot k j - 2 * k) * fibRoot k j ^ (k - 1) ∧
      (Polynomial.derivative (trinomialPoly k ℂ)).eval (fibRoot k j) =
        (fibRoot k j - 1) * ∏ s ∈ Finset.univ.erase j, (fibRoot k j - fibRoot k s) := by
  constructor
  · rw [derivative_trinomialPoly (by omega : 1 ≤ k) ℂ]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_natCast,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_pow]
    push_cast
    rfl
  · let P : ℂ[X] :=
      (Polynomial.X - 1) * ∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (fibRoot k s))
    have hB : trinomialPoly k ℂ = (Polynomial.X - Polynomial.C (fibRoot k j)) * P := by
      rw [← X_sub_one_mul_auxPoly, auxPoly_eq_prod_fibRoot hk,
        ← Finset.mul_prod_erase Finset.univ (fun s ↦ Polynomial.X - Polynomial.C (fibRoot k s))
          (Finset.mem_univ j)]
      dsimp [P]
      ring
    rw [hB, Polynomial.derivative_mul]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
    simp [P, Polynomial.eval_prod]

end RootDerivative

/-! ### 2. Explicit Binet coefficients and their properties -/

section BinetCoeff

/-- Explicit Binet coefficient
$c_j = \frac{\zeta_j - 1}{((k + 1)\zeta_j - 2k)\zeta_j^{k - 1}}$ for $k \in \mathbb{N}$ and
$j \in \mathrm{Fin}\,k$. -/
@[expose] noncomputable def binetCoeff (k : ℕ) (j : Fin k) : ℂ :=
  (fibRoot k j - 1) / (((k + 1 : ℂ) * fibRoot k j - 2 * k) * fibRoot k j ^ (k - 1))

/-- Definitional unfolding of `binetCoeff`. -/
theorem binetCoeff_def (k : ℕ) (j : Fin k) :
    binetCoeff k j =
      (fibRoot k j - 1) / (((k + 1 : ℂ) * fibRoot k j - 2 * k) * fibRoot k j ^ (k - 1)) :=
  rfl

/-- Derivative formula $c_j = \frac{\zeta_j - 1}{B_k'(\zeta_j)}$ for $k \ge 2$. -/
theorem binetCoeff_eq_div_derivative {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    binetCoeff k j =
      (fibRoot k j - 1) / (Polynomial.derivative (trinomialPoly k ℂ)).eval (fibRoot k j) := by
  rw [binetCoeff_def, (derivative_trinomialPoly_eval_fibRoot hk j).1]

/-- Product-inverse representation $c_j = \left(\prod_{s \ne j} (\zeta_j - \zeta_s)\right)^{-1}$
for $k \ge 2$. -/
theorem binetCoeff_eq_inv_prod {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    binetCoeff k j = (∏ s ∈ Finset.univ.erase j, (fibRoot k j - fibRoot k s))⁻¹ := by
  rw [binetCoeff_eq_div_derivative hk j, (derivative_trinomialPoly_eval_fibRoot hk j).2]
  have hne : fibRoot k j - 1 ≠ 0 := sub_ne_zero.mpr (fibRoot_ne_one hk j)
  rw [div_mul_eq_div_div, div_self hne, one_div]

/-- Every Binet coefficient $c_j$ ($j \in \mathrm{Fin}\,k$) is nonzero for $k \ge 2$. -/
theorem binetCoeff_ne_zero {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    binetCoeff k j ≠ 0 := by
  rw [binetCoeff_def]
  exact div_ne_zero (sub_ne_zero.mpr (fibRoot_ne_one hk j))
    (mul_ne_zero (k_add_one_mul_fibRoot_sub_two_k_ne_zero hk j)
      (pow_ne_zero _ (fibRoot_ne_zero hk j)))

/-- Real expression for the principal Binet coefficient $c_0$ for every $k \ge 1$. -/
theorem binetCoeff_zero_eq_ofReal {k : ℕ} (hk : 1 ≤ k) :
    binetCoeff k ⟨0, hk⟩ =
      (((principalRoot k - 1) /
        (((k + 1 : ℝ) * principalRoot k - 2 * k) * principalRoot k ^ (k - 1)) : ℝ) : ℂ) := by
  rw [binetCoeff_def, fibRoot_zero hk]
  push_cast
  rfl

/-- For every $k \ge 2$, the principal Binet coefficient $c_0$ is strictly positive and real:
$0 < \mathrm{Re}(c_0)$ and $\mathrm{Im}(c_0) = 0$. -/
theorem binetCoeff_zero_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < (binetCoeff k ⟨0, by omega⟩).re ∧ (binetCoeff k ⟨0, by omega⟩).im = 0 := by
  have hk1 : 1 ≤ k := by omega
  rw [binetCoeff_zero_eq_ofReal hk1, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hgt1 : 1 < principalRoot k := (principalRoot_dominates hk ⟨1, by omega⟩ (by simp)).2.1
  have hdm_lo := (principalRoot_dm_bounds hk).1
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub : 2 - principalRoot k < 2 / ((k : ℝ) + 1) := by linarith
  have hmul : (2 - principalRoot k) * ((k : ℝ) + 1) < 2 := (lt_div_iff₀ hk1_pos).mp hsub
  have hlin : 0 < ((k : ℝ) + 1) * principalRoot k - 2 * (k : ℝ) := by linarith
  have hnum : 0 < principalRoot k - 1 := sub_pos.mpr hgt1
  have hpow : 0 < principalRoot k ^ (k - 1) := pow_pos (by linarith) _
  exact div_pos hnum (mul_pos hlin hpow)

/-- Complex conjugation pairs the secondary Binet coefficients:
$\overline{c_j} = c_{k - j}$ for $0 < j < k$ and $k \ge 2$. -/
theorem conj_binetCoeff {k : ℕ} (hk : 2 ≤ k) {j : Fin k} (hj : 0 < (j : ℕ)) :
    star (binetCoeff k j) = binetCoeff k ⟨k - (j : ℕ), by omega⟩ := by
  rw [binetCoeff_def, binetCoeff_def, Complex.star_def, map_div₀, map_sub, map_one, map_mul,
    map_sub, map_mul, map_add, map_natCast, map_one, map_mul, map_ofNat, map_natCast, map_pow]
  change (star (fibRoot k j) - 1) /
      (((k + 1 : ℂ) * star (fibRoot k j) - 2 * k) * star (fibRoot k j) ^ (k - 1)) = _
  rw [conj_fibRoot hk hj]

end BinetCoeff

/-! ### 3. Vandermonde linear system and uniqueness -/

section VandermondeSystem

/-- For $k \ge 2$, the Vandermonde matrix `Matrix.vandermonde (fibRoot k)` has nonzero
determinant. -/
theorem det_vandermonde_fibRoot_ne_zero {k : ℕ} (hk : 2 ≤ k) :
    (Matrix.vandermonde (fibRoot k)).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr (fibRoot_injective hk)

/-- The vector `binetCoeff k` solves the transposed Vandermonde system
$V^\top c = (F_k(0), \dots, F_k(k - 1))^\top$ for $k \ge 2$. -/
theorem vandermonde_transpose_mulVec_binetCoeff {k : ℕ} (hk : 2 ≤ k) :
    (Matrix.vandermonde (fibRoot k))ᵀ *ᵥ binetCoeff k = fun i : Fin k ↦ fibSeq k ℂ i := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hdeg : ((Polynomial.X : ℂ[X]) ^ (i : ℕ)).degree < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr i.isLt
  have hcoeff := Lagrange.coeff_eq_sum (s := Finset.univ) (v := fibRoot k)
    (P := (Polynomial.X : ℂ[X]) ^ (i : ℕ)) (fibRoot_injective hk).injOn hdeg
  rw [Finset.card_univ, Fintype.card_fin] at hcoeff
  have hsum :
      (∑ j : Fin k, fibRoot k j ^ (i : ℕ) * binetCoeff k j) =
        ∑ j ∈ (Finset.univ : Finset (Fin k)),
          ((Polynomial.X : ℂ[X]) ^ (i : ℕ)).eval (fibRoot k j) /
            ∏ s ∈ Finset.univ.erase j, (fibRoot k j - fibRoot k s) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X, binetCoeff_eq_inv_prod hk j, div_eq_mul_inv]
  rw [hsum, ← hcoeff, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [← h, fibSeq_sub_one (by omega : 0 < k) ℂ]
  · exact (fibSeq_eq_zero_of_lt ℂ (by omega)).symm

/-- Uniqueness of the Vandermonde solution: any vector $c : \mathrm{Fin}\,k \to \mathbb{C}$
satisfying $V^\top c = (F_k(0), \dots, F_k(k - 1))^\top$ equals `binetCoeff k`. -/
theorem eq_binetCoeff_of_vandermonde_transpose_mulVec {k : ℕ} (hk : 2 ≤ k) {c : Fin k → ℂ}
    (hc : (Matrix.vandermonde (fibRoot k))ᵀ *ᵥ c = fun i : Fin k ↦ fibSeq k ℂ i) :
    c = binetCoeff k := by
  have hdiff : (Matrix.vandermonde (fibRoot k))ᵀ *ᵥ (c - binetCoeff k) = 0 := by
    rw [Matrix.mulVec_sub, hc, vandermonde_transpose_mulVec_binetCoeff hk, sub_self]
  have hzero : c - binetCoeff k = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (fibRoot_injective hk) fun i ↦ ?_
    have hi := congrFun hdiff i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  exact sub_eq_zero.mp hzero

end VandermondeSystem

/-! ### 4. Binet formulas on $\mathbb{N}$ and $\mathbb{Z}$ -/

section BinetFormula

private lemma isSolution_fibRoot_pow {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (fibRecurrence k ℂ).IsSolution (fun n ↦ fibRoot k j ^ n) := by
  rw [LinearRecurrence.geom_sol_iff_root_charPoly]
  exact isRoot_fibRoot_auxPoly hk j

private lemma binetCoeff_mul_zpow {k : ℕ} (hk : 2 ≤ k) (j : Fin k) (n : ℤ) :
    binetCoeff k j * fibRoot k j ^ n =
      ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
        fibRoot k j ^ (n - (k : ℤ) + 1) := by
  have hz_ne : fibRoot k j ≠ 0 := fibRoot_ne_zero hk j
  have hexp : n - ((k - 1 : ℕ) : ℤ) = n - (k : ℤ) + 1 := by omega
  rw [binetCoeff_def, ← zpow_natCast (fibRoot k j) (k - 1), ← hexp, zpow_sub₀ hz_ne]
  have hpow_ne : fibRoot k j ^ ((k - 1 : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ hz_ne
  have hden_ne : ((k + 1 : ℂ) * fibRoot k j - 2 * k) ≠ 0 :=
    k_add_one_mul_fibRoot_sub_two_k_ne_zero hk j
  field_simp [hpow_ne, hden_ne]

/-- Binet formula for $k$-generalized Fibonacci numbers on $\mathbb{N}$ ($k \ge 2$):
$F_k(n) = \sum_{j=0}^{k-1} c_j \zeta_j^n$. -/
theorem fibSeq_eq_sum_binetCoeff {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    fibSeq k ℂ n = ∑ j : Fin k, binetCoeff k j * fibRoot k j ^ n := by
  let u : ℕ → ℂ := fun m ↦ ∑ j : Fin k, binetCoeff k j * fibRoot k j ^ m
  have hu_sol : (fibRecurrence k ℂ).IsSolution u := by
    rw [LinearRecurrence.is_sol_iff_mem_solSpace]
    have hu_eq :
        u = ∑ j : Fin k, binetCoeff k j • (fun m : ℕ ↦ fibRoot k j ^ m) := by
      ext m
      simp [u, smul_eq_mul]
    rw [hu_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ ((LinearRecurrence.is_sol_iff_mem_solSpace _ _).mp
        (isSolution_fibRoot_pow hk j))
  have hfib_sol : (fibRecurrence k ℂ).IsSolution (fibSeq k ℂ) :=
    isSolution_fibSeq (by omega : 0 < k) ℂ
  have hinit : Set.EqOn (fibSeq k ℂ) u ↑(Finset.range (fibRecurrence k ℂ).order) := by
    intro m hm
    rw [Finset.mem_coe, Finset.mem_range, fibRecurrence_order] at hm
    have hv := congrFun (vandermonde_transpose_mulVec_binetCoeff hk) ⟨m, hm⟩
    simpa [u, Matrix.mulVec, dotProduct, mul_comm] using hv.symm
  have heq : fibSeq k ℂ = u :=
    ((fibRecurrence k ℂ).eq_iff_eqOn_range_order (fibSeq k ℂ) u hfib_sol hu_sol).mpr hinit
  exact congrFun heq n

/-- Expanded Binet formula on $\mathbb{N}$ ($k \ge 2$):
$F_k(n) = \sum_{j=0}^{k-1} \frac{\zeta_j - 1}{(k+1)\zeta_j - 2k} \zeta_j^{n - k + 1}$. -/
theorem fibSeq_eq_sum_zpow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    fibSeq k ℂ n =
      ∑ j : Fin k,
        ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
          fibRoot k j ^ ((n : ℤ) - (k : ℤ) + 1) := by
  rw [fibSeq_eq_sum_binetCoeff hk n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← zpow_natCast (fibRoot k j) n, binetCoeff_mul_zpow hk j n]

private lemma zpow_fibRoot_add_order {k : ℕ} (hk : 2 ≤ k) (j : Fin k) (n : ℤ) :
    fibRoot k j ^ (n + (k : ℤ)) = ∑ i : Fin k, fibRoot k j ^ (n + (i : ℤ)) := by
  have hroot := isRoot_fibRoot_auxPoly hk j
  rw [Polynomial.IsRoot.def, auxPoly_def] at hroot
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.eval_pow, Polynomial.eval_X, map_one, one_mul, sub_eq_zero] at hroot
  have hcast :
      fibRoot k j ^ (k : ℤ) = ∑ i : Fin k, fibRoot k j ^ (i : ℤ) := by
    simpa only [zpow_natCast] using hroot
  rw [zpow_add₀ (fibRoot_ne_zero hk j), hcast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← zpow_add₀ (fibRoot_ne_zero hk j)]

/-- Two-sided Binet formula extending `fibSeq_eq_sum_binetCoeff` to all integers
$n \in \mathbb{Z}$ (Remark 4.1 of `arXiv:2410.07922v4`). -/
theorem fibSeqInt_eq_sum_binetCoeff {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    fibSeqInt k ℂ n = ∑ j : Fin k, binetCoeff k j * fibRoot k j ^ n := by
  let g : ℤ → ℂ := fun m ↦ ∑ j : Fin k, binetCoeff k j * fibRoot k j ^ m
  change fibSeqInt k ℂ n = g n
  have hg_rec : ∀ m : ℤ, g (m + (k : ℤ)) = ∑ i : Fin k, g (m + (i : ℤ)) := by
    intro m
    dsimp [g]
    simp_rw [zpow_fibRoot_add_order hk _ m, Finset.mul_sum]
    exact Finset.sum_comm
  suffices h : ∀ d : ℕ, ∀ m : ℤ, (-m).toNat = d → fibSeqInt k ℂ m = g m from
    h (-n).toNat n rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m hm_eq
    by_cases hm0 : 0 ≤ m
    · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
      rw [fibSeqInt_natCast, fibSeq_eq_sum_binetCoeff hk r]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zpow_natCast]
    · have hrec_f := fibSeqInt_of_not_nonneg (by omega : 0 < k) ℂ hm0
      have hrec_g := hg_rec m
      have split_sum : ∀ f : ℤ → ℂ,
          (∑ i : Fin k, f (m + (i : ℤ))) =
            f m + ∑ i ∈ Finset.Ico 1 k, f (m + (i : ℤ)) := by
        intro f
        rw [← Finset.sum_range (fun i ↦ f (m + (i : ℤ))), Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]
        simp
      rw [split_sum g] at hrec_g
      have hmk_eq : fibSeqInt k ℂ (m + (k : ℤ)) = g (m + (k : ℤ)) :=
        ih (-(m + (k : ℤ))).toNat (by omega) (m + (k : ℤ)) rfl
      have hsub_eq :
          (∑ i ∈ Finset.Ico 1 k, fibSeqInt k ℂ (m + (i : ℤ))) =
            ∑ i ∈ Finset.Ico 1 k, g (m + (i : ℤ)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        exact ih (-(m + (i : ℤ))).toNat (by omega) (m + (i : ℤ)) rfl
      rw [hrec_f, hmk_eq, hsub_eq, hrec_g, add_sub_cancel_right]

/-- Expanded two-sided Binet formula on $\mathbb{Z}$ ($k \ge 2$, Remark 4.1):
$F_k(n) = \sum_{j=0}^{k-1} \frac{\zeta_j - 1}{(k+1)\zeta_j - 2k} \zeta_j^{n - k + 1}$. -/
theorem fibSeqInt_eq_sum_zpow {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    fibSeqInt k ℂ n =
      ∑ j : Fin k,
        ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
          fibRoot k j ^ (n - (k : ℤ) + 1) := by
  rw [fibSeqInt_eq_sum_binetCoeff hk n]
  refine Finset.sum_congr rfl fun j _ ↦ binetCoeff_mul_zpow hk j n

end BinetFormula

/-! ### 5. Dresden–Du sequence bridge and index shift -/

section DresdenDu

/-- The Dresden–Du $k$-generalized Fibonacci sequence $F_n^{(k)}$ (Remark 4.2 of
`arXiv:2410.07922v4`): $F_n^{(k)} = 0$ for $n < 1$, $F_1^{(k)} = 1$, and
$F_n^{(k)} = \sum_{i=1}^k F_{n - i}^{(k)}$ for $n \ge 2$ when $k \ge 1$ (totalized to `0` if
$k = 0$). -/
def dresdenDuFib (k : ℕ) (R : Type*) [CommSemiring R] (n : ℤ) : R :=
  if hk : 1 ≤ k then
    if hn1 : n < 1 then 0
    else if hn2 : n = 1 then 1
    else
      ∑ i ∈ (Finset.Icc 1 k).attach,
        have _ : (n - (i.1 : ℤ)).toNat < n.toNat := by
          have := (Finset.mem_Icc.mp i.2).1
          omega
        dresdenDuFib k R (n - (i.1 : ℤ))
  else
    0
termination_by n.toNat

/-- Base value $F_n^{(k)} = 0$ for $n < 1$. -/
@[simp]
theorem dresdenDuFib_of_lt_one (k : ℕ) (R : Type*) [CommSemiring R] {n : ℤ} (hn : n < 1) :
    dresdenDuFib k R n = 0 := by
  rw [dresdenDuFib]
  split_ifs <;> rfl

/-- Base value $F_1^{(k)} = 1$ for $k \ge 1$. -/
@[simp]
theorem dresdenDuFib_one {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommSemiring R] :
    dresdenDuFib k R 1 = 1 := by
  rw [dresdenDuFib]
  simp [hk]

/-- Recurrence relation $F_n^{(k)} = \sum_{i=1}^k F_{n - i}^{(k)}$ for $k \ge 1$ and $n \ge 2$. -/
@[simp]
theorem dresdenDuFib_of_two_le {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommSemiring R] {n : ℤ}
    (hn : 2 ≤ n) :
    dresdenDuFib k R n = ∑ i ∈ Finset.Icc 1 k, dresdenDuFib k R (n - (i : ℤ)) := by
  rw [dresdenDuFib]
  have hn1 : ¬ (n < 1) := by omega
  have hn2 : n ≠ 1 := by omega
  simp only [hk, ↓reduceDIte, hn1, hn2]
  exact Finset.sum_attach (Finset.Icc 1 k) (fun i ↦ dresdenDuFib k R (n - (i : ℤ)))

/-- Index-shift identity relating Mane's sequence `fibSeq` and Dresden–Du's sequence
`dresdenDuFib` (Remark 4.2 of `arXiv:2410.07922v4`): $F_k(n) = F_{n - k + 2}^{(k)}$ for all
$k \ge 1$ and $n \in \mathbb{N}$. -/
theorem fibSeq_eq_dresdenDuFib {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommSemiring R] (n : ℕ) :
    fibSeq k R n = dresdenDuFib k R ((n : ℤ) - (k : ℤ) + 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n (k - 1) with hlt | heq | hgt
    · rw [fibSeq_eq_zero_of_lt R hlt, dresdenDuFib_of_lt_one k R (by omega)]
    · rw [heq, fibSeq_sub_one hk R]
      have harg : ((k - 1 : ℕ) : ℤ) - (k : ℤ) + 2 = 1 := by omega
      rw [harg, dresdenDuFib_one hk R]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
      have harg2 : 2 ≤ ((m + k : ℕ) : ℤ) - (k : ℤ) + 2 := by omega
      rw [fibSeq_add_order hk R m, dresdenDuFib_of_two_le hk R harg2,
        ← Finset.sum_range (fun j ↦ fibSeq k R (m + j))]
      refine Finset.sum_nbij' (fun j ↦ k - j) (fun i ↦ k - i)
        (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.mem_Icc] at hi
        rw [Finset.mem_range]
        omega
      · rw [Finset.mem_range] at hj
        omega
      · rw [Finset.mem_Icc] at hi
        omega
      · rw [Finset.mem_range] at hj
        rw [ih (m + j) (by omega)]
        congr 1
        omega

/-- Dresden–Du's Binet formula (Theorem 1 of Dresden–Du, Remark 4.2 of `arXiv:2410.07922v4`):
for $k \ge 2$ and $n \ge 1$,
$F_n^{(k)} = \sum_{j=0}^{k-1} \frac{\zeta_j - 1}{(k+1)\zeta_j - 2k} \zeta_j^{n - 1}$. -/
theorem dresdenDuFib_eq_sum_zpow {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 1 ≤ n) :
    dresdenDuFib k ℂ n =
      ∑ j : Fin k,
        ((fibRoot k j - 1) / ((k + 1 : ℂ) * fibRoot k j - 2 * k)) *
          fibRoot k j ^ (n - 1) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ n + (k : ℤ) - 2 by omega)
  have hshift : (m : ℤ) - (k : ℤ) + 2 = n := by omega
  have hexp : (m : ℤ) - (k : ℤ) + 1 = n - 1 := by omega
  conv_lhs =>
    rw [← hshift, ← fibSeq_eq_dresdenDuFib (by omega : 1 ≤ k) ℂ m, fibSeq_eq_sum_zpow hk m]
  simp_rw [hexp]

private lemma fibSeqInt_add_order_b {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] (n : ℤ) :
    fibSeqInt k R (n + k) = ∑ i : Fin k, fibSeqInt k R (n + i) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show (m : ℤ) + (k : ℤ) = ((m + k : ℕ) : ℤ) by push_cast; ring,
      fibSeqInt_natCast, fibSeq_add_order hk R m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (m : ℤ) + (i : ℤ) = ((m + i.1 : ℕ) : ℤ) by push_cast; ring, fibSeqInt_natCast]
  · have hdef := fibSeqInt_of_not_nonneg hk R hn
    rw [← Finset.sum_range (fun i ↦ fibSeqInt k R (n + (i : ℤ))), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.cast_zero, add_zero]
    rw [hdef]
    ring

/-- Backward evaluation of `fibSeqInt` at $-1$: for every $k \ge 1$, `fibSeqInt k R (-1) = 1`. -/
theorem fibSeqInt_neg_one {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommRing R] :
    fibSeqInt k R (-1) = 1 := by
  have hrec := fibSeqInt_add_order_b hk R (-1)
  have harg : (-1 : ℤ) + (k : ℤ) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [harg, fibSeqInt_natCast, fibSeq_sub_one hk R] at hrec
  rw [← Finset.sum_range (fun i ↦ fibSeqInt k R (-1 + (i : ℤ))), Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hk] at hrec
  have hzero : (∑ i ∈ Finset.Ico 1 k, fibSeqInt k R (-1 + (i : ℤ))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hik : i < k := (Finset.mem_Ico.mp hi).2
    have hnat : (-1 : ℤ) + (i : ℤ) = ((i - 1 : ℕ) : ℤ) := by omega
    rw [hnat, fibSeqInt_natCast, fibSeq_eq_zero_of_lt R (by omega)]
  simp only [Nat.cast_zero, add_zero, hzero] at hrec
  exact hrec.symm

/-- Witnessing the Remark 4.2 domain boundary: for every $k \ge 2$, the shifted equality
$F_k(n) = F_{n - k + 2}^{(k)}$ fails at $n = -1$, where `fibSeqInt k R (-1) = 1` while
`dresdenDuFib k R ((-1 : ℤ) - k + 2) = 0`. -/
theorem fibSeqInt_neg_one_ne_dresdenDuFib {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommRing R]
    [Nontrivial R] :
    fibSeqInt k R (-1) ≠ dresdenDuFib k R ((-1 : ℤ) - (k : ℤ) + 2) := by
  rw [fibSeqInt_neg_one (by omega : 1 ≤ k) R, dresdenDuFib_of_lt_one k R (by omega)]
  exact one_ne_zero

/-- Bridge identifying `dresdenDuFib k ℕ n` with the canonical multistep Fibonacci sequence
`Nat.fibStep k n` (`PaperLib.NumberTheory.FibonacciPolynomial.Multistep`) for $k \ge 1$ and
$n \in \mathbb{N}$. -/
theorem dresdenDuFib_natCast_eq_fibStep {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    dresdenDuFib k ℕ n = Nat.fibStep k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 1 with h0 | rfl | h2
    · obtain rfl : n = 0 := by omega
      simp [Nat.fibStep_zero_right]
    · rw [Nat.cast_one, dresdenDuFib_one hk ℕ, Nat.fibStep_one_right hk]
    · have hn2 : (2 : ℤ) ≤ (n : ℤ) := by omega
      rw [dresdenDuFib_of_two_le hk ℕ hn2, Nat.fibStep_of_two_le hk h2]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rcases le_or_gt i n with hin | hni
      · rw [show (n : ℤ) - (i : ℤ) = ((n - i : ℕ) : ℤ) by omega]
        exact ih (n - i) (by omega)
      · have hneg : (n : ℤ) - (i : ℤ) < 1 := by omega
        have hsub0 : n - i = 0 := by omega
        rw [dresdenDuFib_of_lt_one k ℕ hneg, hsub0, Nat.fibStep_zero_right]

/-- Semiring-cast bridge expressing `dresdenDuFib k R n` as `(Nat.fibStep k n : R)` for $k \ge 1$
and $n \in \mathbb{N}$. -/
theorem dresdenDuFib_eq_fibStep {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommSemiring R] (n : ℕ) :
    dresdenDuFib k R n = (Nat.fibStep k n : R) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n 1 with h0 | rfl | h2
    · obtain rfl : n = 0 := by omega
      simp [Nat.fibStep_zero_right]
    · rw [Nat.cast_one, dresdenDuFib_one hk R, Nat.fibStep_one_right hk, Nat.cast_one]
    · have hn2 : (2 : ℤ) ≤ (n : ℤ) := by omega
      rw [dresdenDuFib_of_two_le hk R hn2, Nat.fibStep_of_two_le hk h2, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rcases le_or_gt i n with hin | hni
      · rw [show (n : ℤ) - (i : ℤ) = ((n - i : ℕ) : ℤ) by omega]
        exact ih (n - i) (by omega)
      · have hneg : (n : ℤ) - (i : ℤ) < 1 := by omega
        have hsub0 : n - i = 0 := by omega
        rw [dresdenDuFib_of_lt_one k R hneg, hsub0, Nat.fibStep_zero_right, Nat.cast_zero]

/-- Direct shift identity `dresdenDuFib k R (n + 1) = fibSeq k R (n + k - 1)` for $k \ge 2$ and
$n \in \mathbb{N}$, bridged via `Nat.fibStep_succ_eq_kBonacci`. -/
theorem dresdenDuFib_succ_eq_fibSeq {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommSemiring R] (n : ℕ) :
    dresdenDuFib k R ((n : ℤ) + 1) = fibSeq k R (n + k - 1) := by
  have h1 : 1 ≤ k := by omega
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
    dresdenDuFib_eq_fibStep h1 R (n + 1), Nat.fibStep_succ_eq_kBonacci hk n]

end DresdenDu

end Papers.arxiv_2410_07922
