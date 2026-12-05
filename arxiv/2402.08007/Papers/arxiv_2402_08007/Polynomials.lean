module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, "Zeta functions of certain
   quadratic orders", arXiv:2402.08007, https://arxiv.org/abs/2402.08007, DOI:
   https://doi.org/10.1016/j.jnt.2023.06.002. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Numerator Polynomials and Recurrence Solutions for Quadratic Order Zeta Functions

This module defines the three explicit families of integer polynomials $R_n(X)$, $U_n(X)$, and
$S_n(X)$ appearing as the numerators of the zeta functions of the orders
$\mathcal{O}_n = \mathcal{O}_K[p^n \Delta]$ in ramified, unramified, and split quadratic
extensions of a $p$-adic field with residue cardinality $q$. It establishes their explicit
coefficient formulas, constant terms, degrees, Yun's functional equation
$(q X^2)^n P(1/(qX)) = P(X)$ (together with the completed complex functional equation
$\tilde{J}(s) = \tilde{J}(1 - s)$), and the algebraic recurrence-solving theorems for all three
cases.

## Main declarations

- `Papers.«arxiv-2402.08007».ramifiedPoly`: the polynomial
  $R_n(X) = \sum_{k=0}^{n} q^k X^{2k} \in \mathbb{Z}[X]$.
- `Papers.«arxiv-2402.08007».unramifiedPoly`: the polynomial $U_n(X) \in \mathbb{Z}[X]$ with
  $U_0(X) = 1$ and $U_{n+1}(X) = (1 + X) R_n(X) + q^{n+1} X^{2n+2}$.
- `Papers.«arxiv-2402.08007».splitPoly`: the polynomial $S_n(X) \in \mathbb{Z}[X]$ with
  $S_0(X) = 1$ and $S_{n+1}(X) = (1 - X) R_n(X) + q^{n+1} X^{2n+2}$.
- `Papers.«arxiv-2402.08007».coeff_ramifiedPoly`,
  `Papers.«arxiv-2402.08007».coeff_unramifiedPoly`,
  `Papers.«arxiv-2402.08007».coeff_splitPoly`: explicit coefficient formulas for all three
  families, with sum expansions `unramifiedPoly_eq_sum` and `splitPoly_eq_sum`.
- `Papers.«arxiv-2402.08007».ramifiedPoly_eval_zero`,
  `Papers.«arxiv-2402.08007».unramifiedPoly_eval_zero`,
  `Papers.«arxiv-2402.08007».splitPoly_eval_zero`: constant term $P(0) = 1$.
- `Papers.«arxiv-2402.08007».natDegree_ramifiedPoly`,
  `Papers.«arxiv-2402.08007».natDegree_unramifiedPoly`,
  `Papers.«arxiv-2402.08007».natDegree_splitPoly`: degree $2n$ when $q \ne 0$.
- `Papers.«arxiv-2402.08007».ramifiedPoly_functional_eq`,
  `Papers.«arxiv-2402.08007».unramifiedPoly_functional_eq`,
  `Papers.«arxiv-2402.08007».splitPoly_functional_eq`: Yun's functional equation
  $(q x^2)^n P((q x)^{-1}) = P(x)$ over any field, and the complex completed versions
  `ramifiedPoly_completed_functional_eq`, `unramifiedPoly_completed_functional_eq`,
  `splitPoly_completed_functional_eq`.
- `Papers.«arxiv-2402.08007».solve_ramified_recurrence`,
  `Papers.«arxiv-2402.08007».solve_unramified_recurrence`,
  `Papers.«arxiv-2402.08007».solve_split_recurrence`: algebraic solutions of the ramified,
  unramified, and split zeta-function recurrences over $\mathbb{C}$.

## Source correspondence

- Section 1, first theorem and Section 5 (`\label{solutionrecurrence}`):
  `ramifiedPoly`, `unramifiedPoly`, `splitPoly`, their coefficient and sum formulas, and
  `solve_ramified_recurrence`, `solve_unramified_recurrence`, `solve_split_recurrence`.
- Section 2 (`\label{polynomial}`): constant term, degree $2n$, and functional equations
  `*_functional_eq` and `*_completed_functional_eq`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2402_08007

/-! ### Polynomial definitions -/

/-- The numerator polynomial $R_n(X) = \sum_{k=0}^{n} q^k X^{2k} \in \mathbb{Z}[X]$ for the
ramified quadratic order $\mathcal{O}_n$ over a residue field of size $q$. -/
noncomputable def ramifiedPoly (q n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C ((q : ℤ) ^ k) * Polynomial.X ^ (2 * k)

/-- The numerator polynomial $U_n(X) \in \mathbb{Z}[X]$ for the unramified quadratic order
$\mathcal{O}_n$, defined by $U_0(X) = 1$ and
$U_{n+1}(X) = (1 + X) R_n(X) + q^{n+1} X^{2(n+1)}$. -/
noncomputable def unramifiedPoly (q : ℕ) : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 =>
    (1 + Polynomial.X) * ramifiedPoly q n +
      Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1))

/-- The numerator polynomial $S_n(X) \in \mathbb{Z}[X]$ for the split quadratic order
$\mathcal{O}_n$, defined by $S_0(X) = 1$ and
$S_{n+1}(X) = (1 - X) R_n(X) + q^{n+1} X^{2(n+1)}$. -/
noncomputable def splitPoly (q : ℕ) : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 =>
    (1 - Polynomial.X) * ramifiedPoly q n +
      Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1))

lemma ramifiedPoly_def (q n : ℕ) :
    ramifiedPoly q n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C ((q : ℤ) ^ k) * Polynomial.X ^ (2 * k) :=
  rfl

lemma unramifiedPoly_def (q n : ℕ) :
    unramifiedPoly q n =
      match n with
      | 0 => 1
      | k + 1 =>
        (1 + Polynomial.X) * ramifiedPoly q k +
          Polynomial.C ((q : ℤ) ^ (k + 1)) * Polynomial.X ^ (2 * (k + 1)) := by
  cases n <;> rfl

lemma splitPoly_def (q n : ℕ) :
    splitPoly q n =
      match n with
      | 0 => 1
      | k + 1 =>
        (1 - Polynomial.X) * ramifiedPoly q k +
          Polynomial.C ((q : ℤ) ^ (k + 1)) * Polynomial.X ^ (2 * (k + 1)) := by
  cases n <;> rfl

@[simp, grind =]
lemma ramifiedPoly_zero (q : ℕ) : ramifiedPoly q 0 = 1 := by
  simp [ramifiedPoly_def]

@[simp, grind =]
lemma ramifiedPoly_succ (q n : ℕ) :
    ramifiedPoly q (n + 1) =
      ramifiedPoly q n + Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1)) := by
  simp [ramifiedPoly_def, Finset.sum_range_succ]

@[simp, grind =]
lemma unramifiedPoly_zero (q : ℕ) : unramifiedPoly q 0 = 1 := rfl

@[simp, grind =]
lemma unramifiedPoly_succ (q n : ℕ) :
    unramifiedPoly q (n + 1) =
      (1 + Polynomial.X) * ramifiedPoly q n +
        Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1)) := rfl

@[simp, grind =]
lemma splitPoly_zero (q : ℕ) : splitPoly q 0 = 1 := rfl

@[simp, grind =]
lemma splitPoly_succ (q n : ℕ) :
    splitPoly q (n + 1) =
      (1 - Polynomial.X) * ramifiedPoly q n +
        Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1)) := rfl

/-! ### Explicit coefficient formulas and sum expansions -/

/-- Explicit coefficient formula for `ramifiedPoly q n`: the $m$-th coefficient is $q^{m/2}$
when $m$ is even and $m \le 2n$, and $0$ otherwise. -/
theorem coeff_ramifiedPoly (q n m : ℕ) :
    (ramifiedPoly q n).coeff m = if Even m ∧ m ≤ 2 * n then (q : ℤ) ^ (m / 2) else 0 := by
  rw [ramifiedPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rcases h with ⟨⟨k, rfl⟩, hle⟩
    have hk : k ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single k]
    · have h2k : 2 * k = k + k := by omega
      have hdiv : (k + k) / 2 = k := by omega
      simp [h2k, hdiv]
    · intro j _ hjk
      have hne : k + k ≠ 2 * j := by omega
      simp [hne]
    · intro hk'
      exact (hk' hk).elim
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hne : m ≠ 2 * j := by
      intro hm
      apply h
      refine ⟨⟨j, by omega⟩, by omega⟩
    simp [hne]

private lemma coeff_signed_linear_ramified (q n m : ℕ) (ε : ℤ) (hε : ε ^ 2 = 1) :
    ((1 + Polynomial.C ε * Polynomial.X) * ramifiedPoly q n +
        Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1))).coeff m =
      if m ≤ 2 * (n + 1) then ε ^ m * (q : ℤ) ^ (m / 2) else 0 := by
  have hexp :
      (1 + Polynomial.C ε * Polynomial.X) * ramifiedPoly q n +
          Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1)) =
        ramifiedPoly q n + Polynomial.C ε * (Polynomial.X * ramifiedPoly q n) +
          Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1)) := by
    ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  cases m with
  | zero =>
    simp [coeff_ramifiedPoly]
  | succ m =>
    rw [Polynomial.coeff_X_mul, coeff_ramifiedPoly, coeff_ramifiedPoly]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hnot : ¬ Even (k + k + 1) := by
        rintro ⟨j, hj⟩
        omega
      have hev : Even (k + k) := ⟨k, rfl⟩
      have hdiv : (k + k + 1) / 2 = k := by omega
      have hdiv' : (k + k) / 2 = k := by omega
      have hne : k + k + 1 ≠ 2 * (n + 1) := by omega
      have hpow : ε ^ (k + k + 1) = ε := by
        rw [pow_succ, ← two_mul, pow_mul, hε, one_pow, one_mul]
      by_cases hle : k + k + 1 ≤ 2 * (n + 1)
      · have hle' : k + k ≤ 2 * n := by omega
        simp [hnot, hev, hle, hle', hdiv, hdiv', hne, hpow]
      · have hle' : ¬ k + k ≤ 2 * n := by omega
        simp [hnot, hev, hle, hle', hne]
    · have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
      have hnot : ¬ Even (2 * k + 1) := by
        rintro ⟨j, hj⟩
        omega
      have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hpow : ε ^ (2 * k + 1 + 1) = 1 := by
        have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [h2, pow_mul, hε, one_pow]
      by_cases hlt : k + 1 ≤ n
      · have hle1 : 2 * k + 1 + 1 ≤ 2 * n := by omega
        have hle2 : 2 * k + 1 + 1 ≤ 2 * (n + 1) := by omega
        have hne : 2 * k + 1 + 1 ≠ 2 * (n + 1) := by omega
        simp [hev, hnot, hle1, hle2, hdiv, hne, hpow]
      · by_cases heq : k = n
        · subst heq
          have heq' : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
          have hpow' : ε ^ (2 * (k + 1)) = 1 := by rw [pow_mul, hε, one_pow]
          simp [hnot, heq', hpow']
        · have hle1 : ¬ 2 * k + 1 + 1 ≤ 2 * n := by omega
          have hle2 : ¬ 2 * k + 1 + 1 ≤ 2 * (n + 1) := by omega
          have hne : 2 * k + 1 + 1 ≠ 2 * (n + 1) := by omega
          simp [hev, hnot, hle1, hle2, hne]

/-- Explicit coefficient formula for `unramifiedPoly q n`: the $m$-th coefficient is
$q^{\lfloor m/2 \rfloor}$ for $m \le 2n$, and $0$ otherwise. -/
theorem coeff_unramifiedPoly (q n m : ℕ) :
    (unramifiedPoly q n).coeff m = if m ≤ 2 * n then (q : ℤ) ^ (m / 2) else 0 := by
  cases n with
  | zero =>
    rw [unramifiedPoly_zero, Polynomial.coeff_one]
    cases m <;> simp
  | succ n =>
    have h := coeff_signed_linear_ramified q n m 1 (by norm_num)
    simpa [unramifiedPoly_succ] using h

/-- Explicit coefficient formula for `splitPoly q n`: the $m$-th coefficient is
$(-1)^m q^{\lfloor m/2 \rfloor}$ for $m \le 2n$, and $0$ otherwise. -/
theorem coeff_splitPoly (q n m : ℕ) :
    (splitPoly q n).coeff m = if m ≤ 2 * n then (-1 : ℤ) ^ m * (q : ℤ) ^ (m / 2) else 0 := by
  cases n with
  | zero =>
    rw [splitPoly_zero, Polynomial.coeff_one]
    cases m <;> simp
  | succ n =>
    have h := coeff_signed_linear_ramified q n m (-1) (by norm_num)
    have heq : (1 + Polynomial.C (-1 : ℤ) * Polynomial.X : Polynomial ℤ) = 1 - Polynomial.X := by
      simp [sub_eq_add_neg]
    rw [heq] at h
    simpa [splitPoly_succ] using h

private lemma coeff_sum_range_C_mul_X_pow (N : ℕ) (f : ℕ → ℤ) (m : ℕ) :
    (∑ j ∈ Finset.range (N + 1), Polynomial.C (f j) * Polynomial.X ^ j).coeff m =
      if m ≤ N then f m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm
      simp [Ne.symm hjm]
    · intro hm
      exact (hm (Finset.mem_range.mpr (by omega))).elim
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hne : m ≠ j := by omega
    simp [hne]

/-- Explicit sum representation of `unramifiedPoly q n`. -/
theorem unramifiedPoly_eq_sum (q n : ℕ) :
    unramifiedPoly q n =
      ∑ m ∈ Finset.range (2 * n + 1), Polynomial.C ((q : ℤ) ^ (m / 2)) * Polynomial.X ^ m := by
  ext m
  rw [coeff_unramifiedPoly, coeff_sum_range_C_mul_X_pow]

/-- Explicit sum representation of `splitPoly q n`. -/
theorem splitPoly_eq_sum (q n : ℕ) :
    splitPoly q n =
      ∑ m ∈ Finset.range (2 * n + 1),
        Polynomial.C ((-1 : ℤ) ^ m * (q : ℤ) ^ (m / 2)) * Polynomial.X ^ m := by
  ext m
  rw [coeff_splitPoly, coeff_sum_range_C_mul_X_pow]

/-! ### Constant term and degree -/

/-- The constant term of `ramifiedPoly q n` is $1$. -/
@[simp]
theorem ramifiedPoly_eval_zero (q n : ℕ) : (ramifiedPoly q n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_ramifiedPoly]
  simp

/-- The constant term of `unramifiedPoly q n` is $1$. -/
@[simp]
theorem unramifiedPoly_eval_zero (q n : ℕ) : (unramifiedPoly q n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_unramifiedPoly]
  simp

/-- The constant term of `splitPoly q n` is $1$. -/
@[simp]
theorem splitPoly_eval_zero (q n : ℕ) : (splitPoly q n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_splitPoly]
  simp

private lemma natDegree_eq_two_mul_of_coeff {P : Polynomial ℤ} {n : ℕ}
    (hhi : ∀ m, 2 * n < m → P.coeff m = 0) (htop : P.coeff (2 * n) ≠ 0) :
    P.natDegree = 2 * n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ htop
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hhi

/-- When $q \ne 0$, the degree of `ramifiedPoly q n` is $2n$. -/
theorem natDegree_ramifiedPoly {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (ramifiedPoly q n).natDegree = 2 * n := by
  refine natDegree_eq_two_mul_of_coeff ?_ ?_
  · intro m hm
    rw [coeff_ramifiedPoly]
    have hnot : ¬ (Even m ∧ m ≤ 2 * n) := by omega
    simp [hnot]
  · rw [coeff_ramifiedPoly]
    have hcond : Even (2 * n) ∧ 2 * n ≤ 2 * n := ⟨⟨n, by omega⟩, le_rfl⟩
    simp only [hcond, and_self, ↓reduceIte]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)

/-- When $q \ne 0$, the degree of `unramifiedPoly q n` is $2n$. -/
theorem natDegree_unramifiedPoly {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (unramifiedPoly q n).natDegree = 2 * n := by
  refine natDegree_eq_two_mul_of_coeff ?_ ?_
  · intro m hm
    rw [coeff_unramifiedPoly]
    have hnot : ¬ m ≤ 2 * n := by omega
    simp [hnot]
  · rw [coeff_unramifiedPoly]
    simp only [le_refl, ↓reduceIte]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)

/-- When $q \ne 0$, the degree of `splitPoly q n` is $2n$. -/
theorem natDegree_splitPoly {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (splitPoly q n).natDegree = 2 * n := by
  refine natDegree_eq_two_mul_of_coeff ?_ ?_
  · intro m hm
    rw [coeff_splitPoly]
    have hnot : ¬ m ≤ 2 * n := by omega
    simp [hnot]
  · rw [coeff_splitPoly]
    simp only [le_refl, ↓reduceIte]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq))

/-! ### Yun's functional equation -/

/-- Evaluation of `ramifiedPoly q n` in any commutative ring $R$. -/
lemma aeval_ramifiedPoly {R : Type*} [CommRing R] (q n : ℕ) (x : R) :
    Polynomial.aeval x (ramifiedPoly q n) =
      ∑ k ∈ Finset.range (n + 1), (q : R) ^ k * x ^ (2 * k) := by
  simp [ramifiedPoly_def]

private lemma sum_functional_eq_of_palindromic {F : Type*} [Field F] {q : ℕ} {x : F}
    (hx : x ≠ 0) (hq : (q : F) ≠ 0) (n : ℕ) (c : ℕ → F)
    (hc : ∀ m ≤ 2 * n, c (2 * n - m) = c m) :
    ((q : F) * x ^ 2) ^ n *
        ∑ m ∈ Finset.range (2 * n + 1), c m * (q : F) ^ (m / 2) * (((q : F) * x)⁻¹) ^ m =
      ∑ m ∈ Finset.range (2 * n + 1), c m * (q : F) ^ (m / 2) * x ^ m := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hqpow : n + (2 * n - m) / 2 = (2 * n - m) + m / 2 := by omega
  have hxpow : 2 * n = (2 * n - m) + m := by omega
  have hterm :
      ((q : F) * x ^ 2) ^ n * (q : F) ^ ((2 * n - m) / 2) * (((q : F) * x)⁻¹) ^ (2 * n - m) =
        (q : F) ^ (m / 2) * x ^ m := by
    rw [inv_pow, mul_pow, mul_pow, ← pow_mul]
    have hden : (q : F) ^ (2 * n - m) * x ^ (2 * n - m) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hx)
    rw [← div_eq_mul_inv, div_eq_iff hden]
    have hqeq : (q : F) ^ (n + (2 * n - m) / 2) = (q : F) ^ ((2 * n - m) + m / 2) :=
      congrArg ((q : F) ^ ·) hqpow
    have hxeq : x ^ (2 * n) = x ^ ((2 * n - m) + m) := congrArg (x ^ ·) hxpow
    calc
      (q : F) ^ n * x ^ (2 * n) * (q : F) ^ ((2 * n - m) / 2)
          = (q : F) ^ (n + (2 * n - m) / 2) * x ^ (2 * n) := by
            rw [pow_add]; ring
      _ = (q : F) ^ ((2 * n - m) + m / 2) * x ^ ((2 * n - m) + m) := by
            rw [hqeq, hxeq]
      _ = (q : F) ^ (m / 2) * x ^ m * ((q : F) ^ (2 * n - m) * x ^ (2 * n - m)) := by
            rw [pow_add, pow_add]; ring
  calc
    ((q : F) * x ^ 2) ^ n *
        (c (2 * n + 1 - 1 - m) * (q : F) ^ ((2 * n + 1 - 1 - m) / 2) *
          (((q : F) * x)⁻¹) ^ (2 * n + 1 - 1 - m))
        = c (2 * n - m) *
          (((q : F) * x ^ 2) ^ n * (q : F) ^ ((2 * n - m) / 2) *
            (((q : F) * x)⁻¹) ^ (2 * n - m)) := by
          have : 2 * n + 1 - 1 - m = 2 * n - m := by omega
          rw [this]; ring
    _ = c m * ((q : F) ^ (m / 2) * x ^ m) := by
          rw [hc m hle, hterm]
    _ = c m * (q : F) ^ (m / 2) * x ^ m := by ring

/-- Yun's functional equation for `ramifiedPoly q n` over any field $F$:
$(q x^2)^n R_n((q x)^{-1}) = R_n(x)$. -/
theorem ramifiedPoly_functional_eq {F : Type*} [Field F] {q : ℕ} {x : F}
    (hx : x ≠ 0) (hq : (q : F) ≠ 0) (n : ℕ) :
    ((q : F) * x ^ 2) ^ n * Polynomial.aeval (((q : F) * x)⁻¹) (ramifiedPoly q n) =
      Polynomial.aeval x (ramifiedPoly q n) := by
  rw [aeval_ramifiedPoly, aeval_ramifiedPoly, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, inv_pow, mul_pow, mul_pow, ← pow_mul, ← div_eq_mul_inv]
  have hden : (q : F) ^ (2 * (n - k)) * x ^ (2 * (n - k)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hx)
  rw [mul_div_assoc', div_eq_iff hden]
  have hqpow : n + (n - k) = 2 * (n - k) + k := by omega
  have hxpow : 2 * n = 2 * (n - k) + 2 * k := by omega
  have hqeq : (q : F) ^ (n + (n - k)) = (q : F) ^ (2 * (n - k) + k) :=
    congrArg ((q : F) ^ ·) hqpow
  have hxeq : x ^ (2 * n) = x ^ (2 * (n - k) + 2 * k) := congrArg (x ^ ·) hxpow
  calc
    (q : F) ^ n * x ^ (2 * n) * (q : F) ^ (n - k)
        = (q : F) ^ (n + (n - k)) * x ^ (2 * n) := by rw [pow_add]; ring
    _ = (q : F) ^ (2 * (n - k) + k) * x ^ (2 * (n - k) + 2 * k) := by rw [hqeq, hxeq]
    _ = (q : F) ^ k * x ^ (2 * k) * ((q : F) ^ (2 * (n - k)) * x ^ (2 * (n - k))) := by
        rw [pow_add, pow_add]; ring

/-- Yun's functional equation for `unramifiedPoly q n` over any field $F$:
$(q x^2)^n U_n((q x)^{-1}) = U_n(x)$. -/
theorem unramifiedPoly_functional_eq {F : Type*} [Field F] {q : ℕ} {x : F}
    (hx : x ≠ 0) (hq : (q : F) ≠ 0) (n : ℕ) :
    ((q : F) * x ^ 2) ^ n * Polynomial.aeval (((q : F) * x)⁻¹) (unramifiedPoly q n) =
      Polynomial.aeval x (unramifiedPoly q n) := by
  have h := sum_functional_eq_of_palindromic hx hq n (fun _ ↦ (1 : F)) (fun _ _ ↦ rfl)
  simpa [unramifiedPoly_eq_sum] using h

/-- Yun's functional equation for `splitPoly q n` over any field $F$:
$(q x^2)^n S_n((q x)^{-1}) = S_n(x)$. -/
theorem splitPoly_functional_eq {F : Type*} [Field F] {q : ℕ} {x : F}
    (hx : x ≠ 0) (hq : (q : F) ≠ 0) (n : ℕ) :
    ((q : F) * x ^ 2) ^ n * Polynomial.aeval (((q : F) * x)⁻¹) (splitPoly q n) =
      Polynomial.aeval x (splitPoly q n) := by
  have hpal : ∀ m ≤ 2 * n, ((-1 : F) ^ (2 * n - m)) = (-1 : F) ^ m := by
    intro m hm
    have hmul : (-1 : F) ^ (2 * n - m) * (-1 : F) ^ m = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hm, pow_mul]
      norm_num
    have hsq : (-1 : F) ^ m * (-1 : F) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : F) ^ (2 * n - m)
          = (-1 : F) ^ (2 * n - m) * ((-1 : F) ^ m * (-1 : F) ^ m) := by rw [hsq, mul_one]
      _ = ((-1 : F) ^ (2 * n - m) * (-1 : F) ^ m) * (-1 : F) ^ m := by ring
      _ = (-1 : F) ^ m := by rw [hmul, one_mul]
  have h := sum_functional_eq_of_palindromic hx hq n (fun m ↦ (-1 : F) ^ m) hpal
  simpa [splitPoly_eq_sum] using h

private lemma completed_functional_eq_of_functional_eq {q n : ℕ} (hq : 0 < q) (s : ℂ)
    {P : Polynomial ℤ}
    (hfe : ∀ {x : ℂ}, x ≠ 0 →
      ((q : ℂ) * x ^ 2) ^ n * Polynomial.aeval (((q : ℂ) * x)⁻¹) P = Polynomial.aeval x P) :
    ((q : ℂ) ^ ((n : ℂ) * s)) * Polynomial.aeval ((q : ℂ) ^ (-s)) P =
      ((q : ℂ) ^ ((n : ℂ) * (1 - s))) * Polynomial.aeval ((q : ℂ) ^ (-(1 - s))) P := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hx0 : (q : ℂ) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ hq0 h.1
  have hinv : ((q : ℂ) * (q : ℂ) ^ (-s))⁻¹ = (q : ℂ) ^ (-(1 - s)) := by
    calc
      ((q : ℂ) * (q : ℂ) ^ (-s))⁻¹
          = ((q : ℂ) ^ (1 : ℂ) * (q : ℂ) ^ (-s))⁻¹ := by rw [Complex.cpow_one]
      _ = ((q : ℂ) ^ ((1 : ℂ) + (-s)))⁻¹ := by rw [← Complex.cpow_add _ _ hq0]
      _ = (q : ℂ) ^ (-((1 : ℂ) + (-s))) := by rw [← Complex.cpow_neg]
      _ = (q : ℂ) ^ (-(1 - s)) := by ring_nf
  have hpow_nat : ∀ (k : ℕ) (z : ℂ), ((q : ℂ) ^ z) ^ k = (q : ℂ) ^ ((k : ℂ) * z) := by
    intro k z
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, ← Complex.cpow_add _ _ hq0]
      congr 1
      push_cast
      ring
  have hfac :
      (q : ℂ) ^ ((n : ℂ) * s) * ((q : ℂ) * ((q : ℂ) ^ (-s)) ^ 2) ^ n =
        (q : ℂ) ^ ((n : ℂ) * (1 - s)) := by
    have hbase : (q : ℂ) * ((q : ℂ) ^ (-s)) ^ 2 = (q : ℂ) ^ (1 - 2 * s) := by
      calc
        (q : ℂ) * ((q : ℂ) ^ (-s)) ^ 2
            = (q : ℂ) ^ (1 : ℂ) * ((q : ℂ) ^ (-s) * (q : ℂ) ^ (-s)) := by
              rw [Complex.cpow_one, sq]
        _ = (q : ℂ) ^ (1 : ℂ) * (q : ℂ) ^ ((-s) + (-s)) := by
              rw [← Complex.cpow_add _ _ hq0]
        _ = (q : ℂ) ^ ((1 : ℂ) + ((-s) + (-s))) := by
              rw [← Complex.cpow_add _ _ hq0]
        _ = (q : ℂ) ^ (1 - 2 * s) := by ring_nf
    rw [hbase, hpow_nat, ← Complex.cpow_add _ _ hq0]
    congr 1
    ring
  calc
    (q : ℂ) ^ ((n : ℂ) * s) * Polynomial.aeval ((q : ℂ) ^ (-s)) P
        = (q : ℂ) ^ ((n : ℂ) * s) *
          (((q : ℂ) * ((q : ℂ) ^ (-s)) ^ 2) ^ n *
            Polynomial.aeval (((q : ℂ) * (q : ℂ) ^ (-s))⁻¹) P) := by
          rw [hfe hx0]
    _ = ((q : ℂ) ^ ((n : ℂ) * s) * ((q : ℂ) * ((q : ℂ) ^ (-s)) ^ 2) ^ n) *
          Polynomial.aeval ((q : ℂ) ^ (-(1 - s))) P := by
          rw [hinv, mul_assoc]
    _ = (q : ℂ) ^ ((n : ℂ) * (1 - s)) * Polynomial.aeval ((q : ℂ) ^ (-(1 - s))) P := by
          rw [hfac]

/-- Completed functional equation $\tilde{J}(s) = \tilde{J}(1 - s)$ for `ramifiedPoly q n`
over $\mathbb{C}$ when $q > 0$. -/
theorem ramifiedPoly_completed_functional_eq {q : ℕ} (hq : 0 < q) (n : ℕ) (s : ℂ) :
    ((q : ℂ) ^ ((n : ℂ) * s)) * Polynomial.aeval ((q : ℂ) ^ (-s)) (ramifiedPoly q n) =
      ((q : ℂ) ^ ((n : ℂ) * (1 - s))) *
        Polynomial.aeval ((q : ℂ) ^ (-(1 - s))) (ramifiedPoly q n) :=
  completed_functional_eq_of_functional_eq hq s fun hx ↦
    ramifiedPoly_functional_eq hx (Nat.cast_ne_zero.mpr hq.ne') n

/-- Completed functional equation $\tilde{J}(s) = \tilde{J}(1 - s)$ for `unramifiedPoly q n`
over $\mathbb{C}$ when $q > 0$. -/
theorem unramifiedPoly_completed_functional_eq {q : ℕ} (hq : 0 < q) (n : ℕ) (s : ℂ) :
    ((q : ℂ) ^ ((n : ℂ) * s)) * Polynomial.aeval ((q : ℂ) ^ (-s)) (unramifiedPoly q n) =
      ((q : ℂ) ^ ((n : ℂ) * (1 - s))) *
        Polynomial.aeval ((q : ℂ) ^ (-(1 - s))) (unramifiedPoly q n) :=
  completed_functional_eq_of_functional_eq hq s fun hx ↦
    unramifiedPoly_functional_eq hx (Nat.cast_ne_zero.mpr hq.ne') n

/-- Completed functional equation $\tilde{J}(s) = \tilde{J}(1 - s)$ for `splitPoly q n`
over $\mathbb{C}$ when $q > 0$. -/
theorem splitPoly_completed_functional_eq {q : ℕ} (hq : 0 < q) (n : ℕ) (s : ℂ) :
    ((q : ℂ) ^ ((n : ℂ) * s)) * Polynomial.aeval ((q : ℂ) ^ (-s)) (splitPoly q n) =
      ((q : ℂ) ^ ((n : ℂ) * (1 - s))) *
        Polynomial.aeval ((q : ℂ) ^ (-(1 - s))) (splitPoly q n) :=
  completed_functional_eq_of_functional_eq hq s fun hx ↦
    splitPoly_functional_eq hx (Nat.cast_ne_zero.mpr hq.ne') n

/-! ### Algebraic recurrence solvers -/

/-- Polynomial recurrence satisfied by `ramifiedPoly q n` in $\mathbb{Z}[X]$. -/
theorem ramifiedPoly_recurrence (q n : ℕ) :
    ramifiedPoly q (n + 1) =
      (1 - Polynomial.X) * ramifiedPoly q n +
        Polynomial.C ((q : ℤ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1)) +
        Polynomial.X * ramifiedPoly q n := by
  rw [ramifiedPoly_succ]
  ring

/-- Polynomial recurrence satisfied by `unramifiedPoly q n` in $\mathbb{Z}[X]$. -/
theorem unramifiedPoly_recurrence (q n : ℕ) :
    unramifiedPoly q (n + 1) =
      (1 - Polynomial.X ^ 2) * ramifiedPoly q n +
        Polynomial.C (((q : ℤ) + 1) * (q : ℤ) ^ n) * Polynomial.X ^ (2 * (n + 1)) +
        Polynomial.X * unramifiedPoly q n := by
  cases n with
  | zero =>
    rw [unramifiedPoly_succ, unramifiedPoly_zero, ramifiedPoly_zero]
    simp only [zero_add, pow_zero, pow_one, mul_one, map_add, map_one]
    ring
  | succ n =>
    rw [unramifiedPoly_succ, unramifiedPoly_succ, ramifiedPoly_succ]
    have hC1 : Polynomial.C ((q : ℤ) ^ (n + 2)) =
        Polynomial.C (q : ℤ) * Polynomial.C ((q : ℤ) ^ (n + 1)) := by
      rw [← map_mul, pow_succ']
    have hC2 : Polynomial.C (((q : ℤ) + 1) * (q : ℤ) ^ (n + 1)) =
        (Polynomial.C (q : ℤ) + 1) * Polynomial.C ((q : ℤ) ^ (n + 1)) := by
      rw [map_mul, map_add, map_one]
    have hX : (Polynomial.X : Polynomial ℤ) ^ (2 * (n + 1 + 1)) =
        Polynomial.X ^ 2 * Polynomial.X ^ (2 * (n + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hC1, hC2, hX]
    ring

/-- Polynomial recurrence satisfied by `splitPoly q n` in $\mathbb{Z}[X]$. -/
theorem splitPoly_recurrence (q n : ℕ) :
    splitPoly q (n + 1) =
      (1 - Polynomial.X) ^ 2 * ramifiedPoly q n +
        Polynomial.C (((q : ℤ) - 1) * (q : ℤ) ^ n) * Polynomial.X ^ (2 * (n + 1)) +
        Polynomial.X * splitPoly q n := by
  cases n with
  | zero =>
    rw [splitPoly_succ, splitPoly_zero, ramifiedPoly_zero]
    simp only [zero_add, pow_zero, pow_one, mul_one, map_sub, map_one]
    ring
  | succ n =>
    rw [splitPoly_succ, splitPoly_succ, ramifiedPoly_succ]
    have hC1 : Polynomial.C ((q : ℤ) ^ (n + 2)) =
        Polynomial.C (q : ℤ) * Polynomial.C ((q : ℤ) ^ (n + 1)) := by
      rw [← map_mul, pow_succ']
    have hC2 : Polynomial.C (((q : ℤ) - 1) * (q : ℤ) ^ (n + 1)) =
        (Polynomial.C (q : ℤ) - 1) * Polynomial.C ((q : ℤ) ^ (n + 1)) := by
      rw [map_mul, map_sub, map_one]
    have hX : (Polynomial.X : Polynomial ℤ) ^ (2 * (n + 1 + 1)) =
        Polynomial.X ^ 2 * Polynomial.X ^ (2 * (n + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hC1, hC2, hX]
    ring

private lemma solve_linear_recurrence {ζ : ℕ → ℂ} {x d : ℂ} {P : ℕ → Polynomial ℤ}
    {f g : ℕ → ℂ} (hd : d ≠ 0) (h0 : d * ζ 0 = 1) (hP0 : P 0 = 1)
    (hrec : ∀ n, ζ (n + 1) = f n + g n / d + x * ζ n)
    (hpoly : ∀ n,
      Polynomial.aeval x (P (n + 1)) = d * f n + g n + x * Polynomial.aeval x (P n)) :
    ∀ n, d * ζ n = Polynomial.aeval x (P n) := by
  intro n
  induction n with
  | zero =>
    simpa [hP0] using h0
  | succ n ih =>
    rw [hpoly n, hrec n, mul_add, mul_add, mul_div_cancel₀ _ hd, ← ih]
    ring

/-- Algebraic solution of the ramified-case recurrence over $\mathbb{C}$:
if $(1 - x) \zeta(0) = 1$ and $\zeta$ satisfies the ramified recurrence with $1 - x \ne 0$,
then $(1 - x) \zeta(n) = R_n(x)$ for all $n \in \mathbb{N}$. -/
theorem solve_ramified_recurrence {ζ : ℕ → ℂ} {q : ℕ} {x : ℂ}
    (h1 : 1 - x ≠ 0)
    (h0 : (1 - x) * ζ 0 = 1)
    (hrec : ∀ n,
      ζ (n + 1) =
        (∑ d ∈ Finset.range (n + 1), ((q : ℂ) ^ d) * x ^ (2 * d)) +
          ((q : ℂ) ^ (n + 1) * x ^ (2 * (n + 1))) / (1 - x) + x * ζ n) :
    ∀ n, (1 - x) * ζ n = Polynomial.aeval x (ramifiedPoly q n) :=
  solve_linear_recurrence h1 h0 (ramifiedPoly_zero q) hrec fun n ↦ by
    have h := congrArg (Polynomial.aeval x) (ramifiedPoly_recurrence q n)
    simpa [aeval_ramifiedPoly] using h

/-- Algebraic solution of the unramified-case recurrence over $\mathbb{C}$:
if $(1 - x^2) \zeta(0) = 1$ and $\zeta$ satisfies the unramified recurrence with $1 - x^2 \ne 0$,
then $(1 - x^2) \zeta(n) = U_n(x)$ for all $n \in \mathbb{N}$. -/
theorem solve_unramified_recurrence {ζ : ℕ → ℂ} {q : ℕ} {x : ℂ}
    (h1 : 1 - x ^ 2 ≠ 0)
    (h0 : (1 - x ^ 2) * ζ 0 = 1)
    (hrec : ∀ n,
      ζ (n + 1) =
        (∑ d ∈ Finset.range (n + 1), ((q : ℂ) ^ d) * x ^ (2 * d)) +
          (((q : ℂ) + 1) * (q : ℂ) ^ n * x ^ (2 * (n + 1))) / (1 - x ^ 2) + x * ζ n) :
    ∀ n, (1 - x ^ 2) * ζ n = Polynomial.aeval x (unramifiedPoly q n) :=
  solve_linear_recurrence h1 h0 (unramifiedPoly_zero q) hrec fun n ↦ by
    have h := congrArg (Polynomial.aeval x) (unramifiedPoly_recurrence q n)
    simpa [aeval_ramifiedPoly] using h

/-- Algebraic solution of the split-case recurrence over $\mathbb{C}$:
if $(1 - x)^2 \zeta(0) = 1$ and $\zeta$ satisfies the split recurrence with $1 - x \ne 0$,
then $(1 - x)^2 \zeta(n) = S_n(x)$ for all $n \in \mathbb{N}$. -/
theorem solve_split_recurrence {ζ : ℕ → ℂ} {q : ℕ} {x : ℂ}
    (h1 : 1 - x ≠ 0)
    (h0 : (1 - x) ^ 2 * ζ 0 = 1)
    (hrec : ∀ n,
      ζ (n + 1) =
        (∑ d ∈ Finset.range (n + 1), ((q : ℂ) ^ d) * x ^ (2 * d)) +
          (((q : ℂ) - 1) * (q : ℂ) ^ n * x ^ (2 * (n + 1))) / (1 - x) ^ 2 + x * ζ n) :
    ∀ n, (1 - x) ^ 2 * ζ n = Polynomial.aeval x (splitPoly q n) :=
  solve_linear_recurrence (pow_ne_zero 2 h1) h0 (splitPoly_zero q) hrec fun n ↦ by
    have h := congrArg (Polynomial.aeval x) (splitPoly_recurrence q n)
    simpa [aeval_ramifiedPoly] using h

end Papers.arxiv_2402_08007
