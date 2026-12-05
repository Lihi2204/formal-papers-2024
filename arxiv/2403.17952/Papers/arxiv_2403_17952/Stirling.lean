module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2403_17952.Defs

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Unsigned Stirling Numbers of the First Kind (Section 2.1)

This module formalizes Section 2.1 of Ende Pan and Ce Xu, *Mneimneh-type Binomial Sums of
Multiple Harmonic-type Sums* (`arXiv:2403.17952`):

- rising-factorial generating polynomial identity in $R[X]$ and field evaluation;
- exact relation $s(n, k) = (n - 1)! \, \zeta_{n-1}(\{1\}_{k-1})$;
- low-order harmonic evaluations $s(n, 1), \dots, s(n, 5)$;
- logarithmic generating series $\log^k(1 - x) = (-1)^k k! \sum_{n=1}^\infty s(n,k) x^n / n!$
  for $|x| < 1$ together with Abel-limit convergence at the left endpoint $x = -1$.

## Main declarations

- `Papers.arxiv_2403_17952.factorial_mul_X_mul_prod_one_add_div_eq_sum_stirlingFirst`
- `Papers.arxiv_2403_17952.factorial_mul_eval_prod_one_add_div_eq_sum_stirlingFirst`
- `Papers.arxiv_2403_17952.stirlingFirst_eq_factorial_mul_unsignedHarmonic`
- `Papers.arxiv_2403_17952.stirlingFirst_one_right_of_pos` ..
  `Papers.arxiv_2403_17952.stirlingFirst_five_right`
- `Papers.arxiv_2403_17952.log_pow_eq_stirlingFirst_tsum`
- `Papers.arxiv_2403_17952.tendsto_stirlingFirst_div_factorial_neg_one`

## Source correspondence

- Section 2.1:
  `factorial_mul_X_mul_prod_one_add_div_eq_sum_stirlingFirst`,
  `factorial_mul_eval_prod_one_add_div_eq_sum_stirlingFirst`,
  `stirlingFirst_eq_factorial_mul_unsignedHarmonic`,
  `stirlingFirst_one_right_of_pos`..`stirlingFirst_five_right`,
  `log_pow_eq_stirlingFirst_tsum`, `tendsto_stirlingFirst_div_factorial_neg_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17952

open Filter Finset
open scoped Topology

section StirlingPrelims

/-- Rising-factorial generating polynomial identity:
$n! \, X \prod_{j=1}^n \left(1 + \frac{X}{j}\right) = \sum_{k=0}^n s(n+1, k+1) X^{k+1}$
in $R[X]$ over any commutative $\mathbb{Q}$-algebra $R$ and $n \in \mathbb{N}_0$. -/
theorem factorial_mul_X_mul_prod_one_add_div_eq_sum_stirlingFirst
    (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (n.factorial : Polynomial R) * Polynomial.X *
        (∏ j ∈ Icc 1 n, (1 + Polynomial.C (algebraMap ℚ R (j : ℚ)⁻¹) * Polynomial.X)) =
      ∑ k ∈ range (n + 1), Polynomial.C (Nat.stirlingFirst (n + 1) (k + 1) : R) *
        Polynomial.X ^ (k + 1) := by
  have hprod :
      (n.factorial : Polynomial R) *
          (∏ j ∈ Icc 1 n, (1 + Polynomial.C (algebraMap ℚ R (j : ℚ)⁻¹) * Polynomial.X)) =
        ∏ j ∈ Icc 1 n, (Polynomial.X + (j : Polynomial R)) := by
    induction n with
    | zero =>
      rw [Nat.factorial_zero, Nat.cast_one, one_mul, Icc_eq_empty_of_lt zero_lt_one, prod_empty,
        prod_empty]
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, prod_Icc_succ_top (Nat.succ_pos n),
        prod_Icc_succ_top (Nat.succ_pos n)]
      have hmul :
          ((n + 1 : ℕ) : Polynomial R) *
              (1 + Polynomial.C (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹)) * Polynomial.X) =
            Polynomial.X + ((n + 1 : ℕ) : Polynomial R) := by
        rw [mul_add, mul_one, ← mul_assoc,
          show ((n + 1 : ℕ) : Polynomial R) = Polynomial.C (algebraMap ℚ R ((n + 1 : ℕ) : ℚ)) by
            simp,
          ← Polynomial.C_mul, ← map_mul, mul_inv_cancel₀ (by positivity), map_one,
          Polynomial.C_1, one_mul, add_comm]
      calc
        ((n + 1 : ℕ) : Polynomial R) * (n.factorial : Polynomial R) *
            ((∏ j ∈ Icc 1 n, (1 + Polynomial.C (algebraMap ℚ R (j : ℚ)⁻¹) * Polynomial.X)) *
              (1 + Polynomial.C (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹)) * Polynomial.X))
            = ((n.factorial : Polynomial R) *
                ∏ j ∈ Icc 1 n, (1 + Polynomial.C (algebraMap ℚ R (j : ℚ)⁻¹) * Polynomial.X)) *
                (((n + 1 : ℕ) : Polynomial R) *
                  (1 + Polynomial.C (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹)) * Polynomial.X)) := by
              ring
        _ = (∏ j ∈ Icc 1 n, (Polynomial.X + (j : Polynomial R))) *
              (Polynomial.X + ((n + 1 : ℕ) : Polynomial R)) := by rw [ih, hmul]
  have hasc : ∀ m : ℕ,
      Polynomial.X * (∏ j ∈ Icc 1 m, (Polynomial.X + (j : Polynomial R))) =
        ascPochhammer R (m + 1) := fun m ↦ by
    induction m with
    | zero => simp [ascPochhammer_one]
    | succ m ih =>
      symm
      rw [ascPochhammer_succ_right, ← ih, prod_Icc_succ_top (Nat.succ_pos m)]
      push_cast
      ring
  rw [mul_right_comm, hprod, mul_comm _ Polynomial.X, hasc n,
    ascPochhammer_eq_sum_C_stirlingFirst R (n + 1), Finset.sum_range_succ']
  simp

/-- Field evaluation of the rising-factorial generating polynomial identity:
for any characteristic-zero field $K$, $n \in \mathbb{N}_0$, and $x \in K$,
$n! \, x \prod_{j=1}^n \left(1 + \frac{x}{j}\right) = \sum_{k=0}^n s(n+1, k+1) x^{k+1}$. -/
theorem factorial_mul_eval_prod_one_add_div_eq_sum_stirlingFirst
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (x : K) :
    (n.factorial : K) * x * (∏ j ∈ Icc 1 n, (1 + x / (j : K))) =
      ∑ k ∈ range (n + 1), (Nat.stirlingFirst (n + 1) (k + 1) : K) * x ^ (k + 1) := by
  have h := congrArg (Polynomial.eval x)
    (factorial_mul_X_mul_prod_one_add_div_eq_sum_stirlingFirst K n)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum, map_ratCast, div_eq_inv_mul] using h

/-- Relation between unsigned Stirling numbers of the first kind and unsigned multiple harmonic
sums: for all $k, n \ge 1$, $s(n, k) = (n - 1)! \, \zeta_{n-1}(\{1\}_{k-1})$. -/
theorem stirlingFirst_eq_factorial_mul_unsignedHarmonic {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Nat.stirlingFirst n k : ℝ) =
      ((n - 1).factorial : ℝ) * unsignedHarmonic (n - 1) (List.replicate (k - 1) 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hn hk
  simp only [Nat.add_sub_cancel]
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp [Nat.stirlingFirst_self]
    | succ r => simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : 1 < r + 2)]
  | succ m ih =>
    cases r with
    | zero => simp [Nat.stirlingFirst_one_right]
    | succ r =>
      rw [Nat.stirlingFirst_succ_succ (m + 1) (r + 1)]
      push_cast
      rw [ih (r + 1), ih r, Nat.factorial_succ m]
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      rw [List.replicate_succ, unsignedHarmonic_succ]
      push_cast
      rw [pow_one]
      field_simp [hm1]

/-- First-column evaluation $s(n, 1) = (n - 1)!$ for $n \ge 1$. -/
theorem stirlingFirst_one_right_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Nat.stirlingFirst n 1 = (n - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Nat.stirlingFirst_one_right m

/-- Second-column evaluation $s(n, 2) = (n - 1)! \, H_{n-1}$ for $n \ge 1$. -/
theorem stirlingFirst_two_right {n : ℕ} (hn : 1 ≤ n) :
    (Nat.stirlingFirst n 2 : ℝ) = ((n - 1).factorial : ℝ) * (harmonic (n - 1) : ℝ) := by
  rw [stirlingFirst_eq_factorial_mul_unsignedHarmonic hn (by decide), List.replicate_succ,
    List.replicate_zero, unsignedHarmonic_singleton, Nat.cast_one, Harmonic.genHarmonic_one]

private lemma harmonic_cast_succ (m : ℕ) :
    (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹ := by
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]

private lemma genHarmonic_cast_succ (m k : ℕ) :
    Harmonic.genHarmonic (m + 1) (k : ℝ) =
      Harmonic.genHarmonic m (k : ℝ) + (((m : ℝ) + 1) ^ k)⁻¹ := by
  rw [Harmonic.genHarmonic_natCast, sum_Icc_succ_top (Nat.succ_pos m),
    ← Harmonic.genHarmonic_natCast, Nat.cast_add, Nat.cast_one, one_div]

/-- Third-column evaluation
$s(n, 3) = \frac{(n - 1)!}{2} \bigl(H_{n-1}^2 - H_{n-1}^{(2)}\bigr)$ for $n \ge 1$. -/
theorem stirlingFirst_three_right {n : ℕ} (hn : 1 ≤ n) :
    (Nat.stirlingFirst n 3 : ℝ) =
      ((n - 1).factorial : ℝ) / 2 *
        ((harmonic (n - 1) : ℝ) ^ 2 - Harmonic.genHarmonic (n - 1) 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp [Nat.stirlingFirst_eq_zero_of_lt (by decide : 1 < 3)]
  | succ m ih =>
    rw [Nat.stirlingFirst_succ_succ (m + 1) 2, Nat.factorial_succ m]
    push_cast
    rw [ih, stirlingFirst_two_right (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
      harmonic_cast_succ, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, genHarmonic_cast_succ]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
    ring

/-- Fourth-column evaluation
$s(n, 4) = \frac{(n - 1)!}{6} \bigl(H_{n-1}^3 - 3 H_{n-1} H_{n-1}^{(2)} + 2 H_{n-1}^{(3)}\bigr)$
for $n \ge 1$. -/
theorem stirlingFirst_four_right {n : ℕ} (hn : 1 ≤ n) :
    (Nat.stirlingFirst n 4 : ℝ) =
      ((n - 1).factorial : ℝ) / 6 *
        ((harmonic (n - 1) : ℝ) ^ 3 - 3 * (harmonic (n - 1) : ℝ) * Harmonic.genHarmonic (n - 1) 2 +
          2 * Harmonic.genHarmonic (n - 1) 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp [Nat.stirlingFirst_eq_zero_of_lt (by decide : 1 < 4)]
  | succ m ih =>
    rw [Nat.stirlingFirst_succ_succ (m + 1) 3, Nat.factorial_succ m]
    push_cast
    rw [ih, stirlingFirst_three_right (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
      harmonic_cast_succ, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, genHarmonic_cast_succ,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, genHarmonic_cast_succ]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
    ring

/-- Fifth-column evaluation
$s(n, 5) = \frac{(n - 1)!}{24} \bigl(H_{n-1}^4 - 6 H_{n-1}^{(4)} - 6 H_{n-1}^2 H_{n-1}^{(2)} +
  3 (H_{n-1}^{(2)})^2 + 8 H_{n-1} H_{n-1}^{(3)}\bigr)$ for $n \ge 1$. -/
theorem stirlingFirst_five_right {n : ℕ} (hn : 1 ≤ n) :
    (Nat.stirlingFirst n 5 : ℝ) =
      ((n - 1).factorial : ℝ) / 24 *
        ((harmonic (n - 1) : ℝ) ^ 4 - 6 * Harmonic.genHarmonic (n - 1) 4 -
          6 * (harmonic (n - 1) : ℝ) ^ 2 * Harmonic.genHarmonic (n - 1) 2 +
          3 * Harmonic.genHarmonic (n - 1) 2 ^ 2 +
          8 * (harmonic (n - 1) : ℝ) * Harmonic.genHarmonic (n - 1) 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp [Nat.stirlingFirst_eq_zero_of_lt (by decide : 1 < 5)]
  | succ m ih =>
    rw [Nat.stirlingFirst_succ_succ (m + 1) 4, Nat.factorial_succ m]
    push_cast
    rw [ih, stirlingFirst_four_right (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
      harmonic_cast_succ, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, genHarmonic_cast_succ,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, genHarmonic_cast_succ,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, genHarmonic_cast_succ]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
    ring

/-- Exponential generating series of the unsigned Stirling numbers of the first kind on $(-1, 1)$:
for $k \ge 1$ and $|x| < 1$,
$\log^k(1 - x) = (-1)^k k! \sum_{n=1}^{\infty} s(n, k) \frac{x^n}{n!}$. -/
theorem log_pow_eq_stirlingFirst_tsum {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : |x| < 1) :
    Real.log (1 - x) ^ k =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        ∑' n : ℕ, (Nat.stirlingFirst (n + 1) k : ℝ) * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hsum := Real.hasSum_signedStirlingFirst_div_factorial k (t := -x) (by simpa using hx)
  have hsum' :
      HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ k * ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ)))
        (Real.log (1 - x) ^ k / (k.factorial : ℝ)) := by
    refine (hsum.congr_fun fun n ↦ ?_).trans_eq (by rw [sub_eq_add_neg])
    by_cases hnk : n < k
    · simp [Nat.signedStirlingFirst_eq_zero_of_lt hnk, Nat.stirlingFirst_eq_zero_of_lt hnk]
    · have hle : k ≤ n := not_lt.mp hnk
      rw [Nat.signedStirlingFirst_def]
      push_cast
      have heven : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ k := by
        rw [← pow_add, show n - k + n = 2 * (n - k) + k by omega, pow_add]
        simp
      rw [neg_pow x n]
      calc
        (-1 : ℝ) ^ k * ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ))
            = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ n) *
                ((Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ)) := by rw [heven]
        _ = (-1 : ℝ) ^ (n - k) * (Nat.stirlingFirst n k : ℝ) *
              ((-1 : ℝ) ^ n * x ^ n) / (n.factorial : ℝ) := by ring
  have htsum :
      ∑' n : ℕ, (Nat.stirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ) =
        ∑' n : ℕ, (Nat.stirlingFirst (n + 1) k : ℝ) * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have h0 : (Nat.stirlingFirst 0 k : ℝ) * x ^ 0 / ((0 : ℕ).factorial : ℝ) = 0 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp
    rw [((hsum'.summable.div_const ((-1 : ℝ) ^ k)).congr fun n ↦ by simp).tsum_eq_zero_add,
      h0, zero_add]
  have hmul := congrArg ((k.factorial : ℝ) * ·) hsum'.tsum_eq.symm
  have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [tsum_mul_left, htsum, mul_div_cancel₀ _ hkfac] at hmul
  linear_combination hmul

private lemma prod_one_add_mul_X_coeff_nonneg (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ j ∈ s, 0 ≤ c j)
    (r : ℕ) : 0 ≤ (∏ j ∈ s, (1 + Polynomial.C (c j) * Polynomial.X)).coeff r := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => cases r <;> simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [prod_insert ha, add_mul, one_mul, Polynomial.coeff_add, mul_assoc,
      Polynomial.coeff_C_mul]
    have h1 := ih (fun j hj ↦ hc j (mem_insert_of_mem hj)) r
    cases r with
    | zero => simp [h1]
    | succ r =>
      have h2 := ih (fun j hj ↦ hc j (mem_insert_of_mem hj)) r
      have ha0 : 0 ≤ c a := hc a (mem_insert_self a s)
      rw [Polynomial.coeff_X_mul]
      exact add_nonneg h1 (mul_nonneg ha0 h2)

private lemma prod_one_add_mul_X_coeff_erase_le (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ j ∈ s, 0 ≤ c j)
    {a : ℕ} (ha : a ∈ s) (r : ℕ) :
    (∏ j ∈ s.erase a, (1 + Polynomial.C (c j) * Polynomial.X)).coeff r ≤
      (∏ j ∈ s, (1 + Polynomial.C (c j) * Polynomial.X)).coeff r := by
  have hs : ∏ j ∈ s, (1 + Polynomial.C (c j) * Polynomial.X) =
      (1 + Polynomial.C (c a) * Polynomial.X) *
        ∏ j ∈ s.erase a, (1 + Polynomial.C (c j) * Polynomial.X) :=
    (mul_prod_erase s (fun j ↦ 1 + Polynomial.C (c j) * Polynomial.X) ha).symm
  rw [hs, add_mul, one_mul, Polynomial.coeff_add]
  cases r with
  | zero =>
    rw [mul_assoc, Polynomial.coeff_C_mul]
    simp
  | succ r =>
    have hnn := mul_nonneg (hc a ha) (prod_one_add_mul_X_coeff_nonneg (s.erase a) c
      (fun j hj ↦ hc j (mem_of_mem_erase hj)) r)
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    linarith

private lemma prod_one_add_mul_X_eq_sum_erase_deriv (s : Finset ℕ) (c : ℕ → ℝ) :
    Polynomial.derivative (∏ j ∈ s, (1 + Polynomial.C (c j) * Polynomial.X)) =
      ∑ j ∈ s, Polynomial.C (c j) * ∏ i ∈ s.erase j, (1 + Polynomial.C (c i) * Polynomial.X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Polynomial.derivative_mul, ih, Polynomial.derivative_add,
      Polynomial.derivative_one, zero_add, Polynomial.derivative_C_mul_X, sum_insert ha]
    have herase_a : (insert a s).erase a = s := erase_insert ha
    rw [herase_a, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
    have h_ins_erase : (insert a s).erase j = insert a (s.erase j) := by
      ext i
      simp only [mem_erase, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl fun hi ↦ Or.inr ⟨h1, hi⟩,
        fun h ↦ h.elim (fun ha' ↦ ⟨ha'.symm ▸ hja.symm, Or.inl ha'⟩) fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
    rw [h_ins_erase, prod_insert (fun h ↦ ha (mem_of_mem_erase h))]
    ring

private lemma coeff_prod_one_add_inv_eq_unsignedHarmonic (n r : ℕ) :
    (∏ j ∈ Icc 1 n, (1 + Polynomial.C ((j : ℝ)⁻¹) * Polynomial.X)).coeff r =
      unsignedHarmonic n (List.replicate r 1) := by
  induction n generalizing r with
  | zero => cases r <;> simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [prod_Icc_succ_top (Nat.succ_pos n), mul_add, mul_one, Polynomial.coeff_add,
      mul_comm _ (Polynomial.C (((n + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X), mul_assoc,
      Polynomial.coeff_C_mul]
    cases r with
    | zero =>
      simp [ih 0]
    | succ r =>
      rw [Polynomial.coeff_X_mul, ih (r + 1), ih r, List.replicate_succ, unsignedHarmonic_succ]
      push_cast
      rw [pow_one, one_div]

private lemma unsignedHarmonic_replicate_one_lower (n r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * unsignedHarmonic n (List.replicate (r + 1) 1) ≥
      (harmonic n : ℝ) * unsignedHarmonic n (List.replicate r 1) -
        2 * unsignedHarmonic n (List.replicate (r - 1) 1) := by
  let c : ℕ → ℝ := fun j ↦ (j : ℝ)⁻¹
  let s : Finset ℕ := Icc 1 n
  let P : Finset ℕ → Polynomial ℝ := fun t ↦ ∏ j ∈ t, (1 + Polynomial.C (c j) * Polynomial.X)
  have hc : ∀ j ∈ s, 0 ≤ c j := fun j _ ↦ by positivity
  have hderiv : ((r + 1 : ℕ) : ℝ) * unsignedHarmonic n (List.replicate (r + 1) 1) =
      ∑ j ∈ s, c j * (P (s.erase j)).coeff r := by
    have hd : (P s).derivative.coeff r = ((r + 1 : ℕ) : ℝ) * (P s).coeff (r + 1) := by
      rw [Polynomial.coeff_derivative]; push_cast; ring
    rw [← coeff_prod_one_add_inv_eq_unsignedHarmonic n (r + 1), ← hd]
    dsimp only [P]
    rw [prod_one_add_mul_X_eq_sum_erase_deriv, Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul]
  have hterm : ∀ j ∈ s,
      c j * (P s).coeff r - (c j) ^ 2 * (P s).coeff (r - 1) ≤ c j * (P (s.erase j)).coeff r := by
    intro j hj
    have hs_eq : (P s).coeff r =
        (P (s.erase j)).coeff r +
          (if r = 0 then 0 else c j * (P (s.erase j)).coeff (r - 1)) := by
      have hmul : P s = (1 + Polynomial.C (c j) * Polynomial.X) * P (s.erase j) :=
        (mul_prod_erase s (fun i ↦ 1 + Polynomial.C (c i) * Polynomial.X) hj).symm
      rw [hmul, add_mul, one_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
      cases r with
      | zero => simp
      | succ r' => simp [Polynomial.coeff_X_mul]
    have hle_prev : (if r = 0 then 0 else c j * (P (s.erase j)).coeff (r - 1)) ≤
        c j * (P s).coeff (r - 1) := by
      cases r with
      | zero =>
        simp only [↓reduceIte, Nat.zero_sub]
        exact mul_nonneg (hc j hj) (prod_one_add_mul_X_coeff_nonneg s c hc 0)
      | succ r' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_left (prod_one_add_mul_X_coeff_erase_le s c hc hj r') (hc j hj)
    have hsub : (P s).coeff r - c j * (P s).coeff (r - 1) ≤ (P (s.erase j)).coeff r := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (hc j hj)
    linarith
  have hsum_le : (∑ j ∈ s, c j) * (P s).coeff r - (∑ j ∈ s, (c j) ^ 2) * (P s).coeff (r - 1) ≤
      ((r + 1 : ℕ) : ℝ) * unsignedHarmonic n (List.replicate (r + 1) 1) := by
    rw [hderiv, sum_mul, sum_mul, ← sum_sub_distrib]
    exact sum_le_sum hterm
  have hsum_c : ∑ j ∈ s, c j = (harmonic n : ℝ) := by
    rw [← Harmonic.genHarmonic_one, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      Harmonic.genHarmonic_natCast]
    exact sum_congr rfl fun j _ ↦ by simp [c]
  have hsum_c_sq : ∑ j ∈ s, (c j) ^ 2 ≤ 2 := by
    have h_tele : ∀ m : ℕ,
        ∑ j ∈ Icc 1 (m + 1), ((j : ℝ)⁻¹) ^ 2 ≤ 2 - 1 / ((m + 1 : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => norm_num
      | succ k ih =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1)]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h1 : (((k + 1 + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤
            1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
          push_cast
          rw [inv_pow, ← one_div, div_sub_div _ _ hk1.ne' hk2.ne',
            div_le_div_iff₀ (by positivity) (mul_pos hk1 hk2)]
          nlinarith
        have hk_cast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        have hk_cast2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        have h1' : (((k : ℝ) + 2)⁻¹) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
          simpa only [hk_cast2] using h1
        rw [hk_cast1] at ih
        rw [hk_cast2]
        linarith
    cases n with
    | zero => simp [s]
    | succ m =>
      exact (h_tele m).trans (by linarith [show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity])
  have hcoeff_r : (P s).coeff r = unsignedHarmonic n (List.replicate r 1) :=
    coeff_prod_one_add_inv_eq_unsignedHarmonic n r
  have hcoeff_r1 : (P s).coeff (r - 1) = unsignedHarmonic n (List.replicate (r - 1) 1) :=
    coeff_prod_one_add_inv_eq_unsignedHarmonic n (r - 1)
  have hnn_r1 : 0 ≤ unsignedHarmonic n (List.replicate (r - 1) 1) := by
    rw [← hcoeff_r1]
    exact prod_one_add_mul_X_coeff_nonneg s c hc (r - 1)
  rw [hsum_c, hcoeff_r, hcoeff_r1] at hsum_le
  nlinarith

private lemma unsignedHarmonic_replicate_one_le_pow (n r : ℕ) :
    unsignedHarmonic n (List.replicate r 1) ≤ (harmonic n : ℝ) ^ r := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, unsignedHarmonic_cons, pow_succ']
    have hsum_rec : ∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ 1) = (harmonic n : ℝ) := by
      rw [← Harmonic.genHarmonic_one, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
        Harmonic.genHarmonic_natCast]
      simp [one_div]
    calc
      ∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ 1) * unsignedHarmonic (m - 1) (List.replicate r 1)
          ≤ ∑ m ∈ Icc 1 n, (1 / (m : ℝ) ^ 1) * (harmonic n : ℝ) ^ r := by
            refine sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hmn : m - 1 ≤ n := by have := (mem_Icc.mp hm).2; omega
            refine (ih (m - 1)).trans (pow_le_pow_left₀ ?_ ?_ r)
            · rw [← Harmonic.genHarmonic_one]; exact Harmonic.genHarmonic_nonneg _ 1
            · rw [← Harmonic.genHarmonic_one, ← Harmonic.genHarmonic_one]
              exact Harmonic.genHarmonic_mono_left hmn 1
      _ = (harmonic n : ℝ) * (harmonic n : ℝ) ^ r := by
            rw [← sum_mul, hsum_rec]

private lemma tendsto_harmonic_atTop :
    Tendsto (fun n : ℕ ↦ (harmonic n : ℝ)) atTop atTop :=
  tendsto_atTop_mono log_add_one_le_harmonic
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

private lemma eventually_mul_unsignedHarmonic_replicate_one_le (r : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      C * unsignedHarmonic n (List.replicate r 1) ≤
        unsignedHarmonic n (List.replicate (r + 1) 1) := by
  induction r generalizing C with
  | zero =>
    filter_upwards [tendsto_harmonic_atTop.eventually_ge_atTop C] with n hn
    rw [List.replicate_zero, unsignedHarmonic_nil, mul_one, List.replicate_one,
      unsignedHarmonic_singleton, Nat.cast_one, Harmonic.genHarmonic_one]
    exact hn
  | succ r ih =>
    have hpos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
    filter_upwards [ih 1,
      tendsto_harmonic_atTop.eventually_ge_atTop (((r + 2 : ℕ) : ℝ) * C + 2)] with n hn1 hnh
    have hlow := unsignedHarmonic_replicate_one_lower n (r + 1)
    have hnn := unsignedHarmonic_nonneg n (List.replicate (r + 1) 1)
    rw [one_mul] at hn1
    have hmul : ((r + 2 : ℕ) : ℝ) * (C * unsignedHarmonic n (List.replicate (r + 1) 1)) ≤
        ((r + 2 : ℕ) : ℝ) * unsignedHarmonic n (List.replicate (r + 2) 1) := by
      have h1 : (((r + 2 : ℕ) : ℝ) * C + 2) * unsignedHarmonic n (List.replicate (r + 1) 1) ≤
          (harmonic n : ℝ) * unsignedHarmonic n (List.replicate (r + 1) 1) :=
        mul_le_mul_of_nonneg_right hnh hnn
      simp only [Nat.add_sub_cancel] at hlow
      have h2 : (r + 1 + 1 : ℕ) = r + 2 := rfl
      rw [h2] at hlow
      linarith
    exact le_of_mul_le_mul_left hmul hpos

private lemma tendsto_stirlingFirst_div_factorial_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Nat.stirlingFirst (n + 1) k : ℝ) / ((n + 1).factorial : ℝ))
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n ↦ (Nat.stirlingFirst (n + 1) k : ℝ) / ((n + 1).factorial : ℝ)
  have ha_eq : ∀ n : ℕ,
      a n = unsignedHarmonic n (List.replicate (k - 1) 1) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    dsimp only [a]
    rw [stirlingFirst_eq_factorial_mul_unsignedHarmonic (by omega : 1 ≤ n + 1) hk,
      Nat.add_sub_cancel, Nat.factorial_succ n, Nat.cast_mul]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  have hlog_bound : ∀ n : ℕ, 0 ≤ a n ∧
      a n ≤ (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ (k - 1) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [ha_eq]
    refine ⟨div_nonneg (unsignedHarmonic_nonneg _ _) (by positivity),
      div_le_div_of_nonneg_right ((unsignedHarmonic_replicate_one_le_pow n (k - 1)).trans ?_)
        (by positivity)⟩
    refine pow_le_pow_left₀ ?_ ?_ (k - 1)
    · rw [← Harmonic.genHarmonic_one]; exact Harmonic.genHarmonic_nonneg _ 1
    · refine (harmonic_le_one_add_log n).trans ?_
      cases n with
      | zero => simp
      | succ n =>
        gcongr
        omega
  rcases Nat.eq_zero_or_pos (k - 1) with hd0 | hdpos
  · have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun n ↦ (hlog_bound n).1) (fun n ↦ ?_) hinv
    simpa [hd0] using (hlog_bound n).2
  · let d : ℕ := k - 1
    let e : ℝ := 1 / ((d + 1 : ℕ) : ℝ)
    have he_pos : 0 < e := by positivity
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x ^ e) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop he_pos).tendsto_div_nhds_zero
    have hone_div : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ e) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop he_pos)
    have hpow_lim : Tendsto (fun x : ℝ ↦ ((1 + Real.log x) / x ^ e) ^ d) atTop (𝓝 0) := by
      have hadd := hone_div.add hlog_div
      have hlim := hadd.pow d
      rw [zero_add, zero_pow hdpos.ne'] at hlim
      exact hlim.congr fun x ↦ by rw [add_div]
    have hcomp := hpow_lim.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero (fun n ↦ (hlog_bound n).1) (fun n ↦ (hlog_bound n).2.trans ?_) hcomp
    dsimp only [Function.comp_apply]
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_nn : 0 ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by linarith [Real.log_nonneg hn1]
    rw [div_pow, ← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ e) d,
      ← Real.rpow_mul hn_pos.le]
    refine div_le_div_of_nonneg_left (pow_nonneg hlog_nn d) (by positivity) ?_
    have hde_le : e * (d : ℝ) ≤ 1 := by
      dsimp only [e]
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      push_cast; linarith
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hde_le

/-- Generating series at the left endpoint $x = -1$: for every $k \ge 1$,
$(-1)^k k! \sum_{n=1}^{\infty} (-1)^n \frac{s(n, k)}{n!}$ converges to $\log^k 2$. -/
theorem tendsto_stirlingFirst_div_factorial_neg_one {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun N : ℕ ↦
      (-1 : ℝ) ^ k * (k.factorial : ℝ) *
        ∑ n ∈ range N, (Nat.stirlingFirst (n + 1) k : ℝ) * (-1 : ℝ) ^ (n + 1) /
          ((n + 1).factorial : ℝ))
      atTop (𝓝 (Real.log 2 ^ k)) := by
  let a : ℕ → ℝ := fun n ↦ (Nat.stirlingFirst (n + 1) k : ℝ) / ((n + 1).factorial : ℝ)
  have ha_zero : Tendsto a atTop (𝓝 0) := tendsto_stirlingFirst_div_factorial_zero hk
  have ha_ev_anti : ∀ᶠ n : ℕ in atTop, a (n + 1) ≤ a n := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · filter_upwards with n
      dsimp only [a]
      rw [Nat.stirlingFirst_one_right, Nat.stirlingFirst_one_right]
      have hfac : ((n + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
      have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      calc
        ((n + 1).factorial : ℝ) / ((n + 1 + 1).factorial : ℝ)
            = ((n + 1).factorial : ℝ) / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) := by
              rw [Nat.factorial_succ (n + 1)]; push_cast; ring
        _ = 1 / ((n : ℝ) + 2) := by field_simp [hfac]
        _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = (n.factorial : ℝ) / ((n + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ n]; push_cast; field_simp [hfac0]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk2
      filter_upwards [eventually_mul_unsignedHarmonic_replicate_one_le r 1] with n hn
      have hst : (Nat.stirlingFirst (n + 1) (r + 1) : ℝ) ≤
          (Nat.stirlingFirst (n + 1) (r + 2) : ℝ) := by
        rw [stirlingFirst_eq_factorial_mul_unsignedHarmonic (by omega : 1 ≤ n + 1) (by omega),
          stirlingFirst_eq_factorial_mul_unsignedHarmonic (by omega : 1 ≤ n + 1) (by omega),
          Nat.add_sub_cancel, show r + 1 - 1 = r by omega, show r + 2 - 1 = r + 1 by omega]
        rw [one_mul] at hn
        exact mul_le_mul_of_nonneg_left hn (by positivity)
      dsimp only [a]
      have hrec : (Nat.stirlingFirst (n + 2) (r + 2) : ℝ) =
          (Nat.stirlingFirst (n + 1) (r + 1) : ℝ) +
            ((n + 1 : ℕ) : ℝ) * (Nat.stirlingFirst (n + 1) (r + 2) : ℝ) := by
        rw [Nat.stirlingFirst_succ_succ (n + 1) (r + 1)]
        push_cast; ring
      rw [show n + 1 + 1 = n + 2 by omega, hrec, Nat.factorial_succ (n + 1)]
      push_cast
      have hfac1 : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) hfac1]
      nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ha_ev_anti
  have hanti : Antitone (fun m : ℕ ↦ a (m + N₀)) :=
    antitone_nat_of_succ_le fun m ↦ by
      rw [Nat.add_right_comm]
      exact hN₀ (m + N₀) (Nat.le_add_left N₀ m)
  have hzero_shift : Tendsto (fun m : ℕ ↦ a (m + N₀)) atTop (𝓝 0) :=
    ha_zero.comp (tendsto_add_atTop_nat N₀)
  obtain ⟨L₀, hL₀⟩ := hanti.tendsto_alternating_series_of_tendsto_zero hzero_shift
  let P₀ : ℝ := ∑ n ∈ range N₀, (-1 : ℝ) ^ (n + 1) * a n
  let L : ℝ := P₀ + (-1 : ℝ) ^ (N₀ + 1) * L₀
  have hS : Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (-1 : ℝ) ^ (n + 1) * a n) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hsplit : ∀ M : ℕ, ∑ n ∈ range (M + N₀), (-1 : ℝ) ^ (n + 1) * a n =
        P₀ + (-1 : ℝ) ^ (N₀ + 1) * ∑ m ∈ range M, (-1 : ℝ) ^ m * a (m + N₀) := fun M ↦ by
      rw [add_comm M N₀, sum_range_add, mul_sum]
      congr 1
      refine sum_congr rfl fun m _ ↦ ?_
      rw [add_comm N₀ m, pow_add]; ring
    simpa [hsplit] using tendsto_const_nhds.add ((hL₀.const_mul ((-1 : ℝ) ^ (N₀ + 1))))
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (-1 : ℝ) ^ n * a (n - 1)
  have hg_sum : Tendsto (fun N : ℕ ↦ ∑ i ∈ range N, g i) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hS.congr fun N ↦ ?_
    rw [sum_range_succ']
    simp only [g, ↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]
  have h_abel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hg_sum
  have h_log : Tendsto (fun y : ℝ ↦ Real.log (1 + y) ^ k / ((-1 : ℝ) ^ k * (k.factorial : ℝ)))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.log 2 ^ k / ((-1 : ℝ) ^ k * (k.factorial : ℝ)))) := by
    have hc : ContinuousAt (fun y : ℝ ↦ Real.log (1 + y) ^ k / ((-1 : ℝ) ^ k * (k.factorial : ℝ)))
        1 := by
      refine ((Real.continuousAt_log (by norm_num)).comp
        (continuous_const.add continuous_id).continuousAt |>.pow k).div_const _
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    norm_num at ht
    exact ht
  have hev_eq : (fun y : ℝ ↦ ∑' n : ℕ, g n * y ^ n) =ᶠ[𝓝[<] (1 : ℝ)]
      fun y : ℝ ↦ Real.log (1 + y) ^ k / ((-1 : ℝ) ^ k * (k.factorial : ℝ)) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with y hy
    have hxy : |-y| < 1 := by rw [abs_neg, abs_of_pos hy.1]; exact hy.2
    have hlog := log_pow_eq_stirlingFirst_tsum hk hxy
    rw [sub_neg_eq_add] at hlog
    have hsummable : Summable (fun n : ℕ ↦ g n * y ^ n) := by
      have hy1 : |y| < 1 := by rw [abs_of_pos hy.1]; exact hy.2
      have hs1 := ((Real.hasSum_signedStirlingFirst_div_factorial k (t := y)
        hy1).summable.mul_left ((-1 : ℝ) ^ k))
      rw [← summable_nat_add_iff 1] at hs1 ⊢
      refine hs1.congr fun n ↦ ?_
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, a, Nat.signedStirlingFirst_def]
      by_cases hnk : n + 1 < k
      · simp [Nat.stirlingFirst_eq_zero_of_lt hnk]
      · have hle : k ≤ n + 1 := not_lt.mp hnk
        have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1 - k) = (-1 : ℝ) ^ (n + 1) := by
          rw [← pow_add, show k + (n + 1 - k) = n + 1 by omega]
        push_cast
        calc
          (-1 : ℝ) ^ k * (((-1 : ℝ) ^ (n + 1 - k) * (Nat.stirlingFirst (n + 1) k : ℝ)) *
              y ^ (n + 1) / ((n + 1).factorial : ℝ))
              = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1 - k)) *
                  ((Nat.stirlingFirst (n + 1) k : ℝ) / ((n + 1).factorial : ℝ)) *
                  y ^ (n + 1) := by ring
          _ = (-1 : ℝ) ^ (n + 1) *
                ((Nat.stirlingFirst (n + 1) k : ℝ) / ((n + 1).factorial : ℝ)) *
                y ^ (n + 1) := by rw [hpow]
    rw [hsummable.tsum_eq_zero_add]
    have hg0 : g 0 * y ^ 0 = 0 := by simp [g]
    rw [hg0, zero_add, hlog]
    have hconst : (-1 : ℝ) ^ k * (k.factorial : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    rw [eq_div_iff hconst, mul_comm _ ((-1 : ℝ) ^ k * (k.factorial : ℝ))]
    congr 1
    refine tsum_congr fun n ↦ ?_
    simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, a]
    rw [neg_pow]
    ring
  have hL_eq : L = Real.log 2 ^ k / ((-1 : ℝ) ^ k * (k.factorial : ℝ)) :=
    tendsto_nhds_unique (h_abel.congr' hev_eq) h_log
  have hfinal := hS.const_mul ((-1 : ℝ) ^ k * (k.factorial : ℝ))
  have hconst : (-1 : ℝ) ^ k * (k.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [hL_eq, mul_div_cancel₀ _ hconst] at hfinal
  exact hfinal.congr fun N ↦ congrArg _ (sum_congr rfl fun n _ ↦ by dsimp only [a]; ring)

end StirlingPrelims

end Papers.arxiv_2403_17952
