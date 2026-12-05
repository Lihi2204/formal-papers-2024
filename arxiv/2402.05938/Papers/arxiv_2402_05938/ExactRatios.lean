module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "The
   Jackson-Richmond 4CT Constant is EXACTLY 10/27", arXiv:2402.05938,
   https://arxiv.org/abs/2402.05938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2402_05938.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Coefficient Ratios, Recurrences, and Asymptotic Limits for `arXiv:2402.05938`

This module derives the universal Lagrange–Bürmann finite-sum representation of the coefficient
ratio $A_r(n) = [x^n](g(x)^r) / [x^n]g(x)$ for all $r, n \ge 1$, specializes it to the exact
rational formulas for $A_2(n)$, $A_3(n)$, and $A_4(n)$, establishes the hypergeometric
convolution identity and second-order linear recurrence corresponding to the first proof sketch,
proves the uniform bounds $0 \le A_2(n) < 1$, and computes the limits $B_2 = 10/27$,
$B_3 = 25/243$, and $B_4 = 500/19683$.

## Main declarations

- `Papers.arxiv_2402_05938.jrLagrangeBasePoly`,
  `Papers.arxiv_2402_05938.jrRatio_eq_sum_range`: universal Lagrange–Bürmann finite-sum formula
  for $A_r(n)$ ($r \ge 1$, $n \ge 1$).
- `Papers.arxiv_2402_05938.jrRatio2Formula`, `Papers.arxiv_2402_05938.jrRatio3Formula`,
  `Papers.arxiv_2402_05938.jrRatio4Formula` and `jrRatio_two_eq`, `jrRatio_three_eq`,
  `jrRatio_four_eq`: exact rational formulas for $A_2(n)$, $A_3(n)$, and $A_4(n)$.
- `Papers.arxiv_2402_05938.coeff_jrSeries_sq_eq_sum`,
  `Papers.arxiv_2402_05938.jrRatio_two_eq_sum_Ico`,
  `Papers.arxiv_2402_05938.jrRatio_two_linear_rec`,
  `Papers.arxiv_2402_05938.eq_jrRatio2Formula_of_linear_rec`: hypergeometric convolution sum
  and second-order linear recurrence verification.
- `Papers.arxiv_2402_05938.jrRatio_two_nonneg`, `Papers.arxiv_2402_05938.jrRatio_two_lt_one`,
  `Papers.arxiv_2402_05938.exists_pos_tendsto_jrRatio_two`,
  `Papers.arxiv_2402_05938.jrRatio_two_tendsto`,
  `Papers.arxiv_2402_05938.jrRatio_three_tendsto`,
  `Papers.arxiv_2402_05938.jrRatio_four_tendsto`: uniform bounds and asymptotic limits.

## Source correspondence

- `main.tex:49-56`: `exists_pos_tendsto_jrRatio_two`.
- `main.tex:62`: `jrRatio_two_tendsto`, `jrRatio_two_tendsto_rat`.
- `main.tex:66-69`: `jrRatio2Formula`, `jrRatio_two_eq`, `coeff_jrSeries_sq_div_coeff_eq`.
- `main.tex:72-74`: `coeff_jrSeries_sq_eq_sum`, `jrRatio_two_eq_sum_Ico`, `jrRatio_two_one`,
  `jrRatio_two_two`, `jrRatio_two_linear_rec`, `eq_jrRatio2Formula_of_linear_rec`.
- `main.tex:103`: `jrRatio_two_nonneg`, `jrRatio_two_lt_one`.
- `main.tex:125-144`: `jrRatio3Formula`, `jrRatio_three_eq`, `jrRatio_three_tendsto`,
  `jrRatio4Formula`, `jrRatio_four_eq`, `jrRatio_four_tendsto`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_05938

open PowerSeries

/-! ### Universal Lagrange–Bürmann finite-sum formula for $A_r(n)$ -/

/-- Base polynomial $X^{r-1} (1 - 3X + X^2)^{r-1} \in \mathbb{Q}[X]$ appearing in the
Lagrange–Bürmann coefficient formula for $[X^n](g(X)^r)$. -/
noncomputable def jrLagrangeBasePoly (r : ℕ) : Polynomial ℚ :=
  Polynomial.X ^ (r - 1) * (1 - 3 * Polynomial.X + Polynomial.X ^ 2) ^ (r - 1)

/-- Unfolding formula for `jrLagrangeBasePoly`. -/
theorem jrLagrangeBasePoly_def (r : ℕ) :
    jrLagrangeBasePoly r =
      Polynomial.X ^ (r - 1) * (1 - 3 * Polynomial.X + Polynomial.X ^ 2) ^ (r - 1) := by rfl

/-- Degree upper bound `(jrLagrangeBasePoly r).natDegree ≤ 3 * r - 3`. -/
theorem natDegree_jrLagrangeBasePoly_le (r : ℕ) :
    (jrLagrangeBasePoly r).natDegree ≤ 3 * r - 3 := by
  rw [jrLagrangeBasePoly_def]
  have hq : (1 - 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ).natDegree ≤ 2 := by
    have h1 : (1 : Polynomial ℚ).natDegree ≤ 0 := by simp
    have h2 : (3 * Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
      calc
        (3 * Polynomial.X : Polynomial ℚ).natDegree
          ≤ (3 : Polynomial ℚ).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := by norm_num
    have h12 : (1 - 3 * Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (h1.trans (by omega)) h2)
    have h3 : (Polynomial.X ^ 2 : Polynomial ℚ).natDegree ≤ 2 := Polynomial.natDegree_X_pow_le 2
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (h12.trans (by omega)) h3)
  have hleft : (Polynomial.X ^ (r - 1) : Polynomial ℚ).natDegree ≤ r - 1 :=
    Polynomial.natDegree_X_pow_le (r - 1)
  have hright :
      ((1 - 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ) ^ (r - 1)).natDegree ≤
        2 * (r - 1) := by
    calc
      ((1 - 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ) ^ (r - 1)).natDegree
        ≤ (r - 1) * (1 - 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ (r - 1) * 2 := Nat.mul_le_mul_left (r - 1) hq
      _ = 2 * (r - 1) := mul_comm _ _
  calc
    (Polynomial.X ^ (r - 1) *
        (1 - 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ) ^ (r - 1)).natDegree
      ≤ (Polynomial.X ^ (r - 1) : Polynomial ℚ).natDegree +
          ((1 - 3 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ) ^ (r - 1)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (r - 1) + 2 * (r - 1) := Nat.add_le_add hleft hright
    _ = 3 * r - 3 := by omega

private lemma factorial_add_eq_prod_mul_factorial (A d : ℕ) :
    ((A + d).factorial : ℚ) =
      (∏ i ∈ Finset.range d, ((A : ℚ) + 1 + i)) * (A.factorial : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Nat.factorial_succ]
    push_cast
    rw [Finset.prod_range_succ, ih]
    ring

private lemma add_factorial_eq_prod_mul_factorial (B j : ℕ) :
    ((B + j).factorial : ℚ) =
      (∏ i ∈ Finset.range j, ((B + j : ℚ) - i)) * (B.factorial : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, Nat.factorial_succ]
    push_cast
    rw [Finset.prod_range_succ', ih]
    have hprod :
        ∏ k ∈ Finset.range j, ((B : ℚ) + ((j : ℚ) + 1) - ((k + 1 : ℕ) : ℚ)) =
          ∏ i ∈ Finset.range j, ((B : ℚ) + (j : ℚ) - (i : ℚ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [hprod]
    simp only [Nat.cast_zero, sub_zero]
    ring

private lemma coeff_one_sub_four_X_mul_invOneSubPow (r m j : ℕ) (hj : j ≤ m) :
    coeff m (X ^ j * ((1 - 4 * X) * (invOneSubPow ℚ (3 * m + 3 * r + 4)).val)) =
      3 * ((r : ℚ) + 1 + j) * ((4 * m + 3 * r + 2 - j).factorial : ℚ) /
        (((m - j).factorial : ℚ) * ((3 * m + 3 * r + 3).factorial : ℚ)) := by
  rw [coeff_X_pow_mul', ite_eq_left hj]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hsub1 : j + k - j = k := by omega
  have hsub2 : 4 * (j + k) + 3 * r + 2 - j = 3 * j + 4 * k + 3 * r + 2 := by omega
  rw [hsub1, hsub2]
  have hinv :
      (invOneSubPow ℚ (3 * (j + k) + 3 * r + 4)).val =
        (mk fun t ↦ ((3 * (j + k) + 3 * r + 3 + t).choose (3 * (j + k) + 3 * r + 3) : ℚ)) := by
    have heq : 3 * (j + k) + 3 * r + 4 = (3 * (j + k) + 3 * r + 3) + 1 := by omega
    rw [heq, invOneSubPow_val_succ_eq_mk_add_choose]
  rw [hinv, sub_mul, one_mul, map_sub,
    show (4 * X : ℚ⟦X⟧) *
        (mk fun t ↦ ((3 * (j + k) + 3 * r + 3 + t).choose (3 * (j + k) + 3 * r + 3) : ℚ)) =
      (4 : ℚ⟦X⟧) *
        (X * mk fun t ↦ ((3 * (j + k) + 3 * r + 3 + t).choose (3 * (j + k) + 3 * r + 3) : ℚ)) by
      ring,
    coeff_ofNat_mul]
  cases k with
  | zero =>
    simp only [coeff_mk, add_zero, Nat.choose_self, Nat.cast_one, coeff_zero_X_mul, mul_zero,
      sub_zero, Nat.factorial_zero]
    have hnum : 3 * ((r : ℚ) + 1 + j) * ((3 * j + 3 * r + 2).factorial : ℚ) =
        ((3 * j + 3 * r + 3).factorial : ℚ) := by
      have hsucc : 3 * j + 3 * r + 3 = (3 * j + 3 * r + 2) + 1 := by omega
      rw [hsucc, Nat.factorial_succ (3 * j + 3 * r + 2)]
      push_cast
      ring
    have hden : ((3 * j + 3 * r + 3).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [one_mul, hnum, div_self hden]
  | succ s =>
    rw [coeff_mk, coeff_succ_X_mul, coeff_mk]
    set A : ℕ := 3 * (j + (s + 1)) + 3 * r + 3
    have hA : A = 3 * j + 3 * s + 3 * r + 6 := by omega
    have h4 : 3 * j + 4 * (s + 1) + 3 * r + 2 = A + s := by omega
    have hch1 : ((A + (s + 1)).choose A : ℚ) *
        ((A.factorial : ℚ) * ((s + 1).factorial : ℚ)) =
        ((A + (s + 1)).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : A ≤ A + (s + 1))
      have hsub : A + (s + 1) - A = s + 1 := by omega
      rw [hsub] at hnat
      exact_mod_cast
        (by linear_combination hnat :
          (A + (s + 1)).choose A * (A.factorial * (s + 1).factorial) = (A + (s + 1)).factorial)
    have hch0 : ((A + s).choose A : ℚ) * ((A.factorial : ℚ) * (s.factorial : ℚ)) =
        ((A + s).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : A ≤ A + s)
      have hsub : A + s - A = s := by omega
      rw [hsub] at hnat
      exact_mod_cast
        (by linear_combination hnat :
          (A + s).choose A * (A.factorial * s.factorial) = (A + s).factorial)
    have hfA : (A.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfs : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hch1' : ((A + (s + 1)).choose A : ℚ) =
        ((A + s + 1 : ℕ) : ℚ) * ((A + s).factorial : ℚ) /
          ((A.factorial : ℚ) * ((s + 1 : ℕ) : ℚ) * (s.factorial : ℚ)) := by
      have h1 : A + (s + 1) = (A + s) + 1 := by omega
      have hfac : ((A + s + 1 : ℕ) : ℚ) * ((A + s).factorial : ℚ) =
          ((A + (s + 1)).factorial : ℚ) := by
        rw [h1, Nat.factorial_succ (A + s)]
        push_cast
        ring
      have hfs1' : ((s + 1 : ℕ) : ℚ) * (s.factorial : ℚ) = ((s + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ s]
        push_cast
        ring
      rw [eq_div_iff (by positivity), hfac]
      calc
        ((A + (s + 1)).choose A : ℚ) *
            ((A.factorial : ℚ) * ((s + 1 : ℕ) : ℚ) * (s.factorial : ℚ))
          = ((A + (s + 1)).choose A : ℚ) *
              ((A.factorial : ℚ) * (((s + 1 : ℕ) : ℚ) * (s.factorial : ℚ))) := by ring
        _ = ((A + (s + 1)).choose A : ℚ) *
              ((A.factorial : ℚ) * ((s + 1).factorial : ℚ)) := by rw [hfs1']
        _ = ((A + (s + 1)).factorial : ℚ) := hch1
    have hch0' : ((A + s).choose A : ℚ) =
        ((A + s).factorial : ℚ) / ((A.factorial : ℚ) * (s.factorial : ℚ)) := by
      rw [← hch0]
      field_simp
    rw [hch1', hch0', h4, Nat.factorial_succ s]
    have hAcast : (A : ℚ) = 3 * j + 3 * s + 3 * r + 6 := by exact_mod_cast hA
    push_cast
    field_simp
    rw [hAcast]
    ring

/-- **Universal Lagrange–Bürmann finite-sum representation of $A_r(n)$.** For all $r \ge 1$ and
$n \ge 1$,
$$A_r(n) = \sum_{j=0}^{3r-3} [x^j]\bigl(x^{r-1}(1-3x+x^2)^{r-1}\bigr)\,
  \frac{3r(r+1+j)}{2}\,
  \frac{\bigl(\prod_{i=0}^{3r-4-j}(4n+2+i)\bigr)(n+1)\bigl(\prod_{i=0}^{j-1}(n-1-i)\bigr)}
       {\prod_{i=0}^{3r-3}(3n+3+i)}.$$ -/
theorem jrRatio_eq_sum_range {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    jrRatio r n = ∑ j ∈ Finset.range (3 * r - 2),
      (jrLagrangeBasePoly r).coeff j * (3 * (r : ℚ) * ((r : ℚ) + 1 + j) / 2) *
        ((∏ i ∈ Finset.range (3 * r - 3 - j), (4 * (n : ℚ) + 2 + i)) *
          ((n : ℚ) + 1) * (∏ i ∈ Finset.range j, ((n : ℚ) - 1 - i))) /
        (∏ i ∈ Finset.range (3 * r - 2), (3 * (n : ℚ) + 3 + i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [jrRatio_def, coeff_jrSeries_pow_lagrange ℚ hr m, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_jrSeries, Algebra.algebraMap_self, RingHom.id_apply,
    jrCoeff_of_pos (by omega)]
  have hpoly_deg : (jrLagrangeBasePoly r).natDegree < 3 * r - 2 := by
    have := natDegree_jrLagrangeBasePoly_le r
    omega
  have hcoe : ((jrLagrangeBasePoly r : Polynomial ℚ) : ℚ⟦X⟧) =
      (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1) : ℚ⟦X⟧) := by
    rw [jrLagrangeBasePoly_def]
    have h3 : ((3 : Polynomial ℚ) : ℚ⟦X⟧) = 3 := by
      rw [show (3 : Polynomial ℚ) = Polynomial.C 3 from (map_ofNat Polynomial.C 3).symm,
        Polynomial.coe_C]
      exact map_ofNat C 3
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_add,
      Polynomial.coe_sub, Polynomial.coe_one, h3]
  have hpoly_eq :
      (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1) : ℚ⟦X⟧) =
        ∑ j ∈ Finset.range (3 * r - 2),
          C ((jrLagrangeBasePoly r).coeff j) * X ^ j := by
    rw [← hcoe]
    ext k
    rw [Polynomial.coeff_coe, map_sum]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [Finset.mem_range] at hk
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le hpoly_deg (Nat.le_of_not_lt hk))
  rw [mul_assoc (X ^ (r - 1) * (1 - 3 * X + X ^ 2) ^ (r - 1)), hpoly_eq, Finset.sum_mul,
    map_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < 3 * r - 2 := Finset.mem_range.mp hj
  have hj_le : j ≤ 3 * r - 3 := by omega
  rw [mul_assoc (C ((jrLagrangeBasePoly r).coeff j)), coeff_C_mul]
  by_cases hjm : j ≤ m
  · rw [coeff_one_sub_four_X_mul_invOneSubPow r m j hjm]
    have h4eq : 4 * m + 3 * r + 2 - j = (4 * m + 5) + (3 * r - 3 - j) := by omega
    have h3eq : 3 * m + 3 * r + 3 = (3 * m + 5) + (3 * r - 2) := by omega
    have hmeq : m = (m - j) + j := by omega
    have h4fac : ((4 * m + 3 * r + 2 - j).factorial : ℚ) =
        (∏ i ∈ Finset.range (3 * r - 3 - j), (4 * ((m + 1 : ℕ) : ℚ) + 2 + i)) *
          ((4 * (m + 1) + 1).factorial : ℚ) := by
      rw [h4eq, factorial_add_eq_prod_mul_factorial (4 * m + 5) (3 * r - 3 - j)]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    have h3fac : ((3 * m + 3 * r + 3).factorial : ℚ) =
        (∏ i ∈ Finset.range (3 * r - 2), (3 * ((m + 1 : ℕ) : ℚ) + 3 + i)) *
          ((3 * (m + 1) + 2).factorial : ℚ) := by
      rw [h3eq, factorial_add_eq_prod_mul_factorial (3 * m + 5) (3 * r - 2)]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    have hmfac : (((m + 1 + 1).factorial) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) + 1) *
          (∏ i ∈ Finset.range j, (((m + 1 : ℕ) : ℚ) - 1 - i)) * ((m - j).factorial : ℚ) := by
      have hsucc : ((m + 1 + 1).factorial : ℚ) =
          (((m + 1 : ℕ) : ℚ) + 1) * ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
        push_cast
        ring
      rw [hsucc, show m.factorial = (m - j + j).factorial by congr 1]
      rw [add_factorial_eq_prod_mul_factorial (m - j) j]
      have hprod : ∏ i ∈ Finset.range j, (((m - j : ℕ) : ℚ) + j - i) =
          ∏ i ∈ Finset.range j, (((m + 1 : ℕ) : ℚ) - 1 - i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hcast : ((m - j : ℕ) : ℚ) + j = (m : ℚ) := by exact_mod_cast hmeq.symm
        rw [hcast]
        push_cast
        ring
      rw [hprod]
      ring
    have hm1_ne : (((m + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    have hmj_ne : ((m - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4f_ne : ((4 * (m + 1) + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3f_ne : ((3 * (m + 1) + 2).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3prod_ne :
        ∏ i ∈ Finset.range (3 * r - 2), (3 * ((m + 1 : ℕ) : ℚ) + 3 + i) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
    rw [h4fac, h3fac, hmfac]
    push_cast
    field_simp
  · have hlt : m < j := Nat.lt_of_not_ge hjm
    rw [coeff_X_pow_mul', ite_eq_right hjm, mul_zero, mul_zero, zero_div]
    have hprod_zero : ∏ i ∈ Finset.range j, (((m + 1 : ℕ) : ℚ) - 1 - i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hlt) ?_
      push_cast
      ring
    rw [hprod_zero, mul_zero, mul_zero, zero_div]

/-! ### Exact rational formulas for $A_2(n)$, $A_3(n)$, and $A_4(n)$ -/

/-- Exact rational formula for $A_2(n) = [x^n](g(x)^2) / [x^n]g(x)$ (`main.tex:68`). -/
def jrRatio2Formula (n : ℕ) : ℚ :=
  10 * ((n : ℚ) - 1) * ((n : ℚ) ^ 2 + 14 * n + 12) /
    (3 * (3 * n + 5) * (3 * n + 4) * (n + 2))

/-- Unfolding formula for `jrRatio2Formula`. -/
theorem jrRatio2Formula_def (n : ℕ) :
    jrRatio2Formula n =
      10 * ((n : ℚ) - 1) * ((n : ℚ) ^ 2 + 14 * n + 12) /
        (3 * (3 * n + 5) * (3 * n + 4) * (n + 2)) := by rfl

/-- Exact rational formula for $A_3(n) = [x^n](g(x)^3) / [x^n]g(x)$ (`main.tex:133`). -/
def jrRatio3Formula (n : ℕ) : ℚ :=
  5 * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
      (5 * (n : ℚ) ^ 4 + 160 * n ^ 3 + 1803 * n ^ 2 + 3768 * n + 2016) /
    (3 * (3 * n + 8) * (3 * n + 5) * (3 * n + 7) * (3 * n + 4) * (n + 3) * (n + 2))

/-- Unfolding formula for `jrRatio3Formula`. -/
theorem jrRatio3Formula_def (n : ℕ) :
    jrRatio3Formula n =
      5 * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
          (5 * (n : ℚ) ^ 4 + 160 * n ^ 3 + 1803 * n ^ 2 + 3768 * n + 2016) /
        (3 * (3 * n + 8) * (3 * n + 5) * (3 * n + 7) * (3 * n + 4) * (n + 3) * (n + 2)) := by
  rfl

/-- Exact rational formula for $A_4(n) = [x^n](g(x)^4) / [x^n]g(x)$ (`main.tex:140`). -/
def jrRatio4Formula (n : ℕ) : ℚ :=
  20 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) *
      (25 * (n : ℚ) ^ 6 + 1350 * n ^ 5 + 31495 * n ^ 4 + 347406 * n ^ 3 +
        1211092 * n ^ 2 + 1580304 * n + 665280) /
    (27 * (3 * n + 11) * (3 * n + 8) * (3 * n + 5) * (3 * n + 10) *
      (3 * n + 7) * (3 * n + 4) * (n + 4) * (n + 3) * (n + 2))

/-- Unfolding formula for `jrRatio4Formula`. -/
theorem jrRatio4Formula_def (n : ℕ) :
    jrRatio4Formula n =
      20 * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) *
          (25 * (n : ℚ) ^ 6 + 1350 * n ^ 5 + 31495 * n ^ 4 + 347406 * n ^ 3 +
            1211092 * n ^ 2 + 1580304 * n + 665280) /
        (27 * (3 * n + 11) * (3 * n + 8) * (3 * n + 5) * (3 * n + 10) *
          (3 * n + 7) * (3 * n + 4) * (n + 4) * (n + 3) * (n + 2)) := by rfl

private lemma jrLagrangeBasePoly_two :
    jrLagrangeBasePoly 2 =
      Polynomial.X - 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [jrLagrangeBasePoly_def]
  ring

private lemma jrLagrangeBasePoly_three :
    jrLagrangeBasePoly 3 =
      Polynomial.X ^ 2 - 6 * Polynomial.X ^ 3 + 11 * Polynomial.X ^ 4 -
        6 * Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [jrLagrangeBasePoly_def]
  ring

private lemma jrLagrangeBasePoly_four :
    jrLagrangeBasePoly 4 =
      Polynomial.X ^ 3 - 9 * Polynomial.X ^ 4 + 30 * Polynomial.X ^ 5 -
        45 * Polynomial.X ^ 6 + 30 * Polynomial.X ^ 7 - 9 * Polynomial.X ^ 8 +
        Polynomial.X ^ 9 := by
  rw [jrLagrangeBasePoly_def]
  ring

/-- **Lemma (`main.tex:66-69`).** For all integers $n \ge 1$,
$$A_2(n) = \frac{10(n-1)(n^2+14n+12)}{3(3n+5)(3n+4)(n+2)}.$$ -/
theorem jrRatio_two_eq {n : ℕ} (hn : 1 ≤ n) : jrRatio 2 n = jrRatio2Formula n := by
  rw [jrRatio_eq_sum_range (by omega) hn, jrRatio2Formula_def]
  have hc0 : (jrLagrangeBasePoly 2).coeff 0 = 0 := by
    rw [jrLagrangeBasePoly_two]; simp
  have hc1 : (jrLagrangeBasePoly 2).coeff 1 = 1 := by
    rw [jrLagrangeBasePoly_two]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hc2 : (jrLagrangeBasePoly 2).coeff 2 = -3 := by
    rw [jrLagrangeBasePoly_two]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]
  have hc3 : (jrLagrangeBasePoly 2).coeff 3 = 1 := by
    rw [jrLagrangeBasePoly_two]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]
  rw [show 3 * 2 - 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hc0, hc1, hc2, hc3]
  simp only [Nat.reduceMul, Nat.reduceSub]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, mul_one, one_mul,
    zero_mul, zero_div, zero_add, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
  field_simp
  ring

/-- Explicit ratio form of `jrRatio_two_eq` matching `main.tex:66-69`. -/
theorem coeff_jrSeries_sq_div_coeff_eq {n : ℕ} (hn : 1 ≤ n) :
    coeff n ((jrSeries ℚ) ^ 2) / coeff n (jrSeries ℚ) =
      10 * ((n : ℚ) - 1) * ((n : ℚ) ^ 2 + 14 * n + 12) /
        (3 * (3 * n + 5) * (3 * n + 4) * (n + 2)) := by
  simpa only [jrRatio_def, jrRatio2Formula_def] using jrRatio_two_eq hn

/-- Exact rational formula for $A_3(n)$ (`main.tex:132-134`) for all $n \ge 1$. -/
theorem jrRatio_three_eq {n : ℕ} (hn : 1 ≤ n) : jrRatio 3 n = jrRatio3Formula n := by
  rw [jrRatio_eq_sum_range (by omega) hn, jrRatio3Formula_def]
  have hc0 : (jrLagrangeBasePoly 3).coeff 0 = 0 := by
    rw [jrLagrangeBasePoly_three]; simp
  have hc1 : (jrLagrangeBasePoly 3).coeff 1 = 0 := by
    rw [jrLagrangeBasePoly_three]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc2 : (jrLagrangeBasePoly 3).coeff 2 = 1 := by
    rw [jrLagrangeBasePoly_three]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc3 : (jrLagrangeBasePoly 3).coeff 3 = -6 := by
    rw [jrLagrangeBasePoly_three]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc4 : (jrLagrangeBasePoly 3).coeff 4 = 11 := by
    rw [jrLagrangeBasePoly_three]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc5 : (jrLagrangeBasePoly 3).coeff 5 = -6 := by
    rw [jrLagrangeBasePoly_three]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc6 : (jrLagrangeBasePoly 3).coeff 6 = 1 := by
    rw [jrLagrangeBasePoly_three]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  rw [show 3 * 3 - 2 = 7 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  simp only [Nat.reduceMul, Nat.reduceSub]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, mul_one, one_mul,
    zero_mul, zero_div, zero_add, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
  field_simp
  ring

/-- Exact rational formula for $A_4(n)$ (`main.tex:139-141`) for all $n \ge 1$. -/
theorem jrRatio_four_eq {n : ℕ} (hn : 1 ≤ n) : jrRatio 4 n = jrRatio4Formula n := by
  rw [jrRatio_eq_sum_range (by omega) hn, jrRatio4Formula_def]
  have hc0 : (jrLagrangeBasePoly 4).coeff 0 = 0 := by
    rw [jrLagrangeBasePoly_four]; simp
  have hc1 : (jrLagrangeBasePoly 4).coeff 1 = 0 := by
    rw [jrLagrangeBasePoly_four]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc2 : (jrLagrangeBasePoly 4).coeff 2 = 0 := by
    rw [jrLagrangeBasePoly_four]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc3 : (jrLagrangeBasePoly 4).coeff 3 = 1 := by
    rw [jrLagrangeBasePoly_four]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc4 : (jrLagrangeBasePoly 4).coeff 4 = -9 := by
    rw [jrLagrangeBasePoly_four]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc5 : (jrLagrangeBasePoly 4).coeff 5 = 30 := by
    rw [jrLagrangeBasePoly_four]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc6 : (jrLagrangeBasePoly 4).coeff 6 = -45 := by
    rw [jrLagrangeBasePoly_four]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc7 : (jrLagrangeBasePoly 4).coeff 7 = 30 := by
    rw [jrLagrangeBasePoly_four]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc8 : (jrLagrangeBasePoly 4).coeff 8 = -9 := by
    rw [jrLagrangeBasePoly_four]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  have hc9 : (jrLagrangeBasePoly 4).coeff 9 = 1 := by
    rw [jrLagrangeBasePoly_four]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_mul]
  rw [show 3 * 4 - 2 = 10 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
  simp only [Nat.reduceMul, Nat.reduceSub]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, mul_one, one_mul,
    zero_mul, zero_div, zero_add, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
  field_simp
  ring

/-! ### Hypergeometric convolution sum and linear recurrence verification -/

/-- Cauchy convolution formula $[X^n](g(X)^2) = \sum_{k=1}^{n-1} a_k a_{n-k}$. -/
theorem coeff_jrSeries_sq_eq_sum {n : ℕ} :
    coeff n (jrSeries ℚ ^ 2) = ∑ k ∈ Finset.Ico 1 n, jrCoeff k * jrCoeff (n - k) := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ coeff k (jrSeries ℚ) * coeff l (jrSeries ℚ))]
  simp only [coeff_jrSeries, Algebra.algebraMap_self, RingHom.id_apply]
  cases n with
  | zero =>
    simp [Finset.Ico_eq_empty_of_le]
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, jrCoeff_zero, mul_zero, add_zero]
    rw [Finset.sum_range_succ', Nat.sub_zero, jrCoeff_zero, zero_mul, add_zero]
    rw [← Finset.sum_Ico_add' (fun k ↦ jrCoeff k * jrCoeff (m + 1 - k)) 0 m 1]
    simp

/-- Terminating hypergeometric sum representation of $A_2(n)$ (`main.tex:72-73`). -/
theorem jrRatio_two_eq_sum_Ico (n : ℕ) :
    jrRatio 2 n = ∑ k ∈ Finset.Ico 1 n, jrCoeff k * jrCoeff (n - k) / jrCoeff n := by
  rw [jrRatio_def, coeff_jrSeries_sq_eq_sum, coeff_jrSeries, Algebra.algebraMap_self,
    RingHom.id_apply, Finset.sum_div]

/-- Initial value $A_2(1) = 0$. -/
@[simp]
theorem jrRatio_two_one : jrRatio 2 1 = 0 := by
  rw [jrRatio_two_eq_sum_Ico 1]
  simp

/-- Initial value $A_2(2) = 1/3$. -/
@[simp]
theorem jrRatio_two_two : jrRatio 2 2 = 1 / 3 := by
  rw [jrRatio_two_eq_sum_Ico 2]
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton, show 2 - 1 = 1 by rfl, jrCoeff_one, jrCoeff_two]
  norm_num

/-- Initial value `jrRatio2Formula 1 = 0`. -/
@[simp]
theorem jrRatio2Formula_one : jrRatio2Formula 1 = 0 := by
  rw [jrRatio2Formula_def]; norm_num

/-- Initial value `jrRatio2Formula 2 = 1 / 3`. -/
@[simp]
theorem jrRatio2Formula_two : jrRatio2Formula 2 = 1 / 3 := by
  rw [jrRatio2Formula_def]; norm_num

/-- Second-order homogeneous linear recurrence satisfied by `jrRatio2Formula` for all `n : ℕ`. -/
theorem jrRatio2Formula_linear_rec (n : ℕ) :
    ((n : ℚ) + 4) * (3 * n + 10) * (3 * n + 11) * (1205 * n + 291) *
        jrRatio2Formula (n + 2) -
      4 * ((n : ℚ) + 3) * (3 * n + 7) * (3 * n + 8) * (538 * n + 533) *
        jrRatio2Formula (n + 1) +
      ((n : ℚ) + 2) * (3 * n + 4) * (3 * n + 5) * (947 * n + 1067) *
        jrRatio2Formula n = 0 := by
  rw [jrRatio2Formula_def, jrRatio2Formula_def, jrRatio2Formula_def]
  push_cast
  field_simp
  ring

/-- Second-order homogeneous linear recurrence satisfied by `jrRatio 2` for all `n ≥ 1`. -/
theorem jrRatio_two_linear_rec {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℚ) + 4) * (3 * n + 10) * (3 * n + 11) * (1205 * n + 291) *
        jrRatio 2 (n + 2) -
      4 * ((n : ℚ) + 3) * (3 * n + 7) * (3 * n + 8) * (538 * n + 533) *
        jrRatio 2 (n + 1) +
      ((n : ℚ) + 2) * (3 * n + 4) * (3 * n + 5) * (947 * n + 1067) *
        jrRatio 2 n = 0 := by
  rw [jrRatio_two_eq hn, jrRatio_two_eq (by omega), jrRatio_two_eq (by omega)]
  exact jrRatio2Formula_linear_rec n

/-- Uniqueness of solutions to the second-order linear recurrence from initial conditions at
$n = 1$ and $n = 2$ (`main.tex:72-74`). -/
theorem eq_jrRatio2Formula_of_linear_rec {f : ℕ → ℚ} (h1 : f 1 = 0) (h2 : f 2 = 1 / 3)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      ((n : ℚ) + 4) * (3 * n + 10) * (3 * n + 11) * (1205 * n + 291) * f (n + 2) -
        4 * ((n : ℚ) + 3) * (3 * n + 7) * (3 * n + 8) * (538 * n + 533) * f (n + 1) +
        ((n : ℚ) + 2) * (3 * n + 4) * (3 * n + 5) * (947 * n + 1067) * f n = 0) :
    ∀ n, 1 ≤ n → f n = jrRatio2Formula n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [h1]
    rcases eq_or_ne n 2 with rfl | hn2
    · simp [h2]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hm_rec := hrec m hm1
    have hF_rec := jrRatio2Formula_linear_rec m
    have ih1 : f (m + 1) = jrRatio2Formula (m + 1) := ih (m + 1) (by omega) (by omega)
    have ih0 : f m = jrRatio2Formula m := ih m (by omega) hm1
    have hlead :
        ((m : ℚ) + 4) * (3 * m + 10) * (3 * m + 11) * (1205 * m + 291) ≠ 0 := by positivity
    apply mul_left_cancel₀ hlead
    rw [ih1, ih0] at hm_rec
    linear_combination hm_rec - hF_rec

/-! ### Uniform bounds and asymptotic limits -/

/-- Nonnegativity $0 \le A_2(n)$ for all $n \ge 1$. -/
theorem jrRatio_two_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ jrRatio 2 n := by
  rw [jrRatio_two_eq hn, jrRatio2Formula_def]
  have hn1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  positivity

/-- Strict upper bound $A_2(n) < 1$ for all $n \ge 1$ (`main.tex:103`). -/
theorem jrRatio_two_lt_one {n : ℕ} (hn : 1 ≤ n) : jrRatio 2 n < 1 := by
  rw [jrRatio_two_eq hn, jrRatio2Formula_def]
  have hd : (0 : ℚ) < 3 * (3 * (n : ℚ) + 5) * (3 * n + 4) * (n + 2) := by positivity
  rw [div_lt_one hd]
  have hdiff :
      3 * (3 * (n : ℚ) + 5) * (3 * n + 4) * (n + 2) -
        10 * ((n : ℚ) - 1) * ((n : ℚ) ^ 2 + 14 * n + 12) =
      17 * (n : ℚ) ^ 3 + 5 * (n : ℚ) ^ 2 + 242 * n + 240 := by
    ring
  have hpos : 0 < 17 * (n : ℚ) ^ 3 + 5 * (n : ℚ) ^ 2 + 242 * n + 240 := by positivity
  linarith

private lemma tendsto_inv_natCast_pow_zero (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) ^ k) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [zero_pow (by omega : k ≠ 0)] using h1.pow k

private lemma tendsto_const_mul_inv_natCast_pow_zero (c : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ c * (1 / (n : ℝ)) ^ k) Filter.atTop (nhds 0) := by
  simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_inv_natCast_pow_zero k hk)

/-- **Fact (`main.tex:62`, `main.tex:128`).** $\lim_{n\to\infty} A_2(n) = c = 10/27$. -/
theorem jrRatio_two_tendsto :
    Filter.Tendsto (fun n ↦ (jrRatio 2 n : ℝ)) Filter.atTop (nhds (jrConst : ℝ)) := by
  have h_eq : (fun n : ℕ ↦ (jrRatio 2 n : ℝ)) =ᶠ[Filter.atTop]
      fun n : ℕ ↦
        (10 * (1 - 1 / (n : ℝ)) *
          (1 + 14 * (1 / (n : ℝ)) + 12 * (1 / (n : ℝ)) ^ 2)) /
        (3 * (3 + 5 * (1 / (n : ℝ))) * (3 + 4 * (1 / (n : ℝ))) *
          (1 + 2 * (1 / (n : ℝ)))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [jrRatio_two_eq hn, jrRatio2Formula_def]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [Filter.tendsto_congr' h_eq, jrConst_def]
  have hinv := tendsto_inv_natCast_pow_zero 1 (le_refl 1)
  simp only [pow_one] at hinv
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ 10 * (1 - 1 / (n : ℝ)) *
        (1 + 14 * (1 / (n : ℝ)) + 12 * (1 / (n : ℝ)) ^ 2))
      Filter.atTop (nhds 10) := by
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    have ht2 : Filter.Tendsto
        (fun n : ℕ ↦ 1 + 14 * (1 / (n : ℝ)) + 12 * (1 / (n : ℝ)) ^ 2)
        Filter.atTop (nhds 1) := by
      have h14 := tendsto_const_mul_inv_natCast_pow_zero 14 1 (le_refl 1)
      have h12 := tendsto_const_mul_inv_natCast_pow_zero 12 2 (by omega)
      simp only [pow_one] at h14
      simpa only [add_zero] using (tendsto_const_nhds.add h14).add h12
    simpa only [mul_one] using (tendsto_const_nhds (x := (10 : ℝ)).mul ht1).mul ht2
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ 3 * (3 + 5 * (1 / (n : ℝ))) * (3 + 4 * (1 / (n : ℝ))) *
        (1 + 2 * (1 / (n : ℝ))))
      Filter.atTop (nhds 27) := by
    have hd1 : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) + 5 * (1 / (n : ℝ)))
        Filter.atTop (nhds 3) := by
      have h5 := tendsto_const_mul_inv_natCast_pow_zero 5 1 (le_refl 1)
      simp only [pow_one] at h5
      simpa only [add_zero] using tendsto_const_nhds.add h5
    have hd2 : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) + 4 * (1 / (n : ℝ)))
        Filter.atTop (nhds 3) := by
      have h4 := tendsto_const_mul_inv_natCast_pow_zero 4 1 (le_refl 1)
      simp only [pow_one] at h4
      simpa only [add_zero] using tendsto_const_nhds.add h4
    have hd3 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 * (1 / (n : ℝ)))
        Filter.atTop (nhds 1) := by
      have h2 := tendsto_const_mul_inv_natCast_pow_zero 2 1 (le_refl 1)
      simp only [pow_one] at h2
      simpa only [add_zero] using tendsto_const_nhds.add h2
    have hlim := ((tendsto_const_nhds (x := (3 : ℝ)).mul hd1).mul hd2).mul hd3
    simpa only [show (3 : ℝ) * 3 * 3 * 1 = 27 by norm_num] using hlim
  have hdiv : Filter.Tendsto
      (fun n : ℕ ↦
        (10 * (1 - 1 / (n : ℝ)) *
          (1 + 14 * (1 / (n : ℝ)) + 12 * (1 / (n : ℝ)) ^ 2)) /
        (3 * (3 + 5 * (1 / (n : ℝ))) * (3 + 4 * (1 / (n : ℝ))) *
          (1 + 2 * (1 / (n : ℝ)))))
      Filter.atTop (nhds (10 / 27 : ℝ)) :=
    hnum.div hden (by norm_num)
  rw [show ((10 / 27 : ℚ) : ℝ) = (10 / 27 : ℝ) by norm_num]
  exact hdiv

/-- Explicit rational limit `Tendsto (fun n ↦ (jrRatio 2 n : ℝ)) atTop (𝓝 (10 / 27))`. -/
theorem jrRatio_two_tendsto_rat :
    Filter.Tendsto (fun n ↦ (jrRatio 2 n : ℝ)) Filter.atTop (nhds (10 / 27 : ℝ)) := by
  simpa only [jrConst_def, Rat.cast_div, Rat.cast_ofNat] using jrRatio_two_tendsto

/-- **Theorem (`main.tex:49-56`).** There exists a positive constant $c$ such that
$\lim_{n\to\infty} A_2(n) = c$. -/
theorem exists_pos_tendsto_jrRatio_two :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun n ↦ (jrRatio 2 n : ℝ)) Filter.atTop (nhds c) :=
  ⟨(jrConst : ℝ), by norm_num [jrConst_def], jrRatio_two_tendsto⟩

/-- Uniqueness of the limit constant in `exists_pos_tendsto_jrRatio_two`: $c = 10/27$
(`main.tex:62`). -/
theorem jrRatio_two_limit_eq {c : ℝ}
    (hc : Filter.Tendsto (fun n ↦ (jrRatio 2 n : ℝ)) Filter.atTop (nhds c)) :
    c = 10 / 27 :=
  tendsto_nhds_unique hc jrRatio_two_tendsto_rat

/-- Asymptotic limit $B_3 = \lim_{n\to\infty} A_3(n) = 25/243$ (`main.tex:136`). -/
theorem jrRatio_three_tendsto :
    Filter.Tendsto (fun n ↦ (jrRatio 3 n : ℝ)) Filter.atTop (nhds (25 / 243 : ℝ)) := by
  have h_eq : (fun n : ℕ ↦ (jrRatio 3 n : ℝ)) =ᶠ[Filter.atTop]
      fun n : ℕ ↦
        (5 * (1 - 1 / (n : ℝ)) * (1 - 2 * (1 / (n : ℝ))) *
          (5 + 160 * (1 / (n : ℝ)) + 1803 * (1 / (n : ℝ)) ^ 2 +
            3768 * (1 / (n : ℝ)) ^ 3 + 2016 * (1 / (n : ℝ)) ^ 4)) /
        (3 * (3 + 8 * (1 / (n : ℝ))) * (3 + 5 * (1 / (n : ℝ))) *
          (3 + 7 * (1 / (n : ℝ))) * (3 + 4 * (1 / (n : ℝ))) *
          (1 + 3 * (1 / (n : ℝ))) * (1 + 2 * (1 / (n : ℝ)))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [jrRatio_three_eq hn, jrRatio3Formula_def]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [Filter.tendsto_congr' h_eq]
  have hinv := tendsto_inv_natCast_pow_zero 1 (le_refl 1)
  simp only [pow_one] at hinv
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ 5 * (1 - 1 / (n : ℝ)) * (1 - 2 * (1 / (n : ℝ))) *
        (5 + 160 * (1 / (n : ℝ)) + 1803 * (1 / (n : ℝ)) ^ 2 +
          3768 * (1 / (n : ℝ)) ^ 3 + 2016 * (1 / (n : ℝ)) ^ 4))
      Filter.atTop (nhds 25) := by
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    have ht2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 * (1 / (n : ℝ)))
        Filter.atTop (nhds 1) := by
      have h2 := tendsto_const_mul_inv_natCast_pow_zero 2 1 (le_refl 1)
      simp only [pow_one] at h2
      simpa only [sub_zero] using tendsto_const_nhds.sub h2
    have ht3 : Filter.Tendsto
        (fun n : ℕ ↦ 5 + 160 * (1 / (n : ℝ)) + 1803 * (1 / (n : ℝ)) ^ 2 +
          3768 * (1 / (n : ℝ)) ^ 3 + 2016 * (1 / (n : ℝ)) ^ 4)
        Filter.atTop (nhds 5) := by
      have ha := tendsto_const_mul_inv_natCast_pow_zero 160 1 (le_refl 1)
      have hb := tendsto_const_mul_inv_natCast_pow_zero 1803 2 (by omega)
      have hc := tendsto_const_mul_inv_natCast_pow_zero 3768 3 (by omega)
      have hd := tendsto_const_mul_inv_natCast_pow_zero 2016 4 (by omega)
      simp only [pow_one] at ha
      simpa only [add_zero] using (((tendsto_const_nhds.add ha).add hb).add hc).add hd
    simpa only [show (5 : ℝ) * 1 * 1 * 5 = 25 by norm_num] using
      ((tendsto_const_nhds (x := (5 : ℝ)).mul ht1).mul ht2).mul ht3
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ 3 * (3 + 8 * (1 / (n : ℝ))) * (3 + 5 * (1 / (n : ℝ))) *
        (3 + 7 * (1 / (n : ℝ))) * (3 + 4 * (1 / (n : ℝ))) *
        (1 + 3 * (1 / (n : ℝ))) * (1 + 2 * (1 / (n : ℝ))))
      Filter.atTop (nhds 243) := by
    have hd (a c : ℝ) :
        Filter.Tendsto (fun n : ℕ ↦ a + c * (1 / (n : ℝ))) Filter.atTop (nhds a) := by
      have hc := tendsto_const_mul_inv_natCast_pow_zero c 1 (le_refl 1)
      simp only [pow_one] at hc
      simpa only [add_zero] using tendsto_const_nhds.add hc
    have hlim := ((((((tendsto_const_nhds (x := (3 : ℝ)).mul (hd 3 8)).mul (hd 3 5)).mul
      (hd 3 7)).mul (hd 3 4)).mul (hd 1 3)).mul (hd 1 2))
    simpa only [show (3 : ℝ) * 3 * 3 * 3 * 3 * 1 * 1 = 243 by norm_num] using hlim
  exact hnum.div hden (by norm_num)

/-- Asymptotic limit $B_4 = \lim_{n\to\infty} A_4(n) = 500/19683$ (`main.tex:143`). -/
theorem jrRatio_four_tendsto :
    Filter.Tendsto (fun n ↦ (jrRatio 4 n : ℝ)) Filter.atTop (nhds (500 / 19683 : ℝ)) := by
  have h_eq : (fun n : ℕ ↦ (jrRatio 4 n : ℝ)) =ᶠ[Filter.atTop]
      fun n : ℕ ↦
        (20 * (1 - 1 / (n : ℝ)) * (1 - 2 * (1 / (n : ℝ))) * (1 - 3 * (1 / (n : ℝ))) *
          (25 + 1350 * (1 / (n : ℝ)) + 31495 * (1 / (n : ℝ)) ^ 2 +
            347406 * (1 / (n : ℝ)) ^ 3 + 1211092 * (1 / (n : ℝ)) ^ 4 +
            1580304 * (1 / (n : ℝ)) ^ 5 + 665280 * (1 / (n : ℝ)) ^ 6)) /
        (27 * (3 + 11 * (1 / (n : ℝ))) * (3 + 8 * (1 / (n : ℝ))) *
          (3 + 5 * (1 / (n : ℝ))) * (3 + 10 * (1 / (n : ℝ))) *
          (3 + 7 * (1 / (n : ℝ))) * (3 + 4 * (1 / (n : ℝ))) *
          (1 + 4 * (1 / (n : ℝ))) * (1 + 3 * (1 / (n : ℝ))) *
          (1 + 2 * (1 / (n : ℝ)))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [jrRatio_four_eq hn, jrRatio4Formula_def]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [Filter.tendsto_congr' h_eq]
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ 20 * (1 - 1 / (n : ℝ)) * (1 - 2 * (1 / (n : ℝ))) *
        (1 - 3 * (1 / (n : ℝ))) *
        (25 + 1350 * (1 / (n : ℝ)) + 31495 * (1 / (n : ℝ)) ^ 2 +
          347406 * (1 / (n : ℝ)) ^ 3 + 1211092 * (1 / (n : ℝ)) ^ 4 +
          1580304 * (1 / (n : ℝ)) ^ 5 + 665280 * (1 / (n : ℝ)) ^ 6))
      Filter.atTop (nhds 500) := by
    have hsub (c : ℝ) :
        Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - c * (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
      have hc := tendsto_const_mul_inv_natCast_pow_zero c 1 (le_refl 1)
      simp only [pow_one] at hc
      simpa only [sub_zero] using tendsto_const_nhds.sub hc
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [one_mul] using hsub 1
    have ht4 : Filter.Tendsto
        (fun n : ℕ ↦ 25 + 1350 * (1 / (n : ℝ)) + 31495 * (1 / (n : ℝ)) ^ 2 +
          347406 * (1 / (n : ℝ)) ^ 3 + 1211092 * (1 / (n : ℝ)) ^ 4 +
          1580304 * (1 / (n : ℝ)) ^ 5 + 665280 * (1 / (n : ℝ)) ^ 6)
        Filter.atTop (nhds 25) := by
      have ha := tendsto_const_mul_inv_natCast_pow_zero 1350 1 (le_refl 1)
      have hb := tendsto_const_mul_inv_natCast_pow_zero 31495 2 (by omega)
      have hc := tendsto_const_mul_inv_natCast_pow_zero 347406 3 (by omega)
      have hd := tendsto_const_mul_inv_natCast_pow_zero 1211092 4 (by omega)
      have he := tendsto_const_mul_inv_natCast_pow_zero 1580304 5 (by omega)
      have hf := tendsto_const_mul_inv_natCast_pow_zero 665280 6 (by omega)
      simp only [pow_one] at ha
      simpa only [add_zero] using
        (((((tendsto_const_nhds.add ha).add hb).add hc).add hd).add he).add hf
    simpa only [show (20 : ℝ) * 1 * 1 * 1 * 25 = 500 by norm_num] using
      (((tendsto_const_nhds (x := (20 : ℝ)).mul ht1).mul (hsub 2)).mul (hsub 3)).mul ht4
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ 27 * (3 + 11 * (1 / (n : ℝ))) * (3 + 8 * (1 / (n : ℝ))) *
        (3 + 5 * (1 / (n : ℝ))) * (3 + 10 * (1 / (n : ℝ))) *
        (3 + 7 * (1 / (n : ℝ))) * (3 + 4 * (1 / (n : ℝ))) *
        (1 + 4 * (1 / (n : ℝ))) * (1 + 3 * (1 / (n : ℝ))) *
        (1 + 2 * (1 / (n : ℝ))))
      Filter.atTop (nhds 19683) := by
    have hd (a c : ℝ) :
        Filter.Tendsto (fun n : ℕ ↦ a + c * (1 / (n : ℝ))) Filter.atTop (nhds a) := by
      have hc := tendsto_const_mul_inv_natCast_pow_zero c 1 (le_refl 1)
      simp only [pow_one] at hc
      simpa only [add_zero] using tendsto_const_nhds.add hc
    have hlim := (((((((((tendsto_const_nhds (x := (27 : ℝ)).mul (hd 3 11)).mul
      (hd 3 8)).mul (hd 3 5)).mul (hd 3 10)).mul (hd 3 7)).mul (hd 3 4)).mul
      (hd 1 4)).mul (hd 1 3)).mul (hd 1 2))
    simpa only [show (27 : ℝ) * 3 * 3 * 3 * 3 * 3 * 3 * 1 * 1 * 1 = 19683 by norm_num] using hlim
  exact hnum.div hden (by norm_num)

end Papers.arxiv_2402_05938
