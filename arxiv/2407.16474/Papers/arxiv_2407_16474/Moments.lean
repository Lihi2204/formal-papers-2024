module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa,
"Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators",
arXiv:2407.16474 (v1), https://arxiv.org/abs/2407.16474.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_16474.Defs
public import Papers.arxiv_2407_16474.DiffOp
public import Papers.arxiv_2407_16474.FiniteDiff

import Mathlib.RingTheory.Binomial

/-!
# Moments and Central Moments of the Generalized Szász–Mirakjan–Durrmeyer Operators

Formalization of Section 2 (Proposition 4 and Remarks 5–7, Proposition 8 and Remarks 9–11) and
Lemma 15 with Remark 16 from Abel, Acu, Heilmann, and Raşa,
*Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators*
(`arXiv:2407.16474v1`).

## Main declarations

* **Raw moments (Proposition 4 `\label{prop-moments}`, Remarks 5–7)**:
  `Papers.arxiv_2407_16474.szaszOp_monomial_zero`,
  `Papers.arxiv_2407_16474.szaszOp_monomial`,
  `Papers.arxiv_2407_16474.szaszOp_monomial_of_le`,
  `Papers.arxiv_2407_16474.szaszOp_monomial_eq_sum_diffOp2Pow`,
  `Papers.arxiv_2407_16474.szaszOp_monomial_eq_sum_diffOp2Pow_of_le`,
  `Papers.arxiv_2407_16474.not_szaszOp_monomial_eq_sum_without_factorial`,
  `Papers.arxiv_2407_16474.szaszOp_monomial_self_eq`,
  `Papers.arxiv_2407_16474.szaszOp_monomial_poly_asymptotic`,
  `Papers.arxiv_2407_16474.szaszOp_monomial_asymptotic`.
* **Central moments (Proposition 8 `\label{prop-central-moments}`, Remarks 9–11)**:
  `Papers.arxiv_2407_16474.centralMomentMain`,
  `Papers.arxiv_2407_16474.centralMomentMain_def`,
  `Papers.arxiv_2407_16474.centralMomentMain_zero`,
  `Papers.arxiv_2407_16474.centralMomentMain_one`,
  `Papers.arxiv_2407_16474.centralMomentMain_two`,
  `Papers.arxiv_2407_16474.centralMomentRem`,
  `Papers.arxiv_2407_16474.centralMomentRem_def`,
  `Papers.arxiv_2407_16474.centralMomentRem_zero`,
  `Papers.arxiv_2407_16474.centralMomentRem_of_le_one`,
  `Papers.arxiv_2407_16474.szaszOp_centralMoment_zero`,
  `Papers.arxiv_2407_16474.szaszOp_centralMoment`,
  `Papers.arxiv_2407_16474.centralMomentMain_of_le_lt`,
  `Papers.arxiv_2407_16474.centralMomentMain_two_mul_sub_one`,
  `Papers.arxiv_2407_16474.centralMomentMain_of_two_mul_le`,
  `Papers.arxiv_2407_16474.centralMomentRem_eq_zero_of_le`,
  `Papers.arxiv_2407_16474.neg_one_pow_mul_centralMomentRem_eq`,
  `Papers.arxiv_2407_16474.centralMomentRem_sign`,
  `Papers.arxiv_2407_16474.centralMomentRemBound`,
  `Papers.arxiv_2407_16474.centralMomentRemBound_def`,
  `Papers.arxiv_2407_16474.centralMomentRemBound_zero`,
  `Papers.arxiv_2407_16474.centralMomentRemBound_of_le_one`,
  `Papers.arxiv_2407_16474.centralMomentRemBound_nonneg`,
  `Papers.arxiv_2407_16474.abs_centralMomentRem_le`,
  `Papers.arxiv_2407_16474.centralMomentRem_eq_terminating2F0`,
  `Papers.arxiv_2407_16474.centralMomentRem_eq_kummerUPolyReal`.
* **Low-order central-moment bounds and asymptotic estimates (`lemma-estimate-central-moment`)**:
  `Papers.arxiv_2407_16474.szaszOp_centralMoment_one_bounds`,
  `Papers.arxiv_2407_16474.szaszOp_centralMoment_two_bounds`,
  `Papers.arxiv_2407_16474.szaszOp_centralMoment_one_eq_of_le`,
  `Papers.arxiv_2407_16474.szaszOp_centralMoment_two_eq_of_le`,
  `Papers.arxiv_2407_16474.szaszOp_centralMoment_two_asymptotic`,
  `Papers.arxiv_2407_16474.szaszOp_centralMoment_isBigO`.

## Source correspondence

* `main.tex` (`arXiv:2407.16474v1`):
  - Section 2 (`\label{prop-moments}`, Remarks 5–7):
    `szaszOp_monomial_zero`, `szaszOp_monomial`, `szaszOp_monomial_of_le`,
    `szaszOp_monomial_eq_sum_diffOp2Pow`, `szaszOp_monomial_eq_sum_diffOp2Pow_of_le`,
    `not_szaszOp_monomial_eq_sum_without_factorial`, `szaszOp_monomial_self_eq`,
    `szaszOp_monomial_poly_asymptotic`, `szaszOp_monomial_asymptotic`.
  - Section 2 (`\label{prop-central-moments}`, Remarks 9–11): `centralMomentMain`,
    `centralMomentRem`, `szaszOp_centralMoment_zero`, `szaszOp_centralMoment`,
    `centralMomentMain_of_le_lt`, `centralMomentMain_two_mul_sub_one`,
    `centralMomentMain_of_two_mul_le`, `centralMomentRem_eq_zero_of_le`, `centralMomentRem_sign`,
    `centralMomentRemBound`, `abs_centralMomentRem_le`, `centralMomentRem_eq_terminating2F0`,
    `centralMomentRem_eq_kummerUPolyReal`.
  - Section 3 (`\label{lemma-estimate-central-moment}` and Remark 16):
    `szaszOp_centralMoment_one_bounds`, `szaszOp_centralMoment_two_bounds`,
    `szaszOp_centralMoment_one_eq_of_le`, `szaszOp_centralMoment_two_eq_of_le`,
    `szaszOp_centralMoment_two_asymptotic`, `szaszOp_centralMoment_isBigO`.

## Formalization Notes

* In Remark 5, item 2) after Proposition 4, the denominator `k!` is
  omitted in `\sum_{k=0}^r \frac{1}{n^k} (\mathcal{D}_j^{2k} e_r)(x)` (unlike
  `\label{Snjj-moments-asymptotic}`); `szaszOp_monomial_eq_sum_diffOp2Pow` restores `1 / (n ^ k *
  k !)` and `not_szaszOp_monomial_eq_sum_without_factorial` records a counterexample at
  `j = 0, r = 2, n = 1, x = 1` (`7 ≠ 9`).
* In the proof of Proposition 4, the intermediate expression writes
  `n^{-r} e^{-nx} (T_1 + T_2)` in place of `n^{-r} e^{-nx} (T_1 - T_2)` (while
  `\label{Snjj-moments-general}` carries the minus sign).
* In Remark 9 after Proposition 8, the vanishing range is stated
  with `0 ≤ s - k - j ≤ s - 2k` (`k ≤ j`), whereas for `k = j` (`s ≥ 2j`) one has
  `(s - 2j)^{\underline{s - 2j}} = (s - 2j)! ≠ 0`; the strict condition `0 ≤ s - k - j < s - 2k`
  (`k < j`) yields the stated summation lower bounds `s - j + 1` and `j`.
* In Remark 10 after Proposition 8, the supremum defining
  `K_{s,j}` prints `(nx)^k` inside the `k`-sum instead of the supremum variable `t^k`;
  `centralMomentRemBound` uses `t^k`.
* In Remark 11 after Proposition 8,
  `U(k - j + 1, k - j + 2 + s, -nx)` is evaluated at a nonpositive integer first parameter and
  negative real argument `-nx`; `centralMomentRem_eq_kummerUPolyReal` uses the entire polynomial
  continuation `kummerUPolyReal`.
-/

@[expose] public section

namespace Papers.arxiv_2407_16474

open Asymptotics Filter MeasureTheory Polynomial Set
open scoped Nat

/-! ### 1. Raw Moments (`prop-moments` and Remarks 5–7) -/

section RawMoments

private lemma descPochhammer_eval_add_real (a b : ℝ) (n : ℕ) :
    (descPochhammer ℝ n).eval (a + b) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (descPochhammer ℝ j).eval a *
          (descPochhammer ℝ (n - j)).eval b := by
  have hcast : ∀ (k : ℕ) (x : ℝ),
      (descPochhammer ℝ k).eval x = (descPochhammer ℤ k).smeval x := fun k x ↦ by
    rw [← descPochhammer_map (Int.castRingHom ℝ), eval_map, ← algebraMap_int_eq, ← aeval_def,
      aeval_eq_smeval]
  simp_rw [hcast]
  rw [Ring.descPochhammer_smeval_add n (Commute.all a b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (n.choose i : ℝ) * ((descPochhammer ℤ i).smeval a * (descPochhammer ℤ j).smeval b))]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma descPochhammer_eval_eq_choose_mul_factorial (r k : ℕ) :
    (descPochhammer ℝ r).eval (k : ℝ) = (k.choose r : ℝ) * (r ! : ℝ) := by
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

private lemma hasSum_pow_div_factorial_mul_descPochhammer (y : ℝ) (i : ℕ) :
    HasSum
      (fun k : ℕ ↦ (y ^ k / (k ! : ℝ)) * (descPochhammer ℝ i).eval (k : ℝ))
      (y ^ i * Real.exp y) := by
  have hexp : HasSum (fun m : ℕ ↦ y ^ i * (y ^ m / (m ! : ℝ))) (y ^ i * Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp y).mul_left (y ^ i)
  have hshift :
      HasSum (fun k : ℕ ↦ if k < i then 0 else y ^ i * (y ^ (k - i) / ((k - i)! : ℝ)))
        (y ^ i * Real.exp y) := by
    have hzero :
        ∑ k ∈ Finset.range i,
          (if k < i then (0 : ℝ) else y ^ i * (y ^ (k - i) / ((k - i)! : ℝ))) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [Finset.mem_range.mp hk]
    rw [← add_zero (y ^ i * Real.exp y)]
    nth_rw 2 [← hzero]
    refine (hasSum_nat_add_iff (f := fun k : ℕ ↦
      if k < i then 0 else y ^ i * (y ^ (k - i) / ((k - i)! : ℝ))) i).mp ?_
    simpa only [Nat.add_sub_cancel, show ∀ m : ℕ, ¬ (m + i < i) from fun m ↦ by omega,
      ite_false] using hexp
  refine hshift.congr_fun fun k ↦ ?_
  by_cases hki : k < i
  · simp [hki, descPochhammer_eval_natCast_of_lt hki]
  · have hik : i ≤ k := Nat.le_of_not_lt hki
    have hfac : (k.choose i : ℝ) * (i ! : ℝ) * ((k - i)! : ℝ) = (k ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hki_ne : ((k - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [ite_eq_right hki, descPochhammer_eval_eq_choose_mul_factorial]
    have hpow : y ^ k = y ^ i * y ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hik]
    rw [hpow]
    field_simp [hki_ne, hk_ne]
    rw [← hfac]
    ring

private lemma szaszOp_monomial_term_eq {n : ℝ} (hn : 0 < n) (j : ℤ) (r : ℕ) (x : ℝ) (k : ℕ) :
    szaszBasis n (k : ℤ) x *
        (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n ((k : ℤ) - j) t * t ^ r) =
      if (k : ℤ) < j then 0
      else n ^ (-(r : ℤ)) * Real.exp (-n * x) *
        (((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j)) := by
  by_cases hkj : (k : ℤ) < j
  · have hkjt : (k : ℤ) - j < 0 := by omega
    have hint : (fun t : ℝ ↦ szaszBasis n ((k : ℤ) - j) t * t ^ r) = 0 := by
      ext t; simp [szaszBasis_of_neg n hkjt t]
    simp [hkj]
  · have hkjt : 0 ≤ (k : ℤ) - j := by omega
    set m : ℕ := ((k : ℤ) - j).toNat
    have hm : (m : ℤ) = (k : ℤ) - j := Int.toNat_of_nonneg hkjt
    have hm_int := integral_szaszBasis_mul_pow hn m r
    rw [← hm, hm_int, szaszBasis_natCast, ite_eq_right hkj]
    have hfac : ((m + r)! : ℝ) = ((m + r).descFactorial r : ℝ) * (m ! : ℝ) := by
      have hnat := Nat.factorial_mul_descFactorial (Nat.le_add_left r m)
      rw [Nat.add_sub_cancel, mul_comm] at hnat
      exact_mod_cast hnat.symm
    have hcast : ((m + r : ℕ) : ℝ) = (k : ℝ) + r - j := by
      have h1 : (m : ℝ) = (k : ℝ) - j := by exact_mod_cast hm
      push_cast; linarith
    have hdp : (descPochhammer ℝ r).eval ((k : ℝ) + r - j) = ((m + r).descFactorial r : ℝ) := by
      rw [← hcast, descPochhammer_eval_eq_descFactorial]
    have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hn_ne : n ≠ 0 := hn.ne'
    rw [hdp, hfac, pow_succ, zpow_neg, zpow_natCast]
    field_simp [hm_ne, hk_ne, hn_ne]

/-- Zero-order moment of `szaszOp`: $(S_{n,j} e_0)(x) = 1$ for `n > 0`. -/
theorem szaszOp_monomial_zero {n : ℝ} (hn : 0 < n) (j : ℤ) (x : ℝ) :
    szaszOp n j (fun _ ↦ (1 : ℝ)) x = 1 :=
  szaszOp_one hn j x

/-- Exact closed-form `r`-th raw moment of `S_{n,j}` for `n > 0`, `j : ℤ`, `1 ≤ r`, and `x : ℝ`:
`∑ k ≤ r, (1 / n^k) * C(r, k) * (r - j)_{(k)} * x^(r - k) -
  n^(-r) * exp (-n * x) * ∑ k < (j - r).toNat, ((n * x)^k / k!) * (k + r - j)_{(r)}`. -/
theorem szaszOp_monomial {n : ℝ} (hn : 0 < n) (j : ℤ) {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    szaszOp n j (fun t ↦ t ^ r) x =
      (∑ k ∈ Finset.range (r + 1),
        (1 / n ^ k) * (r.choose k : ℝ) *
          (descPochhammer ℝ k).eval ((r : ℝ) - j) * x ^ (r - k)) -
        n ^ (-(r : ℤ)) * Real.exp (-n * x) *
          ∑ k ∈ Finset.range (j - r).toNat,
            ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j) := by
  rw [szaszOp_eq_tsum_add, zero_pow (by omega), zero_mul, add_zero]
  set a : ℕ → ℝ := fun k ↦
    n ^ (-(r : ℤ)) * Real.exp (-n * x) *
      (((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j))
  have hterm : (fun k : ℕ ↦ szaszBasis n (k : ℤ) x *
      (n * ∫ t in Set.Ioi (0 : ℝ), szaszBasis n ((k : ℤ) - j) t * t ^ r)) =
      fun k : ℕ ↦ if (k : ℤ) < j then 0 else a k := by
    ext k
    exact szaszOp_monomial_term_eq hn j r x k
  rw [hterm]
  have hasSum_inner :
      HasSum (fun k : ℕ ↦ ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j))
        (∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * (descPochhammer ℝ (r - i)).eval ((r : ℝ) - j) *
            ((n * x) ^ i * Real.exp (n * x))) := by
    have hsplit : (fun k : ℕ ↦ ((n * x) ^ k / (k ! : ℝ)) *
        (descPochhammer ℝ r).eval ((k : ℝ) + ((r : ℝ) - j))) =
        fun k : ℕ ↦ ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * (descPochhammer ℝ (r - i)).eval ((r : ℝ) - j) *
            (((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ i).eval (k : ℝ)) := by
      ext k
      rw [descPochhammer_eval_add_real (k : ℝ) ((r : ℝ) - j) r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum_eq : (fun k : ℕ ↦ ((n * x) ^ k / (k ! : ℝ)) *
        (descPochhammer ℝ r).eval ((k : ℝ) + r - j)) =
        fun k : ℕ ↦ ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * (descPochhammer ℝ (r - i)).eval ((r : ℝ) - j) *
            (((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ i).eval (k : ℝ)) := by
      ext k
      rw [show (k : ℝ) + r - j = (k : ℝ) + ((r : ℝ) - j) by ring]
      exact congrFun hsplit k
    rw [hsum_eq]
    refine hasSum_sum fun i _ ↦ ?_
    exact HasSum.mul_left _ (hasSum_pow_div_factorial_mul_descPochhammer (n * x) i)
  have hasSum_a :
      HasSum a
        (∑ k ∈ Finset.range (r + 1),
          (1 / n ^ k) * (r.choose k : ℝ) *
            (descPochhammer ℝ k).eval ((r : ℝ) - j) * x ^ (r - k)) := by
    have ha_mul := HasSum.mul_left (n ^ (-(r : ℤ)) * Real.exp (-n * x)) hasSum_inner
    have hsum_target :
        n ^ (-(r : ℤ)) * Real.exp (-n * x) *
            ∑ i ∈ Finset.range (r + 1),
              (r.choose i : ℝ) * (descPochhammer ℝ (r - i)).eval ((r : ℝ) - j) *
                ((n * x) ^ i * Real.exp (n * x)) =
          ∑ k ∈ Finset.range (r + 1),
            (1 / n ^ k) * (r.choose k : ℝ) *
              (descPochhammer ℝ k).eval ((r : ℝ) - j) * x ^ (r - k) := by
      rw [Finset.mul_sum, ← Finset.sum_range_reflect _ (r + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : r + 1 - 1 - k = r - k := by omega
      rw [hsub, Nat.sub_sub_self hkr, Nat.choose_symm hkr, mul_pow, zpow_neg, zpow_natCast]
      have hexp : Real.exp (-n * x) * Real.exp (n * x) = 1 := by
        rw [← Real.exp_add]; simp
      have hpow_n : n ^ (r - k) * n ^ k = n ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hkr]
      have hn_ne : n ≠ 0 := hn.ne'
      calc
        (n ^ r)⁻¹ * Real.exp (-n * x) *
            ((r.choose k : ℝ) * (descPochhammer ℝ k).eval ((r : ℝ) - j) *
              (n ^ (r - k) * x ^ (r - k) * Real.exp (n * x)))
          = ((n ^ r)⁻¹ * n ^ (r - k)) * (Real.exp (-n * x) * Real.exp (n * x)) *
              (r.choose k : ℝ) * (descPochhammer ℝ k).eval ((r : ℝ) - j) * x ^ (r - k) := by
            ring
        _ = (1 / n ^ k) * (r.choose k : ℝ) *
              (descPochhammer ℝ k).eval ((r : ℝ) - j) * x ^ (r - k) := by
            rw [hexp, mul_one, ← hpow_n]; field_simp [hn_ne]
    rwa [← hsum_target]
  have hfin : HasSum (fun k : ℕ ↦ if (k : ℤ) < j then a k else 0)
      (∑ k ∈ Finset.range j.toNat, a k) := by
    have hsum_ite :
        ∑ k ∈ Finset.range j.toNat, (if (k : ℤ) < j then a k else 0) =
          ∑ k ∈ Finset.range j.toNat, a k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : (k : ℤ) < j := by rw [Finset.mem_range] at hk; omega
      simp [hkj]
    rw [← hsum_ite, ← zero_add (∑ k ∈ Finset.range j.toNat, _)]
    refine (hasSum_nat_add_iff j.toNat).mp ?_
    have hzero : (fun m : ℕ ↦ if ((m + j.toNat : ℕ) : ℤ) < j then a (m + j.toNat) else 0) =
        fun _ ↦ 0 := by
      ext m
      have hnot : ¬ ((m + j.toNat : ℕ) : ℤ) < j := by omega
      exact ite_eq_right hnot
    rw [hzero]
    exact hasSum_zero
  have hdiff := hasSum_a.sub hfin
  have hdiff_fun :
      (fun k : ℕ ↦ a k - (if (k : ℤ) < j then a k else 0)) =
        fun k : ℕ ↦ if (k : ℤ) < j then 0 else a k := by
    ext k; split_ifs <;> ring
  rw [hdiff_fun] at hdiff
  rw [hdiff.tsum_eq]
  congr 1
  have hsum_sub : ∑ k ∈ Finset.range j.toNat, a k = ∑ k ∈ Finset.range (j - r).toNat, a k := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_).symm
    have hk_lt : (k : ℤ) < j := by rw [Finset.mem_range] at hk; omega
    have hk_ge : j - r ≤ (k : ℤ) := by rw [Finset.mem_range] at hnot; omega
    set d : ℕ := ((k : ℤ) + r - j).toNat
    have hd : (d : ℤ) = (k : ℤ) + r - j := Int.toNat_of_nonneg (by omega)
    have hdr : d < r := by omega
    have hcast_d : (d : ℝ) = (k : ℝ) + r - j := by exact_mod_cast hd
    simp only [a]
    rw [← hcast_d, descPochhammer_eval_natCast_of_lt hdr, mul_zero, mul_zero]
  rw [hsum_sub, ← Finset.mul_sum]

/-- Exact polynomial raw-moment identity when `j ≤ r` (`n > 0`): the exponential remainder sum
vanishes identically, including at `r = 0`. -/
theorem szaszOp_monomial_of_le {n : ℝ} (hn : 0 < n) {j : ℤ} {r : ℕ}
    (hjr : j ≤ (r : ℤ)) (x : ℝ) :
    szaszOp n j (fun t ↦ t ^ r) x =
      ∑ k ∈ Finset.range (r + 1),
        (1 / n ^ k) * (r.choose k : ℝ) *
          (descPochhammer ℝ k).eval ((r : ℝ) - j) * x ^ (r - k) := by
  rcases r with _ | r
  · simp [szaszOp_monomial_zero hn j x]
  · have hzero : (j - ((r + 1 : ℕ) : ℤ)).toNat = 0 := by omega
    rw [szaszOp_monomial hn j (Nat.succ_pos r) x, hzero, Finset.range_zero, Finset.sum_empty,
      mul_zero, sub_zero]

/-- Differential-operator raw-moment identity: expresses `(S_{n,j} e_r)(x)` in terms of
`diffOp2Pow j k (fun t ↦ t ^ r) x` with weights `1 / (n ^ k * k!)` (`n > 0`, `1 ≤ r`, `x ≠ 0`). -/
theorem szaszOp_monomial_eq_sum_diffOp2Pow {n : ℝ} (hn : 0 < n) (j : ℤ) {r : ℕ}
    (hr : 1 ≤ r) {x : ℝ} (hx : x ≠ 0) :
    szaszOp n j (fun t ↦ t ^ r) x =
      (∑ k ∈ Finset.range (r + 1),
        (1 / (n ^ k * (k ! : ℝ))) * diffOp2Pow j k (fun t ↦ t ^ r) x) -
        n ^ (-(r : ℤ)) * Real.exp (-n * x) *
          ∑ k ∈ Finset.range (j - r).toNat,
            ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j) := by
  rw [szaszOp_monomial hn j hr x]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [diffOp2Pow_monomial hx, descPochhammer_eval_eq_choose_mul_factorial,
    show (r : ℤ) - k = ((r - k : ℕ) : ℤ) by omega, zpow_natCast]
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hk_ne]

/-- Exact differential-operator raw-moment identity for `j ≤ r` (`n > 0`, `x ≠ 0`) without an
exponential remainder term. -/
theorem szaszOp_monomial_eq_sum_diffOp2Pow_of_le {n : ℝ} (hn : 0 < n) {j : ℤ} {r : ℕ}
    (hjr : j ≤ (r : ℤ)) {x : ℝ} (hx : x ≠ 0) :
    szaszOp n j (fun t ↦ t ^ r) x =
      ∑ k ∈ Finset.range (r + 1),
        (1 / (n ^ k * (k ! : ℝ))) * diffOp2Pow j k (fun t ↦ t ^ r) x := by
  rcases r with _ | r
  · simp [szaszOp_monomial_zero hn j x]
  · have hzero : (j - ((r + 1 : ℕ) : ℤ)).toNat = 0 := by omega
    rw [szaszOp_monomial_eq_sum_diffOp2Pow hn j (Nat.succ_pos r) hx, hzero, Finset.range_zero,
      Finset.sum_empty, mul_zero, sub_zero]

/-- Explicit counterexample showing that omitting `k!` in `1 / (n^k * k!)` fails at
`n = 1, j = 0, r = 2, x = 1`, where `(S_{1,0} e_2)(1) = 7` while the unfactored sum gives `9`. -/
theorem not_szaszOp_monomial_eq_sum_without_factorial :
    szaszOp 1 0 (fun t : ℝ ↦ t ^ 2) 1 = 7 ∧
      (∑ k ∈ Finset.range 3,
        (1 : ℝ) ^ (-(k : ℤ)) * diffOp2Pow 0 k (fun t : ℝ ↦ t ^ 2) 1) -
        (1 : ℝ) ^ (-(2 : ℤ)) * Real.exp (-1 * 1) *
          ∑ k ∈ Finset.range ((0 : ℤ) - 2).toNat,
            ((1 * 1 : ℝ) ^ k / (k ! : ℝ)) * (descPochhammer ℝ 2).eval ((k : ℝ) + 2 - 0) = 9 ∧
      ¬ (∀ (n : ℝ), 0 < n → ∀ (j : ℤ) (r : ℕ), 1 ≤ r → ∀ (x : ℝ), 0 < x →
        szaszOp n j (fun t ↦ t ^ r) x =
          (∑ k ∈ Finset.range (r + 1),
            n ^ (-(k : ℤ)) * diffOp2Pow j k (fun t ↦ t ^ r) x) -
            n ^ (-(r : ℤ)) * Real.exp (-n * x) *
              ∑ k ∈ Finset.range (j - r).toNat,
                ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j)) := by
  have hlhs : szaszOp 1 0 (fun t : ℝ ↦ t ^ 2) 1 = 7 := by
    rw [szaszOp_monomial_of_le zero_lt_one (by omega : (0 : ℤ) ≤ 2) 1]
    simp [Finset.sum_range_succ, descPochhammer_succ_eval]
    norm_num
  have hrhs :
      (∑ k ∈ Finset.range 3,
        (1 : ℝ) ^ (-(k : ℤ)) * diffOp2Pow 0 k (fun t : ℝ ↦ t ^ 2) 1) -
        (1 : ℝ) ^ (-(2 : ℤ)) * Real.exp (-1 * 1) *
          ∑ k ∈ Finset.range ((0 : ℤ) - 2).toNat,
            ((1 * 1 : ℝ) ^ k / (k ! : ℝ)) * (descPochhammer ℝ 2).eval ((k : ℝ) + 2 - 0) = 9 := by
    rw [show ((0 : ℤ) - 2).toNat = 0 by omega, Finset.range_zero, Finset.sum_empty, mul_zero,
      sub_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [diffOp2Pow_monomial one_ne_zero, descPochhammer_succ_eval]
    norm_num
  refine ⟨hlhs, hrhs, fun h ↦ ?_⟩
  have hbad := h 1 zero_lt_one 0 2 (by omega) 1 zero_lt_one
  rw [hlhs] at hbad
  norm_num at hbad hrhs
  linarith

/-- Specialization of `szaszOp_monomial_of_le` to `r = j.toNat`, recovering preservation of the
monomial `e_j(t) = t^j` for `1 ≤ j` and `n > 0`. -/
theorem szaszOp_monomial_self_eq {n : ℝ} (hn : 0 < n) {j : ℤ} (hj : 1 ≤ j) (x : ℝ) :
    szaszOp n j (fun t ↦ t ^ j.toNat) x = x ^ j.toNat := by
  have hj0 : 0 ≤ j := by omega
  have hj_le : j ≤ (j.toNat : ℤ) := by omega
  rw [szaszOp_monomial_of_le hn hj_le x, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    have hcast : (j.toNat : ℝ) - j = 0 := by
      have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
      exact_mod_cast sub_eq_zero.mpr this
    rw [hcast, descPochhammer_ne_zero_eval_zero ℝ hk0]
    ring
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos j.toNat)) hnot

/-- Polynomial-form raw-moment asymptotic discrepancy for all `x : ℝ`:
`(S_{n,j} e_r)(x) - ∑ k ≤ r, (1 / n^k) * C(r, k) * (r - j)_{(k)} * x^(r - k)` is
`O(n^(j - 1 - 2r) * exp (-n * x))` as `n → ∞`. -/
theorem szaszOp_monomial_poly_asymptotic (j : ℤ) (r : ℕ) (x : ℝ) :
    (fun n : ℝ ↦ szaszOp n j (fun t ↦ t ^ r) x -
      ∑ k ∈ Finset.range (r + 1),
        (1 / n ^ k) * (r.choose k : ℝ) *
          (descPochhammer ℝ k).eval ((r : ℝ) - j) * x ^ (r - k)) =O[atTop]
      fun n : ℝ ↦ n ^ (j - 1 - 2 * (r : ℤ)) * Real.exp (-n * x) := by
  rcases r with _ | r
  · refine (isBigO_iff.mpr ⟨0, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩)
    simp only [pow_zero]
    rw [szaszOp_monomial_zero (by linarith) j x]
    simp
  · set C : ℝ := ∑ k ∈ Finset.range (j - (r + 1 : ℕ)).toNat,
      (|x| ^ k / (k ! : ℝ)) * |(descPochhammer ℝ (r + 1)).eval ((k : ℝ) + (r + 1 : ℕ) - j)|
    refine isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : 0 < n := by linarith
    rw [szaszOp_monomial hn_pos j (Nat.succ_pos r) x, sub_sub_cancel_left]
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
      abs_of_pos (zpow_pos hn_pos _), abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos hn_pos _), abs_of_pos (Real.exp_pos _)]
    have hsum_le :
        |∑ k ∈ Finset.range (j - (r + 1 : ℕ)).toNat,
            ((n * x) ^ k / (k ! : ℝ)) *
              (descPochhammer ℝ (r + 1)).eval ((k : ℝ) + (r + 1 : ℕ) - j)| ≤
          n ^ (j - 1 - ((r + 1 : ℕ) : ℤ)) * C := by
      calc
        |∑ k ∈ Finset.range (j - (r + 1 : ℕ)).toNat,
            ((n * x) ^ k / (k ! : ℝ)) *
              (descPochhammer ℝ (r + 1)).eval ((k : ℝ) + (r + 1 : ℕ) - j)|
          ≤ ∑ k ∈ Finset.range (j - (r + 1 : ℕ)).toNat,
              |((n * x) ^ k / (k ! : ℝ)) *
                (descPochhammer ℝ (r + 1)).eval ((k : ℝ) + (r + 1 : ℕ) - j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (j - (r + 1 : ℕ)).toNat,
              n ^ (k : ℤ) * ((|x| ^ k / (k ! : ℝ)) *
                |(descPochhammer ℝ (r + 1)).eval ((k : ℝ) + (r + 1 : ℕ) - j)|) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos hn_pos,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k !)), zpow_natCast]
            ring
        _ ≤ ∑ k ∈ Finset.range (j - (r + 1 : ℕ)).toNat,
              n ^ (j - 1 - ((r + 1 : ℕ) : ℤ)) * ((|x| ^ k / (k ! : ℝ)) *
                |(descPochhammer ℝ (r + 1)).eval ((k : ℝ) + (r + 1 : ℕ) - j)|) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : (k : ℤ) ≤ j - 1 - ((r + 1 : ℕ) : ℤ) := by
              rw [Finset.mem_range] at hk; omega
            gcongr
        _ = n ^ (j - 1 - ((r + 1 : ℕ) : ℤ)) * C := (Finset.mul_sum _ _ _).symm
    have hexp_pow :
        n ^ (-((r + 1 : ℕ) : ℤ)) * n ^ (j - 1 - ((r + 1 : ℕ) : ℤ)) =
          n ^ (j - 1 - 2 * ((r + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hn_pos.ne']
      congr 1; omega
    calc
      n ^ (-((r + 1 : ℕ) : ℤ)) * Real.exp (-n * x) *
          |∑ k ∈ Finset.range (j - (r + 1 : ℕ)).toNat,
            ((n * x) ^ k / (k ! : ℝ)) *
              (descPochhammer ℝ (r + 1)).eval ((k : ℝ) + (r + 1 : ℕ) - j)|
        ≤ n ^ (-((r + 1 : ℕ) : ℤ)) * Real.exp (-n * x) *
            (n ^ (j - 1 - ((r + 1 : ℕ) : ℤ)) * C) := by gcongr
      _ = C * (n ^ (j - 1 - 2 * ((r + 1 : ℕ) : ℤ)) * Real.exp (-n * x)) := by
          rw [← hexp_pow]; ring

/-- Differential-operator asymptotic relation for raw moments at `x > 0` and `r : ℕ`:
`(S_{n,j} e_r)(x) = ∑ k ≤ r, (1 / (n^k k!)) * (D_j^{2k} e_r)(x) + O(n^(j - 1 - 2r) * exp (-n * x))`
as `n → ∞`. -/
theorem szaszOp_monomial_asymptotic (j : ℤ) (r : ℕ) {x : ℝ} (hx : 0 < x) :
    (fun n : ℝ ↦ szaszOp n j (fun t ↦ t ^ r) x -
      ∑ k ∈ Finset.range (r + 1),
        (1 / (n ^ k * (k ! : ℝ))) * diffOp2Pow j k (fun t ↦ t ^ r) x) =O[atTop]
      fun n : ℝ ↦ n ^ (j - 1 - 2 * (r : ℤ)) * Real.exp (-n * x) := by
  have heq :
      (fun n : ℝ ↦ szaszOp n j (fun t ↦ t ^ r) x -
        ∑ k ∈ Finset.range (r + 1),
          (1 / (n ^ k * (k ! : ℝ))) * diffOp2Pow j k (fun t ↦ t ^ r) x) =
      (fun n : ℝ ↦ szaszOp n j (fun t ↦ t ^ r) x -
        ∑ k ∈ Finset.range (r + 1),
          (1 / n ^ k) * (r.choose k : ℝ) *
            (descPochhammer ℝ k).eval ((r : ℝ) - j) * x ^ (r - k)) := by
    ext n
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [diffOp2Pow_monomial hx.ne', descPochhammer_eval_eq_choose_mul_factorial,
      show (r : ℤ) - k = ((r - k : ℕ) : ℤ) by omega, zpow_natCast]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hk_ne]
  rw [heq]
  exact szaszOp_monomial_poly_asymptotic j r x

end RawMoments

/-! ### 2. Central Moments (`prop-central-moments` and Remarks 9–11) -/

section CentralMoments

/-- Main polynomial part $M_{n,j,s,1}(x)$ of the `s`-th central moment `(S_{n,j} ψ_x^s)(x)`. -/
noncomputable def centralMomentMain (n : ℝ) (j : ℤ) (s : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (s / 2 + 1),
    (x ^ k / ((k ! : ℝ) * n ^ (s - k))) *
      (descPochhammer ℝ (2 * k)).eval (s : ℝ) *
      (descPochhammer ℝ (s - 2 * k)).eval ((s : ℝ) - k - j)

/-- Unfolding identity for `centralMomentMain`. -/
lemma centralMomentMain_def (n : ℝ) (j : ℤ) (s : ℕ) (x : ℝ) :
    centralMomentMain n j s x =
      ∑ k ∈ Finset.range (s / 2 + 1),
        (x ^ k / ((k ! : ℝ) * n ^ (s - k))) *
          (descPochhammer ℝ (2 * k)).eval (s : ℝ) *
          (descPochhammer ℝ (s - 2 * k)).eval ((s : ℝ) - k - j) :=
  rfl

/-- Zeroth-order main central moment: `centralMomentMain n j 0 x = 1`. -/
@[simp, grind =]
lemma centralMomentMain_zero (n : ℝ) (j : ℤ) (x : ℝ) :
    centralMomentMain n j 0 x = 1 := by
  simp [centralMomentMain_def]

/-- First-order main central moment: `centralMomentMain n j 1 x = (1 - j) / n`. -/
lemma centralMomentMain_one (n : ℝ) (j : ℤ) (x : ℝ) :
    centralMomentMain n j 1 x = (1 - (j : ℝ)) / n := by
  simp [centralMomentMain_def]
  ring

/-- Second-order main central moment:
`centralMomentMain n j 2 x = 2 * x / n + (j - 1) * (j - 2) / n ^ 2`. -/
lemma centralMomentMain_two (n : ℝ) (j : ℤ) (x : ℝ) :
    centralMomentMain n j 2 x = 2 * x / n + ((j : ℝ) - 1) * ((j : ℝ) - 2) / n ^ 2 := by
  rw [centralMomentMain_def, show 2 / 2 + 1 = 2 by norm_num, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, sub_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul,
    Nat.mul_zero, descPochhammer_zero, eval_one, Nat.cast_ofNat, mul_one,
    descPochhammer_succ_eval, descPochhammer_one, eval_X, Nat.sub_zero, pow_one,
    Nat.factorial_one, Nat.sub_self]
  ring

/-- Remainder term $M_{n,j,s,2}(x)$ of the `s`-th central moment `(S_{n,j} ψ_x^s)(x)`. -/
noncomputable def centralMomentRem (n : ℝ) (j : ℤ) (s : ℕ) (x : ℝ) : ℝ :=
  -Real.exp (-n * x) *
    ∑ r ∈ Finset.Ico 1 (s + 1),
      (s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
        ∑ k ∈ Finset.range (j - r).toNat,
          ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j)

/-- Unfolding identity for `centralMomentRem`. -/
lemma centralMomentRem_def (n : ℝ) (j : ℤ) (s : ℕ) (x : ℝ) :
    centralMomentRem n j s x =
      -Real.exp (-n * x) *
        ∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
            ∑ k ∈ Finset.range (j - r).toNat,
              ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j) :=
  rfl

/-- Zeroth-order remainder central moment vanishes: `centralMomentRem n j 0 x = 0`. -/
@[simp, grind =]
lemma centralMomentRem_zero (n : ℝ) (j : ℤ) (x : ℝ) :
    centralMomentRem n j 0 x = 0 := by
  simp [centralMomentRem_def]

/-- Vanishing of `centralMomentRem` when `j ≤ 1`. -/
@[simp, grind =]
lemma centralMomentRem_of_le_one (n : ℝ) {j : ℤ} (hj : j ≤ 1) (s : ℕ) (x : ℝ) :
    centralMomentRem n j s x = 0 := by
  rw [centralMomentRem_def]
  have hsum :
      ∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
            ∑ k ∈ Finset.range (j - r).toNat,
              ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hto : (j - r).toNat = 0 := by omega
    simp [hto]
  rw [hsum, mul_zero]

private lemma memExpGrowthClass_fun_sum {A : ℝ} (hA : 0 ≤ A) {ι : Type*} (u : Finset ι)
    (F : ι → ℝ → ℝ) (hF : ∀ i ∈ u, MemExpGrowthClass A (F i)) :
    MemExpGrowthClass A (fun t ↦ ∑ i ∈ u, F i t) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using MemExpGrowthClass.zero hA
  | insert a u ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a u, F i t) = F a + fun t ↦ ∑ i ∈ u, F i t := by
      ext t
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hF a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma szaszOp_fun_sum {n A : ℝ} (hA : 0 ≤ A) (hAn : A < n) (j : ℤ) {ι : Type*}
    (u : Finset ι) (F : ι → ℝ → ℝ) (hF : ∀ i ∈ u, MemExpGrowthClass A (F i)) (x : ℝ) :
    szaszOp n j (fun t ↦ ∑ i ∈ u, F i t) x = ∑ i ∈ u, szaszOp n j (F i) x := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact szaszOp_const (lt_of_le_of_lt hA hAn) j 0 x
  | insert a u ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a u, F i t) = F a + fun t ↦ ∑ i ∈ u, F i t := by
      ext t
      simp [Finset.sum_insert ha]
    rw [hsum, szaszOp_add hAn j (hF a (Finset.mem_insert_self a u))
      (memExpGrowthClass_fun_sum hA u F fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Zeroth-order central moment of `szaszOp`: $(S_{n,j} \psi_x^0)(x) = 1$ for `n > 0`. -/
theorem szaszOp_centralMoment_zero {n : ℝ} (hn : 0 < n) (j : ℤ) (x : ℝ) :
    szaszOp n j (fun t ↦ (t - x) ^ 0) x = 1 := by
  simp only [pow_zero]
  exact szaszOp_monomial_zero hn j x

/-- Decomposition of the `s`-th central moment `(S_{n,j} ψ_x^s)(x)` into its polynomial main
part `centralMomentMain n j s x` and exponential remainder `centralMomentRem n j s x` for
`n > 0`, `j : ℤ`, `s : ℕ`, and `x : ℝ`. -/
theorem szaszOp_centralMoment {n : ℝ} (hn : 0 < n) (j : ℤ) (s : ℕ) (x : ℝ) :
    szaszOp n j (fun t ↦ (t - x) ^ s) x =
      centralMomentMain n j s x + centralMomentRem n j s x := by
  have hexp : (fun t : ℝ ↦ (t - x) ^ s) =
      fun t ↦ ∑ r ∈ Finset.range (s + 1), ((s.choose r : ℝ) * (-x) ^ (s - r)) * t ^ r := by
    ext t
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hexp]
  have hmem : ∀ r ∈ Finset.range (s + 1),
      MemExpGrowthClass (n / 2) (fun t : ℝ ↦ ((s.choose r : ℝ) * (-x) ^ (s - r)) * t ^ r) :=
    fun r _ ↦ (MemExpGrowthClass.pow (half_pos hn) r).smul _
  rw [szaszOp_fun_sum (half_pos hn).le (half_lt_self hn) j _ _ hmem x]
  have hsmul : ∀ r : ℕ,
      szaszOp n j (fun t : ℝ ↦ ((s.choose r : ℝ) * (-x) ^ (s - r)) * t ^ r) x =
        (s.choose r : ℝ) * (-x) ^ (s - r) * szaszOp n j (fun t : ℝ ↦ t ^ r) x :=
    fun r ↦ szaszOp_smul n j _ (fun t : ℝ ↦ t ^ r) x
  simp_rw [hsmul]
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos s)]
  have hr0 : (s.choose 0 : ℝ) * (-x) ^ (s - 0) * szaszOp n j (fun t : ℝ ↦ t ^ 0) x =
      (s.choose 0 : ℝ) * (-x) ^ (s - 0) *
        ∑ m ∈ Finset.range (0 + 1),
          ((0 : ℕ).choose m : ℝ) * (descPochhammer ℝ m).eval (((0 : ℕ) : ℝ) - j) *
            (n⁻¹) ^ m * x ^ (0 - m) := by
    simp [szaszOp_monomial_zero hn j x]
  have htail :
      ∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * (-x) ^ (s - r) * szaszOp n j (fun t : ℝ ↦ t ^ r) x =
        (∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * (-x) ^ (s - r) *
            ∑ m ∈ Finset.range (r + 1),
              (r.choose m : ℝ) * (descPochhammer ℝ m).eval ((r : ℝ) - j) *
                (n⁻¹) ^ m * x ^ (r - m)) +
          centralMomentRem n j s x := by
    have hterm : ∀ r ∈ Finset.Ico 1 (s + 1),
        (s.choose r : ℝ) * (-x) ^ (s - r) * szaszOp n j (fun t : ℝ ↦ t ^ r) x =
          (s.choose r : ℝ) * (-x) ^ (s - r) *
            (∑ m ∈ Finset.range (r + 1),
              (r.choose m : ℝ) * (descPochhammer ℝ m).eval ((r : ℝ) - j) *
                (n⁻¹) ^ m * x ^ (r - m)) -
          Real.exp (-n * x) *
            ((s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
              ∑ k ∈ Finset.range (j - r).toNat,
                ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      rw [szaszOp_monomial hn j hr1 x]
      have hpoly :
          (∑ k ∈ Finset.range (r + 1),
            (1 / n ^ k) * (r.choose k : ℝ) * (descPochhammer ℝ k).eval ((r : ℝ) - j) *
              x ^ (r - k)) =
            ∑ m ∈ Finset.range (r + 1),
              (r.choose m : ℝ) * (descPochhammer ℝ m).eval ((r : ℝ) - j) *
                (n⁻¹) ^ m * x ^ (r - m) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [one_div, inv_pow]
        ring
      rw [hpoly]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, centralMomentRem_def]
    ring
  have hcombine :
      (s.choose 0 : ℝ) * (-x) ^ (s - 0) *
          ∑ m ∈ Finset.range (0 + 1),
            ((0 : ℕ).choose m : ℝ) * (descPochhammer ℝ m).eval (((0 : ℕ) : ℝ) - j) *
              (n⁻¹) ^ m * x ^ (0 - m) +
        ∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * (-x) ^ (s - r) *
            ∑ m ∈ Finset.range (r + 1),
              (r.choose m : ℝ) * (descPochhammer ℝ m).eval ((r : ℝ) - j) *
                (n⁻¹) ^ m * x ^ (r - m) =
        ∑ r ∈ Finset.range (s + 1),
          (s.choose r : ℝ) * (-x) ^ (s - r) *
            ∑ m ∈ Finset.range (r + 1),
              (r.choose m : ℝ) * (descPochhammer ℝ m).eval ((r : ℝ) - j) *
                (n⁻¹) ^ m * x ^ (r - m) := by
    conv_rhs => rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos s)]
  rw [hr0, htail, ← add_assoc, hcombine,
    centralMomentMain_poly_identity (R := ℝ) s (j : ℝ) x n⁻¹]
  congr 1
  rw [centralMomentMain_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- Lower-index truncation of `centralMomentMain n j s x` when `j ≤ s ≤ 2 * j - 1`: all terms
with `k ≤ s - j` vanish, so the sum starts at `k = s - j.toNat + 1`. -/
theorem centralMomentMain_of_le_lt (n : ℝ) {j : ℤ} {s : ℕ} (hjs : j ≤ s)
    (hsj : (s : ℤ) ≤ 2 * j - 1) (x : ℝ) :
    centralMomentMain n j s x =
      ∑ k ∈ Finset.Ico (s - j.toNat + 1) (s / 2 + 1),
        (x ^ k / ((k ! : ℝ) * n ^ (s - k))) *
          (descPochhammer ℝ (2 * k)).eval (s : ℝ) *
          (descPochhammer ℝ (s - 2 * k)).eval ((s : ℝ) - k - j) := by
  have hj : 0 ≤ j := by omega
  rw [centralMomentMain_def]
  have hsub : s - j.toNat + 1 ≤ s / 2 + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hsub]
  have hzero :
      ∑ k ∈ Finset.range (s - j.toNat + 1),
        (x ^ k / ((k ! : ℝ) * n ^ (s - k))) *
          (descPochhammer ℝ (2 * k)).eval (s : ℝ) *
          (descPochhammer ℝ (s - 2 * k)).eval ((s : ℝ) - k - j) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ s - j.toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hj_cast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
    set d : ℕ := s - k - j.toNat
    have hd_cast : (d : ℝ) = (s : ℝ) - k - j := by
      have hd_int : (d : ℤ) = (s : ℤ) - k - j := by omega
      exact_mod_cast hd_int
    have hd_lt : d < s - 2 * k := by omega
    rw [← hd_cast, descPochhammer_eval_natCast_of_lt hd_lt, mul_zero]
  rw [hzero, zero_add]

/-- Exact vanishing of the main polynomial central moment when `s = 2 * j - 1`:
`centralMomentMain n j s x = 0`. -/
theorem centralMomentMain_two_mul_sub_one (n : ℝ) {j : ℤ} {s : ℕ}
    (hs : (s : ℤ) = 2 * j - 1) (x : ℝ) :
    centralMomentMain n j s x = 0 := by
  have hjs : j ≤ s := by omega
  have hsj : (s : ℤ) ≤ 2 * j - 1 := by omega
  rw [centralMomentMain_of_le_lt n hjs hsj x]
  have hle : s / 2 + 1 ≤ s - j.toNat + 1 := by omega
  rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]

/-- Lower-index truncation of `centralMomentMain n j s x` when `0 ≤ j` and `2 * j ≤ s`: all terms
with `k < j` vanish, so the sum starts at `k = j.toNat`. -/
theorem centralMomentMain_of_two_mul_le (n : ℝ) {j : ℤ} (hj : 0 ≤ j) {s : ℕ}
    (hjs : 2 * j ≤ s) (x : ℝ) :
    centralMomentMain n j s x =
      ∑ k ∈ Finset.Ico j.toNat (s / 2 + 1),
        (x ^ k / ((k ! : ℝ) * n ^ (s - k))) *
          (descPochhammer ℝ (2 * k)).eval (s : ℝ) *
          (descPochhammer ℝ (s - 2 * k)).eval ((s : ℝ) - k - j) := by
  rw [centralMomentMain_def]
  have hle : j.toNat ≤ s / 2 + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  have hzero :
      ∑ k ∈ Finset.range j.toNat,
        (x ^ k / ((k ! : ℝ) * n ^ (s - k))) *
          (descPochhammer ℝ (2 * k)).eval (s : ℝ) *
          (descPochhammer ℝ (s - 2 * k)).eval ((s : ℝ) - k - j) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < j.toNat := Finset.mem_range.mp hk
    have hj_cast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
    set d : ℕ := s - k - j.toNat
    have hd_cast : (d : ℝ) = (s : ℝ) - k - j := by
      have hd_int : (d : ℤ) = (s : ℤ) - k - j := by omega
      exact_mod_cast hd_int
    have hd_lt : d < s - 2 * k := by omega
    rw [← hd_cast, descPochhammer_eval_natCast_of_lt hd_lt, mul_zero]
  rw [hzero, zero_add]

/-- Vanishing of the central-moment exponential remainder whenever `j ≤ 1`:
`centralMomentRem n j s x = 0`. -/
theorem centralMomentRem_eq_zero_of_le (n : ℝ) {j : ℤ} (hj : j ≤ 1) (s : ℕ) (x : ℝ) :
    centralMomentRem n j s x = 0 :=
  centralMomentRem_of_le_one n hj s x

private lemma descPochhammer_eval_reflect (r : ℕ) (a : ℝ) :
    (descPochhammer ℝ r).eval a =
      (-1 : ℝ) ^ r * (descPochhammer ℝ r).eval ((r : ℝ) - 1 - a) := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    rw [descPochhammer_succ_eval, ih a, descPochhammer_succ_left, eval_mul, eval_X, eval_comp,
      eval_sub, eval_X, eval_one]
    have heq : ((r + 1 : ℕ) : ℝ) - 1 - a - 1 = (r : ℝ) - 1 - a := by push_cast; ring
    rw [heq, pow_succ]
    push_cast
    ring

private noncomputable def centralMomentRemKernel (s : ℕ) (j : ℤ) (t : ℝ) : ℝ :=
  Real.exp (-t) *
    ∑ r ∈ Finset.Ico 1 (s + 1),
      (s.choose r : ℝ) * t ^ (s - r) *
        ∑ k ∈ Finset.range (j - r).toNat,
          (t ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)

private lemma centralMomentRemKernel_nonneg (s : ℕ) (j : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ centralMomentRemKernel s j t := by
  rw [centralMomentRemKernel]
  refine mul_nonneg (Real.exp_pos (-t)).le (Finset.sum_nonneg fun r hr ↦ ?_)
  have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht _))
    (Finset.sum_nonneg fun k hk ↦ ?_)
  have hkj : k < (j - r).toNat := Finset.mem_range.mp hk
  set m : ℕ := ((j : ℤ) - 1 - k).toNat
  have hm_cast : (m : ℝ) = (j : ℝ) - 1 - k := by
    have hm_int : (m : ℤ) = (j : ℤ) - 1 - k := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hm_int
  rw [← hm_cast, descPochhammer_eval_eq_descFactorial]
  positivity

/-- Exact sign-stripped formula for `centralMomentRem n j s x`:
`-(-1)^s * centralMomentRem n j s x = exp (-n * x) * ∑ r = 1..s, C(s, r) * x^(s - r) * n^(-r) *
  ∑ k < (j - r).toNat, ((n * x)^k / k!) * (j - 1 - k)_{(r)}`. -/
theorem neg_one_pow_mul_centralMomentRem_eq (n : ℝ) (j : ℤ) (s : ℕ) (x : ℝ) :
    -(-1 : ℝ) ^ s * centralMomentRem n j s x =
      Real.exp (-n * x) *
        ∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * x ^ (s - r) * n ^ (-(r : ℤ)) *
            ∑ k ∈ Finset.range (j - r).toNat,
              ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k) := by
  rw [centralMomentRem_def]
  have hpull :
      -(-1 : ℝ) ^ s * (-Real.exp (-n * x) *
          ∑ r ∈ Finset.Ico 1 (s + 1),
            (s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
              ∑ k ∈ Finset.range (j - r).toNat,
                ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j)) =
        Real.exp (-n * x) *
          ∑ r ∈ Finset.Ico 1 (s + 1),
            (-1 : ℝ) ^ s * ((s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
              ∑ k ∈ Finset.range (j - r).toNat,
                ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j)) := by
    rw [show -(-1 : ℝ) ^ s * (-Real.exp (-n * x) *
        ∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
            ∑ k ∈ Finset.range (j - r).toNat,
              ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j)) =
        Real.exp (-n * x) * ((-1 : ℝ) ^ s *
          ∑ r ∈ Finset.Ico 1 (s + 1),
            (s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
              ∑ k ∈ Finset.range (j - r).toNat,
                ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j)) by ring,
      Finset.mul_sum]
  rw [hpull]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2
  have hinner :
      ∑ k ∈ Finset.range (j - r).toNat,
          ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j) =
        (-1 : ℝ) ^ r *
          ∑ k ∈ Finset.range (j - r).toNat,
            ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [descPochhammer_eval_reflect r ((k : ℝ) + r - j),
      show (r : ℝ) - 1 - ((k : ℝ) + r - j) = (j : ℝ) - 1 - k by ring]
    ring
  rw [hinner, neg_eq_neg_one_mul x, mul_pow]
  have hsign : (-1 : ℝ) ^ s * (-1 : ℝ) ^ (s - r) * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add, ← pow_add, show s + (s - r) + r = 2 * s by omega, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ s * ((s.choose r : ℝ) * ((-1 : ℝ) ^ (s - r) * x ^ (s - r)) * n ^ (-(r : ℤ)) *
        ((-1 : ℝ) ^ r * ∑ k ∈ Finset.range (j - r).toNat,
          ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)))
      = ((-1 : ℝ) ^ s * (-1 : ℝ) ^ (s - r) * (-1 : ℝ) ^ r) *
          ((s.choose r : ℝ) * x ^ (s - r) * n ^ (-(r : ℤ)) *
            ∑ k ∈ Finset.range (j - r).toNat,
              ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)) := by ring
    _ = (s.choose r : ℝ) * x ^ (s - r) * n ^ (-(r : ℤ)) *
          ∑ k ∈ Finset.range (j - r).toNat,
            ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k) := by
        rw [hsign, one_mul]

private lemma neg_one_pow_mul_centralMomentRem_eq_kernel_div {n : ℝ} (hn : 0 < n) (j : ℤ)
    (s : ℕ) (x : ℝ) :
    -(-1 : ℝ) ^ s * centralMomentRem n j s x = centralMomentRemKernel s j (n * x) / n ^ s := by
  rw [neg_one_pow_mul_centralMomentRem_eq, centralMomentRemKernel, mul_div_assoc,
    Finset.sum_div, show -(n * x) = -n * x by ring]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2
  have hn_ne : n ≠ 0 := hn.ne'
  rw [zpow_neg, zpow_natCast, mul_pow]
  have hpow_n : n ^ (s - r) * n ^ r = n ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hrs]
  field_simp [hn_ne]
  rw [← hpow_n]
  ring

/-- Sign property `-(-1)^s * centralMomentRem n j s x ≥ 0` for all `n > 0`, `x ≥ 0`, `j : ℤ`,
and `s : ℕ`. -/
theorem centralMomentRem_sign {n : ℝ} (hn : 0 < n) (j : ℤ) (s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ -(-1 : ℝ) ^ s * centralMomentRem n j s x := by
  rw [neg_one_pow_mul_centralMomentRem_eq_kernel_div hn j s x]
  exact div_nonneg (centralMomentRemKernel_nonneg s j (mul_nonneg hn.le hx))
    (pow_nonneg hn.le s)

/-- Uniform constant $K_{s,j}$ bounding the remainder central moment, defined as the supremum over
`t ≥ 0` of `exp (-t) * ∑ r = 1..s, C(s, r) * t^(s - r) * ∑ k < (j - r).toNat, (t^k / k!) *
(j - 1 - k)_{(r)}`. -/
noncomputable def centralMomentRemBound (s : ℕ) (j : ℤ) : ℝ :=
  sSup ((fun t : ℝ ↦ Real.exp (-t) *
    ∑ r ∈ Finset.Ico 1 (s + 1),
      (s.choose r : ℝ) * t ^ (s - r) *
        ∑ k ∈ Finset.range (j - r).toNat,
          (t ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)) '' Set.Ici 0)

/-- Unfolding identity for `centralMomentRemBound`. -/
lemma centralMomentRemBound_def (s : ℕ) (j : ℤ) :
    centralMomentRemBound s j =
      sSup ((fun t : ℝ ↦ Real.exp (-t) *
        ∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * t ^ (s - r) *
            ∑ k ∈ Finset.range (j - r).toNat,
              (t ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)) '' Set.Ici 0) :=
  rfl

/-- At `s = 0`, `centralMomentRemBound 0 j = 0`. -/
@[simp, grind =]
lemma centralMomentRemBound_zero (j : ℤ) : centralMomentRemBound 0 j = 0 := by
  rw [centralMomentRemBound_def]
  have himg : ((fun t : ℝ ↦ Real.exp (-t) *
      ∑ r ∈ Finset.Ico 1 (0 + 1),
        ((0 : ℕ).choose r : ℝ) * t ^ (0 - r) *
          ∑ k ∈ Finset.range (j - r).toNat,
            (t ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)) '' Set.Ici 0) =
      {0} := by
    ext y
    simp only [Finset.Ico_eq_empty_of_le (by omega : 0 + 1 ≤ 1), Finset.sum_empty, mul_zero,
      Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, le_rfl, rfl⟩
  rw [himg, csSup_singleton]

/-- Vanishing of `centralMomentRemBound s j` when `j ≤ 1`. -/
@[simp, grind =]
lemma centralMomentRemBound_of_le_one (s : ℕ) {j : ℤ} (hj : j ≤ 1) :
    centralMomentRemBound s j = 0 := by
  rw [centralMomentRemBound_def]
  have hzero : ∀ t : ℝ, centralMomentRemKernel s j t = 0 := fun t ↦ by
    rw [centralMomentRemKernel]
    have hsum :
        ∑ r ∈ Finset.Ico 1 (s + 1),
            (s.choose r : ℝ) * t ^ (s - r) *
              ∑ k ∈ Finset.range (j - r).toNat,
                (t ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hto : (j - r).toNat = 0 := by omega
      simp [hto]
    rw [hsum, mul_zero]
  have himg : ((fun t : ℝ ↦ Real.exp (-t) *
      ∑ r ∈ Finset.Ico 1 (s + 1),
        (s.choose r : ℝ) * t ^ (s - r) *
          ∑ k ∈ Finset.range (j - r).toNat,
            (t ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)) '' Set.Ici 0) =
      {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, _, rfl⟩; exact hzero t
    · rintro rfl; exact ⟨0, le_rfl, hzero 0⟩
  rw [himg, csSup_singleton]

private lemma centralMomentRemKernel_bddAbove (s : ℕ) (j : ℤ) :
    BddAbove (centralMomentRemKernel s j '' Set.Ici 0) := by
  refine ⟨∑ r ∈ Finset.Ico 1 (s + 1), (s.choose r : ℝ) *
      ∑ k ∈ Finset.range (j - r).toNat,
        (((s - r + k)! : ℝ) / (k ! : ℝ)) * |(descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)|, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  have hpow_le : ∀ m : ℕ, Real.exp (-t) * t ^ m ≤ (m ! : ℝ) := fun m ↦ by
    have h := Real.pow_div_factorial_le_exp t ht m
    have hm_pos : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
    calc
      Real.exp (-t) * t ^ m = (m ! : ℝ) * Real.exp (-t) * (t ^ m / (m ! : ℝ)) := by
          field_simp [hm_pos.ne']
      _ ≤ (m ! : ℝ) * Real.exp (-t) * Real.exp t := by gcongr
      _ = (m ! : ℝ) * (Real.exp (-t) * Real.exp t) := by ring
      _ = (m ! : ℝ) := by rw [← Real.exp_add]; simp
  rw [centralMomentRemKernel, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_pos.ne'
  have h1 : Real.exp (-t) * ((s.choose r : ℝ) * t ^ (s - r) *
      ((t ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k))) =
      ((s.choose r : ℝ) / (k ! : ℝ)) * (Real.exp (-t) * t ^ (s - r + k)) *
        (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k) := by
    rw [pow_add]; ring
  rw [h1]
  have hle1 : ((s.choose r : ℝ) / (k ! : ℝ)) * (Real.exp (-t) * t ^ (s - r + k)) *
      (descPochhammer ℝ r).eval ((j : ℝ) - 1 - k) ≤
      ((s.choose r : ℝ) / (k ! : ℝ)) * (Real.exp (-t) * t ^ (s - r + k)) *
        |(descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)| := by
    refine mul_le_mul_of_nonneg_left (le_abs_self _) ?_
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht _))
  refine hle1.trans ?_
  have hle2 : ((s.choose r : ℝ) / (k ! : ℝ)) * (Real.exp (-t) * t ^ (s - r + k)) *
      |(descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)| ≤
      ((s.choose r : ℝ) / (k ! : ℝ)) * ((s - r + k)! : ℝ) *
        |(descPochhammer ℝ r).eval ((j : ℝ) - 1 - k)| := by
    gcongr
    exact hpow_le (s - r + k)
  refine hle2.trans_eq ?_
  ring

/-- Nonnegativity of `centralMomentRemBound s j`. -/
lemma centralMomentRemBound_nonneg (s : ℕ) (j : ℤ) : 0 ≤ centralMomentRemBound s j := by
  rw [centralMomentRemBound_def]
  have h0 : (0 : ℝ) ≤ centralMomentRemKernel s j 0 :=
    centralMomentRemKernel_nonneg s j le_rfl
  exact h0.trans (le_csSup (centralMomentRemKernel_bddAbove s j) ⟨0, le_rfl, rfl⟩)

/-- Uniform remainder estimate `|centralMomentRem n j s x| ≤ centralMomentRemBound s j / n ^ s`
for all `n > 0`, `j : ℤ`, `s : ℕ`, and `x ≥ 0`. -/
theorem abs_centralMomentRem_le {n : ℝ} (hn : 0 < n) (j : ℤ) (s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |centralMomentRem n j s x| ≤ centralMomentRemBound s j / n ^ s := by
  have hsign : |centralMomentRem n j s x| = -(-1 : ℝ) ^ s * centralMomentRem n j s x := by
    have h1 : |-(-1 : ℝ) ^ s * centralMomentRem n j s x| = |centralMomentRem n j s x| := by
      rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, abs_of_nonneg (centralMomentRem_sign hn j s hx)]
  rw [hsign, neg_one_pow_mul_centralMomentRem_eq_kernel_div hn j s x]
  have hsup : centralMomentRemKernel s j (n * x) ≤ centralMomentRemBound s j := by
    rw [centralMomentRemBound_def]
    exact le_csSup (centralMomentRemKernel_bddAbove s j) ⟨n * x, mul_nonneg hn.le hx, rfl⟩
  exact div_le_div_of_nonneg_right hsup (pow_nonneg hn.le s)

private lemma descPochhammer_eval_eq_ascPochhammer_shift (r : ℕ) (a : ℝ) :
    (descPochhammer ℝ r).eval a = (ascPochhammer ℝ r).eval (a - r + 1) := by
  have h := descPochhammer_eval_eq_ascPochhammer ℝ a r
  simpa [sub_add] using h

private lemma terminating2F0_neg_nat_eq_of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (z : ℝ) :
    terminating2F0 m₁ (-(m₁ : ℝ)) (-(m₂ : ℝ)) z =
      terminating2F0 m₂ (-(m₁ : ℝ)) (-(m₂ : ℝ)) z := by
  rw [terminating2F0_eq_sum, terminating2F0_eq_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun r _ hnot ↦ ?_
  have hr : m₁ < r := by rw [Finset.mem_range] at hnot; omega
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_natCast_of_lt hr,
    mul_zero, zero_mul, zero_mul, zero_div]

/-- Representation of `centralMomentRem n j s x` via terminating hypergeometric polynomials
`terminating2F0`: for `n > 0` and `x > 0`,
`centralMomentRem n j s x = -exp (-n * x) * (-x)^s * ∑ k < j.toNat, ((n * x)^k / k!) *
  (terminating2F0 s (k - j + 1) (-s) ((n * x)⁻¹) - 1)`. -/
theorem centralMomentRem_eq_terminating2F0 {n : ℝ} (hn : 0 < n) (j : ℤ) (s : ℕ)
    {x : ℝ} (hx : 0 < x) :
    centralMomentRem n j s x =
      -Real.exp (-n * x) * (-x) ^ s *
        ∑ k ∈ Finset.range j.toNat,
          ((n * x) ^ k / (k ! : ℝ)) *
            (terminating2F0 s ((k : ℝ) - j + 1) (-(s : ℝ)) ((n * x)⁻¹) - 1) := by
  rw [centralMomentRem_def]
  have hext : ∀ r ∈ Finset.Ico 1 (s + 1),
      ∑ k ∈ Finset.range (j - r).toNat,
          ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j) =
        ∑ k ∈ Finset.range j.toNat,
          ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
    have hkj : (k : ℤ) < j := by rw [Finset.mem_range] at hk; omega
    have hkjr : j - r ≤ (k : ℤ) := by rw [Finset.mem_range] at hnot; omega
    set d : ℕ := ((k : ℤ) + r - j).toNat
    have hd_cast : (d : ℝ) = (k : ℝ) + r - j := by
      have hd_int : (d : ℤ) = (k : ℤ) + r - j := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hd_int
    have hdr : d < r := by omega
    rw [← hd_cast, descPochhammer_eval_natCast_of_lt hdr, mul_zero]
  have houter :
      ∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
            ∑ k ∈ Finset.range (j - r).toNat,
              ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j) =
        ∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
            ∑ k ∈ Finset.range j.toNat,
              ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [hext r hr]
  rw [houter]
  have hswap :
      ∑ r ∈ Finset.Ico 1 (s + 1),
          (s.choose r : ℝ) * (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
            ∑ k ∈ Finset.range j.toNat,
              ((n * x) ^ k / (k ! : ℝ)) * (descPochhammer ℝ r).eval ((k : ℝ) + r - j) =
        (-x) ^ s * ∑ k ∈ Finset.range j.toNat,
          ((n * x) ^ k / (k ! : ℝ)) *
            ∑ r ∈ Finset.Ico 1 (s + 1),
              ((ascPochhammer ℝ r).eval ((k : ℝ) - j + 1) * (ascPochhammer ℝ r).eval (-(s : ℝ)) *
                ((n * x)⁻¹) ^ r) / (r ! : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2
    have hch : (s.choose r : ℝ) =
        (-1 : ℝ) ^ r * ((ascPochhammer ℝ r).eval (-(s : ℝ)) / (r ! : ℝ)) := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_choose_mul_factorial]
      have hr_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      field_simp [hr_ne]
      rw [sq, hsq, mul_one]
    have hdp : (descPochhammer ℝ r).eval ((k : ℝ) + r - j) =
        (ascPochhammer ℝ r).eval ((k : ℝ) - j + 1) := by
      rw [descPochhammer_eval_eq_ascPochhammer_shift,
        show (k : ℝ) + r - j - r + 1 = (k : ℝ) - j + 1 by ring]
    have hx_ne : x ≠ 0 := hx.ne'
    have hn_ne : n ≠ 0 := hn.ne'
    have hpow_x : (-x) ^ s * ((-1 : ℝ) ^ r * ((n * x)⁻¹) ^ r) =
        (-x) ^ (s - r) * n ^ (-(r : ℤ)) := by
      rw [neg_eq_neg_one_mul x, mul_pow, mul_pow, inv_pow, mul_pow, mul_inv, zpow_neg, zpow_natCast]
      have hxs : x ^ s = x ^ (s - r) * x ^ r := by rw [← pow_add, Nat.sub_add_cancel hrs]
      have hsign : (-1 : ℝ) ^ s * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (s - r) := by
        have hp : (-1 : ℝ) ^ (s - r) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ s := by
          rw [← pow_add, Nat.sub_add_cancel hrs]
        have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℝ) ^ s * (-1 : ℝ) ^ r = ((-1 : ℝ) ^ (s - r) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ r := by
            rw [hp]
          _ = (-1 : ℝ) ^ (s - r) * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) := by ring
          _ = (-1 : ℝ) ^ (s - r) := by rw [hsq, mul_one]
      rw [hxs]
      field_simp [hx_ne, hn_ne]
      exact hsign
    rw [hch, hdp]
    calc
      (-1 : ℝ) ^ r * ((ascPochhammer ℝ r).eval (-(s : ℝ)) / (r ! : ℝ)) *
          (-x) ^ (s - r) * n ^ (-(r : ℤ)) *
          ((n * x) ^ k / (k ! : ℝ) * (ascPochhammer ℝ r).eval ((k : ℝ) - j + 1))
        = ((-x) ^ (s - r) * n ^ (-(r : ℤ))) * (-1 : ℝ) ^ r *
            ((ascPochhammer ℝ r).eval (-(s : ℝ)) / (r ! : ℝ) *
              ((n * x) ^ k / (k ! : ℝ) * (ascPochhammer ℝ r).eval ((k : ℝ) - j + 1))) := by ring
      _ = ((-x) ^ s * ((-1 : ℝ) ^ r * ((n * x)⁻¹) ^ r)) * (-1 : ℝ) ^ r *
            ((ascPochhammer ℝ r).eval (-(s : ℝ)) / (r ! : ℝ) *
              ((n * x) ^ k / (k ! : ℝ) * (ascPochhammer ℝ r).eval ((k : ℝ) - j + 1))) := by
          rw [← hpow_x]
      _ = (-x) ^ s * ((n * x) ^ k / (k ! : ℝ) *
            ((ascPochhammer ℝ r).eval ((k : ℝ) - j + 1) * (ascPochhammer ℝ r).eval (-(s : ℝ)) *
              ((n * x)⁻¹) ^ r / (r ! : ℝ))) := by
          have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc
            ((-x) ^ s * ((-1 : ℝ) ^ r * ((n * x)⁻¹) ^ r)) * (-1 : ℝ) ^ r *
                ((ascPochhammer ℝ r).eval (-(s : ℝ)) / (r ! : ℝ) *
                  ((n * x) ^ k / (k ! : ℝ) * (ascPochhammer ℝ r).eval ((k : ℝ) - j + 1)))
              = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * ((-x) ^ s * ((n * x) ^ k / (k ! : ℝ) *
                  ((ascPochhammer ℝ r).eval ((k : ℝ) - j + 1) *
                    (ascPochhammer ℝ r).eval (-(s : ℝ)) * ((n * x)⁻¹) ^ r / (r ! : ℝ)))) := by
                ring
            _ = _ := by rw [hsq, one_mul]
  rw [hswap, ← mul_assoc (-Real.exp (-n * x)) ((-x) ^ s)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [terminating2F0_eq_sum, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos s)]
  simp

/-- Representation of `centralMomentRem n j s x` via the entire Kummer-U continuation
`kummerUPolyReal` for `n > 0` and `x > 0`:
`centralMomentRem n j s x = -exp (-n * x) * (-x)^s * ∑ k < j.toNat, ((n * x)^k / k!) *
  ((-n * x)^(k - j + 1) * kummerUPolyReal (j.toNat - 1 - k) (k - j + 2 + s) (-n * x) - 1)`. -/
theorem centralMomentRem_eq_kummerUPolyReal {n : ℝ} (hn : 0 < n) (j : ℤ) (s : ℕ)
    {x : ℝ} (hx : 0 < x) :
    centralMomentRem n j s x =
      -Real.exp (-n * x) * (-x) ^ s *
        ∑ k ∈ Finset.range j.toNat,
          ((n * x) ^ k / (k ! : ℝ)) *
            ((-n * x) ^ ((k : ℤ) - j + 1) *
              kummerUPolyReal (j.toNat - 1 - k) ((k : ℝ) - j + 2 + s) (-n * x) - 1) := by
  rw [centralMomentRem_eq_terminating2F0 hn j s hx]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k < j.toNat := Finset.mem_range.mp hk
  have hj_pos : 0 < j := Int.lt_toNat.mp (Nat.zero_le k |>.trans_lt hkj)
  have hj_cast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj_pos.le
  set m : ℕ := j.toNat - 1 - k
  have hm_cast : (m : ℝ) = j - 1 - k := by
    have hm_int : (m : ℤ) = j - 1 - k := by omega
    exact_mod_cast hm_int
  have hterm : terminating2F0 s ((k : ℝ) - j + 1) (-(s : ℝ)) ((n * x)⁻¹) =
      terminating2F0 m (-(m : ℝ)) (-(s : ℝ)) ((n * x)⁻¹) := by
    rw [show (k : ℝ) - j + 1 = -(m : ℝ) by rw [hm_cast]; ring]
    rcases le_or_gt m s with hms | hsm
    · exact (terminating2F0_neg_nat_eq_of_le hms _).symm
    · rw [terminating2F0_comm s (-(m : ℝ)) (-(s : ℝ)),
        terminating2F0_comm m (-(m : ℝ)) (-(s : ℝ))]
      exact terminating2F0_neg_nat_eq_of_le hsm.le _
  rw [hterm, terminating2F0_neg_nat_eq_kummerUPolyReal m (-(s : ℝ)) (mul_ne_zero hn.ne' hx.ne')]
  have hexp_m : -(m : ℤ) = (k : ℤ) - j + 1 := by omega
  have hb_eq : 1 - (m : ℝ) - (-(s : ℝ)) = (k : ℝ) - j + 2 + s := by
    rw [hm_cast]; ring
  rw [hexp_m, hb_eq, neg_mul]

end CentralMoments

/-! ### 3. Low-Order Central-Moment Bounds and Asymptotics (`lemma-estimate-central-moment`) -/

section Lemma15AndAsymptotics

/-- Two-sided estimate for the first central moment when `2 ≤ j`, `0 ≤ x`, and `n ≥ 1`:
`(1 - j) / n ≤ (S_{n,j} ψ_x^1)(x) ≤ 0`. -/
theorem szaszOp_centralMoment_one_bounds {j : ℤ} (hj : 2 ≤ j) {x : ℝ} (hx : 0 ≤ x)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 - (j : ℝ)) / n ≤ szaszOp n j (fun t ↦ t - x) x ∧
      szaszOp n j (fun t ↦ t - x) x ≤ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (fun t : ℝ ↦ t - x) = fun t ↦ (t - x) ^ 1 := by
    ext t; exact (pow_one (t - x)).symm
  rw [hpow, szaszOp_centralMoment hn_pos j 1 x, centralMomentMain_one]
  have hrem_nonneg : 0 ≤ centralMomentRem n j 1 x := by
    simpa using centralMomentRem_sign hn_pos j 1 hx
  have hrem_eq :
      centralMomentRem n j 1 x =
        Real.exp (-((n : ℝ) * x)) * (n : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (j - 1).toNat,
            ((((n : ℝ) * x) ^ k / (k ! : ℝ)) * ((j : ℝ) - 1 - k)) := by
    have hneg := neg_one_pow_mul_centralMomentRem_eq (n : ℝ) j 1 x
    have hIco : Finset.Ico 1 (1 + 1) = {1} := by decide
    simp only [pow_one, neg_neg, one_mul, hIco, Finset.sum_singleton, Nat.choose_self,
      Nat.cast_one, Nat.sub_self, pow_zero, mul_one, zpow_neg, zpow_one,
      descPochhammer_one, eval_X] at hneg
    simpa [neg_mul, mul_assoc] using hneg
  set t : ℝ := (n : ℝ) * x
  have ht : 0 ≤ t := mul_nonneg hn_pos.le hx
  set M : ℕ := (j - 1).toNat
  have hsum_le :
      ∑ k ∈ Finset.range M, (t ^ k / (k ! : ℝ)) * ((j : ℝ) - 1 - k) ≤
        ((j : ℝ) - 1) * Real.exp t := by
    calc
      ∑ k ∈ Finset.range M, (t ^ k / (k ! : ℝ)) * ((j : ℝ) - 1 - k)
        ≤ ∑ k ∈ Finset.range M, (t ^ k / (k ! : ℝ)) * ((j : ℝ) - 1) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have htk : 0 ≤ t ^ k / (k ! : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg k)) htk
      _ = ((j : ℝ) - 1) * ∑ k ∈ Finset.range M, t ^ k / (k ! : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ ((j : ℝ) - 1) * Real.exp t := by
          have hj1 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
            exact_mod_cast (by omega : (0 : ℤ) ≤ j - 1)
          gcongr
          exact Real.sum_le_exp_of_nonneg ht M
  have hrem_le : centralMomentRem n j 1 x ≤ ((j : ℝ) - 1) / n := by
    rw [hrem_eq]
    have hpre : 0 ≤ Real.exp (-t) * (n : ℝ)⁻¹ := by positivity
    calc
      Real.exp (-t) * (n : ℝ)⁻¹ *
          ∑ k ∈ Finset.range M, (t ^ k / (k ! : ℝ)) * ((j : ℝ) - 1 - k)
        ≤ Real.exp (-t) * (n : ℝ)⁻¹ * (((j : ℝ) - 1) * Real.exp t) := by gcongr
      _ = (Real.exp (-t) * Real.exp t) * ((j : ℝ) - 1) * (n : ℝ)⁻¹ := by ring
      _ = ((j : ℝ) - 1) / n := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, div_eq_mul_inv]
  refine ⟨by linarith, ?_⟩
  have hzero : (1 - (j : ℝ)) / n + ((j : ℝ) - 1) / n = 0 := by ring
  linarith

/-- Two-sided estimate for the second central moment: for every `j : ℤ`, `0 ≤ x`, and `n ≥ 1`,
`0 ≤ (S_{n,j} ψ_x^2)(x) ≤ 2 * x / n + (j - 1) * (j - 2) / n ^ 2`. -/
theorem szaszOp_centralMoment_two_bounds (j : ℤ) {x : ℝ} (hx : 0 ≤ x)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ szaszOp n j (fun t ↦ (t - x) ^ 2) x ∧
      szaszOp n j (fun t ↦ (t - x) ^ 2) x ≤
        2 * x / n + ((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨szaszOp_nonneg hn_pos.le j (fun t _ ↦ sq_nonneg _) hx, ?_⟩
  rw [szaszOp_centralMoment hn_pos j 2 x, centralMomentMain_two]
  have hrem_nonpos : centralMomentRem n j 2 x ≤ 0 := by
    have hsign := centralMomentRem_sign hn_pos j 2 hx
    norm_num at hsign
    exact hsign
  linarith

/-- Exact value and nonnegativity of the first central moment for `j ≤ 1`, `x : ℝ`, and `n ≥ 1`:
`0 ≤ (S_{n,j} ψ_x^1)(x) = (1 - j) / n`. -/
theorem szaszOp_centralMoment_one_eq_of_le {j : ℤ} (hj : j ≤ 1) (x : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ szaszOp n j (fun t ↦ t - x) x ∧
      szaszOp n j (fun t ↦ t - x) x = (1 - (j : ℝ)) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (fun t : ℝ ↦ t - x) = fun t ↦ (t - x) ^ 1 := by
    ext t; exact (pow_one (t - x)).symm
  have heq : szaszOp n j (fun t ↦ t - x) x = (1 - (j : ℝ)) / n := by
    rw [hpow, szaszOp_centralMoment hn_pos j 1 x, centralMomentMain_one,
      centralMomentRem_of_le_one _ hj, add_zero]
  have hj_real : (j : ℝ) ≤ 1 := by exact_mod_cast hj
  exact ⟨by rw [heq]; exact div_nonneg (by linarith) hn_pos.le, heq⟩

/-- Exact value and nonnegativity of the second central moment for `j ≤ 1`, `0 ≤ x`, and `n ≥ 1`:
`0 ≤ (S_{n,j} ψ_x^2)(x) = 2 * x / n + (j - 1) * (j - 2) / n ^ 2`. -/
theorem szaszOp_centralMoment_two_eq_of_le {j : ℤ} (hj : j ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ szaszOp n j (fun t ↦ (t - x) ^ 2) x ∧
      szaszOp n j (fun t ↦ (t - x) ^ 2) x =
        2 * x / n + ((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : szaszOp n j (fun t ↦ (t - x) ^ 2) x =
      2 * x / n + ((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ) ^ 2 := by
    rw [szaszOp_centralMoment hn_pos j 2 x, centralMomentMain_two,
      centralMomentRem_of_le_one _ hj, add_zero]
  exact ⟨szaszOp_nonneg hn_pos.le j (fun t _ ↦ sq_nonneg _) hx, heq⟩

/-- Asymptotic expansion of the second central moment for `0 ≤ x` and `j : ℤ`:
`(S_{n,j} ψ_x^2)(x) - 2 * x / n = O(n ^ (-2))` as `n → ∞`. -/
theorem szaszOp_centralMoment_two_asymptotic {x : ℝ} (hx : 0 ≤ x) (j : ℤ) :
    (fun n : ℕ ↦ szaszOp n j (fun t ↦ (t - x) ^ 2) x - 2 * x / n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℤ) := by
  set C : ℝ := |((j : ℝ) - 1) * ((j : ℝ) - 2)| + centralMomentRemBound 2 j
  refine isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [szaszOp_centralMoment hn_pos j 2 x, centralMomentMain_two,
    show 2 * x / n + ((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ) ^ 2 + centralMomentRem n j 2 x -
        2 * x / n =
      ((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ) ^ 2 + centralMomentRem n j 2 x by ring]
  have hrem := abs_centralMomentRem_le hn_pos j 2 hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hn_pos _), zpow_neg,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← div_eq_mul_inv]
  calc
    |((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ) ^ 2 + centralMomentRem n j 2 x|
      ≤ |((j : ℝ) - 1) * ((j : ℝ) - 2) / (n : ℝ) ^ 2| + |centralMomentRem n j 2 x| :=
        abs_add_le _ _
    _ ≤ |((j : ℝ) - 1) * ((j : ℝ) - 2)| / (n : ℝ) ^ 2 +
          centralMomentRemBound 2 j / (n : ℝ) ^ 2 := by
        rw [abs_div, abs_of_pos (pow_pos hn_pos 2)]
        gcongr
    _ = C / (n : ℝ) ^ 2 := by rw [← add_div]

/-- **Central-moment decay order for Sikkema's criterion**: for `0 ≤ x`, `j : ℤ`, and `s : ℕ`,
`(S_{n,j} ψ_x^s)(x) = O(n ^ (-⌊(s + 1) / 2⌋))` as `n → ∞`. -/
theorem szaszOp_centralMoment_isBigO {x : ℝ} (hx : 0 ≤ x) (j : ℤ) (s : ℕ) :
    (fun n : ℕ ↦ szaszOp n j (fun t ↦ (t - x) ^ s) x) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(((s + 1) / 2 : ℕ) : ℤ)) := by
  rcases s with _ | s
  · refine isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [szaszOp_centralMoment_zero hn_pos j x]
    simp
  · set s₁ : ℕ := s + 1
    set m : ℕ := (s₁ + 1) / 2
    set C : ℝ :=
      (∑ k ∈ Finset.range (s₁ / 2 + 1),
        |x ^ k / (k ! : ℝ) * (descPochhammer ℝ (2 * k)).eval (s₁ : ℝ) *
          (descPochhammer ℝ (s₁ - 2 * k)).eval ((s₁ : ℝ) - k - j)|) +
      centralMomentRemBound s₁ j
    refine isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [szaszOp_centralMoment hn_pos j s₁ x, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (zpow_pos hn_pos _)]
    have hmain : |centralMomentMain n j s₁ x| ≤
        (∑ k ∈ Finset.range (s₁ / 2 + 1),
          |x ^ k / (k ! : ℝ) * (descPochhammer ℝ (2 * k)).eval (s₁ : ℝ) *
            (descPochhammer ℝ (s₁ - 2 * k)).eval ((s₁ : ℝ) - k - j)|) *
          (n : ℝ) ^ (-(m : ℤ)) := by
      rw [centralMomentMain_def, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk_le : k ≤ s₁ / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow_le : (n : ℝ) ^ (-((s₁ - k : ℕ) : ℤ)) ≤ (n : ℝ) ^ (-(m : ℤ)) := by
        refine zpow_le_zpow_right₀ hn1 ?_
        have hmk : m ≤ s₁ - k := by omega
        omega
      have heq_term :
          |(x ^ k / ((k ! : ℝ) * (n : ℝ) ^ (s₁ - k))) *
              (descPochhammer ℝ (2 * k)).eval (s₁ : ℝ) *
              (descPochhammer ℝ (s₁ - 2 * k)).eval ((s₁ : ℝ) - k - j)| =
            |x ^ k / (k ! : ℝ) * (descPochhammer ℝ (2 * k)).eval (s₁ : ℝ) *
              (descPochhammer ℝ (s₁ - 2 * k)).eval ((s₁ : ℝ) - k - j)| *
              (n : ℝ) ^ (-((s₁ - k : ℕ) : ℤ)) := by
        rw [← abs_of_pos (zpow_pos hn_pos (-((s₁ - k : ℕ) : ℤ))), ← abs_mul]
        congr 1
        rw [zpow_neg, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
      rw [heq_term]
      exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
    have hrem : |centralMomentRem n j s₁ x| ≤
        centralMomentRemBound s₁ j * (n : ℝ) ^ (-(m : ℤ)) := by
      have h1 := abs_centralMomentRem_le hn_pos j s₁ hx
      have hpow_le : (n : ℝ) ^ (-(s₁ : ℤ)) ≤ (n : ℝ) ^ (-(m : ℤ)) := by
        refine zpow_le_zpow_right₀ hn1 ?_
        have hms : m ≤ s₁ := by omega
        omega
      rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (centralMomentRemBound_nonneg s₁ j))
    calc
      |centralMomentMain n j s₁ x + centralMomentRem n j s₁ x|
        ≤ |centralMomentMain n j s₁ x| + |centralMomentRem n j s₁ x| := abs_add_le _ _
      _ ≤ _ := add_le_add hmain hrem
      _ = C * (n : ℝ) ^ (-(m : ℤ)) := by rw [← add_mul]

end Lemma15AndAsymptotics

end Papers.arxiv_2407_16474
