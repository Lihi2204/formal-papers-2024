module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Daniels, Nghiem V. Nguyen, "Exact
   Jacobi elliptic solutions of the $abcd$-system", arXiv:2402.16756,
   https://arxiv.org/abs/2402.16756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16756.PolynomialReduction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Existence and Degree Bounds for Periodic Traveling-Wave Solutions

This module formalizes the polynomial degree-termination analysis for periodic traveling-wave
ansätze of the Boussinesq $abcd$-system in both regimes $c \ne 0$ and $c = 0$, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2402_16756.theorem1`, `Papers.arxiv_2402_16756.theorem1_part1`,
  `Papers.arxiv_2402_16756.theorem1_part2`: degree bounds for cnoidal traveling-wave solutions
  when $c \ne 0$, proving that $j_r = k_r = 0$ for all $r \ge 3$ when $a^2 + b^2 \ne 0$, and
  that $j_r = 0$ for all $r \ge 1$ and $k_r = 0$ for all $r \ge 3$ when $a^2 + b^2 = 0$.
* `Papers.arxiv_2402_16756.cnoidalEval_eq_deg2_of_c_ne_zero`,
  `Papers.arxiv_2402_16756.cnoidalEval_eta_const_of_c_ne_zero_of_sq_add_sq_eq_zero`:
  functional reductions of $(\eta, w)$ to degree at most $2$ and to semi-trivial solutions with
  constant $\eta$ when $c \ne 0$.
* `Papers.arxiv_2402_16756.theorem2`, `Papers.arxiv_2402_16756.theorem2_part1`,
  `Papers.arxiv_2402_16756.theorem2_part2`: degree bounds for cnoidal traveling-wave solutions
  when $c = 0$, proving that $j_r = 0$ for all $r \ge 5$ and $k_r = 0$ for all $r \ge 3$ when
  $b^2 + d^2 \ne 0$, and that $j_r = k_r = 0$ for all $r \ge 1$ under admissible parameters when
  $b^2 + d^2 = 0$.
* `Papers.arxiv_2402_16756.cnoidalEval_eq_deg4_deg2_of_c_eq_zero`,
  `Papers.arxiv_2402_16756.cnoidalEval_const_of_c_eq_zero_of_sq_add_sq_eq_zero`:
  functional reductions of $(\eta, w)$ to degrees $(4, 2)$ and to trivial constant solutions when
  $c = 0$.

## Source correspondence

* Section 3 of `abcdsystem.tex`:
  - `theorem1`, `theorem1_part1`, `theorem1_part2`, `cnoidalEval_eq_deg2_of_c_ne_zero`,
    `cnoidalEval_eta_const_of_c_ne_zero_of_sq_add_sq_eq_zero`: Theorem 3.1 and
    the reduced ansätze \eqref{eqn:eta-w-1} and \eqref{eqn:eta-w-ST} in Subsection 3.1 ($c \ne 0$).
  - `theorem2`, `theorem2_part1`, `theorem2_part2`, `cnoidalEval_eq_deg4_deg2_of_c_eq_zero`,
    `cnoidalEval_const_of_c_eq_zero_of_sq_add_sq_eq_zero`: Theorem 3.2 and
    the reduced / trivial ansätze in Subsection 3.2 ($c = 0$).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_16756

open Finset

/-! ### Largest nonzero coefficient index and leading polynomial terms -/

private def maxNz (c : ℕ → ℝ) (n : ℕ) : ℕ :=
  ((range (n + 1)).filter (fun r ↦ c r ≠ 0)).sup id

private lemma maxNz_le (c : ℕ → ℝ) (n : ℕ) : maxNz c n ≤ n := by
  refine Finset.sup_le fun r hr ↦ ?_
  simp only [mem_filter, mem_range] at hr
  exact Nat.lt_succ_iff.mp hr.1

private lemma eq_zero_of_gt_maxNz {c : ℕ → ℝ} {n r : ℕ} (hrn : r ≤ n) (hr : maxNz c n < r) :
    c r = 0 := by
  by_contra hcr
  have hmem : r ∈ (range (n + 1)).filter (fun s ↦ c s ≠ 0) := by
    simp only [mem_filter, mem_range]
    exact ⟨by omega, hcr⟩
  have hle : r ≤ maxNz c n := Finset.le_sup (f := id) hmem
  omega

private lemma apply_maxNz_ne_zero {c : ℕ → ℝ} {n : ℕ} (h : 1 ≤ maxNz c n) :
    c (maxNz c n) ≠ 0 := by
  intro hc0
  have hle : maxNz c n ≤ maxNz c n - 1 := by
    refine Finset.sup_le fun r hr ↦ ?_
    have hle' : r ≤ maxNz c n := Finset.le_sup (f := id) hr
    simp only [mem_filter, mem_range] at hr
    have hne : r ≠ maxNz c n := fun hEq ↦ hr.2 (hEq ▸ hc0)
    change r ≤ maxNz c n - 1
    omega
  omega

private lemma quadCoeff_eq_zero_of_lt {j k : ℕ → ℝ} {n J K q : ℕ}
    (hj : ∀ r ≤ n, J < r → j r = 0) (hk : ∀ s ≤ n, K < s → k s = 0)
    (hq : J + K < q + 1) :
    quadCoeff j k n q = 0 := by
  rw [quadCoeff_def]
  refine sum_eq_zero fun r hr ↦ sum_eq_zero fun s hs ↦ ?_
  split_ifs with hrs
  · rw [mem_range] at hr hs
    have hgt : J < r ∨ K < s := by omega
    rcases hgt with hJr | hKs
    · simp [hj r (by omega) hJr]
    · simp [hk s (by omega) hKs]
  · rfl

private lemma quadCoeff_top {j k : ℕ → ℝ} {n J K q : ℕ}
    (hJn : J ≤ n) (hKn : K ≤ n)
    (hj : ∀ r ≤ n, J < r → j r = 0) (hk : ∀ s ≤ n, K < s → k s = 0)
    (hq : q + 1 = J + K) :
    quadCoeff j k n q = ((q + 1 : ℕ) : ℝ) * j J * k K := by
  rw [quadCoeff_def, sum_eq_single J]
  · rw [sum_eq_single K]
    · simp [hq]
    · intro s hs hsK
      split_ifs with hrs
      · rw [mem_range] at hs
        have hKs : K < s := by omega
        simp [hk s (by omega) hKs]
      · rfl
    · intro hnot
      exact False.elim (hnot (mem_range.mpr (by omega)))
  · intro r hr hrJ
    refine sum_eq_zero fun s hs ↦ ?_
    split_ifs with hrs
    · rw [mem_range] at hr hs
      have hgt : J < r ∨ K < s := by omega
      rcases hgt with hJr | hKs
      · simp [hj r (by omega) hJr]
      · simp [hk s (by omega) hKs]
    · rfl
  · intro hnot
    exact False.elim (hnot (mem_range.mpr (by omega)))

private lemma thirdDerivCoeff_eq_zero_of_lt {c : ℕ → ℝ} {n C q : ℕ}
    (hc : ∀ r ≤ n, C < r → c r = 0) (lam m : ℝ) (hq : C + 1 < q) :
    thirdDerivCoeff c n lam m q = 0 := by
  rw [thirdDerivCoeff_def]
  have h1 : (if 2 ≤ q ∧ q - 1 ≤ n then
      -lam ^ 2 * ((q - 1 : ℕ) : ℝ) * (q : ℝ) * ((q + 1 : ℕ) : ℝ) * m ^ 2 * c (q - 1)
    else 0) = 0 := by
    split_ifs with h
    · simp [hc (q - 1) h.2 (by omega)]
    · rfl
  have h2 : (if q + 1 ≤ n then
      -lam ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 3 * (1 - 2 * m ^ 2) * c (q + 1)
    else 0) = 0 := by
    split_ifs with h
    · simp [hc (q + 1) h (by omega)]
    · rfl
  have h3 : (if q + 3 ≤ n then
      -lam ^ 2 * ((q + 3 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) *
        (m ^ 2 - 1) * c (q + 3)
    else 0) = 0 := by
    split_ifs with h
    · simp [hc (q + 3) h (by omega)]
    · rfl
  rw [h1, h2, h3]
  ring

private lemma thirdDerivCoeff_top {c : ℕ → ℝ} {n C : ℕ} (hC1 : 1 ≤ C) (hCn : C ≤ n)
    (hc : ∀ r ≤ n, C < r → c r = 0) (lam m : ℝ) :
    thirdDerivCoeff c n lam m (C + 1) =
      -lam ^ 2 * (C : ℝ) * ((C + 1 : ℕ) : ℝ) * ((C + 2 : ℕ) : ℝ) * m ^ 2 * c C := by
  rw [thirdDerivCoeff_def]
  have h1 : (if 2 ≤ C + 1 ∧ C + 1 - 1 ≤ n then
      -lam ^ 2 * ((C + 1 - 1 : ℕ) : ℝ) * ((C + 1 : ℕ) : ℝ) * ((C + 1 + 1 : ℕ) : ℝ) *
        m ^ 2 * c (C + 1 - 1)
    else 0) =
      -lam ^ 2 * (C : ℝ) * ((C + 1 : ℕ) : ℝ) * ((C + 2 : ℕ) : ℝ) * m ^ 2 * c C := by
    split_ifs with hg
    · push_cast
      ring
    · omega
  have h2 : (if C + 1 + 1 ≤ n then
      -lam ^ 2 * ((C + 1 + 1 : ℕ) : ℝ) ^ 3 * (1 - 2 * m ^ 2) * c (C + 1 + 1)
    else 0) = 0 := by
    split_ifs with h
    · simp [hc (C + 1 + 1) h (by omega)]
    · rfl
  have h3 : (if C + 1 + 3 ≤ n then
      -lam ^ 2 * ((C + 1 + 3 : ℕ) : ℝ) * ((C + 1 + 2 : ℕ) : ℝ) * ((C + 1 + 1 : ℕ) : ℝ) *
        (m ^ 2 - 1) * c (C + 1 + 3)
    else 0) = 0 := by
    split_ifs with h
    · simp [hc (C + 1 + 3) h (by omega)]
    · rfl
  rw [h1, h2, h3]
  ring

private lemma cnoidalEval_eq_min {c : ℕ → ℝ} {n d : ℕ}
    (hc : ∀ r, d + 1 ≤ r → r ≤ n → c r = 0) (lam m : ℝ) :
    cnoidalEval c n lam m = cnoidalEval c (min n d) lam m := by
  ext ξ
  simp only [cnoidalEval_def]
  rcases le_or_gt n d with hnd | hdn
  · simp [Nat.min_eq_left hnd]
  · rw [Nat.min_eq_right (by omega)]
    refine (sum_subset (range_mono (by omega)) fun r hr hnot ↦ ?_).symm
    rw [mem_range] at hr hnot
    simp [hc r (by omega) (by omega)]

private def truncateSeq (c : ℕ → ℝ) (n d r : ℕ) : ℝ :=
  if r ≤ min n d then c r else 0

private lemma truncateSeq_eq_of_le {c : ℕ → ℝ} {n d r : ℕ}
    (hc : ∀ s, d + 1 ≤ s → s ≤ n → c s = 0) (hr : r ≤ n) :
    truncateSeq c n d r = c r := by
  dsimp [truncateSeq]
  split_ifs with hmin
  · rfl
  · exact (hc r (by omega) hr).symm

private lemma truncateSeq_eq_zero_of_gt {c : ℕ → ℝ} {n d r : ℕ} (hr : d + 1 ≤ r) :
    truncateSeq c n d r = 0 := by
  simp only [truncateSeq, ite_eq_right_iff]
  omega

private lemma cnoidalEval_eq_truncateSeq {c : ℕ → ℝ} {n d : ℕ}
    (hc : ∀ r, d + 1 ≤ r → r ≤ n → c r = 0) (lam m : ℝ) :
    cnoidalEval c n lam m = cnoidalEval (truncateSeq c n d) d lam m := by
  ext ξ
  simp only [cnoidalEval_def]
  rcases le_or_gt n d with hnd | hdn
  · have hsub : ∑ r ∈ range (n + 1), c r * TauCeti.Real.jacobiCnExt m (lam * ξ) ^ r =
        ∑ r ∈ range (n + 1), truncateSeq c n d r * TauCeti.Real.jacobiCnExt m (lam * ξ) ^ r := by
      refine sum_congr rfl fun r hr ↦ ?_
      rw [mem_range] at hr
      rw [truncateSeq_eq_of_le hc (by omega)]
    rw [hsub]
    refine sum_subset (range_mono (by omega)) fun r hr hnot ↦ ?_
    rw [mem_range] at hr hnot
    have h0 : truncateSeq c n d r = 0 := by
      simp only [truncateSeq, ite_eq_right_iff]
      omega
    simp [h0]
  · have hsub : ∑ r ∈ range (d + 1), c r * TauCeti.Real.jacobiCnExt m (lam * ξ) ^ r =
        ∑ r ∈ range (d + 1), truncateSeq c n d r * TauCeti.Real.jacobiCnExt m (lam * ξ) ^ r := by
      refine sum_congr rfl fun r hr ↦ ?_
      rw [mem_range] at hr
      rw [truncateSeq_eq_of_le hc (by omega)]
    rw [← hsub]
    refine (sum_subset (range_mono (by omega)) fun r hr hnot ↦ ?_).symm
    rw [mem_range] at hr hnot
    simp [hc r (by omega) (by omega)]

/-! ### Degree termination when `c ≠ 0` -/

private lemma deg2_bounds_of_c_ne_zero {a b c d lam m sig : ℝ}
    (hc : c ≠ 0) (hlam : lam ≠ 0) (hm0 : m ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m)) :
    ∀ r, 3 ≤ r → r ≤ n → j r = 0 ∧ k r = 0 := by
  have hcoeff := (isAbcdOdeSolution_cnoidalEval_iff hlam hm1 j k n).mp hsol
  set J := maxNz j n
  set K := maxNz k n
  have hJn : J ≤ n := maxNz_le j n
  have hKn : K ≤ n := maxNz_le k n
  have hj_gt : ∀ r ≤ n, J < r → j r = 0 := fun r hrn hr ↦ eq_zero_of_gt_maxNz hrn hr
  have hk_gt : ∀ s ≤ n, K < s → k s = 0 := fun s hsn hs ↦ eq_zero_of_gt_maxNz hsn hs
  have hJK : J ≤ 2 ∧ K ≤ 2 := by
    by_contra hnot
    have hge : 3 ≤ J ∨ 3 ≤ K := by omega
    rcases lt_trichotomy (J + 2) (2 * K) with hlt | heq | hgt
    · have hK2 : 2 ≤ K := by omega
      have hK1 : 1 ≤ K := by omega
      have hkK : k K ≠ 0 := apply_maxNz_ne_zero hK1
      set q := 2 * K - 1
      have hq2n : q ≤ 2 * n := by omega
      have h2 := (hcoeff q hq2n).2
      rw [abcdCoeff2_def] at h2
      have hlin : (if q + 1 ≤ n then
          -sig * ((q + 1 : ℕ) : ℝ) * k (q + 1) + ((q + 1 : ℕ) : ℝ) * j (q + 1) else 0) = 0 := by
        split_ifs with hqn
        · simp [hj_gt (q + 1) hqn (by omega), hk_gt (q + 1) hqn (by omega)]
        · rfl
      have hquad : quadCoeff k k n q = ((q + 1 : ℕ) : ℝ) * k K * k K :=
        quadCoeff_top hKn hKn hk_gt hk_gt (by omega)
      have ht1 : thirdDerivCoeff j n lam m q = 0 :=
        thirdDerivCoeff_eq_zero_of_lt hj_gt lam m (by omega)
      have ht2 : thirdDerivCoeff k n lam m q = 0 :=
        thirdDerivCoeff_eq_zero_of_lt hk_gt lam m (by omega)
      rw [hlin, hquad, ht1, ht2] at h2
      have hq1_cast : ((q + 1 : ℕ) : ℝ) = 2 * (K : ℝ) := by
        have : q + 1 = 2 * K := by omega
        exact_mod_cast this
      rw [hq1_cast] at h2
      have hprod : (K : ℝ) * k K ^ 2 = 0 := by linarith
      have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hKpos (pow_ne_zero 2 hkK) hprod
    · have hK3 : 3 ≤ K := by omega
      have hJ4 : 4 ≤ J := by omega
      have hjJ : j J ≠ 0 := apply_maxNz_ne_zero (by omega)
      have hkK : k K ≠ 0 := apply_maxNz_ne_zero (by omega)
      set q := J + K - 1
      have hq2n : q ≤ 2 * n := by omega
      have h1 := (hcoeff q hq2n).1
      rw [abcdCoeff1_def] at h1
      have hlin : (if q + 1 ≤ n then
          -sig * ((q + 1 : ℕ) : ℝ) * j (q + 1) + ((q + 1 : ℕ) : ℝ) * k (q + 1) else 0) = 0 := by
        split_ifs with hqn
        · simp [hj_gt (q + 1) hqn (by omega), hk_gt (q + 1) hqn (by omega)]
        · rfl
      have hquad : quadCoeff j k n q = ((q + 1 : ℕ) : ℝ) * j J * k K :=
        quadCoeff_top hJn hKn hj_gt hk_gt (by omega)
      have ht1 : thirdDerivCoeff k n lam m q = 0 :=
        thirdDerivCoeff_eq_zero_of_lt hk_gt lam m (by omega)
      have ht2 : thirdDerivCoeff j n lam m q = 0 :=
        thirdDerivCoeff_eq_zero_of_lt hj_gt lam m (by omega)
      rw [hlin, hquad, ht1, ht2] at h1
      have hprod : ((q + 1 : ℕ) : ℝ) * j J * k K = 0 := by linarith
      have hqpos : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (mul_ne_zero hqpos hjJ) hkK hprod
    · have hJ3 : 3 ≤ J := by omega
      have hjJ : j J ≠ 0 := apply_maxNz_ne_zero (by omega)
      set q := J + 1
      have hq2n : q ≤ 2 * n := by omega
      have h2 := (hcoeff q hq2n).2
      rw [abcdCoeff2_def] at h2
      have hlin : (if q + 1 ≤ n then
          -sig * ((q + 1 : ℕ) : ℝ) * k (q + 1) + ((q + 1 : ℕ) : ℝ) * j (q + 1) else 0) = 0 := by
        split_ifs with hqn
        · simp [hj_gt (q + 1) hqn (by omega), hk_gt (q + 1) hqn (by omega)]
        · rfl
      have hquad : quadCoeff k k n q = 0 :=
        quadCoeff_eq_zero_of_lt hk_gt hk_gt (by omega)
      have ht1 : thirdDerivCoeff j n lam m q =
          -lam ^ 2 * (J : ℝ) * ((J + 1 : ℕ) : ℝ) * ((J + 2 : ℕ) : ℝ) * m ^ 2 * j J :=
        thirdDerivCoeff_top (by omega) hJn hj_gt lam m
      have ht2 : thirdDerivCoeff k n lam m q = 0 :=
        thirdDerivCoeff_eq_zero_of_lt hk_gt lam m (by omega)
      rw [hlin, hquad, ht1, ht2] at h2
      have hprod :
          c * (-lam ^ 2 * (J : ℝ) * ((J + 1 : ℕ) : ℝ) * ((J + 2 : ℕ) : ℝ) * m ^ 2 * j J) = 0 := by
        linarith
      have hne :
          c * (-lam ^ 2 * (J : ℝ) * ((J + 1 : ℕ) : ℝ) * ((J + 2 : ℕ) : ℝ) * m ^ 2 * j J) ≠ 0 := by
        refine mul_ne_zero hc (mul_ne_zero ?_ hjJ)
        have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hJ1 : ((J + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hJ2 : ((J + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hJ0) hJ1) hJ2)
          (pow_ne_zero 2 hm0)
        exact neg_ne_zero.mpr (pow_ne_zero 2 hlam)
      exact hne hprod
  intro r hr3 hrn
  exact ⟨hj_gt r hrn (by omega), hk_gt r hrn (by omega)⟩

/-- Degree termination for periodic traveling-wave solutions when `c ≠ 0`: if `a ^ 2 + b ^ 2 ≠ 0`,
then `j r = k r = 0` for all `r ≥ 3`; if `a ^ 2 + b ^ 2 = 0`, then `j r = 0` for all `r ≥ 1` and
`k r = 0` for all `r ≥ 3`. -/
theorem theorem1 {a b c d lam m sig : ℝ}
    (hc : c ≠ 0) (hlam : lam ≠ 0) (hm0 : m ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m)) :
    (a ^ 2 + b ^ 2 ≠ 0 → ∀ r, 3 ≤ r → r ≤ n → j r = 0 ∧ k r = 0) ∧
      (a ^ 2 + b ^ 2 = 0 →
        (∀ r, 1 ≤ r → r ≤ n → j r = 0) ∧ (∀ r, 3 ≤ r → r ≤ n → k r = 0)) := by
  have hdeg2 := deg2_bounds_of_c_ne_zero hc hlam hm0 hm1 j k n hsol
  refine ⟨fun _ ↦ hdeg2, fun hab ↦ ⟨?_, fun r hr3 hrn ↦ (hdeg2 r hr3 hrn).2⟩⟩
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  let j' := truncateSeq j n 2
  let k' := truncateSeq k n 2
  have hj_le : ∀ r ≤ n, j' r = j r := fun _ hrn ↦
    truncateSeq_eq_of_le (fun s hs3 hsn ↦ (hdeg2 s hs3 hsn).1) hrn
  have heta_eq : cnoidalEval j n lam m = cnoidalEval j' 2 lam m :=
    cnoidalEval_eq_truncateSeq (fun r hr3 hrn ↦ (hdeg2 r hr3 hrn).1) lam m
  have hw_eq : cnoidalEval k n lam m = cnoidalEval k' 2 lam m :=
    cnoidalEval_eq_truncateSeq (fun r hr3 hrn ↦ (hdeg2 r hr3 hrn).2) lam m
  rw [heta_eq, hw_eq] at hsol
  have hcoeff2 := (isAbcdOdeSolution_cnoidalEval_iff hlam hm1 j' k' 2).mp hsol
  have hc13 := (hcoeff2 3 (by decide)).1
  have hc12 := (hcoeff2 2 (by decide)).1
  have hc23 := (hcoeff2 3 (by decide)).2
  have hc22 := (hcoeff2 2 (by decide)).2
  have hc21 := (hcoeff2 1 (by decide)).2
  rw [abcdCoeff1_two_three, ha, hb] at hc13
  rw [abcdCoeff1_two_two, ha, hb] at hc12
  rw [abcdCoeff2_two_three] at hc23
  rw [abcdCoeff2_two_two] at hc22
  rw [abcdCoeff2_two_one] at hc21
  have hmul2 : j' 2 * k' 2 = 0 := by linarith
  have hclm : c * lam ^ 2 * m ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc (pow_ne_zero 2 hlam)) (pow_ne_zero 2 hm0)
  have hj'12 : j' 1 = 0 ∧ j' 2 = 0 := by
    rcases mul_eq_zero.mp hmul2 with hj2 | hk2
    · rw [hj2] at hc12
      have hmul12 : j' 1 * k' 2 = 0 := by linarith
      rcases mul_eq_zero.mp hmul12 with hj1 | hk2
      · exact ⟨hj1, hj2⟩
      · rw [hj2, hk2] at hc21
        have hk1 : k' 1 = 0 := by nlinarith
        rw [hk1, hk2] at hc22
        have hj1_prod : c * lam ^ 2 * m ^ 2 * j' 1 = 0 := by linarith
        exact ⟨(mul_eq_zero.mp hj1_prod).resolve_left hclm, hj2⟩
    · rw [hk2] at hc12
      have hmul21 : j' 2 * k' 1 = 0 := by linarith
      rcases mul_eq_zero.mp hmul21 with hj2 | hk1
      · rw [hj2, hk2] at hc21
        have hk1 : k' 1 = 0 := by nlinarith
        rw [hk1, hk2] at hc22
        have hj1_prod : c * lam ^ 2 * m ^ 2 * j' 1 = 0 := by linarith
        exact ⟨(mul_eq_zero.mp hj1_prod).resolve_left hclm, hj2⟩
      · rw [hk2] at hc23
        have hj2_prod : c * lam ^ 2 * m ^ 2 * j' 2 = 0 := by linarith
        have hj2 : j' 2 = 0 := (mul_eq_zero.mp hj2_prod).resolve_left hclm
        rw [hk1, hk2] at hc22
        have hj1_prod : c * lam ^ 2 * m ^ 2 * j' 1 = 0 := by linarith
        exact ⟨(mul_eq_zero.mp hj1_prod).resolve_left hclm, hj2⟩
  intro r hr1 hrn
  rw [← hj_le r hrn]
  rcases eq_or_ne r 1 with rfl | hr_ne1
  · exact hj'12.1
  · rcases eq_or_ne r 2 with rfl | hr_ne2
    · exact hj'12.2
    · exact truncateSeq_eq_zero_of_gt (by omega)

/-- When `c ≠ 0` and `a ^ 2 + b ^ 2 ≠ 0`, all coefficients `j r` and `k r` with `3 ≤ r ≤ n`
vanish. -/
theorem theorem1_part1 {a b c d lam m sig : ℝ}
    (hc : c ≠ 0) (hlam : lam ≠ 0) (hm0 : m ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (hab : a ^ 2 + b ^ 2 ≠ 0) (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m))
    {r : ℕ} (hr3 : 3 ≤ r) (hrn : r ≤ n) :
    j r = 0 ∧ k r = 0 :=
  (theorem1 hc hlam hm0 hm1 j k n hsol).1 hab r hr3 hrn

/-- When `c ≠ 0` and `a ^ 2 + b ^ 2 = 0`, all coefficients `j r` with `1 ≤ r ≤ n` and `k r` with
`3 ≤ r ≤ n` vanish. -/
theorem theorem1_part2 {a b c d lam m sig : ℝ}
    (hc : c ≠ 0) (hlam : lam ≠ 0) (hm0 : m ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (hab : a ^ 2 + b ^ 2 = 0) (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m)) :
    (∀ r, 1 ≤ r → r ≤ n → j r = 0) ∧ (∀ r, 3 ≤ r → r ≤ n → k r = 0) :=
  (theorem1 hc hlam hm0 hm1 j k n hsol).2 hab

/-- When `c ≠ 0`, any cnoidal traveling-wave solution truncates to degree at most `2` in both
`η` and `w`. -/
theorem cnoidalEval_eq_deg2_of_c_ne_zero {a b c d lam m sig : ℝ}
    (hc : c ≠ 0) (hlam : lam ≠ 0) (hm0 : m ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m)) :
    cnoidalEval j n lam m = cnoidalEval j (min n 2) lam m ∧
      cnoidalEval k n lam m = cnoidalEval k (min n 2) lam m := by
  have hdeg2 := deg2_bounds_of_c_ne_zero hc hlam hm0 hm1 j k n hsol
  exact ⟨cnoidalEval_eq_min (fun r hr3 hrn ↦ (hdeg2 r hr3 hrn).1) lam m,
    cnoidalEval_eq_min (fun r hr3 hrn ↦ (hdeg2 r hr3 hrn).2) lam m⟩

/-- When `c ≠ 0` and `a ^ 2 + b ^ 2 = 0`, the surface elevation `η` of any cnoidal traveling-wave
solution is constant (`j 0`), yielding only semi-trivial solutions. -/
theorem cnoidalEval_eta_const_of_c_ne_zero_of_sq_add_sq_eq_zero {a b c d lam m sig : ℝ}
    (hc : c ≠ 0) (hlam : lam ≠ 0) (hm0 : m ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (hab : a ^ 2 + b ^ 2 = 0) (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m)) :
    cnoidalEval j n lam m = fun _ ↦ j 0 := by
  have hj := (theorem1_part2 hc hlam hm0 hm1 hab j k n hsol).1
  have hmin : cnoidalEval j n lam m = cnoidalEval j (min n 0) lam m :=
    cnoidalEval_eq_min hj lam m
  rw [hmin]
  ext ξ
  simp

/-! ### Degree termination when `c = 0` -/

/-- When `c = 0`, all coefficients `j r` with `5 ≤ r ≤ n` and `k r` with `3 ≤ r ≤ n` vanish for
any cnoidal traveling-wave solution. -/
theorem theorem2_part1 {a b c d lam m sig : ℝ}
    (hc : c = 0) (hlam : lam ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m)) :
    (∀ r, 5 ≤ r → r ≤ n → j r = 0) ∧ (∀ r, 3 ≤ r → r ≤ n → k r = 0) := by
  have hcoeff := (isAbcdOdeSolution_cnoidalEval_iff hlam hm1 j k n).mp hsol
  set J := maxNz j n
  set K := maxNz k n
  have hJn : J ≤ n := maxNz_le j n
  have hKn : K ≤ n := maxNz_le k n
  have hj_gt : ∀ r ≤ n, J < r → j r = 0 := fun r hrn hr ↦ eq_zero_of_gt_maxNz hrn hr
  have hk_gt : ∀ s ≤ n, K < s → k s = 0 := fun s hsn hs ↦ eq_zero_of_gt_maxNz hsn hs
  have hJK : J ≤ 4 ∧ K ≤ 2 := by
    by_contra hnot
    have hge : 5 ≤ J ∨ 3 ≤ K := by omega
    rcases lt_trichotomy J (2 * K) with hlt | heq | hgt
    · have hK3 : 3 ≤ K := by omega
      have hkK : k K ≠ 0 := apply_maxNz_ne_zero (by omega)
      set q := 2 * K - 1
      have hq2n : q ≤ 2 * n := by omega
      have h2 := (hcoeff q hq2n).2
      rw [abcdCoeff2_def, hc] at h2
      have hlin : (if q + 1 ≤ n then
          -sig * ((q + 1 : ℕ) : ℝ) * k (q + 1) + ((q + 1 : ℕ) : ℝ) * j (q + 1) else 0) = 0 := by
        split_ifs with hqn
        · simp [hj_gt (q + 1) hqn (by omega), hk_gt (q + 1) hqn (by omega)]
        · rfl
      have hquad : quadCoeff k k n q = ((q + 1 : ℕ) : ℝ) * k K * k K :=
        quadCoeff_top hKn hKn hk_gt hk_gt (by omega)
      have ht2 : thirdDerivCoeff k n lam m q = 0 :=
        thirdDerivCoeff_eq_zero_of_lt hk_gt lam m (by omega)
      rw [hlin, hquad, ht2] at h2
      have hq1_cast : ((q + 1 : ℕ) : ℝ) = 2 * (K : ℝ) := by
        have : q + 1 = 2 * K := by omega
        exact_mod_cast this
      rw [hq1_cast] at h2
      have hprod : (K : ℝ) * k K ^ 2 = 0 := by linarith
      have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hKpos (pow_ne_zero 2 hkK) hprod
    · have hK3 : 3 ≤ K := by omega
      have hJ6 : 6 ≤ J := by omega
      have hjJ : j J ≠ 0 := apply_maxNz_ne_zero (by omega)
      have hkK : k K ≠ 0 := apply_maxNz_ne_zero (by omega)
      set q := J + K - 1
      have hq2n : q ≤ 2 * n := by omega
      have h1 := (hcoeff q hq2n).1
      rw [abcdCoeff1_def] at h1
      have hlin : (if q + 1 ≤ n then
          -sig * ((q + 1 : ℕ) : ℝ) * j (q + 1) + ((q + 1 : ℕ) : ℝ) * k (q + 1) else 0) = 0 := by
        split_ifs with hqn
        · simp [hj_gt (q + 1) hqn (by omega), hk_gt (q + 1) hqn (by omega)]
        · rfl
      have hquad : quadCoeff j k n q = ((q + 1 : ℕ) : ℝ) * j J * k K :=
        quadCoeff_top hJn hKn hj_gt hk_gt (by omega)
      have ht1 : thirdDerivCoeff k n lam m q = 0 :=
        thirdDerivCoeff_eq_zero_of_lt hk_gt lam m (by omega)
      have ht2 : thirdDerivCoeff j n lam m q = 0 :=
        thirdDerivCoeff_eq_zero_of_lt hj_gt lam m (by omega)
      rw [hlin, hquad, ht1, ht2] at h1
      have hprod : ((q + 1 : ℕ) : ℝ) * j J * k K = 0 := by linarith
      have hqpos : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (mul_ne_zero hqpos hjJ) hkK hprod
    · have hJ5 : 5 ≤ J := by omega
      have hjJ : j J ≠ 0 := apply_maxNz_ne_zero (by omega)
      set q := J - 1
      have hq2n : q ≤ 2 * n := by omega
      have h2 := (hcoeff q hq2n).2
      rw [abcdCoeff2_def, hc] at h2
      have hq1_eq : q + 1 = J := by omega
      have hlin : (if q + 1 ≤ n then
          -sig * ((q + 1 : ℕ) : ℝ) * k (q + 1) + ((q + 1 : ℕ) : ℝ) * j (q + 1) else 0) =
          (J : ℝ) * j J := by
        split_ifs with hqn
        · simp [hq1_eq, hk_gt J hJn (by omega)]
        · omega
      have hquad : quadCoeff k k n q = 0 :=
        quadCoeff_eq_zero_of_lt hk_gt hk_gt (by omega)
      have ht2 : thirdDerivCoeff k n lam m q = 0 :=
        thirdDerivCoeff_eq_zero_of_lt hk_gt lam m (by omega)
      rw [hlin, hquad, ht2] at h2
      have hprod : (J : ℝ) * j J = 0 := by linarith
      have hJpos : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hJpos hjJ hprod
  exact ⟨fun r hr5 hrn ↦ hj_gt r hrn (by omega), fun r hr3 hrn ↦ hk_gt r hrn (by omega)⟩

/-- Degree termination for periodic traveling-wave solutions when `c = 0`: if `b ^ 2 + d ^ 2 ≠ 0`,
then `j r = 0` for all `r ≥ 5` and `k r = 0` for all `r ≥ 3`; if `b ^ 2 + d ^ 2 = 0` under
admissible parameters, then `j r = k r = 0` for all `r ≥ 1`. -/
theorem theorem2 {a b c d lam m sig : ℝ}
    (hpar : IsAbcdParams a b c d) (hc : c = 0) (hlam : lam ≠ 0) (hm0 : m ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m)) :
    (b ^ 2 + d ^ 2 ≠ 0 →
      (∀ r, 5 ≤ r → r ≤ n → j r = 0) ∧ (∀ r, 3 ≤ r → r ≤ n → k r = 0)) ∧
      (b ^ 2 + d ^ 2 = 0 → ∀ r, 1 ≤ r → r ≤ n → j r = 0 ∧ k r = 0) := by
  have hp1 := theorem2_part1 hc hlam hm1 j k n hsol
  refine ⟨fun _ ↦ hp1, fun hbd ↦ ?_⟩
  have hb : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
  have hd : d = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
  have hsum := hpar.sum_eq
  have ha : a = 1 / 3 := by linarith
  have hk_ge5 : ∀ r, 5 ≤ r → r ≤ n → k r = 0 := fun r hr5 hrn ↦ hp1.2 r (by omega) hrn
  let j' := truncateSeq j n 4
  let k' := truncateSeq k n 4
  have hj_le : ∀ r ≤ n, j' r = j r := fun _ hrn ↦ truncateSeq_eq_of_le hp1.1 hrn
  have hk_le : ∀ r ≤ n, k' r = k r := fun _ hrn ↦ truncateSeq_eq_of_le hk_ge5 hrn
  have heta_eq : cnoidalEval j n lam m = cnoidalEval j' 4 lam m :=
    cnoidalEval_eq_truncateSeq hp1.1 lam m
  have hw_eq : cnoidalEval k n lam m = cnoidalEval k' 4 lam m :=
    cnoidalEval_eq_truncateSeq hk_ge5 lam m
  rw [heta_eq, hw_eq] at hsol
  have hcoeff4 := (isAbcdOdeSolution_cnoidalEval_iff hlam hm1 j' k' 4).mp hsol
  have hk'3 : k' 3 = 0 := by
    by_cases h3n : 3 ≤ n
    · rw [hk_le 3 h3n]
      exact hp1.2 3 le_rfl h3n
    · dsimp [k', truncateSeq]
      simp [show ¬ (3 ≤ min n 4) by omega]
  have hk'4 : k' 4 = 0 := by
    by_cases h4n : 4 ≤ n
    · rw [hk_le 4 h4n]
      exact hp1.2 4 (by decide) h4n
    · dsimp [k', truncateSeq]
      simp [show ¬ (4 ≤ min n 4) by omega]
  have hc15 := (hcoeff4 5 (by decide)).1
  have hc23 := (hcoeff4 3 (by decide)).2
  have h15_eq : abcdCoeff1 j' k' 4 a b lam m sig 5 = 6 * j' 4 * k' 2 := by
    simp [abcdCoeff1_def, quadCoeff_def, thirdDerivCoeff_def, sum_range_succ, ha, hb, hk'3, hk'4]
  have h23_eq : abcdCoeff2 j' k' 4 c d lam m sig 3 = 4 * j' 4 + 2 * k' 2 ^ 2 := by
    simp [abcdCoeff2_def, quadCoeff_def, thirdDerivCoeff_def, sum_range_succ, hc, hd, hk'3, hk'4]
    ring
  rw [h15_eq] at hc15
  rw [h23_eq] at hc23
  have hj'4_k'2 : j' 4 = 0 ∧ k' 2 = 0 := by
    have hmul : j' 4 * k' 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hj4 | hk2
    · exact ⟨hj4, by nlinarith⟩
    · exact ⟨by nlinarith, hk2⟩
  have hc22 := (hcoeff4 2 (by decide)).2
  have h22_eq : abcdCoeff2 j' k' 4 c d lam m sig 2 = 3 * j' 3 := by
    simp [abcdCoeff2_def, quadCoeff_def, thirdDerivCoeff_def, sum_range_succ, hc, hd,
      hj'4_k'2.2, hk'3]
  rw [h22_eq] at hc22
  have hj'3 : j' 3 = 0 := by linarith
  have hc21 := (hcoeff4 1 (by decide)).2
  have hc12 := (hcoeff4 2 (by decide)).1
  have h21_eq : abcdCoeff2 j' k' 4 c d lam m sig 1 = k' 1 ^ 2 + 2 * j' 2 := by
    simp [abcdCoeff2_def, quadCoeff_def, thirdDerivCoeff_def, sum_range_succ, hc, hd,
      hj'4_k'2.1, hj'4_k'2.2, hk'4]
    ring
  have h12_eq : abcdCoeff1 j' k' 4 a b lam m sig 2 =
      -2 * lam ^ 2 * m ^ 2 * k' 1 + 3 * j' 2 * k' 1 := by
    simp [abcdCoeff1_def, quadCoeff_def, thirdDerivCoeff_def, sum_range_succ, ha, hb,
      hj'3, hj'4_k'2.2, hk'3]
    ring
  rw [h21_eq] at hc21
  rw [h12_eq] at hc12
  have hquad_k1 : k' 1 * (4 * lam ^ 2 * m ^ 2 + 3 * k' 1 ^ 2) = 0 := by
    have hj2_val : j' 2 = -(1 / 2) * k' 1 ^ 2 := by linarith
    rw [hj2_val] at hc12
    linarith
  have hpos : 0 < 4 * lam ^ 2 * m ^ 2 + 3 * k' 1 ^ 2 := by positivity
  have hk'1 : k' 1 = 0 := (mul_eq_zero.mp hquad_k1).resolve_right (ne_of_gt hpos)
  have hj'2 : j' 2 = 0 := by nlinarith
  have hc20 := (hcoeff4 0 (by decide)).2
  have h20_eq : abcdCoeff2 j' k' 4 c d lam m sig 0 = j' 1 := by
    simp [abcdCoeff2_def, quadCoeff_def, thirdDerivCoeff_def, sum_range_succ, hc, hd,
      hj'3, hk'1, hk'3]
  rw [h20_eq] at hc20
  have hj'1 : j' 1 = 0 := hc20
  intro r hr1 hrn
  rw [← hj_le r hrn, ← hk_le r hrn]
  rcases eq_or_ne r 1 with rfl | hr_ne1
  · exact ⟨hj'1, hk'1⟩
  · rcases eq_or_ne r 2 with rfl | hr_ne2
    · exact ⟨hj'2, hj'4_k'2.2⟩
    · rcases eq_or_ne r 3 with rfl | hr_ne3
      · exact ⟨hj'3, hk'3⟩
      · rcases eq_or_ne r 4 with rfl | hr_ne4
        · exact ⟨hj'4_k'2.1, hk'4⟩
        · exact ⟨truncateSeq_eq_zero_of_gt (by omega), truncateSeq_eq_zero_of_gt (by omega)⟩

/-- When `c = 0` and `b ^ 2 + d ^ 2 = 0` under admissible parameters, all coefficients `j r` and
`k r` with `1 ≤ r ≤ n` vanish. -/
theorem theorem2_part2 {a b c d lam m sig : ℝ}
    (hpar : IsAbcdParams a b c d) (hc : c = 0) (hlam : lam ≠ 0) (hm0 : m ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (hbd : b ^ 2 + d ^ 2 = 0) (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m))
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    j r = 0 ∧ k r = 0 :=
  (theorem2 hpar hc hlam hm0 hm1 j k n hsol).2 hbd r hr1 hrn

/-- When `c = 0`, any cnoidal traveling-wave solution truncates to degree at most `4` in `η` and
degree at most `2` in `w`. -/
theorem cnoidalEval_eq_deg4_deg2_of_c_eq_zero {a b c d lam m sig : ℝ}
    (hc : c = 0) (hlam : lam ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m)) :
    cnoidalEval j n lam m = cnoidalEval j (min n 4) lam m ∧
      cnoidalEval k n lam m = cnoidalEval k (min n 2) lam m := by
  have hp1 := theorem2_part1 hc hlam hm1 j k n hsol
  exact ⟨cnoidalEval_eq_min hp1.1 lam m, cnoidalEval_eq_min hp1.2 lam m⟩

/-- When `c = 0` and `b ^ 2 + d ^ 2 = 0` under admissible parameters, any cnoidal traveling-wave
solution is trivial (`η = j 0` and `w = k 0`). -/
theorem cnoidalEval_const_of_c_eq_zero_of_sq_add_sq_eq_zero {a b c d lam m sig : ℝ}
    (hpar : IsAbcdParams a b c d) (hc : c = 0) (hlam : lam ≠ 0) (hm0 : m ≠ 0) (hm1 : m ^ 2 ≤ 1)
    (hbd : b ^ 2 + d ^ 2 = 0) (j k : ℕ → ℝ) (n : ℕ)
    (hsol : IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m)) :
    cnoidalEval j n lam m = (fun _ ↦ j 0) ∧ cnoidalEval k n lam m = (fun _ ↦ k 0) := by
  have hjk := (theorem2 hpar hc hlam hm0 hm1 j k n hsol).2 hbd
  have hminj : cnoidalEval j n lam m = cnoidalEval j (min n 0) lam m :=
    cnoidalEval_eq_min (fun r hr1 hrn ↦ (hjk r hr1 hrn).1) lam m
  have hmink : cnoidalEval k n lam m = cnoidalEval k (min n 0) lam m :=
    cnoidalEval_eq_min (fun r hr1 hrn ↦ (hjk r hr1 hrn).2) lam m
  rw [hminj, hmink]
  constructor <;> (ext ξ; simp)

end Papers.arxiv_2402_16756

end
