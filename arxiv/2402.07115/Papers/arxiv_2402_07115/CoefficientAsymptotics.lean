module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Simple error bounds for an
   asymptotic expansion of the partition function", arXiv:2402.07115,
   https://arxiv.org/abs/2402.07115, DOI: https://doi.org/10.1007/s11139-024-00958-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07115.Defs

import PaperLib.Combinatorics.Enumerative.Kazarinoff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Asymptotic Bounds and Equivalents for Expansion Coefficients and Threshold

This module establishes explicit upper bounds for the partition asymptotic expansion coefficients
$c_{2m}$ and $c_{2m+1}$ via Kazarinoff's central binomial inequality, proves the Weierstrass
product inequality and the elementary Second Proof asymptotic formulas for $c_{2m}$ and
$c_{2m+1}$, and proves the first-order asymptotic $\nu_N(C) \sim \frac{6}{\pi^2}(N \ln N)^2$ for
the Lambert $W_{-1}$ threshold $\nu_N(C)$.

## Main declarations

* `Papers.arxiv_2402_07115.abs_coeffC_two_mul_le`, `Papers.arxiv_2402_07115.coeffC_two_mul_le`,
  `Papers.arxiv_2402_07115.abs_coeffC_two_mul_add_one_le`,
  `Papers.arxiv_2402_07115.neg_le_coeffC_two_mul_add_one`: explicit Kazarinoff-type bounds on
  $|c_{2m}|$, $c_{2m}$, $|c_{2m+1}|$, and $-c_{2m+1}$.
* `Papers.arxiv_2402_07115.one_sub_sum_le_prod_one_sub`:
  subtractive Weierstrass product inequality for finite products $\prod_{i \in s} (1 - a_i)$
  with $0 \le a_i \le 1$.
* `Papers.arxiv_2402_07115.le_tildeCoeff_two_mul`,
  `Papers.arxiv_2402_07115.le_abs_tildeCoeff_two_mul_add_one`: Second Proof lower bounds on
  $\widetilde{c}_{2m}$ and $|\widetilde{c}_{2m+1}|$.
* `Papers.arxiv_2402_07115.isEquivalent_coeffC_two_mul`,
  `Papers.arxiv_2402_07115.isEquivalent_coeffC_two_mul_add_one`: asymptotic equivalents for
  $c_{2m}$ (`\eqref{eq11}`) and $c_{2m+1}$ (`\eqref{eq12}`).
* `Papers.arxiv_2402_07115.isEquivalent_nu`: asymptotic equivalence
  $\nu_N(C) \sim \frac{6}{\pi^2}(N \ln N)^2$ as $N \to \infty$ for fixed $C > 0$.

## Source correspondence

* `main.tex` (arXiv:2402.07115):
  - `\label{lemma2}` (lines 250--281): `Papers.arxiv_2402_07115.abs_coeffC_two_mul_le`,
    `Papers.arxiv_2402_07115.coeffC_two_mul_le`,
    `Papers.arxiv_2402_07115.abs_coeffC_two_mul_add_one_le`,
    `Papers.arxiv_2402_07115.neg_le_coeffC_two_mul_add_one`.
  - `\label{appendix}`, `\eqref{eq11}`, `\eqref{eq12}` (lines 97--103, 398--449):
    `Papers.arxiv_2402_07115.one_sub_sum_le_prod_one_sub`,
    `Papers.arxiv_2402_07115.le_tildeCoeff_two_mul`,
    `Papers.arxiv_2402_07115.le_abs_tildeCoeff_two_mul_add_one`,
    `Papers.arxiv_2402_07115.isEquivalent_coeffC_two_mul`,
    `Papers.arxiv_2402_07115.isEquivalent_coeffC_two_mul_add_one`.
  - Line 112: `Papers.arxiv_2402_07115.isEquivalent_nu`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter
open scoped Asymptotics Nat Topology

namespace Papers.arxiv_2402_07115

/-! ### Combinatorial and algebraic helpers -/

private lemma factorial_mul_prod_range (a k : ℕ) :
    a ! * ∏ j ∈ Finset.range k, (a + j + 1) = (a + k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.mul_comm _ (a + k + 1),
      ← Nat.factorial_succ]

private lemma four_mul_sqrt_six_pow (n : ℕ) :
    (4 * Real.sqrt 6) ^ n = 2 ^ n * (Real.sqrt 24) ^ n := by
  have hsq : (4 * Real.sqrt 6) ^ 2 = (2 * Real.sqrt 24) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hbase : 4 * Real.sqrt 6 = 2 * Real.sqrt 24 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  rw [hbase, mul_pow]

private lemma pi_rpow_three_halves : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma abs_coeffC_eq_abs_tildeCoeff_div (n : ℕ) :
    |coeffC n| = |tildeCoeff n| / (4 * Real.sqrt 6) ^ n := by
  have hbase_pos : 0 < (4 * Real.sqrt 6) ^ n := by positivity
  have habs : |(4 * Real.sqrt 6) ^ n| = (4 * Real.sqrt 6) ^ n := abs_of_pos hbase_pos
  rw [tildeCoeff_def, abs_mul, habs, mul_div_cancel_left₀ _ hbase_pos.ne']

private lemma sqrt_mul_sqrt_eq {x r d : ℝ} (hx : 0 ≤ x) (h : x * r = 2 * x ^ 2 / d) :
    Real.sqrt x * Real.sqrt r = Real.sqrt 2 * x / Real.sqrt d := by
  rw [← Real.sqrt_mul hx, h, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq hx]

private lemma sqrt_pi_add_quarter {y d : ℝ} (hd : 0 ≤ d) (h : y + 1 / 4 = d / 4) :
    Real.sqrt (Real.pi * (y + 1 / 4)) = Real.sqrt Real.pi * Real.sqrt d / 2 := by
  rw [Real.sqrt_mul Real.pi_pos.le, h, Real.sqrt_div hd,
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

private lemma coeff_prefactor_eq {c x d p : ℝ} (hd : 0 < d) :
    (6 / Real.pi) * c * x * (p / (Real.sqrt Real.pi * Real.sqrt d / 2)) =
      (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * c * (Real.sqrt 2 * x / Real.sqrt d) * p := by
  rw [pi_rpow_three_halves]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hd).ne']
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]

private lemma choose_two_mul_add_one_mul_eq {m k : ℕ} (hk : k ≤ m) :
    ((2 * m + 1).choose (m - k) : ℝ) * ((m + 1 + k : ℕ) : ℝ) =
      (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) *
        ∏ j ∈ Finset.range k, (1 - (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1)) := by
  set P₁ : ℕ := ∏ j ∈ Finset.range k, (m - k + j + 1)
  set P₂ : ℕ := ∏ j ∈ Finset.range k, (m + j + 1)
  have hP₁ : (m - k)! * P₁ = m ! := by
    simpa [P₁, Nat.sub_add_cancel hk] using factorial_mul_prod_range (m - k) k
  have hP₂ : m ! * P₂ = (m + k)! := factorial_mul_prod_range m k
  have hch1 : (2 * m + 1).choose (m - k) * (m - k)! * (m + 1 + k)! = (2 * m + 1)! := by
    simpa [show 2 * m + 1 - (m - k) = m + 1 + k by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : m - k ≤ 2 * m + 1)
  have hch2 : (2 * m).choose m * m ! * m ! = (2 * m)! := by
    simpa [show 2 * m - m = m by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  have hfac1 : (m + 1 + k) * (m + k)! = (m + 1 + k)! := by
    rw [show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ]
  have hnat :
      (2 * m + 1).choose (m - k) * (m + 1 + k) * P₂ * ((m - k)! * m !) =
        (2 * m + 1) * (2 * m).choose m * P₁ * ((m - k)! * m !) := by
    calc
      (2 * m + 1).choose (m - k) * (m + 1 + k) * P₂ * ((m - k)! * m !)
        = (2 * m + 1).choose (m - k) * (m - k)! * ((m + 1 + k) * (m ! * P₂)) := by ring
      _ = (2 * m + 1)! := by rw [hP₂, hfac1]; exact hch1
      _ = (2 * m + 1) * ((2 * m).choose m * m ! * m !) := by rw [hch2, Nat.factorial_succ (2 * m)]
      _ = (2 * m + 1) * (2 * m).choose m * m ! * ((m - k)! * P₁) := by rw [hP₁]; ring
      _ = (2 * m + 1) * (2 * m).choose m * P₁ * ((m - k)! * m !) := by ring
  have hnat' :
      (2 * m + 1).choose (m - k) * (m + 1 + k) * P₂ = (2 * m + 1) * (2 * m).choose m * P₁ :=
    Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hnat
  have hsub_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have hprod :
      ∏ j ∈ Finset.range k, (1 - (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1)) = (P₁ : ℝ) / (P₂ : ℝ) := by
    have hcongr :
        ∏ j ∈ Finset.range k, (1 - (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1)) =
          ∏ j ∈ Finset.range k, ((m - k + j + 1 : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      rw [hsub_cast]
      field_simp [(by positivity : (m : ℝ) + (j : ℝ) + 1 ≠ 0)]
      ring
    rw [hcongr, Finset.prod_div_distrib]
    simp [P₁, P₂]
  have hP₂_pos : (0 : ℝ) < (P₂ : ℝ) := by
    exact_mod_cast Finset.prod_pos fun j _ ↦ Nat.succ_pos _
  rw [hprod, mul_div_assoc', eq_div_iff hP₂_pos.ne']
  exact_mod_cast hnat'

private lemma choose_two_mul_add_two_mul_eq {m k : ℕ} (hk : k ≤ m + 1) :
    ((2 * m + 2).choose (m + 1 - k) : ℝ) * ((m + 1 + k : ℕ) : ℝ) =
      ((m : ℝ) + 1) * ((2 * m + 2).choose (m + 1) : ℝ) *
        ∏ j ∈ Finset.range k, (1 - ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1)) := by
  cases k with
  | zero => simp; ring
  | succ k' =>
    set k : ℕ := k' + 1
    set Q₁ : ℕ := ∏ j ∈ Finset.range k, (m + 1 - k + j + 1)
    set Q₂ : ℕ := ∏ j ∈ Finset.range k, (m + j + 1)
    have hQ₁ : (m + 1 - k)! * Q₁ = (m + 1)! := by
      simpa [Q₁, Nat.sub_add_cancel hk] using factorial_mul_prod_range (m + 1 - k) k
    have hQ₂ : m ! * Q₂ = (m + k)! := factorial_mul_prod_range m k
    have hch1 : (2 * m + 2).choose (m + 1 - k) * (m + 1 - k)! * (m + 1 + k)! = (2 * m + 2)! := by
      simpa [show 2 * m + 2 - (m + 1 - k) = m + 1 + k by omega] using
        Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 - k ≤ 2 * m + 2)
    have hch2 : (2 * m + 2).choose (m + 1) * (m + 1)! * (m + 1)! = (2 * m + 2)! := by
      simpa [show 2 * m + 2 - (m + 1) = m + 1 by omega] using
        Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * m + 2)
    have hfac1 : (m + 1 + k) * (m + k)! = (m + 1 + k)! := by
      rw [show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ]
    have hfac2 : (m + 1) * m ! = (m + 1)! := Nat.factorial_succ m
    have hnat :
        (2 * m + 2).choose (m + 1 - k) * (m + 1 + k) * Q₂ * ((m + 1 - k)! * m !) =
          (m + 1) * (2 * m + 2).choose (m + 1) * Q₁ * ((m + 1 - k)! * m !) := by
      calc
        (2 * m + 2).choose (m + 1 - k) * (m + 1 + k) * Q₂ * ((m + 1 - k)! * m !)
          = (2 * m + 2).choose (m + 1 - k) * (m + 1 - k)! * ((m + 1 + k) * (m ! * Q₂)) := by ring
        _ = (2 * m + 2)! := by rw [hQ₂, hfac1]; exact hch1
        _ = (2 * m + 2).choose (m + 1) * (m + 1)! * (m + 1)! := hch2.symm
        _ = (2 * m + 2).choose (m + 1) * ((m + 1) * m !) * ((m + 1 - k)! * Q₁) := by
            rw [hfac2, hQ₁]
        _ = (m + 1) * (2 * m + 2).choose (m + 1) * Q₁ * ((m + 1 - k)! * m !) := by ring
    have hnat' :
        (2 * m + 2).choose (m + 1 - k) * (m + 1 + k) * Q₂ =
          (m + 1) * (2 * m + 2).choose (m + 1) * Q₁ :=
      Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hnat
    have hsub_cast : ((m + 1 - k : ℕ) : ℝ) = (m : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    have hprod :
        ∏ j ∈ Finset.range k, (1 - ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1)) =
          (Q₁ : ℝ) / (Q₂ : ℝ) := by
      have hcongr :
          ∏ j ∈ Finset.range k, (1 - ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1)) =
            ∏ j ∈ Finset.range k,
              ((m + 1 - k + j + 1 : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        push_cast
        rw [hsub_cast]
        push_cast [k]
        field_simp [(by positivity : (m : ℝ) + (j : ℝ) + 1 ≠ 0)]
        ring
      rw [hcongr, Finset.prod_div_distrib]
      simp [Q₁, Q₂]
    have hQ₂_pos : (0 : ℝ) < (Q₂ : ℝ) := by
      exact_mod_cast Finset.prod_pos fun j _ ↦ Nat.succ_pos _
    rw [hprod, mul_div_assoc', eq_div_iff hQ₂_pos.ne']
    exact_mod_cast hnat'

private lemma abs_tildeCoeff_two_mul_eq_prod_sum (m : ℕ) :
    |tildeCoeff (2 * m)| =
      (6 / Real.pi) * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) *
        ∑ k ∈ Finset.range (m + 1),
          (∏ j ∈ Finset.range k, (1 - (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1))) *
            ((Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) := by
  rw [abs_tildeCoeff_two_mul, ← Finset.sum_range_reflect _ (m + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show m + 1 - 1 - k = m - k by omega, show 2 * m + 1 - (m - k) = m + 1 + k by omega,
    show 2 * m + 1 - 2 * (m - k) = 2 * k + 1 by omega, show 2 * m - 2 * (m - k) = 2 * k by omega]
  have hpow : (Real.pi / 6) ^ (2 * k) = (6 / Real.pi) * (Real.pi / 6) ^ (2 * k + 1) := by
    rw [pow_succ']
    field_simp [Real.pi_ne_zero]
  rw [hpow, div_mul_eq_mul_div, ← mul_assoc _ _ ((Real.pi / 6) ^ (2 * k + 1)),
    choose_two_mul_add_one_mul_eq hk_le]
  ring

private lemma abs_tildeCoeff_two_mul_add_one_eq_prod_sum (m : ℕ) :
    |tildeCoeff (2 * m + 1)| =
      (6 / Real.pi) * ((m : ℝ) + 1) * ((2 * m + 2).choose (m + 1) : ℝ) *
        ∑ k ∈ Finset.range (m + 2),
          (∏ j ∈ Finset.range k, (1 - ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1))) *
            ((Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) := by
  rw [abs_tildeCoeff_two_mul_add_one, ← Finset.sum_range_reflect _ (m + 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show m + 2 - 1 - k = m + 1 - k by omega, show 2 * m + 2 - (m + 1 - k) = m + 1 + k by omega,
    show 2 * m + 2 - 2 * (m + 1 - k) = 2 * k by omega,
    show (2 * m + 1 : ℤ) - 2 * ((m + 1 - k : ℕ) : ℤ) = (2 * k : ℤ) - 1 by omega]
  have hpi6 : Real.pi / 6 ≠ 0 := by positivity [Real.pi_pos]
  have hzpow :
      (Real.pi / 6) ^ ((2 * k : ℤ) - 1) = (6 / Real.pi) * (Real.pi / 6) ^ (2 * k) := by
    rw [sub_eq_add_neg, zpow_add₀ hpi6, zpow_neg_one,
      show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    field_simp [Real.pi_ne_zero]
  rw [hzpow, div_mul_eq_mul_div, ← mul_assoc _ _ ((Real.pi / 6) ^ (2 * k)),
    choose_two_mul_add_two_mul_eq hk_le]
  ring

private lemma nat_div_mem_Icc {a b : ℕ} (h : a ≤ b) (hb : 0 < b) :
    0 ≤ (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) ≤ 1 :=
  ⟨by positivity, (div_le_one (by exact_mod_cast hb)).mpr (by exact_mod_cast h)⟩

private lemma even_term_mem_Icc {m k j : ℕ} (hk : k ≤ m) :
    0 ≤ (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1) ∧ (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1) ≤ 1 := by
  simpa [Nat.cast_add, Nat.cast_one] using
    nat_div_mem_Icc (a := k) (b := m + j + 1) (by omega) (by omega)

private lemma odd_term_mem_Icc {m k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m + 1) :
    0 ≤ ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1) ∧
      ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1) ≤ 1 := by
  rw [show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk1, Nat.cast_one]]
  simpa [Nat.cast_add, Nat.cast_one] using
    nat_div_mem_Icc (a := k - 1) (b := m + j + 1) (by omega) (by omega)

private lemma one_sub_mem_Icc {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : 0 ≤ 1 - x ∧ 1 - x ≤ 1 :=
  ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

private lemma sum_range_le_succ {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k ≤ ∑ k ∈ Finset.range (n + 1), f k := by
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (hf n)

private lemma sum_div_add_le {x : ℝ} (hx : 0 ≤ x) (m k : ℕ) :
    ∑ j ∈ Finset.range k, x / ((m : ℝ) + (j : ℝ) + 1) ≤ (k : ℝ) * x / ((m : ℝ) + 1) := by
  calc
    ∑ j ∈ Finset.range k, x / ((m : ℝ) + (j : ℝ) + 1)
      ≤ ∑ _j ∈ Finset.range k, x / ((m : ℝ) + 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        gcongr
        linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    _ = (k : ℝ) * x / ((m : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma sum_prod_mul_le {n : ℕ} {p t : ℕ → ℝ}
    (hp : ∀ k ∈ Finset.range n, p k ≤ 1) (ht : ∀ k, 0 ≤ t k) :
    ∑ k ∈ Finset.range n, p k * t k ≤ ∑ k ∈ Finset.range n, t k := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  simpa using mul_le_mul_of_nonneg_right (hp k hk) (ht k)

private lemma factorial_add_two_real (n : ℕ) :
    ((Nat.factorial (n + 2) : ℕ) : ℝ) =
      ((n : ℝ) + 2) * (((n : ℝ) + 1) * ((Nat.factorial n : ℕ) : ℝ)) := by
  have h : Nat.factorial (n + 2) = (n + 2) * ((n + 1) * Nat.factorial n) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
  exact_mod_cast h

private lemma sum_one_sub_mul {s : Finset ℕ} (a b : ℕ → ℝ) :
    ∑ k ∈ s, (1 - a k) * b k = ∑ k ∈ s, b k - ∑ k ∈ s, a k * b k := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma one_sub_mul_sum_le {S S' R c : ℝ} (hc : 0 ≤ c) (hS : S' ≤ S) (hR : R ≤ c * S') :
    (1 - c) * S ≤ S - R := by
  nlinarith [mul_le_mul_of_nonneg_left hS hc]

private lemma partial_sum_sinh_le (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) ≤
      Real.sinh (Real.pi / 6) := by
  have hs := Real.hasSum_sinh (Real.pi / 6)
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum (Finset.range (m + 1)) fun k _ ↦ by positivity [Real.pi_pos]

private lemma partial_sum_cosh_le (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2),
        (Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ) ≤
      Real.cosh (Real.pi / 6) := by
  have hs := Real.hasSum_cosh (Real.pi / 6)
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum (Finset.range (m + 2)) fun k _ ↦ by positivity [Real.pi_pos]

private lemma sinh_pi_div_six_pos : 0 < Real.sinh (Real.pi / 6) := by
  have h0 : (Real.pi / 6) ≤ Real.sinh (Real.pi / 6) := by simpa using partial_sum_sinh_le 0
  linarith [Real.pi_pos]

private lemma cosh_pi_div_six_pos : 0 < Real.cosh (Real.pi / 6) := by
  have h0 : (1 : ℝ) ≤ Real.cosh (Real.pi / 6) := by
    have hs := Real.hasSum_cosh (Real.pi / 6)
    rw [← hs.tsum_eq]
    simpa using hs.summable.sum_le_tsum (Finset.range 1) fun k _ ↦ by positivity [Real.pi_pos]
  linarith

/-! ### Explicit bounds on $c_{2m}$ and $c_{2m+1}$ -/

/-- Explicit Kazarinoff upper bound on $|c_{2m}|$ for every $m \in \mathbb{N}$. -/
theorem abs_coeffC_two_mul_le (m : ℕ) :
    |coeffC (2 * m)| ≤
      (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
        (Real.sqrt (2 * (m : ℝ) + 1) / (Real.sqrt 24) ^ (2 * m)) *
        Real.sqrt (1 + 1 / (4 * (m : ℝ) + 1)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hprod_le : ∀ k ∈ Finset.range (m + 1),
      ∏ j ∈ Finset.range k, (1 - (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1)) ≤ 1 := fun k hk ↦ by
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact Finset.prod_le_one₀ (fun j _ ↦ (one_sub_mem_Icc (even_term_mem_Icc hk_le)).1)
      (fun j _ ↦ (one_sub_mem_Icc (even_term_mem_Icc hk_le)).2)
  have hsum_le :
      ∑ k ∈ Finset.range (m + 1),
          (∏ j ∈ Finset.range k, (1 - (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1))) *
            ((Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ≤
        Real.sinh (Real.pi / 6) :=
    (sum_prod_mul_le hprod_le fun _ ↦ by positivity).trans (partial_sum_sinh_le m)
  have hkaz := Nat.two_mul_choose_le_four_pow_div_sqrt_pi_add_quarter m
  have h4_eq : (4 : ℝ) ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hsqrt_id :
      Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (1 + 1 / (4 * (m : ℝ) + 1)) =
        Real.sqrt 2 * (2 * (m : ℝ) + 1) / Real.sqrt (4 * (m : ℝ) + 1) := by
    refine sqrt_mul_sqrt_eq (by positivity) ?_
    field_simp [(by positivity : 4 * (m : ℝ) + 1 ≠ 0)]
    ring
  have hden_id :
      Real.sqrt (Real.pi * ((m : ℝ) + 1 / 4)) =
        Real.sqrt Real.pi * Real.sqrt (4 * (m : ℝ) + 1) / 2 :=
    sqrt_pi_add_quarter (by positivity) (by ring)
  have htilde_le :
      |tildeCoeff (2 * m)| ≤
        (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
          Real.sqrt (2 * (m : ℝ) + 1) * 2 ^ (2 * m) * Real.sqrt (1 + 1 / (4 * (m : ℝ) + 1)) := by
    rw [abs_tildeCoeff_two_mul_eq_prod_sum]
    have hpre_nn : 0 ≤ (6 / Real.pi) * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
      positivity
    have hmul1 := mul_le_mul_of_nonneg_left hsum_le hpre_nn
    have hmul2 :
        (6 / Real.pi) * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) * Real.sinh (Real.pi / 6) ≤
          (6 / Real.pi) * Real.sinh (Real.pi / 6) * (2 * (m : ℝ) + 1) *
            (2 ^ (2 * m) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 4))) := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkaz (by positivity : 0 ≤ (6 / Real.pi) * (2 * (m : ℝ) + 1)))
        sinh_pi_div_six_pos.le
      rw [h4_eq] at h
      exact h.trans_eq (by ring)
    refine (hmul1.trans hmul2).trans_eq ?_
    rw [hden_id, coeff_prefactor_eq (by positivity : 0 < 4 * (m : ℝ) + 1), ← hsqrt_id]
    ring
  rw [abs_coeffC_eq_abs_tildeCoeff_div, div_le_iff₀ (by positivity)]
  refine htilde_le.trans_eq ?_
  rw [four_mul_sqrt_six_pow]
  field_simp [(by positivity : (Real.sqrt 24) ^ (2 * m) ≠ 0)]

/-- Explicit Kazarinoff upper bound on $c_{2m}$ for every $m \in \mathbb{N}$. -/
theorem coeffC_two_mul_le (m : ℕ) :
    coeffC (2 * m) ≤
      (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
        (Real.sqrt (2 * (m : ℝ) + 1) / (Real.sqrt 24) ^ (2 * m)) *
        Real.sqrt (1 + 1 / (4 * (m : ℝ) + 1)) := by
  simpa [abs_coeffC_two_mul] using abs_coeffC_two_mul_le m

/-- Explicit Kazarinoff upper bound on $|c_{2m+1}|$ for every $m \in \mathbb{N}$. -/
theorem abs_coeffC_two_mul_add_one_le (m : ℕ) :
    |coeffC (2 * m + 1)| ≤
      (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
        (Real.sqrt (2 * (m : ℝ) + 2) / (Real.sqrt 24) ^ (2 * m + 1)) *
        Real.sqrt (1 - 1 / (4 * (m : ℝ) + 5)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hprod_le : ∀ k ∈ Finset.range (m + 2),
      ∏ j ∈ Finset.range k, (1 - ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1)) ≤ 1 := by
    intro k hk
    rcases k with _ | k'
    · simp
    · have hk1 : 1 ≤ k' + 1 := Nat.succ_pos k'
      have hk_le : k' + 1 ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.prod_le_one₀ (fun j _ ↦ (one_sub_mem_Icc (odd_term_mem_Icc hk1 hk_le)).1)
        (fun j _ ↦ (one_sub_mem_Icc (odd_term_mem_Icc hk1 hk_le)).2)
  have hsum_le :
      ∑ k ∈ Finset.range (m + 2),
          (∏ j ∈ Finset.range k, (1 - ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1))) *
            ((Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) ≤
        Real.cosh (Real.pi / 6) :=
    (sum_prod_mul_le hprod_le fun _ ↦ by positivity).trans (partial_sum_cosh_le m)
  have hkaz := Nat.two_mul_choose_le_four_pow_div_sqrt_pi_add_quarter (m + 1)
  rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hkaz
  have h4_eq : (4 : ℝ) ^ (m + 1) = 2 * 2 ^ (2 * m + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      pow_succ']
  have hsqrt_id :
      Real.sqrt (2 * (m : ℝ) + 2) * Real.sqrt (1 - 1 / (4 * (m : ℝ) + 5)) =
        Real.sqrt 2 * (2 * (m : ℝ) + 2) / Real.sqrt (4 * (m : ℝ) + 5) := by
    refine sqrt_mul_sqrt_eq (by positivity) ?_
    field_simp [(by positivity : 4 * (m : ℝ) + 5 ≠ 0)]
    ring
  have hden_id :
      Real.sqrt (Real.pi * (((m + 1 : ℕ) : ℝ) + 1 / 4)) =
        Real.sqrt Real.pi * Real.sqrt (4 * (m : ℝ) + 5) / 2 :=
    sqrt_pi_add_quarter (by positivity) (by push_cast; ring)
  have htilde_le :
      |tildeCoeff (2 * m + 1)| ≤
        (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
          Real.sqrt (2 * (m : ℝ) + 2) * 2 ^ (2 * m + 1) *
          Real.sqrt (1 - 1 / (4 * (m : ℝ) + 5)) := by
    rw [abs_tildeCoeff_two_mul_add_one_eq_prod_sum]
    have hpre_nn : 0 ≤ (6 / Real.pi) * ((m : ℝ) + 1) * ((2 * m + 2).choose (m + 1) : ℝ) := by
      positivity
    have hmul1 := mul_le_mul_of_nonneg_left hsum_le hpre_nn
    have hmul2 :
        (6 / Real.pi) * ((m : ℝ) + 1) * ((2 * m + 2).choose (m + 1) : ℝ) *
            Real.cosh (Real.pi / 6) ≤
          (6 / Real.pi) * Real.cosh (Real.pi / 6) * (2 * (m : ℝ) + 2) *
            (2 ^ (2 * m + 1) / Real.sqrt (Real.pi * (((m + 1 : ℕ) : ℝ) + 1 / 4))) := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkaz (by positivity : 0 ≤ (6 / Real.pi) * ((m : ℝ) + 1)))
        cosh_pi_div_six_pos.le
      rw [h4_eq] at h
      exact h.trans_eq (by ring)
    refine (hmul1.trans hmul2).trans_eq ?_
    rw [hden_id, coeff_prefactor_eq (by positivity : 0 < 4 * (m : ℝ) + 5), ← hsqrt_id]
    ring
  rw [abs_coeffC_eq_abs_tildeCoeff_div, div_le_iff₀ (by positivity)]
  refine htilde_le.trans_eq ?_
  rw [four_mul_sqrt_six_pow]
  field_simp [(by positivity : (Real.sqrt 24) ^ (2 * m + 1) ≠ 0)]

/-- Explicit Kazarinoff lower bound on $c_{2m+1}$ for every $m \in \mathbb{N}$. -/
theorem neg_le_coeffC_two_mul_add_one (m : ℕ) :
    -(6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
        (Real.sqrt (2 * (m : ℝ) + 2) / (Real.sqrt 24) ^ (2 * m + 1)) *
        Real.sqrt (1 - 1 / (4 * (m : ℝ) + 5)) ≤
      coeffC (2 * m + 1) := by
  have h := abs_coeffC_two_mul_add_one_le m
  rw [abs_coeffC_two_mul_add_one] at h
  linarith

/-! ### Weierstrass product inequality and Appendix A asymptotics -/

/-- **Subtractive Weierstrass product inequality** on $\mathbb{R}$: if $0 \le a_i \le 1$ for all
$i \in s$, then $1 - \sum_{i \in s} a_i \le \prod_{i \in s} (1 - a_i)$. -/
theorem one_sub_sum_le_prod_one_sub {s : Finset ℕ} {a : ℕ → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x u hxu ih =>
    have hx := ha x (Finset.mem_insert_self x u)
    have hu : ∀ i ∈ u, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ u, a i := Finset.sum_nonneg fun i hi ↦ (hu i hi).1
    have hmul_nn : 0 ≤ a x * ∑ i ∈ u, a i := mul_nonneg hx.1 hsum_nn
    have hmul := mul_le_mul_of_nonneg_left (ih hu) (sub_nonneg.mpr hx.2)
    rw [Finset.sum_insert hxu, Finset.prod_insert hxu]
    linarith

/-- Elementary Weierstrass-product lower bound for the even-index rescaled coefficient
$\widetilde{c}_{2m}$ for every $m \in \mathbb{N}$. -/
theorem le_tildeCoeff_two_mul (m : ℕ) :
    (6 / Real.pi) * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) *
        (1 - Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
        (∑ k ∈ Finset.range (m + 1),
          (Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ≤
      tildeCoeff (2 * m) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hterm_prod : ∀ k ∈ Finset.range (m + 1),
      (1 - ((2 * (k : ℝ)) * (2 * (k : ℝ) + 1)) / (2 * (2 * (m : ℝ) + 2))) *
          ((Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ≤
        (∏ j ∈ Finset.range k, (1 - (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1))) *
          ((Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) := by
    intro k hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hw := one_sub_sum_le_prod_one_sub (s := Finset.range k)
      (a := fun j ↦ (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1)) (fun j _ ↦ even_term_mem_Icc hk_le)
    have hsum_ub :
        ∑ j ∈ Finset.range k, (k : ℝ) / ((m : ℝ) + (j : ℝ) + 1) ≤
          (k : ℝ) ^ 2 / ((m : ℝ) + 1) := by
      simpa [sq] using sum_div_add_le (Nat.cast_nonneg k) m k
    have hquad_ub :
        (k : ℝ) ^ 2 / ((m : ℝ) + 1) ≤
          ((2 * (k : ℝ)) * (2 * (k : ℝ) + 1)) / (2 * (2 * (m : ℝ) + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnonneg : 0 ≤ 2 * (k : ℝ) * ((m : ℝ) + 1) := by positivity
      linarith [show (2 * (k : ℝ)) * (2 * (k : ℝ) + 1) * ((m : ℝ) + 1) -
          (k : ℝ) ^ 2 * (2 * (2 * (m : ℝ) + 2)) = 2 * (k : ℝ) * ((m : ℝ) + 1) by ring]
    linarith
  have hsum_split :
      ∑ k ∈ Finset.range (m + 1),
          (1 - ((2 * (k : ℝ)) * (2 * (k : ℝ) + 1)) / (2 * (2 * (m : ℝ) + 2))) *
            ((Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) =
        (∑ k ∈ Finset.range (m + 1),
            (Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) -
          (Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
            ∑ k ∈ Finset.range m,
              (Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) := by
    rw [sum_one_sub_mul]
    congr 1
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac_ne : ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (2 * k + 1)).ne'
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, factorial_add_two_real (2 * k + 1),
      pow_add]
    push_cast
    field_simp [hfac_ne, (by positivity : 2 * (m : ℝ) + 2 ≠ 0),
      (by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : 2 * (k : ℝ) + 3 ≠ 0)]
    ring
  have hsub_le :
      (1 - Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
          (∑ k ∈ Finset.range (m + 1),
            (Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) ≤
        (∑ k ∈ Finset.range (m + 1),
            (Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) -
          (Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
            ∑ k ∈ Finset.range m,
              (Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) :=
    one_sub_mul_sum_le (by positivity) (sum_range_le_succ (fun _ ↦ by positivity) m) le_rfl
  have htilde_eq : |tildeCoeff (2 * m)| = tildeCoeff (2 * m) := by
    rw [tildeCoeff_def, abs_mul, abs_of_nonneg (by positivity), abs_coeffC_two_mul]
  rw [← htilde_eq, abs_tildeCoeff_two_mul_eq_prod_sum]
  have hsum_main := Finset.sum_le_sum hterm_prod
  rw [hsum_split] at hsum_main
  exact (mul_le_mul_of_nonneg_left (hsub_le.trans hsum_main) (by positivity)).trans_eq' (by ring)

/-- Elementary Weierstrass-product lower bound for the odd-index rescaled coefficient
$|\widetilde{c}_{2m+1}|$ for every $m \in \mathbb{N}$. -/
theorem le_abs_tildeCoeff_two_mul_add_one (m : ℕ) :
    (6 / Real.pi) * ((m : ℝ) + 1) * ((2 * m + 2).choose (m + 1) : ℝ) *
        (1 - Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
        (∑ k ∈ Finset.range (m + 2),
          (Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) ≤
      |tildeCoeff (2 * m + 1)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hterm_prod : ∀ k ∈ Finset.range (m + 2),
      (1 - (4 * (k : ℝ) * ((k : ℝ) - 1)) / (2 * (2 * (m : ℝ) + 2))) *
          ((Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) ≤
        (∏ j ∈ Finset.range k, (1 - ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1))) *
          ((Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) := by
    intro k hk
    rcases k with _ | k'
    · simp
    · set k : ℕ := k' + 1
      have hk1 : 1 ≤ k := Nat.succ_pos k'
      have hk_le : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hw := one_sub_sum_le_prod_one_sub (s := Finset.range k)
        (a := fun j ↦ ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1))
        (fun j _ ↦ odd_term_mem_Icc hk1 hk_le)
      have hnum_nn : 0 ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hsum_ub :
          ∑ j ∈ Finset.range k, ((k : ℝ) - 1) / ((m : ℝ) + (j : ℝ) + 1) ≤
            (k : ℝ) * ((k : ℝ) - 1) / ((m : ℝ) + 1) := by
        simpa [mul_comm] using sum_div_add_le hnum_nn m k
      have heq_coef :
          (k : ℝ) * ((k : ℝ) - 1) / ((m : ℝ) + 1) =
            (4 * (k : ℝ) * ((k : ℝ) - 1)) / (2 * (2 * (m : ℝ) + 2)) := by
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
        ring
      linarith
  have hsum_bound :
      (1 - Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
          (∑ k ∈ Finset.range (m + 2),
            (Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.range (m + 2),
          (1 - (4 * (k : ℝ) * ((k : ℝ) - 1)) / (2 * (2 * (m : ℝ) + 2))) *
            ((Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) := by
    have hrem_le :
        ∑ k ∈ Finset.range (m + 2),
            ((4 * (k : ℝ) * ((k : ℝ) - 1)) / (2 * (2 * (m : ℝ) + 2))) *
              ((Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) ≤
          (Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
            ∑ k ∈ Finset.range (m + 1),
              (Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hfac_ne : ((Nat.factorial (2 * k) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (2 * k)).ne'
      have hlhs_eq :
          ((4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) / (2 * (2 * (m : ℝ) + 2))) *
              ((Real.pi / 6) ^ (2 * (k + 1)) / ((Nat.factorial (2 * (k + 1)) : ℕ) : ℝ)) =
            ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) * (Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
              ((Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, factorial_add_two_real (2 * k), pow_add]
        push_cast
        field_simp [hfac_ne, (by positivity : 2 * (m : ℝ) + 2 ≠ 0),
          (by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : 2 * (k : ℝ) + 1 ≠ 0)]
        ring
      rw [hlhs_eq]
      have hk_frac : (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hk_frac
        (by positivity : 0 ≤ (Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
          ((Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)))
    rw [sum_one_sub_mul]
    exact one_sub_mul_sum_le (by positivity)
      (sum_range_le_succ (fun _ ↦ by positivity) (m + 1)) hrem_le
  rw [abs_tildeCoeff_two_mul_add_one_eq_prod_sum]
  have hcomb := mul_le_mul_of_nonneg_left (hsum_bound.trans (Finset.sum_le_sum hterm_prod))
    (by positivity : 0 ≤ (6 / Real.pi) * ((m : ℝ) + 1) * ((2 * m + 2).choose (m + 1) : ℝ))
  exact hcomb.trans_eq' (by ring)

private lemma tendsto_centralBinom_ratio :
    Tendsto (fun m : ℕ ↦ ((2 * m).choose m : ℝ) / (4 ^ m / Real.sqrt (Real.pi * m)))
      atTop (𝓝 1) := by
  have heq := Nat.centralBinom_isEquivalent_four_pow_div_sqrt_pi_mul
  have hne : ∀ᶠ m : ℕ in atTop, 4 ^ m / Real.sqrt (Real.pi * (m : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  refine ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq).congr fun m ↦ ?_
  simp [Nat.centralBinom_eq_two_mul_choose]

private lemma tendsto_partial_sum_sinh_div :
    Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ Finset.range (m + 1),
            (Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) /
          Real.sinh (Real.pi / 6))
      atTop (𝓝 1) := by
  have hdiv := ((Real.hasSum_sinh (Real.pi / 6)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).div_const (Real.sinh (Real.pi / 6))
  simpa only [Function.comp_def, div_self sinh_pi_div_six_pos.ne'] using hdiv

private lemma tendsto_partial_sum_cosh_div :
    Tendsto
      (fun m : ℕ ↦
        (∑ k ∈ Finset.range (m + 2),
            (Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) /
          Real.cosh (Real.pi / 6))
      atTop (𝓝 1) := by
  have hdiv := ((Real.hasSum_cosh (Real.pi / 6)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).div_const (Real.cosh (Real.pi / 6))
  simpa only [Function.comp_def, div_self cosh_pi_div_six_pos.ne'] using hdiv

private lemma tendsto_one_sub_pi_sq_div :
    Tendsto (fun m : ℕ ↦ 1 - Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) atTop (𝓝 1) := by
  have hden : Tendsto (fun m : ℕ ↦ 72 * (2 * (m : ℝ) + 2)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 72)
  have h0 : Tendsto (fun m : ℕ ↦ Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

private lemma tendsto_sqrt_one_add_div (c d : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.sqrt (1 + c / (4 * (m : ℝ) + d))) atTop (𝓝 1) := by
  have hden : Tendsto (fun m : ℕ ↦ 4 * (m : ℝ) + d) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
      tendsto_const_nhds
  have hin : Tendsto (fun m : ℕ ↦ 1 + c / (4 * (m : ℝ) + d)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).div_atTop hden)
  simpa only [Function.comp_def, Real.sqrt_one] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hin

/-- Asymptotic equivalence for even-index coefficients:
$c_{2m} \sim \frac{6\sqrt{2}}{\pi^{3/2}}\sinh(\frac{\pi}{6})\frac{\sqrt{2m+1}}{(\sqrt{24})^{2m}}$
as $m \to \infty$. -/
theorem isEquivalent_coeffC_two_mul :
    (fun m : ℕ ↦ coeffC (2 * m)) ~[Filter.atTop]
      fun m : ℕ ↦
        (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
          (Real.sqrt (2 * (m : ℝ) + 1) / (Real.sqrt 24) ^ (2 * m)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  set g : ℕ → ℝ := fun m ↦
    (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.sinh (Real.pi / 6) *
      (Real.sqrt (2 * (m : ℝ) + 1) / (Real.sqrt 24) ^ (2 * m))
  have hg_pos : ∀ m : ℕ, 0 < g m := fun m ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsinh : 0 < Real.sinh (Real.pi / 6) := sinh_pi_div_six_pos
    positivity
  have hsqrt_hi := tendsto_sqrt_one_add_div 1 1
  have hsqrt_lo : Tendsto (fun m : ℕ ↦ Real.sqrt ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))))
      atTop (𝓝 1) := by
    have hin : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1) / (2 * (m : ℝ))) atTop (𝓝 1) := by
      have hden : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      have hdiv : Tendsto (fun m : ℕ ↦ 1 + 1 / (2 * (m : ℝ))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      field_simp [(Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0)]
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hin
  set lo : ℕ → ℝ := fun m ↦
    (((2 * m).choose m : ℝ) / (4 ^ m / Real.sqrt (Real.pi * m))) *
      Real.sqrt ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) *
      (1 - Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
      ((∑ k ∈ Finset.range (m + 1),
          (Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) /
        Real.sinh (Real.pi / 6))
  have hlo_lim : Tendsto lo atTop (𝓝 1) := by
    have h1 := ((tendsto_centralBinom_ratio.mul hsqrt_lo).mul tendsto_one_sub_pi_sq_div).mul
      tendsto_partial_sum_sinh_div
    simpa [lo] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hsqrt_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsinh : 0 < Real.sinh (Real.pi / 6) := sinh_pi_div_six_pos
    have htilde_eq : coeffC (2 * m) = tildeCoeff (2 * m) / (4 * Real.sqrt 6) ^ (2 * m) := by
      rw [tildeCoeff_def, mul_div_cancel_left₀ _ (by positivity)]
    have h4_eq : (4 : ℝ) ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hpre_eq :
        lo m * g m =
          ((6 / Real.pi) * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) *
              (1 - Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
              ∑ k ∈ Finset.range (m + 1),
                (Real.pi / 6) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)) /
            (4 * Real.sqrt 6) ^ (2 * m) := by
      simp only [lo, g]
      rw [four_mul_sqrt_six_pow, h4_eq, pi_rpow_three_halves,
        Real.sqrt_mul hpi.le, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
      field_simp [hpi.ne', hsinh.ne', (Real.sqrt_pos.mpr hpi).ne', (Real.sqrt_pos.mpr hm_pos).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        (by positivity : (Real.sqrt 24) ^ (2 * m) ≠ 0), (by positivity : (2 : ℝ) ^ (2 * m) ≠ 0)]
      ring_nf
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [Pi.div_apply, le_div_iff₀ (hg_pos m), hpre_eq, htilde_eq]
    exact div_le_div_of_nonneg_right (le_tildeCoeff_two_mul m) (by positivity)
  · filter_upwards with m
    rw [Pi.div_apply, div_le_iff₀ (hg_pos m)]
    exact (coeffC_two_mul_le m).trans_eq (by ring)

/-- Asymptotic equivalence for odd-index coefficients:
$c_{2m+1} \sim -\frac{6\sqrt{2}}{\pi^{3/2}}\cosh(\frac{\pi}{6}) \cdot$
$\frac{\sqrt{2m+2}}{(\sqrt{24})^{2m+1}}$ as $m \to \infty$. -/
theorem isEquivalent_coeffC_two_mul_add_one :
    (fun m : ℕ ↦ coeffC (2 * m + 1)) ~[Filter.atTop]
      fun m : ℕ ↦
        -(6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
          (Real.sqrt (2 * (m : ℝ) + 2) / (Real.sqrt 24) ^ (2 * m + 1)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  set g : ℕ → ℝ := fun m ↦
    -(6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
      (Real.sqrt (2 * (m : ℝ) + 2) / (Real.sqrt 24) ^ (2 * m + 1))
  have hg_neg : ∀ m : ℕ, g m < 0 := fun m ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcosh : 0 < Real.cosh (Real.pi / 6) := cosh_pi_div_six_pos
    have hpos :
        0 < (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
          (Real.sqrt (2 * (m : ℝ) + 2) / (Real.sqrt 24) ^ (2 * m + 1)) := by positivity
    dsimp [g]
    linarith
  have hsqrt_hi : Tendsto (fun m : ℕ ↦ Real.sqrt (1 - 1 / (4 * (m : ℝ) + 5))) atTop (𝓝 1) := by
    simpa [sub_eq_add_neg, neg_div] using tendsto_sqrt_one_add_div (-1) 5
  have hcb_shift :
      Tendsto
        (fun m : ℕ ↦
          ((2 * m + 2).choose (m + 1) : ℝ) /
            (4 ^ (m + 1) / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ))))
        atTop (𝓝 1) := by
    refine (tendsto_centralBinom_ratio.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
    dsimp [Function.comp_def]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
  set lo : ℕ → ℝ := fun m ↦
    (((2 * m + 2).choose (m + 1) : ℝ) /
        (4 ^ (m + 1) / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)))) *
      (1 - Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
      ((∑ k ∈ Finset.range (m + 2),
          (Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) /
        Real.cosh (Real.pi / 6))
  have hlo_lim : Tendsto lo atTop (𝓝 1) := by
    have h1 := (hcb_shift.mul tendsto_one_sub_pi_sq_div).mul tendsto_partial_sum_cosh_div
    simpa [lo] using h1
  have hg_neg_eq : ∀ m : ℕ,
      -g m = (6 * Real.sqrt 2 / Real.pi ^ ((3 : ℝ) / 2)) * Real.cosh (Real.pi / 6) *
        (Real.sqrt (2 * (m : ℝ) + 2) / (Real.sqrt 24) ^ (2 * m + 1)) := fun m ↦ by
    dsimp [g]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hsqrt_hi ?_ ?_
  · filter_upwards with m
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcosh : 0 < Real.cosh (Real.pi / 6) := cosh_pi_div_six_pos
    have hratio : coeffC (2 * m + 1) / g m = |coeffC (2 * m + 1)| / (-g m) := by
      rw [abs_coeffC_two_mul_add_one, neg_div_neg_eq]
    have h4_eq : (4 : ℝ) ^ (m + 1) = 2 * 2 ^ (2 * m + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
    have hpre_eq :
        lo m * (-g m) =
          ((6 / Real.pi) * ((m : ℝ) + 1) * ((2 * m + 2).choose (m + 1) : ℝ) *
              (1 - Real.pi ^ 2 / (72 * (2 * (m : ℝ) + 2))) *
              ∑ k ∈ Finset.range (m + 2),
                (Real.pi / 6) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) /
            (4 * Real.sqrt 6) ^ (2 * m + 1) := by
      simp only [lo, hg_neg_eq]
      rw [four_mul_sqrt_six_pow, h4_eq, pi_rpow_three_halves, Nat.cast_add, Nat.cast_one,
        Real.sqrt_mul hpi.le, show 2 * (m : ℝ) + 2 = 2 * ((m : ℝ) + 1) by ring,
        Real.sqrt_mul (by norm_num)]
      field_simp [hpi.ne', hcosh.ne', (Real.sqrt_pos.mpr hpi).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < (m : ℝ) + 1)).ne',
        (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        (by positivity : (Real.sqrt 24) ^ (2 * m + 1) ≠ 0),
        (by positivity : (2 : ℝ) ^ (2 * m + 1) ≠ 0)]
      ring_nf
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
      ring
    rw [Pi.div_apply, hratio, le_div_iff₀ (neg_pos.mpr (hg_neg m)), hpre_eq,
      abs_coeffC_eq_abs_tildeCoeff_div]
    exact div_le_div_of_nonneg_right (le_abs_tildeCoeff_two_mul_add_one m) (by positivity)
  · filter_upwards with m
    have hratio : coeffC (2 * m + 1) / g m = |coeffC (2 * m + 1)| / (-g m) := by
      rw [abs_coeffC_two_mul_add_one, neg_div_neg_eq]
    rw [Pi.div_apply, hratio, div_le_iff₀ (neg_pos.mpr (hg_neg m)), hg_neg_eq]
    exact (abs_coeffC_two_mul_add_one_le m).trans_eq (by ring)

/-! ### Asymptotic behavior of the threshold $\nu_N(C)$ -/

private lemma tendsto_rpow_const_sqrt_inv (C : ℝ) (hC : 0 < C) :
    Tendsto (fun N : ℕ ↦ (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)))
      atTop (𝓝 1) := by
  have hlog_N1 : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℕ ↦ 1 + (1 : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)]
  have hlogN1_div_N : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 0) := by
    have hprod := hlog_N1.mul hratio
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0), (by positivity : (N : ℝ) + 1 ≠ 0)]
  have hexp_arg :
      Tendsto (fun N : ℕ ↦ (Real.log C + (1 / 2 : ℝ) * Real.log ((N : ℝ) + 1)) / (N : ℝ))
        atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := Real.log C)).div_atTop tendsto_natCast_atTop_atTop).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlogN1_div_N)
    rw [mul_zero, add_zero] at h
    exact h.congr fun N ↦ by ring
  have hexp_lim :
      Tendsto
        (fun N : ℕ ↦
          Real.exp ((Real.log C + (1 / 2 : ℝ) * Real.log ((N : ℝ) + 1)) / (N : ℝ)))
        atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
  rw [Real.rpow_def_of_pos (by positivity),
    Real.log_mul hC.ne' (Real.sqrt_pos.mpr hN1_pos).ne', Real.log_sqrt hN1_pos.le]
  ring_nf

private lemma tendsto_nuArg_nhdsLT {C : ℝ} (hC : 0 < C) :
    Tendsto (fun N : ℕ ↦ nuArg N C) atTop (𝓝[<] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hpi12 : Tendsto (fun N : ℕ ↦ -(Real.pi / (12 * (N : ℝ)))) atTop (𝓝 0) := by
      have hden : Tendsto (fun N : ℕ ↦ 12 * (N : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 12)
      simpa using (tendsto_const_nhds.div_atTop hden).neg
    have hmul := hpi12.mul (tendsto_rpow_const_sqrt_inv C hC)
    rw [zero_mul] at hmul
    exact hmul.congr fun N ↦ (nuArg_def N C).symm
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact nuArg_neg hN hC

private lemma isEquivalent_log_neg_nuArg {C : ℝ} (hC : 0 < C) :
    (fun N : ℕ ↦ Real.log (-nuArg N C)) ~[Filter.atTop] fun N : ℕ ↦ -Real.log (N : ℝ) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hterm1 : Tendsto (fun N : ℕ ↦ Real.log (Real.pi / 12) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hterm2_num :
      Tendsto (fun N : ℕ ↦ Real.log ((C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ))))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_rpow_const_sqrt_inv C hC)
  have hterm2 :
      Tendsto
        (fun N : ℕ ↦
          Real.log ((C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ))) / Real.log (N : ℝ))
        atTop (𝓝 0) := by
    simpa using hterm2_num.div_atTop hlog_atTop
  have hlim :
      Tendsto
        (fun N : ℕ ↦
          1 - Real.log (Real.pi / 12) / Real.log (N : ℝ) -
            Real.log ((C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ))) / Real.log (N : ℝ))
        atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hterm1).sub hterm2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbase_pos : 0 < (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) := by positivity
  rw [Pi.div_apply, nuArg_def]
  have hneg :
      -(-(Real.pi / (12 * (N : ℝ))) * (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ))) =
        ((Real.pi / 12) / (N : ℝ)) * (C * Real.sqrt ((N : ℝ) + 1)) ^ ((1 : ℝ) / (N : ℝ)) := by
    ring
  rw [hneg, Real.log_mul (by positivity) hbase_pos.ne', Real.log_div (by positivity) hN_pos.ne']
  field_simp [hlog_pos.ne']
  ring

/-- Asymptotic equivalence for the exponential-decay threshold $\nu_N(C)$ at fixed $C > 0$:
$\nu_N(C) \sim \frac{6}{\pi^2}(N \ln N)^2$ as $N \to \infty$. -/
theorem isEquivalent_nu {C : ℝ} (hC : 0 < C) :
    (fun N : ℕ ↦ (nu N C : ℝ)) ~[Filter.atTop]
      fun N : ℕ ↦ (6 / Real.pi ^ 2) * ((N : ℝ) * Real.log (N : ℝ)) ^ 2 := by
  set f : ℕ → ℝ := fun N ↦
    (3 / 2 : ℝ) * ((2 * (N : ℝ) / Real.pi) * lambertWNeg (nuArg N C)) ^ 2
  set g : ℕ → ℝ := fun N ↦ (6 / Real.pi ^ 2) * ((N : ℝ) * Real.log (N : ℝ)) ^ 2
  have hW_eq :
      (fun N : ℕ ↦ lambertWNeg (nuArg N C)) ~[Filter.atTop] fun N : ℕ ↦ -Real.log (N : ℝ) :=
    (isEquivalent_lambertWNeg_log_neg.comp_tendsto (tendsto_nuArg_nhdsLT hC)).trans
      (isEquivalent_log_neg_nuArg hC)
  have hfg : f ~[Filter.atTop] g := by
    have hmul := (IsEquivalent.refl (u := fun N : ℕ ↦ 2 * (N : ℝ) / Real.pi)).mul hW_eq
    have hfull := (IsEquivalent.refl (u := fun _ : ℕ ↦ (3 / 2 : ℝ))).mul (hmul.pow 2)
    refine hfull.congr_right ?_
    filter_upwards with N
    dsimp [g]
    ring
  have hg_atTop : Tendsto g atTop atTop := by
    have hNlog : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsq : Tendsto (fun N : ℕ ↦ ((N : ℝ) * Real.log (N : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hNlog
    exact hsq.const_mul_atTop (by positivity [Real.pi_pos])
  have hf_atTop : Tendsto f atTop atTop := hfg.tendsto_atTop_iff.mpr hg_atTop
  have hceil : (fun N : ℕ ↦ (nu N C : ℝ)) ~[Filter.atTop] f := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hhi : Tendsto (fun N : ℕ ↦ 1 + 1 / f N) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hf_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hf_atTop.eventually_gt_atTop 0] with N hf_pos
      rw [Pi.div_apply, one_le_div hf_pos, nu_def]
      exact Nat.le_ceil (f N)
    · filter_upwards [hf_atTop.eventually_gt_atTop 0] with N hf_pos
      rw [Pi.div_apply, div_le_iff₀ hf_pos, nu_def]
      have hlt : (Nat.ceil (f N) : ℝ) < f N + 1 := Nat.ceil_lt_add_one hf_pos.le
      have heq : (1 + 1 / f N) * f N = f N + 1 := by field_simp [hf_pos.ne']
      linarith
  exact hceil.trans hfg

end Papers.arxiv_2402_07115

end
