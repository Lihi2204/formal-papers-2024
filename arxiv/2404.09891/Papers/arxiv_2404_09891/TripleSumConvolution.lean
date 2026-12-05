module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadia Na Li, Wenchang Chu, "Convolution
   Identities of Stirling Numbers", arXiv:2404.09891 (v1), https://arxiv.org/abs/2404.09891v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RStirling
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Papers.arxiv_2404_09891.GeneratingFunction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Triple-Sum Stirling Expansion and Master Convolution Identity

This module formalizes the second half of Section 2 of Nadia Na Li and Wenchang Chu,
*Convolution Identities of Stirling Numbers* (`arXiv:2404.09891v1`), establishing:

- **Proposition 4**: the triple-sum Stirling expansion
  $Q_n(x, y, \lambda) = \sum_{m=0}^{n} \sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{m-i} \frac{m!}{n!}
   \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j} \genfrac{\{}{\}}{0pt}{}{j}{m} x^m \lambda^{i-j} y^j$,
  derived from Proposition 3 via falling-factorial Stirling expansion, the binomial theorem, and
  the alternating-sum formula for Stirling numbers of the second kind.
- **Stenlund's double-sum formula**:
  $P_n(x, z) = \sum_{k=1}^{n} \sum_{j=1}^{k} \frac{(-1)^{j-1} (j-1)!}{(n-1)!}
   \genfrac{[}{]}{0pt}{}{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{j} x^j z^{k-1}$ for all $n \ge 1$.
- **Theorem 5**: the master convolution identity
  $\sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{n+i} \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j}
   \genfrac{\{}{\}}{0pt}{}{j}{m} \lambda^{i-j} y^j =
   \frac{n!}{m!} \sum_{k=0}^{m} (-1)^{m+k} \binom{m}{k} \binom{\lambda + ky}{n}$
  obtained by comparing coefficients of $x^m$ between Propositions 3 and 4.

## Main declarations

- `Papers.arxiv_2404_09891.factorial_mul_stirlingQ_eq_triple_sum`,
  `Papers.arxiv_2404_09891.stirlingQ_eq_triple_sum`: Proposition 4.
- `Papers.arxiv_2404_09891.stenlundP_eq_double_sum`: Stenlund's explicit double-sum formula.
- `Papers.arxiv_2404_09891.stirling_convolution_general`: Theorem 5.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.09891v1`, Sections 1--2):

- `\label{Q3s}` (lines 622--625): `factorial_mul_stirlingQ_eq_triple_sum`,
  `stirlingQ_eq_triple_sum`.
- `\label{P-double}` (lines 486--489): `stenlundP_eq_double_sum`.
- `\label{thm=S}` (lines 631--636): `stirling_convolution_general`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2404_09891

section TripleSumAndConvolution

variable {K : Type*} [Field K] [CharZero K]

/-- Factorial-cleared triple-sum expansion (Proposition 4):
$n!\, Q_n(x, y, \lambda) = \sum_{m=0}^{n} \sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{m-i} m!
 \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j} \genfrac{\{}{\}}{0pt}{}{j}{m} x^m \lambda^{i-j} y^j$. -/
theorem factorial_mul_stirlingQ_eq_triple_sum (n : ℕ) (x y lam : K) :
    (n.factorial : K) * stirlingQ n x y lam =
      ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * (m.factorial : K) * (Nat.stirlingFirst n i : K) *
          (i.choose j : K) * (Nat.stirlingSecond j m : K) * x ^ m * lam ^ (i - j) * y ^ j := by
  rw [stirlingQ_eq_double_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hexpand :
      (n.factorial : K) * ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (n + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * y) n * x ^ m =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
          (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * (m.factorial : K) * (Nat.stirlingFirst n i : K) *
            (i.choose j : K) * (Nat.stirlingSecond j m : K) * x ^ m * lam ^ (i - j) * y ^ j := by
    have hterm_k : ∀ k ∈ Finset.range (m + 1),
        (n.factorial : K) * ((-1 : K) ^ (n + k) * (m.choose k : K) *
          Ring.choose (lam + (k : K) * y) n * x ^ m) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
          (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            x ^ m * lam ^ (i - j) * y ^ j *
            ((-1 : K) ^ (m - k) * (m.choose k : K) * (k : K) ^ j) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hfact := Ring.descPochhammer_eq_factorial_smul_choose (lam + (k : K) * y) n
      rw [← Nat.cast_smul_eq_nsmul K, smul_eq_mul] at hfact
      have hpoch : (descPochhammer ℤ n).smeval (lam + (k : K) * y) =
          (descPochhammer K n).eval (lam + (k : K) * y) := by
        clear hm hmn hfact
        induction n with
        | zero => simp
        | succ d ih =>
          rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
            Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
            Polynomial.smeval_natCast, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_natCast]
          simp
      rw [hpoch, descPochhammer_eq_sum_signedStirlingFirst K n, Polynomial.eval_finsetSum] at hfact
      calc
        (n.factorial : K) * ((-1 : K) ^ (n + k) * (m.choose k : K) *
            Ring.choose (lam + (k : K) * y) n * x ^ m)
            = (-1 : K) ^ (n + k) * (m.choose k : K) * x ^ m *
                ((n.factorial : K) * Ring.choose (lam + (k : K) * y) n) := by ring
        _ = (-1 : K) ^ (n + k) * (m.choose k : K) * x ^ m *
              ∑ i ∈ Finset.range (n + 1),
                (Nat.signedStirlingFirst n i : K) * (lam + (k : K) * y) ^ i := by
            rw [← hfact]
            simp [Polynomial.eval_pow, Polynomial.eval_X, zsmul_eq_mul]
        _ = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
              (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
                x ^ m * lam ^ (i - j) * y ^ j *
                ((-1 : K) ^ (m - k) * (m.choose k : K) * (k : K) ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hpow : (lam + (k : K) * y) ^ i =
                ∑ j ∈ Finset.range (i + 1),
                  lam ^ (i - j) * ((k : K) * y) ^ j * (i.choose j : K) := by
              rw [add_pow, ← Finset.sum_range_reflect]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              simp [Nat.sub_sub_self hji, Nat.choose_symm hji]
            rw [hpow, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsign : (-1 : K) ^ (n + k) * (-1 : K) ^ (n - i) =
                (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * (-1 : K) ^ (m - k) := by
              rw [← zpow_natCast (-1 : K) (n + k), ← zpow_natCast (-1 : K) (n - i),
                ← zpow_natCast (-1 : K) (m - k),
                ← zpow_add₀ (by norm_num : (-1 : K) ≠ 0),
                ← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]
              have hexp : ((n + k : ℕ) : ℤ) + ((n - i : ℕ) : ℤ) =
                  ((m : ℤ) - (i : ℤ) + ((m - k : ℕ) : ℤ)) +
                    2 * ((n : ℤ) - (m : ℤ) + (k : ℤ)) := by omega
              rw [hexp, zpow_add₀ (by norm_num : (-1 : K) ≠ 0),
                zpow_mul, show (-1 : K) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
            simp only [Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg,
              Int.cast_one, Int.cast_natCast, mul_pow]
            calc
              (-1 : K) ^ (n + k) * (m.choose k : K) * x ^ m *
                  ((-1 : K) ^ (n - i) * (Nat.stirlingFirst n i : K) *
                    (lam ^ (i - j) * ((k : K) ^ j * y ^ j) * (i.choose j : K)))
                  = ((-1 : K) ^ (n + k) * (-1 : K) ^ (n - i)) *
                      ((m.choose k : K) * x ^ m * (Nat.stirlingFirst n i : K) *
                        lam ^ (i - j) * (k : K) ^ j * y ^ j * (i.choose j : K)) := by ring
              _ = ((-1 : K) ^ ((m : ℤ) - (i : ℤ)) * (-1 : K) ^ (m - k)) *
                    ((m.choose k : K) * x ^ m * (Nat.stirlingFirst n i : K) *
                      lam ^ (i - j) * (k : K) ^ j * y ^ j * (i.choose j : K)) := by
                  rw [hsign]
              _ = (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
                    x ^ m * lam ^ (i - j) * y ^ j *
                    ((-1 : K) ^ (m - k) * (m.choose k : K) * (k : K) ^ j) := by ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm_k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    have hstir : ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ (m - k) * (m.choose k : K) * (k : K) ^ j =
        (m.factorial : K) * (Nat.stirlingSecond j m : K) := by
      have hcast := congrArg (Int.cast (R := K))
        (Nat.factorial_mul_stirlingSecond_eq_alternating_sum j m)
      simpa [Nat.cast_mul, Int.cast_sum] using hcast.symm
    rw [hstir]
    ring
  rw [hexpand]
  have htrunc_i :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
          (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * (m.factorial : K) * (Nat.stirlingFirst n i : K) *
            (i.choose j : K) * (Nat.stirlingSecond j m : K) * x ^ m * lam ^ (i - j) * y ^ j =
        ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.range (i + 1),
          (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * (m.factorial : K) * (Nat.stirlingFirst n i : K) *
            (i.choose j : K) * (Nat.stirlingSecond j m : K) * x ^ m * lam ^ (i - j) * y ^ j := by
    rw [Nat.range_succ_eq_Iic]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Iic_self) fun i hi hnot ↦ ?_
    have him : i < m := by
      simp only [Finset.mem_Iic, Finset.mem_Icc, not_and] at hi hnot
      omega
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) him
    simp [Nat.stirlingSecond_eq_zero_of_lt hjm]
  rw [htrunc_i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.range_succ_eq_Iic]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Iic_self) fun j hj hnot ↦ ?_
  have hjm : j < m := by
    simp only [Finset.mem_Iic, Finset.mem_Icc, not_and] at hj hnot
    omega
  simp [Nat.stirlingSecond_eq_zero_of_lt hjm]

/-- Proposition 4: triple-sum Stirling expansion
$Q_n(x, y, \lambda) = \sum_{m=0}^{n} \sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{m-i} \frac{m!}{n!}
 \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j} \genfrac{\{}{\}}{0pt}{}{j}{m} x^m \lambda^{i-j} y^j$
over any characteristic-zero field $K$. -/
theorem stirlingQ_eq_triple_sum (n : ℕ) (x y lam : K) :
    stirlingQ n x y lam =
      ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * ((m.factorial : K) / (n.factorial : K)) *
          (Nat.stirlingFirst n i : K) * (i.choose j : K) * (Nat.stirlingSecond j m : K) *
          x ^ m * lam ^ (i - j) * y ^ j := by
  have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h := factorial_mul_stirlingQ_eq_triple_sum n x y lam
  calc
    stirlingQ n x y lam = ((n.factorial : K) * stirlingQ n x y lam) / (n.factorial : K) := by
      rw [mul_div_cancel_left₀ _ hfn]
    _ = (∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
          (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * (m.factorial : K) * (Nat.stirlingFirst n i : K) *
            (i.choose j : K) * (Nat.stirlingSecond j m : K) * x ^ m * lam ^ (i - j) * y ^ j) /
          (n.factorial : K) := by rw [h]
    _ = ∑ m ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
          (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * ((m.factorial : K) / (n.factorial : K)) *
            (Nat.stirlingFirst n i : K) * (i.choose j : K) * (Nat.stirlingSecond j m : K) *
            x ^ m * lam ^ (i - j) * y ^ j := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        ring

private lemma factorial_mul_choose_add_mul_eq_sum_stirlingFirst (r q : ℕ) (z : K) :
    (r.factorial : K) * Ring.choose (((q : K) + 1) * z + (r : K)) r =
      ∑ k ∈ Finset.Icc 1 (r + 1),
        (Nat.stirlingFirst (r + 1) k : K) * ((q : K) + 1) ^ (k - 1) * z ^ (k - 1) := by
  have hpoly :
      ((r.factorial : Polynomial K) *
        Ring.choose ((Polynomial.C ((q : K) + 1)) * Polynomial.X + (r : Polynomial K)) r) *
        (Polynomial.C ((q : K) + 1) * Polynomial.X) =
      (∑ k ∈ Finset.Icc 1 (r + 1),
        Polynomial.C ((Nat.stirlingFirst (r + 1) k : K) * ((q : K) + 1) ^ (k - 1)) *
          Polynomial.X ^ (k - 1)) *
        (Polynomial.C ((q : K) + 1) * Polynomial.X) := by
    have hfact := Ring.descPochhammer_eq_factorial_smul_choose
      ((Polynomial.C ((q : K) + 1)) * Polynomial.X + (r : Polynomial K)) r
    rw [← Nat.cast_smul_eq_nsmul (Polynomial K), smul_eq_mul] at hfact
    have hasc :
        (descPochhammer ℤ r).smeval
            ((Polynomial.C ((q : K) + 1)) * Polynomial.X + (r : Polynomial K)) *
          (Polynomial.C ((q : K) + 1) * Polynomial.X) =
        (ascPochhammer (Polynomial K) (r + 1)).eval
          (Polynomial.C ((q : K) + 1) * Polynomial.X) := by
      clear hfact
      induction r with
      | zero => simp
      | succ d ih =>
        have hstep :
            (descPochhammer ℤ (d + 1)).smeval
                ((Polynomial.C ((q : K) + 1)) * Polynomial.X + ((d + 1 : ℕ) : Polynomial K)) =
              ((Polynomial.C ((q : K) + 1)) * Polynomial.X + ((d + 1 : ℕ) : Polynomial K)) *
                (descPochhammer ℤ d).smeval
                  ((Polynomial.C ((q : K) + 1)) * Polynomial.X + (d : Polynomial K)) := by
          have hsub1 :
              (Polynomial.X - 1 : Polynomial ℤ).smeval
                  ((Polynomial.C ((q : K) + 1)) * Polynomial.X +
                    ((d + 1 : ℕ) : Polynomial K)) =
                ((Polynomial.C ((q : K) + 1)) * Polynomial.X +
                  ((d + 1 : ℕ) : Polynomial K)) - 1 := by simp
          rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
            Polynomial.smeval_comp, hsub1, pow_one]
          refine congrArg _
            (congrArg ((descPochhammer ℤ d).smeval : Polynomial K → Polynomial K) ?_)
          push_cast
          ring
        calc
          (descPochhammer ℤ (d + 1)).smeval
                ((Polynomial.C ((q : K) + 1)) * Polynomial.X + ((d + 1 : ℕ) : Polynomial K)) *
              (Polynomial.C ((q : K) + 1) * Polynomial.X)
              = ((descPochhammer ℤ d).smeval
                  ((Polynomial.C ((q : K) + 1)) * Polynomial.X + (d : Polynomial K)) *
                  (Polynomial.C ((q : K) + 1) * Polynomial.X)) *
                ((Polynomial.C ((q : K) + 1)) * Polynomial.X +
                  ((d + 1 : ℕ) : Polynomial K)) := by
                rw [hstep]
                ring
          _ = (ascPochhammer (Polynomial K) (d + 1)).eval
                (Polynomial.C ((q : K) + 1) * Polynomial.X) *
                ((Polynomial.C ((q : K) + 1)) * Polynomial.X +
                  ((d + 1 : ℕ) : Polynomial K)) := by rw [ih]
          _ = (ascPochhammer (Polynomial K) (d + 2)).eval
                (Polynomial.C ((q : K) + 1) * Polynomial.X) := by
                rw [show d + 2 = (d + 1) + 1 from rfl,
                  ascPochhammer_succ_right (Polynomial K) (d + 1),
                  Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
                  Polynomial.eval_natCast]
    rw [← hfact, hasc, ascPochhammer_eq_sum_C_stirlingFirst (Polynomial K) (r + 1),
      Polynomial.eval_finsetSum, Finset.sum_range_succ']
    simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, map_zero, zero_mul,
      Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hidx :
        ∑ k ∈ Finset.Icc 1 (r + 1),
            Polynomial.C ((Nat.stirlingFirst (r + 1) k : K) * ((q : K) + 1) ^ (k - 1)) *
              Polynomial.X ^ (k - 1) =
          ∑ x ∈ Finset.range (r + 1),
            Polynomial.C ((Nat.stirlingFirst (r + 1) (x + 1) : K) * ((q : K) + 1) ^ x) *
              Polynomial.X ^ x := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro x hx
        refine ⟨x + 1, ?_, by simp⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢
        omega
      · intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [Nat.sub_add_cancel hk1]
    rw [hidx, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_pow, mul_pow, pow_succ, map_natCast Polynomial.C]
    ring
  have hne : (Polynomial.C ((q : K) + 1) * Polynomial.X : Polynomial K) ≠ 0 := by
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr ?_) Polynomial.X_ne_zero
    exact_mod_cast Nat.succ_ne_zero q
  have hpoly_eq := mul_right_cancel₀ hne hpoly
  have heval := congrArg (Polynomial.eval z) hpoly_eq
  have hchoose_eval :
      (Ring.choose ((Polynomial.C ((q : K) + 1)) * Polynomial.X + (r : Polynomial K)) r).eval z =
        Ring.choose (((q : K) + 1) * z + (r : K)) r := by
    have hmap := Ring.map_choose (Polynomial.evalRingHom z)
      ((Polynomial.C ((q : K) + 1)) * Polynomial.X + (r : Polynomial K)) r
    simpa [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_natCast] using hmap
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, hchoose_eval,
    Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at heval
  exact heval

/-- Stenlund's explicit double-sum formula: for all $n \ge 1$,
$P_n(x, z) = \sum_{k=1}^{n} \sum_{j=1}^{k} \frac{(-1)^{j-1} (j-1)!}{(n-1)!}
 \genfrac{[}{]}{0pt}{}{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{j} x^j z^{k-1}$. -/
theorem stenlundP_eq_double_sum {n : ℕ} (hn : 1 ≤ n) (x z : K) :
    stenlundP n x z =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
        ((-1 : K) ^ (j - 1) * ((j - 1).factorial : K) / ((n - 1).factorial : K)) *
          (Nat.stirlingFirst n k : K) * (Nat.stirlingSecond k j : K) * x ^ j * z ^ (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  rw [stenlundP_succ_eq_mul_stirlingQ, stirlingQ_eq_double_sum]
  have hfn : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hrhs :
      ∑ k ∈ Finset.Icc 1 (r + 1), ∑ j ∈ Finset.Icc 1 k,
          ((-1 : K) ^ (j - 1) * ((j - 1).factorial : K) / (r.factorial : K)) *
            (Nat.stirlingFirst (r + 1) k : K) * (Nat.stirlingSecond k j : K) * x ^ j *
            z ^ (k - 1) =
        ∑ m ∈ Finset.range (r + 1), ∑ k ∈ Finset.Icc (m + 1) (r + 1),
          ((-1 : K) ^ m * (m.factorial : K) / (r.factorial : K)) *
            (Nat.stirlingFirst (r + 1) k : K) * (Nat.stirlingSecond k (m + 1) : K) *
            x ^ (m + 1) * z ^ (k - 1) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ ↦ (⟨p.2 - 1, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      omega
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨hb, ha⟩
      subst ha
      congr 1
      omega
    · intro q hq
      refine ⟨⟨q.2, q.1 + 1⟩, ?_, by ext <;> simp⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq ⊢
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hj1 : 1 ≤ p.2 := hp.2.1
      have hj_eq : p.2 - 1 + 1 = p.2 := Nat.sub_add_cancel hj1
      rw [hj_eq]
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Finset.mul_sum]
  have hq_term : ∀ q ∈ Finset.range (m + 1),
      x * ((-1 : K) ^ (r + q) * (m.choose q : K) * Ring.choose (-1 - z + (q : K) * (-z)) r *
        x ^ m) =
      ∑ k ∈ Finset.Icc 1 (r + 1),
        (Nat.stirlingFirst (r + 1) k : K) * x ^ (m + 1) * z ^ (k - 1) / (r.factorial : K) *
          ((-1 : K) ^ q * (m.choose q : K) * ((q : K) + 1) ^ (k - 1)) := by
    intro q _
    have hch_neg : (-1 : K) ^ r * Ring.choose (-1 - z + (q : K) * (-z)) r =
        Ring.choose (((q : K) + 1) * z + (r : K)) r := by
      have h1 : -1 - z + (q : K) * (-z) = -(1 + ((q : K) + 1) * z) := by ring
      rw [h1, Ring.choose_neg]
      simp only [Units.smul_def, Int.cast_negOnePow_natCast, zsmul_eq_mul]
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      congr 1
      ring
    have hpoch := factorial_mul_choose_add_mul_eq_sum_stirlingFirst r q z
    have hch_div : Ring.choose (((q : K) + 1) * z + (r : K)) r =
        (∑ k ∈ Finset.Icc 1 (r + 1),
          (Nat.stirlingFirst (r + 1) k : K) * ((q : K) + 1) ^ (k - 1) * z ^ (k - 1)) /
        (r.factorial : K) := by
      rw [eq_div_iff hfn, mul_comm, hpoch]
    calc
      x * ((-1 : K) ^ (r + q) * (m.choose q : K) * Ring.choose (-1 - z + (q : K) * (-z)) r *
          x ^ m)
          = (-1 : K) ^ q * (m.choose q : K) * x ^ (m + 1) *
              ((-1 : K) ^ r * Ring.choose (-1 - z + (q : K) * (-z)) r) := by
            rw [pow_add, pow_succ]
            ring
      _ = (-1 : K) ^ q * (m.choose q : K) * x ^ (m + 1) *
            ((∑ k ∈ Finset.Icc 1 (r + 1),
              (Nat.stirlingFirst (r + 1) k : K) * ((q : K) + 1) ^ (k - 1) * z ^ (k - 1)) /
              (r.factorial : K)) := by rw [hch_neg, hch_div]
      _ = ∑ k ∈ Finset.Icc 1 (r + 1),
            (Nat.stirlingFirst (r + 1) k : K) * x ^ (m + 1) * z ^ (k - 1) / (r.factorial : K) *
              ((-1 : K) ^ q * (m.choose q : K) * ((q : K) + 1) ^ (k - 1)) := by
            rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
  rw [Finset.sum_congr rfl hq_term, Finset.sum_comm]
  have htrunc :
      ∑ k ∈ Finset.Icc 1 (r + 1), ∑ q ∈ Finset.range (m + 1),
          (Nat.stirlingFirst (r + 1) k : K) * x ^ (m + 1) * z ^ (k - 1) / (r.factorial : K) *
            ((-1 : K) ^ q * (m.choose q : K) * ((q : K) + 1) ^ (k - 1)) =
        ∑ k ∈ Finset.Icc (m + 1) (r + 1), ∑ q ∈ Finset.range (m + 1),
          (Nat.stirlingFirst (r + 1) k : K) * x ^ (m + 1) * z ^ (k - 1) / (r.factorial : K) *
            ((-1 : K) ^ q * (m.choose q : K) * ((q : K) + 1) ^ (k - 1)) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun k hk hnot ↦ ?_
    have hkm : k < m + 1 := by
      simp only [Finset.mem_Icc, not_and] at hk hnot
      omega
    rw [← Finset.mul_sum]
    have halt : ∑ q ∈ Finset.range (m + 1),
        (-1 : K) ^ q * (m.choose q : K) * ((q : K) + 1) ^ (k - 1) = 0 := by
      have hcast := congrArg (Int.cast (R := K))
        (Nat.factorial_mul_rStirlingSecond_eq_alternating_sum 1 (k - 1) m)
      have hr0 : Nat.rStirlingSecond 1 (k - 1 + 1) (m + 1) = 0 := by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_eq : k - 1 + 1 = k := by omega
        rw [hk_eq, Nat.rStirlingSecond_one_left hk1 (by omega),
          Nat.stirlingSecond_eq_zero_of_lt hkm]
      rw [hr0, mul_zero, Nat.cast_zero, Int.cast_zero] at hcast
      have hsign : ∑ q ∈ Finset.range (m + 1),
          (-1 : K) ^ q * (m.choose q : K) * ((q : K) + 1) ^ (k - 1) =
          (-1 : K) ^ m * ∑ q ∈ Finset.range (m + 1),
            (-1 : K) ^ (m - q) * (m.choose q : K) * ((q : K) + 1) ^ (k - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have h1 : (-1 : K) ^ m * (-1 : K) ^ (m - q) = (-1 : K) ^ q := by
          rw [← pow_add]
          have hexp : m + (m - q) = 2 * (m - q) + q := by omega
          rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
        rw [← mul_assoc, ← mul_assoc, h1]
      rw [hsign]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at hcast
      rw [← hcast, mul_zero]
    rw [halt, mul_zero]
  rw [htrunc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : m + 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [← Finset.mul_sum]
  have hstir : ∑ q ∈ Finset.range (m + 1),
      (-1 : K) ^ q * (m.choose q : K) * ((q : K) + 1) ^ (k - 1) =
      (-1 : K) ^ m * (m.factorial : K) * (Nat.stirlingSecond k (m + 1) : K) := by
    have hcast := congrArg (Int.cast (R := K))
      (Nat.factorial_mul_rStirlingSecond_eq_alternating_sum 1 (k - 1) m)
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq, Nat.rStirlingSecond_one_left (by omega) (by omega)] at hcast
    have hsign : ∑ q ∈ Finset.range (m + 1),
        (-1 : K) ^ q * (m.choose q : K) * ((q : K) + 1) ^ (k - 1) =
        (-1 : K) ^ m * ∑ q ∈ Finset.range (m + 1),
          (-1 : K) ^ (m - q) * (m.choose q : K) * ((q : K) + 1) ^ (k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have h1 : (-1 : K) ^ m * (-1 : K) ^ (m - q) = (-1 : K) ^ q := by
        rw [← pow_add]
        have hexp : m + (m - q) = 2 * (m - q) + q := by omega
        rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [← mul_assoc, ← mul_assoc, h1]
    rw [hsign]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_add, Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
    rw [← hcast]
    ring
  rw [hstir]
  ring

/-- Theorem 5: master convolution identity
$\sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{n+i} \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j}
 \genfrac{\{}{\}}{0pt}{}{j}{m} \lambda^{i-j} y^j =
 \frac{n!}{m!} \sum_{k=0}^{m} (-1)^{m+k} \binom{m}{k} \binom{\lambda + ky}{n}$
for all $m \le n$ over any characteristic-zero field $K$. -/
theorem stirling_convolution_general {m n : ℕ} (hmn : m ≤ n) (lam y : K) :
    ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
          (Nat.stirlingSecond j m : K) * lam ^ (i - j) * y ^ j =
      ((n.factorial : K) / (m.factorial : K)) *
        ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (m + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * y) n := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  let p : Polynomial K := ∑ d ∈ Finset.range (n + 1),
    Polynomial.C (∑ k ∈ Finset.range (d + 1),
      (-1 : K) ^ (n + k) * (d.choose k : K) * Ring.choose (lam + (k : K) * y) n) *
      Polynomial.X ^ d
  let q : Polynomial K := ∑ d ∈ Finset.range (n + 1),
    Polynomial.C (∑ i ∈ Finset.Icc d n, ∑ j ∈ Finset.Icc d i,
      (-1 : K) ^ ((d : ℤ) - (i : ℤ)) * ((d.factorial : K) / (n.factorial : K)) *
        (Nat.stirlingFirst n i : K) * (i.choose j : K) * (Nat.stirlingSecond j d : K) *
        lam ^ (i - j) * y ^ j) * Polynomial.X ^ d
  have hpq : p = q := by
    refine Polynomial.funext fun x ↦ ?_
    have hp_eval : p.eval x = stirlingQ n x y lam := by
      rw [stirlingQ_eq_double_sum]
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
    have hq_eval : q.eval x = stirlingQ n x y lam := by
      rw [stirlingQ_eq_triple_sum]
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact hp_eval.trans hq_eval.symm
  have hcoeff := congrArg (fun r : Polynomial K ↦ r.coeff m) hpq
  have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)
  simp only [p, q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hm_mem hnot,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hm_mem hnot] at hcoeff
  have hscale := congrArg ((-1 : K) ^ (n + m) * ((n.factorial : K) / (m.factorial : K)) * ·) hcoeff
  have hlhs :
      (-1 : K) ^ (n + m) * ((n.factorial : K) / (m.factorial : K)) *
        ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
          (-1 : K) ^ ((m : ℤ) - (i : ℤ)) * ((m.factorial : K) / (n.factorial : K)) *
            (Nat.stirlingFirst n i : K) * (i.choose j : K) * (Nat.stirlingSecond j m : K) *
            lam ^ (i - j) * y ^ j =
      ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
          (Nat.stirlingSecond j m : K) * lam ^ (i - j) * y ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsign_lhs : (-1 : K) ^ (n + m) * (-1 : K) ^ ((m : ℤ) - (i : ℤ)) = (-1 : K) ^ (n + i) := by
      rw [← zpow_natCast (-1 : K) (n + m), ← zpow_natCast (-1 : K) (n + i),
        ← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]
      have hexp : ((n + m : ℕ) : ℤ) + ((m : ℤ) - (i : ℤ)) =
          ((n + i : ℕ) : ℤ) + 2 * ((m : ℤ) - (i : ℤ)) := by omega
      rw [hexp, zpow_add₀ (by norm_num : (-1 : K) ≠ 0),
        zpow_mul, show (-1 : K) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
    calc
      (-1 : K) ^ (n + m) * ((n.factorial : K) / (m.factorial : K)) *
          ((-1 : K) ^ ((m : ℤ) - (i : ℤ)) * ((m.factorial : K) / (n.factorial : K)) *
            (Nat.stirlingFirst n i : K) * (i.choose j : K) * (Nat.stirlingSecond j m : K) *
            lam ^ (i - j) * y ^ j)
          = ((-1 : K) ^ (n + m) * (-1 : K) ^ ((m : ℤ) - (i : ℤ))) *
              (((n.factorial : K) / (m.factorial : K)) * ((m.factorial : K) / (n.factorial : K))) *
              (Nat.stirlingFirst n i : K) * (i.choose j : K) * (Nat.stirlingSecond j m : K) *
              lam ^ (i - j) * y ^ j := by ring
      _ = (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * lam ^ (i - j) * y ^ j := by
          rw [hsign_lhs]
          field_simp [hfn, hfm]
  have hrhs :
      (-1 : K) ^ (n + m) * ((n.factorial : K) / (m.factorial : K)) *
        ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (n + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * y) n =
      ((n.factorial : K) / (m.factorial : K)) *
        ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (m + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * y) n := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsign_rhs : (-1 : K) ^ (n + m) * (-1 : K) ^ (n + k) = (-1 : K) ^ (m + k) := by
      rw [← pow_add]
      have hexp : (n + m) + (n + k) = 2 * n + (m + k) := by omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    calc
      (-1 : K) ^ (n + m) * ((n.factorial : K) / (m.factorial : K)) *
          ((-1 : K) ^ (n + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * y) n)
          = ((n.factorial : K) / (m.factorial : K)) *
              (((-1 : K) ^ (n + m) * (-1 : K) ^ (n + k)) *
                (m.choose k : K) * Ring.choose (lam + (k : K) * y) n) := by ring
      _ = ((n.factorial : K) / (m.factorial : K)) *
            ((-1 : K) ^ (m + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * y) n) := by
          rw [hsign_rhs]
  rw [← hlhs, ← hrhs, hscale]

end TripleSumAndConvolution

end Papers.arxiv_2404_09891
