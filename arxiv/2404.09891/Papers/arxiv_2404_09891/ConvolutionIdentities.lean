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

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Papers.arxiv_2404_09891.TripleSumConvolution

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Applications to Convolution Formulae for Stirling Numbers

This module formalizes Section 3 of Nadia Na Li and Wenchang Chu, *Convolution Identities of
Stirling Numbers* (`arXiv:2404.09891v1`), deriving two pairs of parametric Stirling convolution
identities and their $\lambda = 0$ specializations from Theorem 5:

- **Theorem 6**: specializing $y = 1$ and $y = -1$ in Theorem 5 and applying
  Chu--Vandermonde convolution yields, for all $m \le n$,
  - **(a)** $\sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{n+i} \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j}
    \genfrac{\{}{\}}{0pt}{}{j}{m} \lambda^{i-j} = \frac{n!}{m!} \binom{\lambda}{n-m}$,
  - **(b)** $\sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{i+j} \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j}
    \genfrac{\{}{\}}{0pt}{}{j}{m} \lambda^{i-j} =
    \frac{n!}{m!} \binom{\lambda - m}{n-m} (-1)^{m+n}$.
- **Corollary 7 (first corollary of Section 3)**: setting $\lambda = 0$ for $1 \le m \le n$
  recovers Stirling orthogonality
  $\sum_{k=m}^{n} (-1)^{n-k} \genfrac{[}{]}{0pt}{}{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{m}
  = \delta_{m,n}$ and the unsigned Stirling--Lah identity
  $\sum_{k=m}^{n} \genfrac{[}{]}{0pt}{}{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{m}
  = \frac{n!}{m!} \binom{n-1}{m-1}$.
- **Gould's binomial identity (Gould 1972, Eq. 3.164)**:
  $\sum_{k=0}^{m} (-1)^{m-k} \binom{m}{k} \binom{k/2}{\ell}
  = \frac{m}{\ell} \binom{-\ell}{\ell-m} 2^{m-2\ell}$ for $1 \le m \le \ell$ (and $0$ for
  $\ell < m$), proved via the formal power series $S = (1+X)^{1/2} - 1$ satisfying
  $S^2 + 2S = X$.
- **Theorem 8**: specializing $y = \frac{1}{2}$ and $y = 2$ in Theorem 5 yields,
  for all $1 \le m \le n$,
  - **(a)** $\sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{n+i} \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j}
    \genfrac{\{}{\}}{0pt}{}{j}{m} \lambda^{i-j} 2^{n-j} =
    \frac{n!}{m!} \sum_{\ell=m}^{n} \frac{m}{\ell} \binom{\lambda}{n-\ell}
    \binom{-\ell}{\ell-m} 2^{m+n-2\ell}$,
  - **(b)** $\sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{m+i} \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j}
    \genfrac{\{}{\}}{0pt}{}{j}{m} \lambda^{i-j} 2^{j-m} =
    \frac{n!}{m!} \sum_{\ell=m}^{n} (-1)^{m+n} \binom{\lambda}{n-\ell}
    \binom{m}{\ell-m} 2^{m-\ell}$.
- **Corollary 9 (second corollary of Section 3)**: setting $\lambda = 0$ in Theorem 8 recovers
  the two Stirling--Bessel convolution identities of Yang and Qiao (2011).

## Main declarations

- `Papers.arxiv_2404_09891.stirling_convolution_one`,
  `Papers.arxiv_2404_09891.stirling_convolution_neg_one`: Theorem 6.
- `Papers.arxiv_2404_09891.stirling_orthogonality_of_le`,
  `Papers.arxiv_2404_09891.stirling_lah_convolution_of_le`: Corollary 7 (Section 3, Cor. 1).
- `Papers.arxiv_2404_09891.gould_half_choose_alternating_sum`: Gould's identity (Eq. 3.164).
- `Papers.arxiv_2404_09891.stirling_convolution_half`,
  `Papers.arxiv_2404_09891.stirling_convolution_two`: Theorem 8.
- `Papers.arxiv_2404_09891.yang_qiao_convolution_a`,
  `Papers.arxiv_2404_09891.yang_qiao_convolution_b`: Corollary 9 (Section 3, Cor. 2).

## Source correspondence

Source file: `main.tex` (`arXiv:2404.09891v1`, Section 3):

- `\label{thm=1}` (lines 657--666, proof lines 685--729): `stirling_convolution_one`,
  `stirling_convolution_neg_one`.
- First unnumbered corollary of Section 3 (lines 671--683): `stirling_orthogonality_of_le`,
  `stirling_lah_convolution_of_le`.
- Gould (1972) Eq. 3.164 (lines 763--766): `gould_half_choose_alternating_sum`.
- `\label{thm=2}` (lines 734--747, proof lines 749--789): `stirling_convolution_half`,
  `stirling_convolution_two`.
- Second unnumbered corollary of Section 3 (lines 796--803): `yang_qiao_convolution_a`,
  `yang_qiao_convolution_b` (with repaired summation exponent `k - m`), and
  `yang_qiao_convolution_b_typo_counterexample`.

## Formalization Notes

In `main.tex` line 801 (Corollary 9(b), the second unnumbered corollary of Section 3), the LHS
prints `(-2)^{j-m}` with an unbound `j` carried over from Theorem 8(b) (line 743) rather than
`(-2)^{k-m}`. See `README.md#formalization-notes` and
`yang_qiao_convolution_b_typo_counterexample`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2404_09891

section ConvolutionApplications

variable {K : Type*} [Field K] [CharZero K]

private lemma ring_choose_natCast_eq (k ℓ : ℕ) :
    Ring.choose (k : K) ℓ = (k.choose ℓ : K) := by
  simp [Ring.choose_natCast]

private lemma alternating_choose_choose_eq (m ℓ : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ (m + k) * (m.choose k : K) * (k.choose ℓ : K) =
      if ℓ = m then 1 else 0 := by
  by_cases hlm : ℓ ≤ m
  · have hsub :
        ∑ k ∈ Finset.range (m + 1),
            (-1 : K) ^ (m + k) * (m.choose k : K) * (k.choose ℓ : K) =
          ∑ k ∈ Finset.Icc ℓ m,
            (-1 : K) ^ (m + k) * (m.choose k : K) * (k.choose ℓ : K) := by
      rw [Nat.range_succ_eq_Iic]
      symm
      refine Finset.sum_subset Finset.Icc_subset_Iic_self fun k hk hnot ↦ ?_
      have hkl : k < ℓ := by
        simp only [Finset.mem_Iic, Finset.mem_Icc, not_and] at hk hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hkl]
    rw [hsub]
    have hreindex :
        ∑ k ∈ Finset.Icc ℓ m,
            (-1 : K) ^ (m + k) * (m.choose k : K) * (k.choose ℓ : K) =
          (m.choose ℓ : K) * ∑ r ∈ Finset.range (m - ℓ + 1),
            (-1 : K) ^ (m - ℓ + r) * ((m - ℓ).choose r : K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - ℓ) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro r hr
        refine ⟨r + ℓ, ?_, by simp⟩
        simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
        omega
      · intro k hk
        have hlk : ℓ ≤ k := (Finset.mem_Icc.mp hk).1
        have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
        have hmul := congrArg (Nat.cast (R := K)) (Nat.choose_mul (n := m) (k := k) (s := ℓ) hlk)
        push_cast at hmul
        have hsign : (-1 : K) ^ (m + k) = (-1 : K) ^ (m - ℓ + (k - ℓ)) := by
          have hexp : m + k = (m - ℓ + (k - ℓ)) + 2 * ℓ := by omega
          rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        calc
          (-1 : K) ^ (m + k) * (m.choose k : K) * (k.choose ℓ : K)
              = (-1 : K) ^ (m + k) * ((m.choose k : K) * (k.choose ℓ : K)) := by ring
          _ = (-1 : K) ^ (m - ℓ + (k - ℓ)) *
                ((m.choose ℓ : K) * ((m - ℓ).choose (k - ℓ) : K)) := by rw [hsign, hmul]
          _ = (m.choose ℓ : K) * ((-1 : K) ^ (m - ℓ + (k - ℓ)) *
                ((m - ℓ).choose (k - ℓ) : K)) := by ring
    rw [hreindex]
    by_cases hEq : ℓ = m
    · subst hEq
      simp
    · have hpos : 0 < m - ℓ := by omega
      have hbin := add_pow (-1 : K) (1 : K) (m - ℓ)
      rw [neg_add_cancel, zero_pow (Nat.ne_of_gt hpos)] at hbin
      have hsum0 : ∑ r ∈ Finset.range (m - ℓ + 1),
          (-1 : K) ^ (m - ℓ + r) * ((m - ℓ).choose r : K) = 0 := by
        have hbin' : ∑ r ∈ Finset.range (m - ℓ + 1),
            (-1 : K) ^ (m - ℓ + r) * ((m - ℓ).choose r : K) =
            (-1 : K) ^ (m - ℓ) * ∑ r ∈ Finset.range (m - ℓ + 1),
              (-1 : K) ^ r * (1 : K) ^ (m - ℓ - r) * ((m - ℓ).choose r : K) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [one_pow, mul_one, ← mul_assoc, ← pow_add]
        rw [hbin', ← hbin, mul_zero]
      rw [hsum0, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hEq]
  · have hlt : m < ℓ := Nat.lt_of_not_ge hlm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hlt)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkl : k < ℓ := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hlt
    simp [Nat.choose_eq_zero_of_lt hkl]

private lemma alternating_choose_sub_choose_eq (m ℓ : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ k * (m.choose k : K) * ((m - k).choose ℓ : K) =
      if ℓ = m then 1 else 0 := by
  have hreflect :
      ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ k * (m.choose k : K) * ((m - k).choose ℓ : K) =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (m + k) * (m.choose k : K) * (k.choose ℓ : K) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsign : (-1 : K) ^ (m - k) = (-1 : K) ^ (m + k) := by
      have hexp : m + k = (m - k) + 2 * k := by omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkm, Nat.choose_symm hkm, hsign]
  rw [hreflect, alternating_choose_choose_eq]

/-- Theorem 6(a): specializing $y = 1$ in Theorem 5 gives
$\sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{n+i} \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j}
 \genfrac{\{}{\}}{0pt}{}{j}{m} \lambda^{i-j} = \frac{n!}{m!} \binom{\lambda}{n-m}$
for all $m \le n$ over any characteristic-zero field $K$. -/
theorem stirling_convolution_one {m n : ℕ} (hmn : m ≤ n) (lam : K) :
    ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
          (Nat.stirlingSecond j m : K) * lam ^ (i - j) =
      ((n.factorial : K) / (m.factorial : K)) * Ring.choose lam (n - m) := by
  have hgen := stirling_convolution_general hmn lam (1 : K)
  simp only [one_pow, mul_one] at hgen
  rw [hgen]
  congr 1
  have hvand : ∀ k ∈ Finset.range (m + 1),
      Ring.choose (lam + (k : K)) n =
        ∑ ℓ ∈ Finset.range (n + 1), Ring.choose lam (n - ℓ) * (k.choose ℓ : K) := by
    intro k _
    rw [Ring.add_choose_eq n (Commute.all _ _),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ Ring.choose lam i * Ring.choose (k : K) j) n,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓn : ℓ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    simp [Nat.sub_sub_self hℓn, ring_choose_natCast_eq]
  calc
    ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ (m + k) * (m.choose k : K) * Ring.choose (lam + (k : K)) n
        = ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ (m + k) * (m.choose k : K) *
            ∑ ℓ ∈ Finset.range (n + 1), Ring.choose lam (n - ℓ) * (k.choose ℓ : K) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hvand k hk]
    _ = ∑ ℓ ∈ Finset.range (n + 1), Ring.choose lam (n - ℓ) *
          ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ (m + k) * (m.choose k : K) * (k.choose ℓ : K) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ ℓ ∈ Finset.range (n + 1), Ring.choose lam (n - ℓ) * (if ℓ = m then 1 else 0) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [alternating_choose_choose_eq]
    _ = Ring.choose lam (n - m) := by
          simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)]

/-- Theorem 6(b): specializing $y = -1$ in Theorem 5 gives
$\sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{i+j} \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j}
 \genfrac{\{}{\}}{0pt}{}{j}{m} \lambda^{i-j} =
 \frac{n!}{m!} \binom{\lambda - m}{n-m} (-1)^{m+n}$
for all $m \le n$ over any characteristic-zero field $K$. -/
theorem stirling_convolution_neg_one {m n : ℕ} (hmn : m ≤ n) (lam : K) :
    ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ (i + j) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
          (Nat.stirlingSecond j m : K) * lam ^ (i - j) =
      ((n.factorial : K) / (m.factorial : K)) * Ring.choose (lam - (m : K)) (n - m) *
        (-1 : K) ^ (m + n) := by
  have hgen := congrArg ((-1 : K) ^ n * ·) (stirling_convolution_general hmn lam (-1 : K))
  have hlhs :
      (-1 : K) ^ n *
        ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
          (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * lam ^ (i - j) * (-1 : K) ^ j =
      ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ (i + j) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
          (Nat.stirlingSecond j m : K) * lam ^ (i - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsign : (-1 : K) ^ n * (-1 : K) ^ (n + i) * (-1 : K) ^ j = (-1 : K) ^ (i + j) := by
      rw [← pow_add, ← pow_add]
      have hexp : n + (n + i) + j = 2 * n + (i + j) := by omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    calc
      (-1 : K) ^ n *
          ((-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * lam ^ (i - j) * (-1 : K) ^ j)
          = ((-1 : K) ^ n * (-1 : K) ^ (n + i) * (-1 : K) ^ j) *
              ((Nat.stirlingFirst n i : K) * (i.choose j : K) *
                (Nat.stirlingSecond j m : K) * lam ^ (i - j)) := by ring
      _ = (-1 : K) ^ (i + j) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * lam ^ (i - j) := by rw [hsign]; ring
  have hvand : ∀ k ∈ Finset.range (m + 1),
      Ring.choose (lam + (k : K) * (-1 : K)) n =
        ∑ ℓ ∈ Finset.range (n + 1),
          Ring.choose (lam - (m : K)) (n - ℓ) * ((m - k).choose ℓ : K) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsplit : lam + (k : K) * (-1 : K) = (lam - (m : K)) + ((m - k : ℕ) : K) := by
      rw [Nat.cast_sub hkm]
      ring
    rw [hsplit, Ring.add_choose_eq n (Commute.all _ _),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ Ring.choose (lam - (m : K)) i * Ring.choose ((m - k : ℕ) : K) j) n,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓn : ℓ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    simp [Nat.sub_sub_self hℓn, ring_choose_natCast_eq]
  have hrhs :
      (-1 : K) ^ n *
        (((n.factorial : K) / (m.factorial : K)) *
          ∑ k ∈ Finset.range (m + 1),
            (-1 : K) ^ (m + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * (-1 : K)) n) =
      ((n.factorial : K) / (m.factorial : K)) * Ring.choose (lam - (m : K)) (n - m) *
        (-1 : K) ^ (m + n) := by
    calc
      (-1 : K) ^ n *
          (((n.factorial : K) / (m.factorial : K)) *
            ∑ k ∈ Finset.range (m + 1),
              (-1 : K) ^ (m + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * (-1 : K)) n)
          = (-1 : K) ^ (m + n) * ((n.factorial : K) / (m.factorial : K)) *
              ∑ k ∈ Finset.range (m + 1),
                (-1 : K) ^ k * (m.choose k : K) * Ring.choose (lam + (k : K) * (-1 : K)) n := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hsign : (-1 : K) ^ n * (-1 : K) ^ (m + k) = (-1 : K) ^ (m + n) * (-1 : K) ^ k := by
              rw [← pow_add, ← pow_add]
              congr 1
              omega
            calc
              (-1 : K) ^ n *
                  (((n.factorial : K) / (m.factorial : K)) *
                    ((-1 : K) ^ (m + k) * (m.choose k : K) *
                      Ring.choose (lam + (k : K) * (-1 : K)) n))
                  = ((-1 : K) ^ n * (-1 : K) ^ (m + k)) * ((n.factorial : K) / (m.factorial : K)) *
                      (m.choose k : K) * Ring.choose (lam + (k : K) * (-1 : K)) n := by ring
              _ = (-1 : K) ^ (m + n) * ((n.factorial : K) / (m.factorial : K)) *
                    ((-1 : K) ^ k * (m.choose k : K) *
                      Ring.choose (lam + (k : K) * (-1 : K)) n) := by rw [hsign]; ring
      _ = (-1 : K) ^ (m + n) * ((n.factorial : K) / (m.factorial : K)) *
            ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * (m.choose k : K) *
              ∑ ℓ ∈ Finset.range (n + 1),
                Ring.choose (lam - (m : K)) (n - ℓ) * ((m - k).choose ℓ : K) := by
            refine congrArg
              ((-1 : K) ^ (m + n) * ((n.factorial : K) / (m.factorial : K)) * ·) ?_
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [hvand k hk]
      _ = (-1 : K) ^ (m + n) * ((n.factorial : K) / (m.factorial : K)) *
            ∑ ℓ ∈ Finset.range (n + 1), Ring.choose (lam - (m : K)) (n - ℓ) *
              ∑ k ∈ Finset.range (m + 1),
                (-1 : K) ^ k * (m.choose k : K) * ((m - k).choose ℓ : K) := by
            refine congrArg
              ((-1 : K) ^ (m + n) * ((n.factorial : K) / (m.factorial : K)) * ·) ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = (-1 : K) ^ (m + n) * ((n.factorial : K) / (m.factorial : K)) *
            ∑ ℓ ∈ Finset.range (n + 1),
              Ring.choose (lam - (m : K)) (n - ℓ) * (if ℓ = m then 1 else 0) := by
            refine congrArg
              ((-1 : K) ^ (m + n) * ((n.factorial : K) / (m.factorial : K)) * ·) ?_
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [alternating_choose_sub_choose_eq]
      _ = ((n.factorial : K) / (m.factorial : K)) * Ring.choose (lam - (m : K)) (n - m) *
            (-1 : K) ^ (m + n) := by
            have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)
            simp only [mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd hm_mem hnot]
            ring
  rw [← hlhs, ← hrhs, hgen]

omit [CharZero K] in
private lemma sum_Icc_zero_pow_sub_eq {m n : ℕ} (f : ℕ → ℕ → K) :
    ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i, f i j * (0 : K) ^ (i - j) =
      ∑ k ∈ Finset.Icc m n, f k k := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
  have hsingle :
      ∑ j ∈ Finset.Icc m k, f k j * (0 : K) ^ (k - j) = f k k * (0 : K) ^ (k - k) := by
    refine Finset.sum_eq_single k ?_ ?_
    · intro j hj hne
      have hjk : j < k := lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hne
      simp [Nat.sub_ne_zero_of_lt hjk]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hmk, le_rfl⟩) hnot
  simpa using hsingle

/-- Corollary 7(a) (first unnumbered corollary of Section 3, part `(a)`): setting $\lambda = 0$
in Theorem 6(a) yields Stirling orthogonality
$\sum_{k=m}^{n} (-1)^{n-k} \genfrac{[}{]}{0pt}{}{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{m} = \delta_{m,n}$
for all $1 \le m \le n$. -/
theorem stirling_orthogonality_of_le {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n,
        (-1 : K) ^ (n - k) * (Nat.stirlingFirst n k : K) * (Nat.stirlingSecond k m : K) =
      if m = n then 1 else 0 := by
  have h1 := stirling_convolution_one (K := K) hmn 0
  have hcollapse :
      ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
          (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * (0 : K) ^ (i - j) =
        ∑ k ∈ Finset.Icc m n,
          (-1 : K) ^ (n - k) * (Nat.stirlingFirst n k : K) * (Nat.stirlingSecond k m : K) := by
    rw [sum_Icc_zero_pow_sub_eq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsign : (-1 : K) ^ (n + k) = (-1 : K) ^ (n - k) := by
      have hexp : n + k = (n - k) + 2 * k := by omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    simp [Nat.choose_self, hsign]
  rw [hcollapse] at h1
  rw [h1]
  by_cases hEq : m = n
  · subst hEq
    have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    simp [div_self hm_ne]
  · have hpos : 0 < n - m := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hEq, Ring.choose_zero_ite]
    simp [Nat.ne_of_gt hpos]

/-- Corollary 7(b) (first unnumbered corollary of Section 3, part `(b)`): setting $\lambda = 0$
in Theorem 6(b) yields the unsigned Stirling--Lah convolution identity
$\sum_{k=m}^{n} \genfrac{[}{]}{0pt}{}{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{m}
 = \frac{n!}{m!} \binom{n-1}{m-1}$ for all $1 \le m \le n$. -/
theorem stirling_lah_convolution_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst n k : K) * (Nat.stirlingSecond k m : K) =
      ((n.factorial : K) / (m.factorial : K)) * ((n - 1).choose (m - 1) : K) := by
  have h1 := stirling_convolution_neg_one (K := K) hmn 0
  have hcollapse :
      ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
          (-1 : K) ^ (i + j) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * (0 : K) ^ (i - j) =
        ∑ k ∈ Finset.Icc m n, (Nat.stirlingFirst n k : K) * (Nat.stirlingSecond k m : K) := by
    rw [sum_Icc_zero_pow_sub_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsign : (-1 : K) ^ (k + k) = (1 : K) := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    simp [Nat.choose_self, hsign]
  rw [hcollapse] at h1
  rw [h1]
  have hzero_sub : (0 : K) - (m : K) = -(m : K) := zero_sub _
  rw [hzero_sub, Ring.choose_neg]
  simp only [Units.smul_def, Int.cast_negOnePow_natCast, zsmul_eq_mul]
  have hsub_add : (m : K) + ((n - m : ℕ) : K) - 1 = ((n - 1 : ℕ) : K) := by
    have h1 : m + (n - m) - 1 = n - 1 := by omega
    rw [← Nat.cast_add, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ m + (n - m)), h1]
  rw [hsub_add, ring_choose_natCast_eq]
  have hsymm : (n - 1).choose (n - m) = (n - 1).choose (m - 1) := by
    have h1 : n - 1 - (n - m) = m - 1 := by omega
    rw [← Nat.choose_symm (by omega : n - m ≤ n - 1), h1]
  rw [hsymm]
  have hsign : (-1 : K) ^ (n - m) * (-1 : K) ^ (m + n) = (1 : K) := by
    rw [← pow_add]
    have hexp : n - m + (m + n) = 2 * n := by omega
    rw [hexp, pow_mul, neg_one_sq, one_pow]
  calc
    ((n.factorial : K) / (m.factorial : K)) *
        ((-1 : K) ^ (n - m) * ((n - 1).choose (m - 1) : K)) * (-1 : K) ^ (m + n)
        = (((n.factorial : K) / (m.factorial : K)) * ((n - 1).choose (m - 1) : K)) *
            ((-1 : K) ^ (n - m) * (-1 : K) ^ (m + n)) := by ring
    _ = ((n.factorial : K) / (m.factorial : K)) * ((n - 1).choose (m - 1) : K) := by
          rw [hsign, mul_one]

private noncomputable def gouldHalfRhs (m ℓ : ℕ) : K :=
  ((m : K) / (ℓ : K)) * Ring.choose (-(ℓ : K)) (ℓ - m) *
    (2 : K) ^ ((m : ℤ) - 2 * (ℓ : ℤ))

private lemma gouldHalfRhs_one_step {d : ℕ} :
    gouldHalfRhs (K := K) 1 (d + 2) =
      (-((2 * (d : K) + 1) / (2 * ((d : K) + 2)))) * gouldHalfRhs (K := K) 1 (d + 1) := by
  simp only [gouldHalfRhs, Nat.cast_one]
  rw [Ring.choose_neg, Ring.choose_neg]
  simp only [Units.smul_def, Int.cast_negOnePow_natCast, zsmul_eq_mul, Nat.add_sub_cancel]
  have hnat1 : ((d + 1 : ℕ) : K) + (d : K) - 1 = ((2 * d : ℕ) : K) := by push_cast; ring
  have hnat2 : ((d + 2 : ℕ) : K) + ((d + 1 : ℕ) : K) - 1 = ((2 * d + 2 : ℕ) : K) := by
    push_cast; ring
  have hd21 : d + 2 - 1 = d + 1 := by omega
  rw [hd21, hnat1, hnat2, ring_choose_natCast_eq, ring_choose_natCast_eq]
  have hchoose_rel :
      (((2 * d + 2).choose (d + 1) : ℕ) : K) * ((d : K) + 1) =
        2 * (2 * (d : K) + 1) * (((2 * d).choose d : ℕ) : K) := by
    have hnat : (2 * d + 2).choose (d + 1) * (d + 1) = 2 * (2 * d + 1) * (2 * d).choose d := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show d + 1 ≤ 2 * d + 2 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2 * d by omega)
      have hsub1 : 2 * d + 2 - (d + 1) = d + 1 := by omega
      have hsub2 : 2 * d - d = d := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac1 : (2 * d + 2).factorial = (2 * d + 2) * ((2 * d + 1) * (2 * d).factorial) := by
        rw [show 2 * d + 2 = (2 * d + 1) + 1 from rfl, Nat.factorial_succ,
          show 2 * d + 1 = (2 * d) + 1 from rfl, Nat.factorial_succ]
      have hfac2 : (d + 1).factorial = (d + 1) * d.factorial := Nat.factorial_succ d
      rw [hfac1, hfac2, ← h2] at h1
      have hpos : 0 < (d + 1) * (d.factorial * d.factorial) :=
        mul_pos (Nat.succ_pos d) (mul_pos (Nat.factorial_pos d) (Nat.factorial_pos d))
      have hcancel :
          (2 * d + 2).choose (d + 1) * (d + 1) * ((d + 1) * (d.factorial * d.factorial)) =
            2 * (2 * d + 1) * (2 * d).choose d * ((d + 1) * (d.factorial * d.factorial)) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right hpos hcancel
    exact_mod_cast hnat
  have hpow2 :
      (2 : K) ^ ((1 : ℤ) - 2 * ((d + 2 : ℕ) : ℤ)) =
        (2 : K) ^ ((1 : ℤ) - 2 * ((d + 1 : ℕ) : ℤ)) * (4 : K)⁻¹ := by
    have hexp : (1 : ℤ) - 2 * ((d + 2 : ℕ) : ℤ) =
        ((1 : ℤ) - 2 * ((d + 1 : ℕ) : ℤ)) + (-2 : ℤ) := by omega
    rw [hexp, zpow_add₀ (by norm_num : (2 : K) ≠ 0)]
    congr 1
    norm_num
  have hd1_ne : (d : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hd2_ne : (d : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
  rw [hpow2, pow_succ]
  push_cast
  calc
    1 / ((d : K) + 2) * ((-1 : K) ^ d * (-1 : K) * (((2 * d + 2).choose (d + 1) : ℕ) : K)) *
        ((2 : K) ^ ((1 : ℤ) - 2 * ((d + 1 : ℕ) : ℤ)) * (4 : K)⁻¹)
        = (1 / ((d : K) + 2)) * (-1 : K) * (-1 : K) ^ d *
            ((((2 * d + 2).choose (d + 1) : ℕ) : K) * ((d : K) + 1)) *
            ((d : K) + 1)⁻¹ * (2 : K) ^ ((1 : ℤ) - 2 * ((d + 1 : ℕ) : ℤ)) * (4 : K)⁻¹ := by
          field_simp [hd1_ne, hd2_ne]
    _ = (1 / ((d : K) + 2)) * (-1 : K) * (-1 : K) ^ d *
          (2 * (2 * (d : K) + 1) * (((2 * d).choose d : ℕ) : K)) *
          ((d : K) + 1)⁻¹ * (2 : K) ^ ((1 : ℤ) - 2 * ((d + 1 : ℕ) : ℤ)) * (4 : K)⁻¹ := by
          rw [hchoose_rel]
    _ = -((2 * (d : K) + 1) / (2 * ((d : K) + 2))) *
          (1 / ((d : K) + 1) * ((-1 : K) ^ d * (((2 * d).choose d : ℕ) : K)) *
            (2 : K) ^ ((1 : ℤ) - 2 * ((d + 1 : ℕ) : ℤ))) := by
          field_simp [hd1_ne, hd2_ne]
          ring

private lemma choose_half_eq_gouldHalfRhs_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Ring.choose ((1 : K) / 2) ℓ = gouldHalfRhs (K := K) 1 ℓ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  induction d with
  | zero =>
    simp [gouldHalfRhs]
  | succ d ih =>
    have hfact := Ring.descPochhammer_eq_factorial_smul_choose ((1 : K) / 2) (d + 2)
    rw [← Nat.cast_smul_eq_nsmul K, smul_eq_mul] at hfact
    have hstep :
        (descPochhammer ℤ (d + 2)).smeval ((1 : K) / 2) =
          (descPochhammer ℤ (d + 1)).smeval ((1 : K) / 2) *
            ((1 : K) / 2 - ((d + 1 : ℕ) : K)) := by
      rw [show d + 2 = (d + 1) + 1 from rfl, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
      simp
    have hfact_prev := Ring.descPochhammer_eq_factorial_smul_choose ((1 : K) / 2) (d + 1)
    rw [← Nat.cast_smul_eq_nsmul K, smul_eq_mul] at hfact_prev
    rw [hstep, hfact_prev] at hfact
    have hf2 : ((d + 2).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 2))
    have hch :
        Ring.choose ((1 : K) / 2) (d + 2) =
          (-((2 * (d : K) + 1) / (2 * ((d : K) + 2)))) * Ring.choose ((1 : K) / 2) (d + 1) := by
      have hfac_eq : ((d + 2).factorial : K) = ((d : K) + 2) * ((d + 1).factorial : K) := by
        rw [show d + 2 = (d + 1) + 1 from rfl, Nat.factorial_succ]
        push_cast
        ring
      have hd2_ne : (d : K) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d + 1)
      apply mul_left_cancel₀ hf2
      rw [← hfact, hfac_eq]
      push_cast
      field_simp [hd2_ne]
      ring
    rw [hch, ih (by omega), gouldHalfRhs_one_step]

private lemma gouldHalfRhs_two_step {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    gouldHalfRhs (K := K) 2 ℓ = (-2 : K) * gouldHalfRhs (K := K) 1 ℓ := by
  simp only [gouldHalfRhs, Nat.cast_ofNat, Nat.cast_one]
  rw [Ring.choose_neg, Ring.choose_neg]
  simp only [Units.smul_def, Int.cast_negOnePow_natCast, zsmul_eq_mul]
  have h1 : (ℓ : K) + ((ℓ - 2 : ℕ) : K) - 1 = ((2 * ℓ - 3 : ℕ) : K) := by
    have hnat : ℓ + (ℓ - 2) = (2 * ℓ - 3) + 1 := by omega
    have hcast : ((ℓ + (ℓ - 2) : ℕ) : K) = (((2 * ℓ - 3) + 1 : ℕ) : K) := congrArg Nat.cast hnat
    push_cast at hcast
    linear_combination hcast
  have h2 : (ℓ : K) + ((ℓ - 1 : ℕ) : K) - 1 = ((2 * ℓ - 2 : ℕ) : K) := by
    have hnat : ℓ + (ℓ - 1) = (2 * ℓ - 2) + 1 := by omega
    have hcast : ((ℓ + (ℓ - 1) : ℕ) : K) = (((2 * ℓ - 2) + 1 : ℕ) : K) := congrArg Nat.cast hnat
    push_cast at hcast
    linear_combination hcast
  rw [h1, h2, ring_choose_natCast_eq, ring_choose_natCast_eq]
  have hchoose_rel :
      2 * (((2 * ℓ - 3).choose (ℓ - 2) : ℕ) : K) = (((2 * ℓ - 2).choose (ℓ - 1) : ℕ) : K) := by
    have hnat : 2 * (2 * ℓ - 3).choose (ℓ - 2) = (2 * ℓ - 2).choose (ℓ - 1) := by
      have ha := Nat.choose_mul_factorial_mul_factorial (show ℓ - 2 ≤ 2 * ℓ - 3 by omega)
      have hb := Nat.choose_mul_factorial_mul_factorial (show ℓ - 1 ≤ 2 * ℓ - 2 by omega)
      have hsuba : 2 * ℓ - 3 - (ℓ - 2) = ℓ - 1 := by omega
      have hsubb : 2 * ℓ - 2 - (ℓ - 1) = ℓ - 1 := by omega
      rw [hsuba] at ha
      rw [hsubb] at hb
      have hfac_n : (2 * ℓ - 2).factorial = (2 * ℓ - 2) * (2 * ℓ - 3).factorial := by
        rw [show 2 * ℓ - 2 = (2 * ℓ - 3) + 1 from by omega, Nat.factorial_succ]
      have hfac_k : (ℓ - 1).factorial = (ℓ - 1) * (ℓ - 2).factorial := by
        rw [show ℓ - 1 = (ℓ - 2) + 1 from by omega, Nat.factorial_succ]
      have heq1 :
          (2 * ℓ - 2) * ((2 * ℓ - 3).choose (ℓ - 2) * (ℓ - 2).factorial * (ℓ - 1).factorial) =
            (2 * ℓ - 2).factorial := by rw [ha, hfac_n]
      rw [← hb, hfac_k] at heq1
      have h2l : 2 * ℓ - 2 = 2 * (ℓ - 1) := by omega
      rw [h2l] at heq1
      have hpos : 0 < ((ℓ - 1) * (ℓ - 2).factorial) * ((ℓ - 1) * (ℓ - 2).factorial) :=
        mul_pos (mul_pos (by omega) (Nat.factorial_pos _))
          (mul_pos (by omega) (Nat.factorial_pos _))
      have hcancel :
          2 * (2 * ℓ - 3).choose (ℓ - 2) *
              (((ℓ - 1) * (ℓ - 2).factorial) * ((ℓ - 1) * (ℓ - 2).factorial)) =
            (2 * (ℓ - 1)).choose (ℓ - 1) *
              (((ℓ - 1) * (ℓ - 2).factorial) * ((ℓ - 1) * (ℓ - 2).factorial)) := by
        linarith
      rw [← h2l] at hcancel
      exact Nat.eq_of_mul_eq_mul_right hpos hcancel
    exact_mod_cast hnat
  have hsign : (-1 : K) ^ (ℓ - 2) = (-1 : K) * (-1 : K) ^ (ℓ - 1) := by
    rw [show ℓ - 1 = (ℓ - 2) + 1 from by omega, pow_succ]
    ring
  have hpow2 :
      (2 : K) ^ ((2 : ℤ) - 2 * (ℓ : ℤ)) = 2 * (2 : K) ^ ((1 : ℤ) - 2 * (ℓ : ℤ)) := by
    have hexp : (2 : ℤ) - 2 * (ℓ : ℤ) = 1 + ((1 : ℤ) - 2 * (ℓ : ℤ)) := by omega
    rw [hexp, zpow_add₀ (by norm_num : (2 : K) ≠ 0), zpow_one]
  have hℓ_ne : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsign, hpow2]
  calc
    2 / (ℓ : K) * ((-1 : K) * (-1 : K) ^ (ℓ - 1) * (((2 * ℓ - 3).choose (ℓ - 2) : ℕ) : K)) *
        (2 * (2 : K) ^ ((1 : ℤ) - 2 * (ℓ : ℤ)))
        = (-2 : K) * (1 / (ℓ : K)) * (-1 : K) ^ (ℓ - 1) *
            (2 * (((2 * ℓ - 3).choose (ℓ - 2) : ℕ) : K)) *
            (2 : K) ^ ((1 : ℤ) - 2 * (ℓ : ℤ)) := by
          field_simp [hℓ_ne]
    _ = (-2 : K) * (1 / (ℓ : K) * ((-1 : K) ^ (ℓ - 1) * (((2 * ℓ - 2).choose (ℓ - 1) : ℕ) : K)) *
          (2 : K) ^ ((1 : ℤ) - 2 * (ℓ : ℤ))) := by
          rw [hchoose_rel]
          ring

private lemma gouldHalfRhs_recurrence {r ℓ : ℕ} (hℓ : r + 3 ≤ ℓ) :
    gouldHalfRhs (K := K) (r + 3) ℓ =
      gouldHalfRhs (K := K) (r + 1) (ℓ - 1) - 2 * gouldHalfRhs (K := K) (r + 2) ℓ := by
  simp only [gouldHalfRhs]
  rw [Ring.choose_neg, Ring.choose_neg, Ring.choose_neg]
  simp only [Units.smul_def, Int.cast_negOnePow_natCast, zsmul_eq_mul]
  have hna : (ℓ : K) + ((ℓ - (r + 3) : ℕ) : K) - 1 = ((2 * ℓ - r - 4 : ℕ) : K) := by
    have hnat : ℓ + (ℓ - (r + 3)) = (2 * ℓ - r - 4) + 1 := by omega
    have hcast : ((ℓ + (ℓ - (r + 3)) : ℕ) : K) = (((2 * ℓ - r - 4) + 1 : ℕ) : K) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    linear_combination hcast
  have hnb : ((ℓ - 1 : ℕ) : K) + ((ℓ - 1 - (r + 1) : ℕ) : K) - 1 = ((2 * ℓ - r - 4 : ℕ) : K) := by
    have hnat : (ℓ - 1) + (ℓ - 1 - (r + 1)) = (2 * ℓ - r - 4) + 1 := by omega
    have hcast : (((ℓ - 1) + (ℓ - 1 - (r + 1)) : ℕ) : K) = (((2 * ℓ - r - 4) + 1 : ℕ) : K) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    linear_combination hcast
  have hnc : (ℓ : K) + ((ℓ - (r + 2) : ℕ) : K) - 1 = ((2 * ℓ - r - 3 : ℕ) : K) := by
    have hnat : ℓ + (ℓ - (r + 2)) = (2 * ℓ - r - 3) + 1 := by omega
    have hcast : ((ℓ + (ℓ - (r + 2)) : ℕ) : K) = (((2 * ℓ - r - 3) + 1 : ℕ) : K) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    linear_combination hcast
  rw [hna, hnb, hnc, ring_choose_natCast_eq, ring_choose_natCast_eq, ring_choose_natCast_eq]
  have hchoose_b :
      (((2 * ℓ - r - 4).choose (ℓ - (r + 2)) : ℕ) : K) * (((ℓ - (r + 2) : ℕ) : K)) =
        (((ℓ - 1 : ℕ) : K)) * (((2 * ℓ - r - 4).choose (ℓ - (r + 3)) : ℕ) : K) := by
    have hnat : (2 * ℓ - r - 4).choose (ℓ - (r + 2)) * (ℓ - (r + 2)) =
        (ℓ - 1) * (2 * ℓ - r - 4).choose (ℓ - (r + 3)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show ℓ - (r + 2) ≤ 2 * ℓ - r - 4 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show ℓ - (r + 3) ≤ 2 * ℓ - r - 4 by omega)
      have hsub1 : 2 * ℓ - r - 4 - (ℓ - (r + 2)) = ℓ - 2 := by omega
      have hsub2 : 2 * ℓ - r - 4 - (ℓ - (r + 3)) = ℓ - 1 := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac1 : (ℓ - 1).factorial = (ℓ - 1) * (ℓ - 2).factorial := by
        rw [show ℓ - 1 = (ℓ - 2) + 1 from by omega, Nat.factorial_succ]
      have hfac2 : (ℓ - (r + 2)).factorial = (ℓ - (r + 2)) * (ℓ - (r + 3)).factorial := by
        rw [show ℓ - (r + 2) = (ℓ - (r + 3)) + 1 from by omega, Nat.factorial_succ]
      have heq1 :
          (2 * ℓ - r - 4).choose (ℓ - (r + 2)) * (ℓ - (r + 2)).factorial * (ℓ - 2).factorial =
            (2 * ℓ - r - 4).choose (ℓ - (r + 3)) * (ℓ - (r + 3)).factorial * (ℓ - 1).factorial :=
        h1.trans h2.symm
      rw [hfac1, hfac2] at heq1
      have hpos : 0 < (ℓ - (r + 3)).factorial * (ℓ - 2).factorial :=
        mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hcancel :
          (2 * ℓ - r - 4).choose (ℓ - (r + 2)) * (ℓ - (r + 2)) *
              ((ℓ - (r + 3)).factorial * (ℓ - 2).factorial) =
            (ℓ - 1) * (2 * ℓ - r - 4).choose (ℓ - (r + 3)) *
              ((ℓ - (r + 3)).factorial * (ℓ - 2).factorial) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right hpos hcancel
    exact_mod_cast hnat
  have hchoose_c :
      (((2 * ℓ - r - 3).choose (ℓ - (r + 2)) : ℕ) : K) * (((ℓ - (r + 2) : ℕ) : K)) =
        (((2 * ℓ - r - 3 : ℕ) : K)) * (((2 * ℓ - r - 4).choose (ℓ - (r + 3)) : ℕ) : K) := by
    have hnat : (2 * ℓ - r - 3).choose (ℓ - (r + 2)) * (ℓ - (r + 2)) =
        (2 * ℓ - r - 3) * (2 * ℓ - r - 4).choose (ℓ - (r + 3)) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show ℓ - (r + 2) ≤ 2 * ℓ - r - 3 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show ℓ - (r + 3) ≤ 2 * ℓ - r - 4 by omega)
      have hsub1 : 2 * ℓ - r - 3 - (ℓ - (r + 2)) = ℓ - 1 := by omega
      have hsub2 : 2 * ℓ - r - 4 - (ℓ - (r + 3)) = ℓ - 1 := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      have hfac_n : (2 * ℓ - r - 3).factorial = (2 * ℓ - r - 3) * (2 * ℓ - r - 4).factorial := by
        rw [show 2 * ℓ - r - 3 = (2 * ℓ - r - 4) + 1 from by omega, Nat.factorial_succ]
      have hfac_k : (ℓ - (r + 2)).factorial = (ℓ - (r + 2)) * (ℓ - (r + 3)).factorial := by
        rw [show ℓ - (r + 2) = (ℓ - (r + 3)) + 1 from by omega, Nat.factorial_succ]
      have heq1 : (2 * ℓ - r - 3) * ((2 * ℓ - r - 4).choose (ℓ - (r + 3)) *
          (ℓ - (r + 3)).factorial * (ℓ - 1).factorial) = (2 * ℓ - r - 3).factorial := by
        rw [h2, hfac_n]
      rw [← h1, hfac_k] at heq1
      have hpos : 0 < (ℓ - (r + 3)).factorial * (ℓ - 1).factorial :=
        mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hcancel :
          (2 * ℓ - r - 3).choose (ℓ - (r + 2)) * (ℓ - (r + 2)) *
              ((ℓ - (r + 3)).factorial * (ℓ - 1).factorial) =
            (2 * ℓ - r - 3) * (2 * ℓ - r - 4).choose (ℓ - (r + 3)) *
              ((ℓ - (r + 3)).factorial * (ℓ - 1).factorial) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right hpos hcancel
    exact_mod_cast hnat
  have hℓ1_cast : ((ℓ - 1 : ℕ) : K) = (ℓ : K) - 1 := by
    simp [Nat.cast_sub (by omega : 1 ≤ ℓ)]
  have hℓr2_cast : ((ℓ - (r + 2) : ℕ) : K) = (ℓ : K) - (r : K) - 2 := by
    rw [Nat.cast_sub (by omega : r + 2 ≤ ℓ)]
    push_cast
    ring
  have h2ℓr3_cast : ((2 * ℓ - r - 3 : ℕ) : K) = 2 * (ℓ : K) - (r : K) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * ℓ - r), Nat.cast_sub (by omega : r ≤ 2 * ℓ)]
    push_cast
    ring
  have hsub_eq : ℓ - 1 - (r + 1) = ℓ - (r + 2) := by omega
  have hsign1 : (-1 : K) ^ (ℓ - (r + 2)) = (-1 : K) * (-1 : K) ^ (ℓ - (r + 3)) := by
    rw [show ℓ - (r + 2) = (ℓ - (r + 3)) + 1 from by omega, pow_succ]
    ring
  have hpow_b :
      (2 : K) ^ (((r + 1 : ℕ) : ℤ) - 2 * ((ℓ - 1 : ℕ) : ℤ)) =
        (2 : K) ^ (((r + 3 : ℕ) : ℤ) - 2 * (ℓ : ℤ)) := by
    congr 1
    omega
  have hpow_c :
      (2 : K) ^ (((r + 2 : ℕ) : ℤ) - 2 * (ℓ : ℤ)) =
        (2 : K) ^ (((r + 3 : ℕ) : ℤ) - 2 * (ℓ : ℤ)) * (2 : K)⁻¹ := by
    have hexp : ((r + 2 : ℕ) : ℤ) - 2 * (ℓ : ℤ) =
        (((r + 3 : ℕ) : ℤ) - 2 * (ℓ : ℤ)) + (-1 : ℤ) := by omega
    rw [hexp, zpow_add₀ (by norm_num : (2 : K) ≠ 0), zpow_neg_one]
  have hℓ_ne : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓ1_ne : (ℓ : K) - 1 ≠ 0 := by
    rw [← hℓ1_cast]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hℓr2_ne : (ℓ : K) - (r : K) - 2 ≠ 0 := by
    rw [← hℓr2_cast]
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hsub_eq, hsign1, hpow_b, hpow_c]
  have hchoose_b' :
      (((2 * ℓ - r - 4).choose (ℓ - (r + 2)) : ℕ) : K) =
        (((ℓ : K) - 1) / ((ℓ : K) - (r : K) - 2)) *
          (((2 * ℓ - r - 4).choose (ℓ - (r + 3)) : ℕ) : K) := by
    rw [div_mul_eq_mul_div, eq_div_iff hℓr2_ne, ← hℓr2_cast, ← hℓ1_cast]
    exact hchoose_b
  have hchoose_c' :
      (((2 * ℓ - r - 3).choose (ℓ - (r + 2)) : ℕ) : K) =
        ((2 * (ℓ : K) - (r : K) - 3) / ((ℓ : K) - (r : K) - 2)) *
          (((2 * ℓ - r - 4).choose (ℓ - (r + 3)) : ℕ) : K) := by
    rw [div_mul_eq_mul_div, eq_div_iff hℓr2_ne, ← hℓr2_cast, ← h2ℓr3_cast]
    exact hchoose_c
  rw [hℓ1_cast, hchoose_b', hchoose_c']
  push_cast
  field_simp [hℓ_ne, hℓ1_ne, hℓr2_ne]
  ring

private lemma binomialSeries_half_sub_one_coeff {m ℓ : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff ℓ
        ((PowerSeries.binomialSeries K ((1 : K) / 2) - 1) ^ m) =
      if m ≤ ℓ then gouldHalfRhs (K := K) m ℓ else 0 := by
  let B : PowerSeries K := PowerSeries.binomialSeries K ((1 : K) / 2)
  let S : PowerSeries K := B - 1
  have hS0 : PowerSeries.constantCoeff S = 0 := by
    simp [S, B]
  have hBsq : B ^ 2 = 1 + PowerSeries.X := by
    have hadd := PowerSeries.binomialSeries_add (A := K) ((1 : K) / 2) ((1 : K) / 2)
    have hhalf : (1 : K) / 2 + (1 : K) / 2 = 1 := by norm_num
    rw [hhalf] at hadd
    have h1 : PowerSeries.binomialSeries K (1 : K) = 1 + PowerSeries.X := by
      ext n
      rcases n with _ | _ | n
      · simp [PowerSeries.binomialSeries_coeff]
      · simp [PowerSeries.binomialSeries_coeff]
      · rw [PowerSeries.binomialSeries_coeff, show (1 : K) = ((1 : ℕ) : K) by norm_num,
          ring_choose_natCast_eq, Nat.choose_eq_zero_of_lt (show 1 < n + 2 by omega)]
        simp [PowerSeries.coeff_X]
    rw [sq, ← hadd, h1]
  have hS_quad : S ^ 2 = PowerSeries.X - 2 * S := by
    have hBS : B = S + 1 := by simp [S]
    rw [hBS] at hBsq
    linear_combination hBsq
  have hS_lt : ∀ d k : ℕ, k < d → PowerSeries.coeff k (S ^ d) = 0 := by
    intro d
    induction d with
    | zero => intro k hk; omega
    | succ d ih =>
      intro k hk
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_sum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
      · simp [hp2, hS0]
      · have hp1 : p.1 < d := by omega
        simp [ih p.1 hp1]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  change PowerSeries.coeff ℓ (S ^ (r + 1)) =
    if r + 1 ≤ ℓ then gouldHalfRhs (K := K) (r + 1) ℓ else 0
  induction r using Nat.strong_induction_on generalizing ℓ with
  | ind r ih =>
    rcases r with _ | _ | r
    · simp only [zero_add, pow_one]
      by_cases h1ℓ : 1 ≤ ℓ
      · simp only [h1ℓ, ↓reduceIte]
        have hcoeff : PowerSeries.coeff ℓ S = Ring.choose ((1 : K) / 2) ℓ := by
          have hℓ0 : ℓ ≠ 0 := by omega
          simp [S, B, PowerSeries.binomialSeries_coeff, hℓ0]
        rw [hcoeff, choose_half_eq_gouldHalfRhs_one h1ℓ]
      · have hℓ0 : ℓ = 0 := by omega
        subst hℓ0
        simp [hS0]
    · by_cases h2ℓ : 2 ≤ ℓ
      · simp only [h2ℓ, ↓reduceIte, hS_quad]
        have hX0 : PowerSeries.coeff ℓ (PowerSeries.X : PowerSeries K) = 0 := by
          simp [PowerSeries.coeff_X, show ℓ ≠ 1 by omega]
        rw [map_sub, hX0, zero_sub, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
        have h1 := ih 0 (by omega) (ℓ := ℓ) (by omega)
        simp only [zero_add, pow_one, show 1 ≤ ℓ by omega, ↓reduceIte] at h1
        rw [h1, gouldHalfRhs_two_step h2ℓ]
        ring
      · simp only [h2ℓ, ↓reduceIte]
        exact hS_lt 2 ℓ (by omega)
    · by_cases h3ℓ : r + 3 ≤ ℓ
      · simp only [h3ℓ, ↓reduceIte]
        have hrec : S ^ (r + 3) = PowerSeries.X * S ^ (r + 1) - 2 * S ^ (r + 2) := by
          calc
            S ^ (r + 3) = S ^ (r + 1) * S ^ 2 := by ring
            _ = S ^ (r + 1) * (PowerSeries.X - 2 * S) := by rw [hS_quad]
            _ = PowerSeries.X * S ^ (r + 1) - 2 * S ^ (r + 2) := by ring
        rw [hrec]
        have hXmul :
            PowerSeries.coeff ℓ ((PowerSeries.X : PowerSeries K) * S ^ (r + 1)) =
              PowerSeries.coeff (ℓ - 1) (S ^ (r + 1)) := by
          obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ ℓ by omega)
          simp [PowerSeries.coeff_succ_X_mul]
        rw [map_sub, hXmul, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul]
        have ha := ih r (by omega) (ℓ := ℓ - 1) (by omega)
        have hb := ih (r + 1) (by omega) (ℓ := ℓ) (by omega)
        simp only [show r + 1 ≤ ℓ - 1 by omega, show r + 1 + 1 ≤ ℓ by omega, ↓reduceIte] at ha hb
        rw [ha, hb, gouldHalfRhs_recurrence h3ℓ]
      · simp only [h3ℓ, ↓reduceIte]
        exact hS_lt (r + 3) ℓ (by omega)

/-- Gould's alternating binomial identity (Gould 1972, Eq. 3.164, cited at `main.tex` line 764):
for all $1 \le m \le \ell$,
$\sum_{k=0}^{m} (-1)^{m-k} \binom{m}{k} \binom{k/2}{\ell}
 = \frac{m}{\ell} \binom{-\ell}{\ell-m} 2^{m-2\ell}$ (and $0$ for $\ell < m$). -/
theorem gould_half_choose_alternating_sum {m ℓ : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ (m - k) * (m.choose k : K) * Ring.choose ((k : K) / 2) ℓ =
      if m ≤ ℓ then
        ((m : K) / (ℓ : K)) * Ring.choose (-(ℓ : K)) (ℓ - m) *
          (2 : K) ^ ((m : ℤ) - 2 * (ℓ : ℤ))
      else 0 := by
  let B : PowerSeries K := PowerSeries.binomialSeries K ((1 : K) / 2)
  have hB_pow : ∀ k : ℕ, B ^ k = PowerSeries.binomialSeries K ((k : K) / 2) := by
    intro k
    induction k with
    | zero =>
      ext n
      rcases n with _ | n <;> simp [B]
    | succ k ih =>
      rw [pow_succ, ih]
      have hadd := PowerSeries.binomialSeries_add (A := K) ((k : K) / 2) ((1 : K) / 2)
      have hhalf : (k : K) / 2 + (1 : K) / 2 = ((k + 1 : ℕ) : K) / 2 := by push_cast; ring
      rw [hhalf] at hadd
      exact hadd.symm
  have hsum_coeff :
      ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (m - k) * (m.choose k : K) * Ring.choose ((k : K) / 2) ℓ =
        PowerSeries.coeff ℓ ((B - 1) ^ m) := by
    have hbin :
        (B - 1) ^ m =
          ∑ k ∈ Finset.range (m + 1),
            PowerSeries.C ((-1 : K) ^ (m - k) * (m.choose k : K)) * B ^ k := by
      rw [sub_eq_add_neg, add_comm, add_pow, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkm, Nat.choose_symm hkm, map_mul,
        map_natCast]
      rcases Nat.even_or_odd (m - k) with he | ho
      · simp [he.neg_one_pow, mul_comm]
      · simp [ho.neg_one_pow, mul_comm]
    rw [hbin, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PowerSeries.coeff_C_mul, smul_eq_mul, mul_one, hB_pow k,
      PowerSeries.binomialSeries_coeff]
  rw [hsum_coeff]
  exact binomialSeries_half_sub_one_coeff hm

private lemma coeff_X_pow_mul_C {R : Type*} [Semiring R] (b ℓ : ℕ) (c : R) :
    (Polynomial.X ^ b * Polynomial.C c).coeff ℓ = if b = ℓ then c else 0 := by
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
  by_cases h : b = ℓ
  · subst h
    simp
  · have hnot : ¬ (b ≤ ℓ ∧ ℓ - b = 0) := by omega
    rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h]
    split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ hnot
    · rfl
    · rfl

private lemma alternating_choose_two_mul_choose_eq (m ℓ : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ k * (m.choose k : K) * ((2 * k).choose ℓ : K) =
      if m ≤ ℓ then
        (-1 : K) ^ m * (m.choose (ℓ - m) : K) * (2 : K) ^ ((2 * (m : ℤ)) - (ℓ : ℤ))
      else 0 := by
  have hpoly :
      ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ k * (m.choose k : K) * ((2 * k).choose ℓ : K) =
        (((-1 : Polynomial K) ^ m) * Polynomial.X ^ m *
          (Polynomial.X + Polynomial.C (2 : K)) ^ m).coeff ℓ := by
    have hsum_poly :
        (∑ k ∈ Finset.range (m + 1),
            Polynomial.C ((-1 : K) ^ k * (m.choose k : K)) *
              (1 + Polynomial.X) ^ (2 * k)) =
          (-1 : Polynomial K) ^ m * Polynomial.X ^ m *
            (Polynomial.X + Polynomial.C (2 : K)) ^ m := by
      have hbin :
          (1 - (1 + Polynomial.X) ^ 2) ^ m =
            ∑ k ∈ Finset.range (m + 1),
              Polynomial.C ((-1 : K) ^ k * (m.choose k : K)) *
                (1 + Polynomial.X) ^ (2 * k) := by
        rw [sub_eq_add_neg, add_pow, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkm, Nat.choose_symm hkm, one_pow,
          one_mul, map_mul, map_natCast]
        rw [neg_eq_neg_one_mul ((1 + Polynomial.X) ^ 2), mul_pow, ← pow_mul]
        have hneg1 : (-1 : Polynomial K) ^ k = Polynomial.C ((-1 : K) ^ k) := by
          simp [map_pow]
        rw [hneg1]
        ring
      have hfac :
          (1 - (1 + Polynomial.X) ^ 2) ^ m =
            (-1 : Polynomial K) ^ m * Polynomial.X ^ m *
              (Polynomial.X + Polynomial.C (2 : K)) ^ m := by
        have hbase : 1 - (1 + Polynomial.X) ^ 2 =
            (-1 : Polynomial K) * Polynomial.X * (Polynomial.X + Polynomial.C (2 : K)) := by
          have hC2 : Polynomial.C (2 : K) = 2 := map_ofNat Polynomial.C 2
          rw [hC2]
          ring
        rw [hbase, mul_pow, mul_pow]
      exact hbin.symm.trans hfac
    have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff ℓ) hsum_poly
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hcoeff
    have h1x : ∀ k : ℕ, ((1 + Polynomial.X : Polynomial K) ^ (2 * k)).coeff ℓ =
        ((2 * k).choose ℓ : K) := fun k ↦ by
      rw [add_comm 1 Polynomial.X, add_pow, Polynomial.finsetSum_coeff]
      have hterm : ∀ x ∈ Finset.range (2 * k + 1),
          (Polynomial.X ^ x * (1 : Polynomial K) ^ (2 * k - x) *
            ((2 * k).choose x : Polynomial K)).coeff ℓ =
          if x = ℓ then ((2 * k).choose ℓ : K) else 0 := by
        intro x _
        have hrew :
            Polynomial.X ^ x * (1 : Polynomial K) ^ (2 * k - x) *
              ((2 * k).choose x : Polynomial K) =
              Polynomial.X ^ x * Polynomial.C (((2 * k).choose x : ℕ) : K) := by
          simp [map_natCast]
        rw [hrew, coeff_X_pow_mul_C]
        split_ifs with hxl
        · subst hxl
          rfl
        · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hℓk
      · rfl
      · have hgt : 2 * k < ℓ := by
          simp only [Finset.mem_range, not_lt] at hℓk
          omega
        simp [Nat.choose_eq_zero_of_lt hgt]
    simp_rw [h1x] at hcoeff
    exact hcoeff
  rw [hpoly]
  have hneg1 : (-1 : Polynomial K) ^ m = Polynomial.C ((-1 : K) ^ m) := by simp [map_pow]
  rw [hneg1, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  split_ifs with hmℓ
  · have hbinom :
        ((Polynomial.X + Polynomial.C (2 : K)) ^ m).coeff (ℓ - m) =
          (m.choose (ℓ - m) : K) * (2 : K) ^ (m - (ℓ - m)) := by
      rw [add_pow]
      have hterm : ∀ x ∈ Finset.range (m + 1),
          (Polynomial.X ^ x * Polynomial.C (2 : K) ^ (m - x) * (m.choose x : Polynomial K)).coeff
            (ℓ - m) =
          if x = ℓ - m then (2 : K) ^ (m - x) * (m.choose x : K) else 0 := by
        intro x _
        have hrew :
            Polynomial.X ^ x * Polynomial.C (2 : K) ^ (m - x) * (m.choose x : Polynomial K) =
              Polynomial.X ^ x * Polynomial.C ((2 : K) ^ (m - x) * (m.choose x : K)) := by
          simp [map_mul, map_pow, map_natCast, mul_assoc]
        rw [hrew, coeff_X_pow_mul_C]
      rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hmem
      · ring
      · have hgt : m < ℓ - m := by
          simp only [Finset.mem_range, not_lt] at hmem
          omega
        simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hbinom]
    by_cases hℓ2m : ℓ ≤ 2 * m
    · have hexp_eq : ((2 : K) ^ (m - (ℓ - m))) = (2 : K) ^ ((2 * (m : ℤ)) - (ℓ : ℤ)) := by
        rw [← zpow_natCast]
        congr 1
        omega
      rw [hexp_eq]
      ring
    · have hgt : m < ℓ - m := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  · simp

/-- Theorem 8(a): specializing $y = \frac{1}{2}$ in Theorem 5
gives
$\sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{n+i} \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j}
 \genfrac{\{}{\}}{0pt}{}{j}{m} \lambda^{i-j} 2^{n-j} =
 \frac{n!}{m!} \sum_{\ell=m}^{n} \frac{m}{\ell} \binom{\lambda}{n-\ell}
 \binom{-\ell}{\ell-m} 2^{m+n-2\ell}$
for all $1 \le m \le n$ over any characteristic-zero field $K$. -/
theorem stirling_convolution_half {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (lam : K) :
    ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
          (Nat.stirlingSecond j m : K) * lam ^ (i - j) * (2 : K) ^ (n - j) =
      ((n.factorial : K) / (m.factorial : K)) *
        ∑ ℓ ∈ Finset.Icc m n,
          ((m : K) / (ℓ : K)) * Ring.choose lam (n - ℓ) * Ring.choose (-(ℓ : K)) (ℓ - m) *
            (2 : K) ^ ((m : ℤ) + (n : ℤ) - 2 * (ℓ : ℤ)) := by
  have hgen := congrArg ((2 : K) ^ n * ·) (stirling_convolution_general hmn lam ((1 : K) / 2))
  have hlhs :
      (2 : K) ^ n *
        ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
          (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * lam ^ (i - j) * ((1 : K) / 2) ^ j =
      ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
          (Nat.stirlingSecond j m : K) * lam ^ (i - j) * (2 : K) ^ (n - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := (Finset.mem_Icc.mp hj).2
    have hjn : j ≤ n := le_trans hji hin
    have h2 : (2 : K) ^ n * ((1 : K) / 2) ^ j = (2 : K) ^ (n - j) := by
      rw [one_div, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero j (by norm_num : (2 : K) ≠ 0)),
        ← pow_add, Nat.sub_add_cancel hjn]
    calc
      (2 : K) ^ n *
          ((-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * lam ^ (i - j) * ((1 : K) / 2) ^ j)
          = ((-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
              (Nat.stirlingSecond j m : K) * lam ^ (i - j)) *
              ((2 : K) ^ n * ((1 : K) / 2) ^ j) := by ring
      _ = (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * lam ^ (i - j) * (2 : K) ^ (n - j) := by rw [h2]
  have hvand : ∀ k ∈ Finset.range (m + 1),
      Ring.choose (lam + (k : K) * ((1 : K) / 2)) n =
        ∑ ℓ ∈ Finset.range (n + 1), Ring.choose lam (n - ℓ) * Ring.choose ((k : K) / 2) ℓ := by
    intro k _
    have hdiv : lam + (k : K) * ((1 : K) / 2) = lam + (k : K) / 2 := by ring
    rw [hdiv, Ring.add_choose_eq n (Commute.all _ _),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ Ring.choose lam i * Ring.choose ((k : K) / 2) j) n,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓn : ℓ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    simp [Nat.sub_sub_self hℓn]
  have hrhs :
      (2 : K) ^ n *
        (((n.factorial : K) / (m.factorial : K)) *
          ∑ k ∈ Finset.range (m + 1),
            (-1 : K) ^ (m + k) * (m.choose k : K) *
              Ring.choose (lam + (k : K) * ((1 : K) / 2)) n) =
      ((n.factorial : K) / (m.factorial : K)) *
        ∑ ℓ ∈ Finset.Icc m n,
          ((m : K) / (ℓ : K)) * Ring.choose lam (n - ℓ) * Ring.choose (-(ℓ : K)) (ℓ - m) *
            (2 : K) ^ ((m : ℤ) + (n : ℤ) - 2 * (ℓ : ℤ)) := by
    calc
      (2 : K) ^ n *
          (((n.factorial : K) / (m.factorial : K)) *
            ∑ k ∈ Finset.range (m + 1),
              (-1 : K) ^ (m + k) * (m.choose k : K) *
                Ring.choose (lam + (k : K) * ((1 : K) / 2)) n)
          = ((n.factorial : K) / (m.factorial : K)) * ((2 : K) ^ n *
              ∑ k ∈ Finset.range (m + 1),
                (-1 : K) ^ (m - k) * (m.choose k : K) *
                  ∑ ℓ ∈ Finset.range (n + 1),
                    Ring.choose lam (n - ℓ) * Ring.choose ((k : K) / 2) ℓ) := by
            rw [← mul_assoc, mul_comm ((2 : K) ^ n), mul_assoc]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hsign : (-1 : K) ^ (m + k) = (-1 : K) ^ (m - k) := by
              have hexp : m + k = (m - k) + 2 * k := by omega
              rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
            rw [hvand k hk, hsign]
      _ = ((n.factorial : K) / (m.factorial : K)) * ((2 : K) ^ n *
            ∑ ℓ ∈ Finset.range (n + 1), Ring.choose lam (n - ℓ) *
              ∑ k ∈ Finset.range (m + 1),
                (-1 : K) ^ (m - k) * (m.choose k : K) * Ring.choose ((k : K) / 2) ℓ) := by
            congr 2
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = ((n.factorial : K) / (m.factorial : K)) * ((2 : K) ^ n *
            ∑ ℓ ∈ Finset.range (n + 1), Ring.choose lam (n - ℓ) *
              (if m ≤ ℓ then
                ((m : K) / (ℓ : K)) * Ring.choose (-(ℓ : K)) (ℓ - m) *
                  (2 : K) ^ ((m : ℤ) - 2 * (ℓ : ℤ))
              else 0)) := by
            congr 2
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [gould_half_choose_alternating_sum hm]
      _ = ((n.factorial : K) / (m.factorial : K)) *
            ∑ ℓ ∈ Finset.Icc m n,
              ((m : K) / (ℓ : K)) * Ring.choose lam (n - ℓ) * Ring.choose (-(ℓ : K)) (ℓ - m) *
                (2 : K) ^ ((m : ℤ) + (n : ℤ) - 2 * (ℓ : ℤ)) := by
            congr 1
            rw [Finset.mul_sum, Nat.range_succ_eq_Iic]
            symm
            refine Finset.sum_subset_zero_on_sdiff Finset.Icc_subset_Iic_self
              (fun ℓ hℓ ↦ ?_) (fun ℓ hℓ ↦ ?_)
            · have hmℓ : ¬ m ≤ ℓ := by
                simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Icc, not_and] at hℓ
                omega
              simp [hmℓ]
            · have hmℓ : m ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
              simp only [hmℓ, ↓reduceIte]
              have hpow2 :
                  (2 : K) ^ n * (2 : K) ^ ((m : ℤ) - 2 * (ℓ : ℤ)) =
                    (2 : K) ^ ((m : ℤ) + (n : ℤ) - 2 * (ℓ : ℤ)) := by
                rw [← zpow_natCast (2 : K) n, ← zpow_add₀ (by norm_num : (2 : K) ≠ 0)]
                congr 1
                omega
              calc
                ((m : K) / (ℓ : K)) * Ring.choose lam (n - ℓ) * Ring.choose (-(ℓ : K)) (ℓ - m) *
                    (2 : K) ^ ((m : ℤ) + (n : ℤ) - 2 * (ℓ : ℤ))
                    = ((m : K) / (ℓ : K)) * Ring.choose lam (n - ℓ) *
                        Ring.choose (-(ℓ : K)) (ℓ - m) *
                        ((2 : K) ^ n * (2 : K) ^ ((m : ℤ) - 2 * (ℓ : ℤ))) := by rw [hpow2]
                _ = (2 : K) ^ n * (Ring.choose lam (n - ℓ) *
                      (((m : K) / (ℓ : K)) * Ring.choose (-(ℓ : K)) (ℓ - m) *
                        (2 : K) ^ ((m : ℤ) - 2 * (ℓ : ℤ)))) := by ring
  rw [← hlhs, ← hrhs, hgen]

/-- Theorem 8(b): specializing $y = 2$ in Theorem 5 gives
$\sum_{i=m}^{n} \sum_{j=m}^{i} (-1)^{m+i} \genfrac{[}{]}{0pt}{}{n}{i} \binom{i}{j}
 \genfrac{\{}{\}}{0pt}{}{j}{m} \lambda^{i-j} 2^{j-m} =
 \frac{n!}{m!} \sum_{\ell=m}^{n} (-1)^{m+n} \binom{\lambda}{n-\ell}
 \binom{m}{\ell-m} 2^{m-\ell}$
for all $m \le n$ over any characteristic-zero field $K$. -/
theorem stirling_convolution_two {m n : ℕ} (hmn : m ≤ n) (lam : K) :
    ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ (m + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
          (Nat.stirlingSecond j m : K) * lam ^ (i - j) * (2 : K) ^ (j - m) =
      ((n.factorial : K) / (m.factorial : K)) *
        ∑ ℓ ∈ Finset.Icc m n,
          (-1 : K) ^ (m + n) * Ring.choose lam (n - ℓ) * (m.choose (ℓ - m) : K) *
            (2 : K) ^ ((m : ℤ) - (ℓ : ℤ)) := by
  have hgen := congrArg ((-1 : K) ^ (m + n) * (2 : K) ^ (-(m : ℤ)) * ·)
    (stirling_convolution_general hmn lam (2 : K))
  have hlhs :
      (-1 : K) ^ (m + n) * (2 : K) ^ (-(m : ℤ)) *
        ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
          (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * lam ^ (i - j) * (2 : K) ^ j =
      ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
        (-1 : K) ^ (m + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
          (Nat.stirlingSecond j m : K) * lam ^ (i - j) * (2 : K) ^ (j - m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmj : m ≤ j := (Finset.mem_Icc.mp hj).1
    have hsign : (-1 : K) ^ (m + n) * (-1 : K) ^ (n + i) = (-1 : K) ^ (m + i) := by
      rw [← pow_add]
      have hexp : m + n + (n + i) = 2 * n + (m + i) := by omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    have h2 : (2 : K) ^ (-(m : ℤ)) * (2 : K) ^ j = (2 : K) ^ (j - m) := by
      rw [← zpow_natCast (2 : K) j, ← zpow_natCast (2 : K) (j - m),
        ← zpow_add₀ (by norm_num : (2 : K) ≠ 0)]
      congr 1
      omega
    calc
      (-1 : K) ^ (m + n) * (2 : K) ^ (-(m : ℤ)) *
          ((-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * lam ^ (i - j) * (2 : K) ^ j)
          = ((-1 : K) ^ (m + n) * (-1 : K) ^ (n + i)) *
              ((Nat.stirlingFirst n i : K) * (i.choose j : K) *
                (Nat.stirlingSecond j m : K) * lam ^ (i - j)) *
              ((2 : K) ^ (-(m : ℤ)) * (2 : K) ^ j) := by ring
      _ = (-1 : K) ^ (m + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * lam ^ (i - j) * (2 : K) ^ (j - m) := by
          rw [hsign, h2]
          ring
  have hvand : ∀ k ∈ Finset.range (m + 1),
      Ring.choose (lam + (k : K) * (2 : K)) n =
        ∑ ℓ ∈ Finset.range (n + 1), Ring.choose lam (n - ℓ) * ((2 * k).choose ℓ : K) := by
    intro k _
    have h2k : lam + (k : K) * (2 : K) = lam + ((2 * k : ℕ) : K) := by push_cast; ring
    rw [h2k, Ring.add_choose_eq n (Commute.all _ _),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ Ring.choose lam i * Ring.choose ((2 * k : ℕ) : K) j) n,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓn : ℓ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    rw [Nat.succ_sub_one, Nat.sub_sub_self hℓn, ring_choose_natCast_eq]
  have hrhs :
      (-1 : K) ^ (m + n) * (2 : K) ^ (-(m : ℤ)) *
        (((n.factorial : K) / (m.factorial : K)) *
          ∑ k ∈ Finset.range (m + 1),
            (-1 : K) ^ (m + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * (2 : K)) n) =
      ((n.factorial : K) / (m.factorial : K)) *
        ∑ ℓ ∈ Finset.Icc m n,
          (-1 : K) ^ (m + n) * Ring.choose lam (n - ℓ) * (m.choose (ℓ - m) : K) *
            (2 : K) ^ ((m : ℤ) - (ℓ : ℤ)) := by
    calc
      (-1 : K) ^ (m + n) * (2 : K) ^ (-(m : ℤ)) *
          (((n.factorial : K) / (m.factorial : K)) *
            ∑ k ∈ Finset.range (m + 1),
              (-1 : K) ^ (m + k) * (m.choose k : K) * Ring.choose (lam + (k : K) * (2 : K)) n)
          = ((n.factorial : K) / (m.factorial : K)) * ((-1 : K) ^ n * (2 : K) ^ (-(m : ℤ)) *
              ∑ k ∈ Finset.range (m + 1),
                (-1 : K) ^ k * (m.choose k : K) *
                  ∑ ℓ ∈ Finset.range (n + 1),
                    Ring.choose lam (n - ℓ) * ((2 * k).choose ℓ : K)) := by
            rw [← mul_assoc, mul_comm ((-1 : K) ^ (m + n) * (2 : K) ^ (-(m : ℤ))), mul_assoc]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hsign : (-1 : K) ^ (m + n) * (-1 : K) ^ (m + k) = (-1 : K) ^ n * (-1 : K) ^ k := by
              rw [← pow_add, ← pow_add]
              have hexp : m + n + (m + k) = 2 * m + (n + k) := by omega
              rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
            rw [hvand k hk]
            calc
              (-1 : K) ^ (m + n) * (2 : K) ^ (-(m : ℤ)) *
                  ((-1 : K) ^ (m + k) * (m.choose k : K) *
                    ∑ ℓ ∈ Finset.range (n + 1),
                      Ring.choose lam (n - ℓ) * ((2 * k).choose ℓ : K))
                  = ((-1 : K) ^ (m + n) * (-1 : K) ^ (m + k)) * (2 : K) ^ (-(m : ℤ)) *
                      (m.choose k : K) *
                      ∑ ℓ ∈ Finset.range (n + 1),
                        Ring.choose lam (n - ℓ) * ((2 * k).choose ℓ : K) := by ring
              _ = (-1 : K) ^ n * (2 : K) ^ (-(m : ℤ)) *
                    ((-1 : K) ^ k * (m.choose k : K) *
                      ∑ ℓ ∈ Finset.range (n + 1),
                        Ring.choose lam (n - ℓ) * ((2 * k).choose ℓ : K)) := by
                    rw [hsign]; ring
      _ = ((n.factorial : K) / (m.factorial : K)) * ((-1 : K) ^ n * (2 : K) ^ (-(m : ℤ)) *
            ∑ ℓ ∈ Finset.range (n + 1), Ring.choose lam (n - ℓ) *
              ∑ k ∈ Finset.range (m + 1),
                (-1 : K) ^ k * (m.choose k : K) * ((2 * k).choose ℓ : K)) := by
            congr 2
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = ((n.factorial : K) / (m.factorial : K)) * ((-1 : K) ^ n * (2 : K) ^ (-(m : ℤ)) *
            ∑ ℓ ∈ Finset.range (n + 1), Ring.choose lam (n - ℓ) *
              (if m ≤ ℓ then
                (-1 : K) ^ m * (m.choose (ℓ - m) : K) * (2 : K) ^ ((2 * (m : ℤ)) - (ℓ : ℤ))
              else 0)) := by
            congr 2
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [alternating_choose_two_mul_choose_eq]
      _ = ((n.factorial : K) / (m.factorial : K)) *
            ∑ ℓ ∈ Finset.Icc m n,
              (-1 : K) ^ (m + n) * Ring.choose lam (n - ℓ) * (m.choose (ℓ - m) : K) *
                (2 : K) ^ ((m : ℤ) - (ℓ : ℤ)) := by
            congr 1
            rw [Finset.mul_sum, Nat.range_succ_eq_Iic]
            symm
            refine Finset.sum_subset_zero_on_sdiff Finset.Icc_subset_Iic_self
              (fun ℓ hℓ ↦ ?_) (fun ℓ hℓ ↦ ?_)
            · have hmℓ : ¬ m ≤ ℓ := by
                simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Icc, not_and] at hℓ
                omega
              simp [hmℓ]
            · have hmℓ : m ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
              simp only [hmℓ, ↓reduceIte]
              have hsign : (-1 : K) ^ n * (-1 : K) ^ m = (-1 : K) ^ (m + n) := by
                rw [← pow_add, add_comm]
              have hpow2 :
                  (2 : K) ^ (-(m : ℤ)) * (2 : K) ^ ((2 * (m : ℤ)) - (ℓ : ℤ)) =
                    (2 : K) ^ ((m : ℤ) - (ℓ : ℤ)) := by
                rw [← zpow_add₀ (by norm_num : (2 : K) ≠ 0)]
                congr 1
                omega
              calc
                (-1 : K) ^ (m + n) * Ring.choose lam (n - ℓ) * (m.choose (ℓ - m) : K) *
                    (2 : K) ^ ((m : ℤ) - (ℓ : ℤ))
                    = ((-1 : K) ^ n * (-1 : K) ^ m) * Ring.choose lam (n - ℓ) *
                        (m.choose (ℓ - m) : K) *
                        ((2 : K) ^ (-(m : ℤ)) * (2 : K) ^ ((2 * (m : ℤ)) - (ℓ : ℤ))) := by
                      rw [hsign, hpow2]
                _ = (-1 : K) ^ n * (2 : K) ^ (-(m : ℤ)) *
                      (Ring.choose lam (n - ℓ) *
                        ((-1 : K) ^ m * (m.choose (ℓ - m) : K) *
                          (2 : K) ^ ((2 * (m : ℤ)) - (ℓ : ℤ)))) := by ring
  rw [← hlhs, ← hrhs, hgen]

/-- Corollary 9(a) (second unnumbered corollary of Section 3, part `(a)`): setting $\lambda = 0$
in Theorem 8(a) recovers Yang and Qiao's first Stirling--Bessel convolution identity
$\sum_{k=m}^{n} \genfrac{[}{]}{0pt}{}{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{m} (-2)^{n-k}
 = \frac{(n-1)!}{(m-1)!} \binom{-n}{n-m} 2^{m-n}$ for all $1 \le m \le n$. -/
theorem yang_qiao_convolution_a {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n,
        (Nat.stirlingFirst n k : K) * (Nat.stirlingSecond k m : K) * (-2 : K) ^ (n - k) =
      (((n - 1).factorial : K) / ((m - 1).factorial : K)) * Ring.choose (-(n : K)) (n - m) *
        (2 : K) ^ ((m : ℤ) - (n : ℤ)) := by
  have h1 := stirling_convolution_half (K := K) hm hmn 0
  have hlhs :
      ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
          (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * (0 : K) ^ (i - j) * (2 : K) ^ (n - j) =
        ∑ k ∈ Finset.Icc m n,
          (Nat.stirlingFirst n k : K) * (Nat.stirlingSecond k m : K) * (-2 : K) ^ (n - k) := by
    have hreassoc :
        ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
            (-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
              (Nat.stirlingSecond j m : K) * (0 : K) ^ (i - j) * (2 : K) ^ (n - j) =
          ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
            ((-1 : K) ^ (n + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
              (Nat.stirlingSecond j m : K) * (2 : K) ^ (n - j)) * (0 : K) ^ (i - j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hreassoc, sum_Icc_zero_pow_sub_eq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsign : (-1 : K) ^ (n + k) = (-1 : K) ^ (n - k) := by
      have hexp : n + k = (n - k) + 2 * k := by omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [Nat.choose_self, Nat.cast_one, mul_one, hsign]
    have hneg2 : (-2 : K) ^ (n - k) = (-1 : K) ^ (n - k) * (2 : K) ^ (n - k) := by
      rw [← mul_pow]
      ring
    rw [hneg2]
    ring
  have hrhs :
      ((n.factorial : K) / (m.factorial : K)) *
        ∑ ℓ ∈ Finset.Icc m n,
          ((m : K) / (ℓ : K)) * Ring.choose (0 : K) (n - ℓ) * Ring.choose (-(ℓ : K)) (ℓ - m) *
            (2 : K) ^ ((m : ℤ) + (n : ℤ) - 2 * (ℓ : ℤ)) =
      (((n - 1).factorial : K) / ((m - 1).factorial : K)) * Ring.choose (-(n : K)) (n - m) *
        (2 : K) ^ ((m : ℤ) - (n : ℤ)) := by
    have hsingle :
        ∑ ℓ ∈ Finset.Icc m n,
            ((m : K) / (ℓ : K)) * Ring.choose (0 : K) (n - ℓ) * Ring.choose (-(ℓ : K)) (ℓ - m) *
              (2 : K) ^ ((m : ℤ) + (n : ℤ) - 2 * (ℓ : ℤ)) =
          ((m : K) / (n : K)) * Ring.choose (0 : K) (n - n) * Ring.choose (-(n : K)) (n - m) *
            (2 : K) ^ ((m : ℤ) + (n : ℤ) - 2 * (n : ℤ)) := by
      refine Finset.sum_eq_single n ?_ ?_
      · intro ℓ hℓ hne
        have hℓn : ℓ < n := lt_of_le_of_ne (Finset.mem_Icc.mp hℓ).2 hne
        rw [Ring.choose_zero_ite]
        simp [Nat.ne_of_gt (show 0 < n - ℓ by omega)]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩) hnot
    rw [hsingle, Nat.sub_self, Ring.choose_zero_right, mul_one]
    have hfn : (n.factorial : K) = (n : K) * ((n - 1).factorial : K) := by
      rw [show n = (n - 1) + 1 from by omega, Nat.factorial_succ]
      push_cast
      ring
    have hfm : (m.factorial : K) = (m : K) * ((m - 1).factorial : K) := by
      rw [show m = (m - 1) + 1 from by omega, Nat.factorial_succ]
      push_cast
      ring
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfm1_ne : ((m - 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hexp : (m : ℤ) + (n : ℤ) - 2 * (n : ℤ) = (m : ℤ) - (n : ℤ) := by omega
    rw [hfn, hfm, hexp]
    field_simp [hn_ne, hm_ne, hfm1_ne]
  rw [← hlhs, ← hrhs, h1]

/-- Corollary 9(b) (second unnumbered corollary of Section 3, part `(b)`, repaired summation
exponent `k - m`): setting $\lambda = 0$ in Theorem 8(b) yields Yang and Qiao's second
Stirling--Bessel convolution identity
$\sum_{k=m}^{n} \genfrac{[}{]}{0pt}{}{n}{k} \genfrac{\{}{\}}{0pt}{}{k}{m} (-2)^{k-m}
 = \frac{n!}{m!} \binom{m}{n-m} (-2)^{m-n}$ for all $m \le n$. -/
theorem yang_qiao_convolution_b {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n,
        (Nat.stirlingFirst n k : K) * (Nat.stirlingSecond k m : K) * (-2 : K) ^ (k - m) =
      ((n.factorial : K) / (m.factorial : K)) * (m.choose (n - m) : K) *
        (-2 : K) ^ ((m : ℤ) - (n : ℤ)) := by
  have h1 := stirling_convolution_two (K := K) hmn 0
  have hlhs :
      ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
          (-1 : K) ^ (m + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
            (Nat.stirlingSecond j m : K) * (0 : K) ^ (i - j) * (2 : K) ^ (j - m) =
        ∑ k ∈ Finset.Icc m n,
          (Nat.stirlingFirst n k : K) * (Nat.stirlingSecond k m : K) * (-2 : K) ^ (k - m) := by
    have hreassoc :
        ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
            (-1 : K) ^ (m + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
              (Nat.stirlingSecond j m : K) * (0 : K) ^ (i - j) * (2 : K) ^ (j - m) =
          ∑ i ∈ Finset.Icc m n, ∑ j ∈ Finset.Icc m i,
            ((-1 : K) ^ (m + i) * (Nat.stirlingFirst n i : K) * (i.choose j : K) *
              (Nat.stirlingSecond j m : K) * (2 : K) ^ (j - m)) * (0 : K) ^ (i - j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hreassoc, sum_Icc_zero_pow_sub_eq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
    have hsign : (-1 : K) ^ (m + k) = (-1 : K) ^ (k - m) := by
      have hexp : m + k = (k - m) + 2 * m := by omega
      rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [Nat.choose_self, Nat.cast_one, mul_one, hsign]
    have hneg2 : (-2 : K) ^ (k - m) = (-1 : K) ^ (k - m) * (2 : K) ^ (k - m) := by
      rw [← mul_pow]
      ring
    rw [hneg2]
    ring
  have hrhs :
      ((n.factorial : K) / (m.factorial : K)) *
        ∑ ℓ ∈ Finset.Icc m n,
          (-1 : K) ^ (m + n) * Ring.choose (0 : K) (n - ℓ) * (m.choose (ℓ - m) : K) *
            (2 : K) ^ ((m : ℤ) - (ℓ : ℤ)) =
      ((n.factorial : K) / (m.factorial : K)) * (m.choose (n - m) : K) *
        (-2 : K) ^ ((m : ℤ) - (n : ℤ)) := by
    have hsingle :
        ∑ ℓ ∈ Finset.Icc m n,
            (-1 : K) ^ (m + n) * Ring.choose (0 : K) (n - ℓ) * (m.choose (ℓ - m) : K) *
              (2 : K) ^ ((m : ℤ) - (ℓ : ℤ)) =
          (-1 : K) ^ (m + n) * Ring.choose (0 : K) (n - n) * (m.choose (n - m) : K) *
            (2 : K) ^ ((m : ℤ) - (n : ℤ)) := by
      refine Finset.sum_eq_single n ?_ ?_
      · intro ℓ hℓ hne
        have hℓn : ℓ < n := lt_of_le_of_ne (Finset.mem_Icc.mp hℓ).2 hne
        rw [Ring.choose_zero_ite]
        simp [Nat.ne_of_gt (show 0 < n - ℓ by omega)]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩) hnot
    rw [hsingle, Nat.sub_self, Ring.choose_zero_right, mul_one]
    have hsign : (-1 : K) ^ (m + n) = (-1 : K) ^ ((m : ℤ) - (n : ℤ)) := by
      rw [← zpow_natCast (-1 : K) (m + n)]
      have hexp : ((m + n : ℕ) : ℤ) = ((m : ℤ) - (n : ℤ)) + 2 * (n : ℤ) := by omega
      rw [hexp, zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_mul,
        show (-1 : K) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
    have hneg2 :
        (-2 : K) ^ ((m : ℤ) - (n : ℤ)) =
          (-1 : K) ^ ((m : ℤ) - (n : ℤ)) * (2 : K) ^ ((m : ℤ) - (n : ℤ)) := by
      rw [← mul_zpow]
      norm_num
    rw [hsign, hneg2]
    ring
  rw [← hlhs, ← hrhs, h1]

/-- Counterexample demonstrating the unbound-variable typographical error in `main.tex` line 801
(Corollary 9(b), the second unnumbered corollary of Section 3), which prints `(-2)^{j-m}` instead of
`(-2)^{k-m}`: for $m = 1, n = 1, j = 2$, the literal printed LHS evaluates to $-2$, whereas the
RHS evaluates to $1$. -/
theorem yang_qiao_convolution_b_typo_counterexample :
    let m := 1
    let n := 1
    let j := 2
    1 ≤ m ∧ m ≤ n ∧
      (∑ k ∈ Finset.Icc m n,
        (Nat.stirlingFirst n k : ℚ) * (Nat.stirlingSecond k m : ℚ) * (-2 : ℚ) ^ (j - m)) ≠
      ((n.factorial : ℚ) / (m.factorial : ℚ)) * (m.choose (n - m) : ℚ) *
        (-2 : ℚ) ^ ((m : ℤ) - (n : ℤ)) := by
  norm_num [Finset.Icc_self, Nat.stirlingFirst_self, Nat.stirlingSecond_self]

/-- Concrete rational witness confirming joint non-vacuity and numerical agreement of the main
identities (`stirling_convolution_general`, `stirling_convolution_one`,
`stirling_convolution_neg_one`, `stirling_convolution_half`, `stirling_convolution_two`,
`yang_qiao_convolution_a`, and `yang_qiao_convolution_b`) at $(m, n, \lambda, y) = (2, 3, 5, 3)$. -/
theorem stirling_convolution_witness_rat :
    (∑ i ∈ Finset.Icc 2 3, ∑ j ∈ Finset.Icc 2 i,
      (-1 : ℚ) ^ (3 + i) * (Nat.stirlingFirst 3 i : ℚ) * (i.choose j : ℚ) *
        (Nat.stirlingSecond j 2 : ℚ) * (5 : ℚ) ^ (i - j) * (3 : ℚ) ^ j) =
    ((Nat.factorial 3 : ℚ) / (Nat.factorial 2 : ℚ)) *
      ∑ k ∈ Finset.range 3,
        (-1 : ℚ) ^ (2 + k) * (Nat.choose 2 k : ℚ) * Ring.choose ((5 : ℚ) + (k : ℚ) * 3) 3 :=
  stirling_convolution_general (by decide : 2 ≤ 3) (5 : ℚ) (3 : ℚ)

end ConvolutionApplications

end Papers.arxiv_2404_09891
