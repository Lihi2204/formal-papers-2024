module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Mui, "Coalescence Probabilities of
   Cycle Products", arXiv:2409.01415, https://arxiv.org/abs/2409.01415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01415.Defs
public import Papers.arxiv_2409_01415.Identities
public import Papers.arxiv_2409_01415.Setup

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer
import Papers.arxiv_2409_01415.BijectionCycleStep3
import Papers.arxiv_2409_01415.BijectionSubset

/-!
# Coalescence Probability Formula

This module formalizes Corollary 3.9 and Section 4
(`\label{section:coalescence}`, lines 1277--1356) of Holden Mui, *Coalescence Probabilities of
Cycle Products* (`arXiv:2409.01415`), deriving the explicit rational formula for
`coalescenceProb n k`:

- `corollary_coloredcyclesubset`: exact enumeration
  `Fintype.card (ColoredCycleSubset n r k t) =
    Nat.choose (n + t - 1) (r + k - 1) * Nat.choose r t * Nat.choose (k - 1) (t - 1) *
      (n! / (n - r + 1))`.
- `coalescenceTermA` and `coalescenceTermB`: the boundary terms $A(n, k)$ and $B(n, k)$ arising
  when extending the inner summation over $1 \le r \le n$ to $1 - k \le r \le n + 1$ via
  `lemma_identity1`.
- `coalescenceTermA_eq_sum` and `coalescenceTermB_eq_sum`: polynomial partial-fraction
  decompositions of $A(n, k)$ and $B(n, k)$ over the $2k$ roots $p \in \{-k, \dots, k - 1\}$ of
  $\binom{n + k}{2k}$ using `lemma_identity2`, `lemma_identity3`, and `lemma_identity4`.
- `theorem_coalescence`: pairing $p = i$ with $p = -(i + 1)$ for $1 \le i \le k - 1$ to obtain
  the main formula of `\label{theorem:coalescence}`.

## Main declarations

- `Papers.arxiv_2409_01415.corollary_coloredcyclesubset`: total count of `t`-colored `k`-subsets
  of `r`-colored `n`-cycles.
- `Papers.arxiv_2409_01415.coalescenceTermA`, `Papers.arxiv_2409_01415.coalescenceTermB`:
  the boundary rational functions $A(n, k)$ and $B(n, k)$ in Section 4.
- `Papers.arxiv_2409_01415.coalescenceTermA_eq_sum`,
  `Papers.arxiv_2409_01415.coalescenceTermB_eq_sum`: partial-fraction expansions of $A(n, k)$
  and $B(n, k)$.
- `Papers.arxiv_2409_01415.theorem_coalescence`: main coalescence probability formula.

## Source correspondence

- `main.tex`:
  - `\label{corollary:coloredcyclesubset}`: `corollary_coloredcyclesubset`.
  - `\label{theorem:coalescence}`: `coalescenceTermA`, `coalescenceTermB`,
    `coalescenceTermA_eq_sum`, `coalescenceTermB_eq_sum`, `theorem_coalescence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01415

open Finset Polynomial

section BinomialHelpers

private theorem choose_rat_eq_factorial_div {a b : ℕ} (hba : b ≤ a) :
    (Nat.choose a b : ℚ) = (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) := by
  rw [eq_div_iff (by positivity), ← mul_assoc]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hba

private theorem ringChoose_rat_of_nonneg {z : ℤ} (hz : 0 ≤ z) (m : ℕ) :
    Ring.choose (z : ℚ) m = (Nat.choose z.toNat m : ℚ) := by
  have hcast : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hz
  rw [← hcast, Ring.choose_natCast]

private theorem negOnePow_nat_smul_rat (m : ℕ) (x : ℚ) :
    Int.negOnePow m • x = (-1 : ℚ) ^ m * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Int.negOnePow_add, Int.negOnePow_one, mul_smul, Units.neg_smul, one_smul,
      smul_neg, ih, pow_succ]
    ring

private theorem ringChoose_rat_neg (z : ℚ) (m : ℕ) :
    Ring.choose (-z) m = (-1 : ℚ) ^ m * Ring.choose (z + (m : ℚ) - 1) m := by
  rw [Ring.choose_neg, negOnePow_nat_smul_rat]

private theorem ringChoose_rat_neg_one (m : ℕ) :
    Ring.choose (-1 : ℚ) m = (-1 : ℚ) ^ m := by
  rw [ringChoose_rat_neg (1 : ℚ) m]
  have h : (1 : ℚ) + (m : ℚ) - 1 = ((m : ℕ) : ℚ) := by ring
  rw [h, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one]

private theorem ringChoose_rat_succ_right (r : ℚ) (m : ℕ) :
    Ring.choose r (m + 1) = Ring.choose r m * (r - (m : ℚ)) / ((m + 1 : ℕ) : ℚ) := by
  have h0 : ((m + 1).factorial : ℚ) * Ring.choose r (m + 1) =
      ((m.factorial : ℚ) * Ring.choose r m) * (r - (m : ℚ)) := by
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (m + 1)
    have h2 := Ring.descPochhammer_eq_factorial_smul_choose r m
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C] at h1
    simp only [nsmul_eq_mul, zsmul_eq_mul, mul_one, npow_one, npow_zero] at h1
    push_cast at h1
    simp only [nsmul_eq_mul] at h2
    rw [← h1, h2]
  rw [eq_div_iff (by positivity)]
  have hfact : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ m
  have hmul : Ring.choose r (m + 1) * ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) =
      Ring.choose r m * (r - (m : ℚ)) * (m.factorial : ℚ) := by
    calc
      Ring.choose r (m + 1) * ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ)
        = ((m + 1).factorial : ℚ) * Ring.choose r (m + 1) := by rw [hfact]; ring
      _ = Ring.choose r m * (r - (m : ℚ)) * (m.factorial : ℚ) := by rw [h0]; ring
  exact mul_right_cancel₀ (by positivity) hmul

private theorem negOnePow_zpow_sub {a b : ℤ} :
    (-1 : ℚ) ^ (a - b) = (-1 : ℚ) ^ a * (-1 : ℚ) ^ b := by
  have hsq : (-1 : ℚ) ^ b * (-1 : ℚ) ^ b = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_ofNat]
    norm_num
  have hinv : (-1 : ℚ) ^ (-b) = (-1 : ℚ) ^ b := by
    calc
      (-1 : ℚ) ^ (-b) = (-1 : ℚ) ^ (-b) * ((-1 : ℚ) ^ b * (-1 : ℚ) ^ b) := by rw [hsq, mul_one]
      _ = ((-1 : ℚ) ^ (-b) * (-1 : ℚ) ^ b) * (-1 : ℚ) ^ b := by ring
      _ = (-1 : ℚ) ^ b := by rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul]
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), hinv]

end BinomialHelpers

section Step1And2BoundaryReduction

private theorem coalescence_term_rewrite {n k t r : ℕ}
    (ht1 : 1 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    (1 / (((n - 1).factorial : ℚ) * (Nat.choose n k : ℚ))) * (1 / (t : ℚ)) *
      ((Nat.choose (n + t - 1) (r + k - 1) : ℚ) * (Nat.choose r t : ℚ) *
        (Nat.choose (k - 1) (t - 1) : ℚ) * ((n.factorial / (n - r + 1) : ℕ) : ℚ)) =
    (1 / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ) * (Nat.choose (n + k) (2 * k) : ℚ))) *
      ((Nat.choose (n + t - 1) t : ℚ) * (Nat.choose r t : ℚ) *
        (Nat.choose (n + k) (r + k - 1) : ℚ) * (Nat.choose (n - r) (k - t) : ℚ)) := by
  by_cases hbound : r + k ≤ n + t
  · have hdiv : ((n.factorial / (n - r + 1) : ℕ) : ℚ) =
        (n.factorial : ℚ) / ((n - r + 1 : ℕ) : ℚ) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_factorial (by omega) (by omega))
    rw [hdiv, choose_rat_eq_factorial_div hkn,
      choose_rat_eq_factorial_div (show r + k - 1 ≤ n + t - 1 by omega),
      choose_rat_eq_factorial_div (show t - 1 ≤ k - 1 by omega),
      choose_rat_eq_factorial_div (show k ≤ 2 * k by omega),
      choose_rat_eq_factorial_div (show 2 * k ≤ n + k by omega),
      choose_rat_eq_factorial_div (show t ≤ n + t - 1 by omega),
      choose_rat_eq_factorial_div (show r + k - 1 ≤ n + k by omega),
      choose_rat_eq_factorial_div (show k - t ≤ n - r by omega)]
    have hn_fac : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
    have hk_fac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    have ht_fac : (t.factorial : ℚ) = (t : ℚ) * ((t - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : t ≠ 0)).symm
    have hnr_fac : ((n - r + 1).factorial : ℚ) =
        ((n - r + 1 : ℕ) : ℚ) * ((n - r).factorial : ℚ) := by
      have hsucc : n - r + 1 = (n - r) + 1 := rfl
      rw [hsucc, Nat.factorial_succ]
      push_cast
      ring
    have hs1 : n + t - 1 - (r + k - 1) = n - r - (k - t) := by omega
    have hs2 : k - 1 - (t - 1) = k - t := by omega
    have hs3 : 2 * k - k = k := by omega
    have hs4 : n + k - 2 * k = n - k := by omega
    have hs5 : n + t - 1 - t = n - 1 := by omega
    have hs6 : n + k - (r + k - 1) = n - r + 1 := by omega
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hn_fac, hk_fac, ht_fac, hnr_fac]
    field_simp
  · have h1 : Nat.choose (n + t - 1) (r + k - 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose (n - r) (k - t) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

/-- Boundary term $A(n, k)$ corresponding to $r = n + 1$ in Section 4 of `arXiv:2409.01415`. -/
noncomputable def coalescenceTermA (n k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k / (Nat.choose (n + k) (2 * k) : ℚ) *
    ∑ t ∈ Finset.Icc 1 k, (-1 : ℚ) ^ t *
      (Nat.choose (n + t - 1) t : ℚ) * (Nat.choose (n + 1) t : ℚ)

/-- Boundary term $B(n, k)$ corresponding to $1 - k \le r \le 0$ in Section 4 of
`arXiv:2409.01415`. -/
noncomputable def coalescenceTermB (n k : ℕ) : ℚ :=
  1 / (Nat.choose (n + k) (2 * k) : ℚ) *
    ∑ t ∈ Finset.Icc 1 k, (-1 : ℚ) ^ t * (Nat.choose (n + t - 1) t : ℚ) *
      ∑ r' ∈ Finset.range k, (-1 : ℚ) ^ r' * (Nat.choose (r' + t - 1) t : ℚ) *
        (Nat.choose (n + k) (k - 1 - r') : ℚ) * (Nat.choose (n + r') (k - t) : ℚ)

private theorem coalescenceProb_eq_termA_sub_termB {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hcard : ∀ t r, 1 ≤ t → t ≤ k → 1 ≤ r → r ≤ n →
      Fintype.card (ColoredCycleSubset n r k t) =
        Nat.choose (n + t - 1) (r + k - 1) * Nat.choose r t * Nat.choose (k - 1) (t - 1) *
          (n.factorial / (n - r + 1))) :
    coalescenceProb n k =
      (coalescenceTermA n k - (-1 : ℚ) ^ n * coalescenceTermB n k) /
        ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
  rw [lemma_coalescence hk hkn]
  have hstep1 :
      ((-1 : ℚ) ^ n / (((n - 1).factorial : ℚ) * (Nat.choose n k : ℚ)) *
        ∑ t ∈ Finset.Icc 1 k, (1 / (t : ℚ)) *
          ∑ r ∈ Finset.Icc 1 n,
            (-1 : ℚ) ^ r * (Fintype.card (ColoredCycleSubset n r k t) : ℚ)) =
      (-1 : ℚ) ^ n / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ) * (Nat.choose (n + k) (2 * k) : ℚ)) *
        ∑ t ∈ Finset.Icc 1 k, (Nat.choose (n + t - 1) t : ℚ) *
          ∑ r ∈ Finset.Icc 1 n,
            (-1 : ℚ) ^ r * (Nat.choose r t : ℚ) *
              (Nat.choose (n + k) (r + k - 1) : ℚ) * (Nat.choose (n - r) (k - t) : ℚ) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
    rw [hcard t r ht1 htk hr1 hrn]
    push_cast
    have hrew := coalescence_term_rewrite ht1 htk hkn hr1 hrn
    calc
      (-1 : ℚ) ^ n / (((n - 1).factorial : ℚ) * (Nat.choose n k : ℚ)) *
          ((1 / (t : ℚ)) * ((-1 : ℚ) ^ r *
            ((Nat.choose (n + t - 1) (r + k - 1) : ℚ) * (Nat.choose r t : ℚ) *
              (Nat.choose (k - 1) (t - 1) : ℚ) * ((n.factorial / (n - r + 1) : ℕ) : ℚ))))
        = (-1 : ℚ) ^ n * (-1 : ℚ) ^ r *
            ((1 / (((n - 1).factorial : ℚ) * (Nat.choose n k : ℚ))) * (1 / (t : ℚ)) *
              ((Nat.choose (n + t - 1) (r + k - 1) : ℚ) * (Nat.choose r t : ℚ) *
                (Nat.choose (k - 1) (t - 1) : ℚ) * ((n.factorial / (n - r + 1) : ℕ) : ℚ))) := by
          ring
      _ = (-1 : ℚ) ^ n * (-1 : ℚ) ^ r *
            ((1 / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ) * (Nat.choose (n + k) (2 * k) : ℚ))) *
              ((Nat.choose (n + t - 1) t : ℚ) * (Nat.choose r t : ℚ) *
                (Nat.choose (n + k) (r + k - 1) : ℚ) * (Nat.choose (n - r) (k - t) : ℚ))) := by
          rw [hrew]
      _ = (-1 : ℚ) ^ n / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ) * (Nat.choose (n + k) (2 * k) : ℚ)) *
            ((Nat.choose (n + t - 1) t : ℚ) *
              ((-1 : ℚ) ^ r * (Nat.choose r t : ℚ) *
                (Nat.choose (n + k) (r + k - 1) : ℚ) * (Nat.choose (n - r) (k - t) : ℚ))) := by
          ring
  rw [hstep1]
  have hinner_split : ∀ t ∈ Finset.Icc 1 k,
      (∑ r ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ r * (Nat.choose r t : ℚ) *
          (Nat.choose (n + k) (r + k - 1) : ℚ) * (Nat.choose (n - r) (k - t) : ℚ)) =
      (-1 : ℚ) ^ n * (-1 : ℚ) ^ k * (-1 : ℚ) ^ t * (Nat.choose (n + 1) t : ℚ) -
        (-1 : ℚ) ^ t *
          ∑ r' ∈ Finset.range k, (-1 : ℚ) ^ r' * (Nat.choose (r' + t - 1) t : ℚ) *
            (Nat.choose (n + k) (k - 1 - r') : ℚ) * (Nat.choose (n + r') (k - t) : ℚ) := by
    intro t ht
    obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
    have hid1 := lemma_identity1 ht1 htk hkn
    have hsplit_int :
        (∑ r ∈ Finset.Icc (1 - (k : ℤ)) ((n : ℤ) + 1),
          (-1 : ℚ) ^ r * Ring.choose (r : ℚ) t *
            (Nat.choose (n + k) (r + k - 1).toNat : ℚ) *
            Ring.choose ((n : ℤ) - r : ℚ) (k - t)) =
        (∑ r ∈ Finset.Icc (1 - (k : ℤ)) 0,
          (-1 : ℚ) ^ r * Ring.choose (r : ℚ) t *
            (Nat.choose (n + k) (r + k - 1).toNat : ℚ) *
            Ring.choose ((n : ℤ) - r : ℚ) (k - t)) +
        (∑ r ∈ Finset.Icc (1 : ℤ) (n : ℤ),
          (-1 : ℚ) ^ r * Ring.choose (r : ℚ) t *
            (Nat.choose (n + k) (r + k - 1).toNat : ℚ) *
            Ring.choose ((n : ℤ) - r : ℚ) (k - t)) +
        ((-1 : ℚ) ^ ((n : ℤ) + 1) * Ring.choose (((n : ℤ) + 1 : ℤ) : ℚ) t *
          (Nat.choose (n + k) (((n : ℤ) + 1) + k - 1).toNat : ℚ) *
          Ring.choose ((n : ℤ) - ((n : ℤ) + 1) : ℚ) (k - t)) := by
      have h1 : Finset.Icc (1 - (k : ℤ)) ((n : ℤ) + 1) =
          insert ((n : ℤ) + 1) (Finset.Icc (1 - (k : ℤ)) (n : ℤ)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : ((n : ℤ) + 1) ∉ Finset.Icc (1 - (k : ℤ)) (n : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have h2 : ∑ r ∈ Finset.Icc (1 - (k : ℤ)) (n : ℤ),
          (-1 : ℚ) ^ r * Ring.choose (r : ℚ) t *
            (Nat.choose (n + k) (r + k - 1).toNat : ℚ) *
            Ring.choose ((n : ℤ) - r : ℚ) (k - t) =
          (∑ r ∈ Finset.Icc (1 - (k : ℤ)) 0,
            (-1 : ℚ) ^ r * Ring.choose (r : ℚ) t *
              (Nat.choose (n + k) (r + k - 1).toNat : ℚ) *
              Ring.choose ((n : ℤ) - r : ℚ) (k - t)) +
          (∑ r ∈ Finset.Icc (1 : ℤ) (n : ℤ),
            (-1 : ℚ) ^ r * Ring.choose (r : ℚ) t *
              (Nat.choose (n + k) (r + k - 1).toNat : ℚ) *
              Ring.choose ((n : ℤ) - r : ℚ) (k - t)) := by
        rw [← Finset.sum_union]
        · congr 1; ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        · rw [Finset.disjoint_left]; intro r hr1 hr2
          simp only [Finset.mem_Icc] at hr1 hr2; omega
      rw [h1, Finset.sum_insert hnotmem, h2]
      have harg_top :
          (((n : ℤ) : ℚ) - (((n : ℤ) + 1 : ℤ) : ℚ)) = (((n : ℤ) : ℚ) - (((n : ℤ) : ℚ) + 1)) := by
        push_cast; ring
      rw [harg_top]
      ring
    have hlow :
        (∑ r ∈ Finset.Icc (1 - (k : ℤ)) 0,
          (-1 : ℚ) ^ r * Ring.choose (r : ℚ) t *
            (Nat.choose (n + k) (r + k - 1).toNat : ℚ) *
            Ring.choose ((n : ℤ) - r : ℚ) (k - t)) =
        (-1 : ℚ) ^ t *
          ∑ r' ∈ Finset.range k, (-1 : ℚ) ^ r' * (Nat.choose (r' + t - 1) t : ℚ) *
            (Nat.choose (n + k) (k - 1 - r') : ℚ) * (Nat.choose (n + r') (k - t) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ ↦ (-r).toNat) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro r' hr'; rw [Finset.mem_range] at hr'
        exact ⟨-(r' : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_Icc] at hr
        set r' := (-r).toNat
        have hr_eq : r = -(r' : ℤ) := by omega
        rw [hr_eq]
        have hpow : (-1 : ℚ) ^ (-(r' : ℤ)) = (-1 : ℚ) ^ r' := by
          rw [zpow_neg, zpow_natCast]
          have hsq : (-1 : ℚ) ^ r' * (-1 : ℚ) ^ r' = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          calc
            ((-1 : ℚ) ^ r')⁻¹ = ((-1 : ℚ) ^ r')⁻¹ * ((-1 : ℚ) ^ r' * (-1 : ℚ) ^ r') := by
              rw [hsq, mul_one]
            _ = (((-1 : ℚ) ^ r')⁻¹ * (-1 : ℚ) ^ r') * (-1 : ℚ) ^ r' := by ring
            _ = (-1 : ℚ) ^ r' := by rw [inv_mul_cancel₀ (by positivity), one_mul]
        have hch1 : Ring.choose ((-(r' : ℤ) : ℤ) : ℚ) t =
            (-1 : ℚ) ^ t * (Nat.choose (r' + t - 1) t : ℚ) := by
          rw [Int.cast_neg, Int.cast_natCast, ringChoose_rat_neg]
          have harg : (r' : ℚ) + (t : ℚ) - 1 = (((r' + t - 1 : ℕ) : ℤ) : ℚ) := by
            push_cast [Nat.cast_sub (by omega : 1 ≤ r' + t)]; ring
          rw [harg, ringChoose_rat_of_nonneg (by omega), Int.toNat_natCast]
        have hidx : (-(r' : ℤ) + (k : ℤ) - 1).toNat = k - 1 - r' := by omega
        have hch2 : Ring.choose (((n : ℤ) - -(r' : ℤ) : ℤ) : ℚ) (k - t) =
            (Nat.choose (n + r') (k - t) : ℚ) := by
          have harg : (((n : ℤ) - -(r' : ℤ) : ℤ) : ℚ) = (((n + r' : ℕ) : ℤ) : ℚ) := by
            push_cast; ring
          rw [harg, ringChoose_rat_of_nonneg (by omega), Int.toNat_natCast]
        rw [hpow, hch1, hidx]
        push_cast at hch2 ⊢
        rw [hch2]; ring
    have hmid :
        (∑ r ∈ Finset.Icc (1 : ℤ) (n : ℤ),
          (-1 : ℚ) ^ r * Ring.choose (r : ℚ) t *
            (Nat.choose (n + k) (r + k - 1).toNat : ℚ) *
            Ring.choose ((n : ℤ) - r : ℚ) (k - t)) =
        ∑ r ∈ Finset.Icc 1 n,
          (-1 : ℚ) ^ r * (Nat.choose r t : ℚ) *
            (Nat.choose (n + k) (r + k - 1) : ℚ) * (Nat.choose (n - r) (k - t) : ℚ) := by
      refine Finset.sum_bij (fun r _ ↦ r.toNat) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro r hr; rw [Finset.mem_Icc] at hr
        exact ⟨(r : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_Icc] at hr
        set r₀ := r.toNat
        have hr_eq : r = (r₀ : ℤ) := by omega
        rw [hr_eq, zpow_natCast, Int.cast_natCast, Ring.choose_natCast]
        have hidx : ((r₀ : ℤ) + (k : ℤ) - 1).toNat = r₀ + k - 1 := by omega
        have harg : (((n : ℤ) - (r₀ : ℤ) : ℤ) : ℚ) = (((n - r₀ : ℕ) : ℤ) : ℚ) := by
          push_cast [Nat.cast_sub (by omega : r₀ ≤ n)]; ring
        push_cast at harg ⊢
        rw [hidx, harg, Ring.choose_natCast]
    have htop :
        ((-1 : ℚ) ^ ((n : ℤ) + 1) * Ring.choose (((n : ℤ) + 1 : ℤ) : ℚ) t *
          (Nat.choose (n + k) (((n : ℤ) + 1) + k - 1).toNat : ℚ) *
          Ring.choose ((n : ℤ) - ((n : ℤ) + 1) : ℚ) (k - t)) =
        -((-1 : ℚ) ^ n * (-1 : ℚ) ^ k * (-1 : ℚ) ^ t * (Nat.choose (n + 1) t : ℚ)) := by
      have hpow1 : (-1 : ℚ) ^ ((n : ℤ) + 1) = -(-1 : ℚ) ^ n := by
        rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one]; ring
      have hch1 : Ring.choose (((n : ℤ) + 1 : ℤ) : ℚ) t = (Nat.choose (n + 1) t : ℚ) := by
        have harg : (((n : ℤ) + 1 : ℤ) : ℚ) = (((n + 1 : ℕ) : ℤ) : ℚ) := by push_cast; ring
        rw [harg, ringChoose_rat_of_nonneg (by omega), Int.toNat_natCast]
      have hidx : (((n : ℤ) + 1) + (k : ℤ) - 1).toNat = n + k := by omega
      have hch2 : Ring.choose ((n : ℤ) - ((n : ℤ) + 1) : ℚ) (k - t) =
          (-1 : ℚ) ^ (k - t) := by
        have harg : ((n : ℤ) - ((n : ℤ) + 1) : ℚ) = -1 := by ring
        rw [harg, ringChoose_rat_neg_one]
      have hpow2 : (-1 : ℚ) ^ (k - t) = (-1 : ℚ) ^ k * (-1 : ℚ) ^ t := by
        have h1 : (-1 : ℚ) ^ (k - t) = (-1 : ℚ) ^ ((k : ℤ) - (t : ℤ)) := by
          rw [← zpow_natCast, Nat.cast_sub htk]
        rw [h1, negOnePow_zpow_sub, zpow_natCast, zpow_natCast]
      rw [hpow1, hch1, hidx, Nat.choose_self, Nat.cast_one, mul_one, hch2, hpow2]; ring
    rw [hsplit_int, hlow, hmid, htop] at hid1
    linarith
  have h2n : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  simp only [coalescenceTermA, coalescenceTermB]
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [hinner_split t ht]]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hsub1 :
      ((-1 : ℚ) ^ n / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ) * (Nat.choose (n + k) (2 * k) : ℚ)) *
        ∑ t ∈ Finset.Icc 1 k, (Nat.choose (n + t - 1) t : ℚ) *
          ((-1 : ℚ) ^ n * (-1 : ℚ) ^ k * (-1 : ℚ) ^ t * (Nat.choose (n + 1) t : ℚ))) =
      ((-1 : ℚ) ^ k / (Nat.choose (n + k) (2 * k) : ℚ) *
        ∑ t ∈ Finset.Icc 1 k, (-1 : ℚ) ^ t *
          (Nat.choose (n + t - 1) t : ℚ) * (Nat.choose (n + 1) t : ℚ)) /
        ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    calc
      (-1 : ℚ) ^ n * ((k : ℚ) * (Nat.choose (2 * k) k : ℚ) * (Nat.choose (n + k) (2 * k) : ℚ))⁻¹ *
          ((Nat.choose (n + t - 1) t : ℚ) *
            ((-1 : ℚ) ^ n * (-1 : ℚ) ^ k * (-1 : ℚ) ^ t * (Nat.choose (n + 1) t : ℚ)))
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) *
            ((-1 : ℚ) ^ k * (Nat.choose (n + k) (2 * k) : ℚ)⁻¹ *
              ((-1 : ℚ) ^ t * (Nat.choose (n + t - 1) t : ℚ) * (Nat.choose (n + 1) t : ℚ)) *
              ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))⁻¹) := by ring
      _ = (-1 : ℚ) ^ k * (Nat.choose (n + k) (2 * k) : ℚ)⁻¹ *
            ((-1 : ℚ) ^ t * (Nat.choose (n + t - 1) t : ℚ) * (Nat.choose (n + 1) t : ℚ)) *
            ((k : ℚ) * (Nat.choose (2 * k) k : ℚ))⁻¹ := by rw [h2n, one_mul]
  have hsub2 :
      ((-1 : ℚ) ^ n / ((k : ℚ) * (Nat.choose (2 * k) k : ℚ) * (Nat.choose (n + k) (2 * k) : ℚ)) *
        ∑ t ∈ Finset.Icc 1 k, (Nat.choose (n + t - 1) t : ℚ) *
          ((-1 : ℚ) ^ t *
            ∑ r' ∈ Finset.range k, (-1 : ℚ) ^ r' * (Nat.choose (r' + t - 1) t : ℚ) *
              (Nat.choose (n + k) (k - 1 - r') : ℚ) * (Nat.choose (n + r') (k - t) : ℚ))) =
      ((-1 : ℚ) ^ n * (1 / (Nat.choose (n + k) (2 * k) : ℚ) *
        ∑ t ∈ Finset.Icc 1 k, (-1 : ℚ) ^ t * (Nat.choose (n + t - 1) t : ℚ) *
          ∑ r' ∈ Finset.range k, (-1 : ℚ) ^ r' * (Nat.choose (r' + t - 1) t : ℚ) *
            (Nat.choose (n + k) (k - 1 - r') : ℚ) * (Nat.choose (n + r') (k - t) : ℚ))) /
        ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r' _ ↦ by ring
  rw [hsub1, hsub2, ← sub_div]

end Step1And2BoundaryReduction

section PartialFractions

private noncomputable def choosePoly (c : ℚ) : ℕ → ℚ[X]
  | 0 => 1
  | m + 1 =>
    choosePoly c m * (Polynomial.X + Polynomial.C (c - (m : ℚ))) *
      Polynomial.C (1 / ((m + 1 : ℕ) : ℚ))

private theorem eval_choosePoly (c x : ℚ) (m : ℕ) :
    (choosePoly c m).eval x = Ring.choose (x + c) m := by
  induction m with
  | zero => simp [choosePoly]
  | succ m ih =>
    simp only [choosePoly, eval_mul, eval_add, eval_X, eval_C]
    rw [ih, ringChoose_rat_succ_right]
    have hsub : x + c - (m : ℚ) = x + (c - (m : ℚ)) := by ring
    rw [hsub]
    ring

private theorem natDegree_and_leadingCoeff_choosePoly (c : ℚ) (m : ℕ) :
    (choosePoly c m).natDegree = m ∧ (choosePoly c m).leadingCoeff = 1 / (m.factorial : ℚ) := by
  induction m with
  | zero => simp [choosePoly]
  | succ m ih =>
    obtain ⟨hdeg, hlc⟩ := ih
    set P := choosePoly c m
    set L : ℚ[X] := Polynomial.X + Polynomial.C (c - (m : ℚ))
    set K : ℚ[X] := Polynomial.C (1 / ((m + 1 : ℕ) : ℚ))
    have hL_monic : L.Monic := Polynomial.monic_X_add_C _
    have hL_ne : L ≠ 0 := hL_monic.ne_zero
    have hfac_pos : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hP_ne : P ≠ 0 := by
      intro hp
      rw [hp, Polynomial.leadingCoeff_zero] at hlc
      exact absurd hlc (div_ne_zero one_ne_zero hfac_pos.ne').symm
    have hK_ne : K ≠ 0 := Polynomial.C_ne_zero.mpr (one_div_ne_zero (by positivity))
    have hPL_ne : P * L ≠ 0 := mul_ne_zero hP_ne hL_ne
    have hdeg' : (P * L * K).natDegree = m + 1 := by
      rw [Polynomial.natDegree_mul hPL_ne hK_ne, Polynomial.natDegree_mul hP_ne hL_ne, hdeg,
        Polynomial.natDegree_X_add_C, Polynomial.natDegree_C, add_zero]
    have hlc' : (P * L * K).leadingCoeff = 1 / ((m + 1).factorial : ℚ) := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hlc, hL_monic.leadingCoeff,
        Polynomial.leadingCoeff_C, Nat.factorial_succ]
      push_cast
      field_simp
    exact ⟨hdeg', hlc'⟩

private theorem natDegree_choosePoly (c : ℚ) (m : ℕ) : (choosePoly c m).natDegree = m :=
  (natDegree_and_leadingCoeff_choosePoly c m).1

private theorem leadingCoeff_choosePoly (c : ℚ) (m : ℕ) :
    (choosePoly c m).leadingCoeff = 1 / (m.factorial : ℚ) :=
  (natDegree_and_leadingCoeff_choosePoly c m).2

private theorem choosePoly_ne_zero (c : ℚ) (m : ℕ) : choosePoly c m ≠ 0 := by
  intro h
  have hfac_pos : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hlc := leadingCoeff_choosePoly c m
  rw [h, Polynomial.leadingCoeff_zero] at hlc
  exact absurd hlc (div_ne_zero one_ne_zero hfac_pos.ne').symm

private theorem coeff_choosePoly_top (c : ℚ) (m : ℕ) :
    (choosePoly c m).coeff m = 1 / (m.factorial : ℚ) := by
  nth_rw 2 [← natDegree_choosePoly c m]
  rw [Polynomial.coeff_natDegree, leadingCoeff_choosePoly]

private theorem choosePoly_eq_prod (c : ℚ) (m : ℕ) :
    choosePoly c m =
      Polynomial.C (1 / (m.factorial : ℚ)) *
        ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C (c - (j : ℚ))) := by
  induction m with
  | zero => simp [choosePoly]
  | succ m ih =>
    rw [choosePoly, ih, Finset.prod_range_succ, Nat.factorial_succ]
    have hc : Polynomial.C (1 / (m.factorial : ℚ)) *
        Polynomial.C (1 / ((m + 1 : ℕ) : ℚ)) =
        Polynomial.C (1 / (((m + 1).factorial : ℕ) : ℚ)) := by
      rw [← Polynomial.C_mul, Nat.factorial_succ]
      congr 1
      have hm1 : (m.factorial : ℚ) ≠ 0 := by positivity
      have hm2 : (1 + (m : ℚ)) ≠ 0 := by positivity
      push_cast
      field_simp
    calc
      (Polynomial.C (1 / (m.factorial : ℚ)) *
          ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C (c - (j : ℚ)))) *
        (Polynomial.X + Polynomial.C (c - (m : ℚ))) *
        Polynomial.C (1 / ((m + 1 : ℕ) : ℚ))
        = (Polynomial.C (1 / (m.factorial : ℚ)) * Polynomial.C (1 / ((m + 1 : ℕ) : ℚ))) *
            ((∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C (c - (j : ℚ)))) *
              (Polynomial.X + Polynomial.C (c - (m : ℚ)))) := by ring
      _ = Polynomial.C (1 / (((m + 1).factorial : ℕ) : ℚ)) *
            ((∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C (c - (j : ℚ)))) *
              (Polynomial.X + Polynomial.C (c - (m : ℚ)))) := by rw [hc]

private def rootSet (k : ℕ) : Finset ℤ :=
  Finset.Icc (-(k : ℤ)) ((k : ℤ) - 1)

private theorem card_rootSet (k : ℕ) : (rootSet k).card = 2 * k := by
  simp only [rootSet, Int.card_Icc]
  omega

private noncomputable def denomPoly (k : ℕ) : ℚ[X] :=
  choosePoly (k : ℚ) (2 * k)

private noncomputable def lagrangeBase (k : ℕ) (p : ℤ) : ℚ[X] :=
  Polynomial.C (1 / ((2 * k).factorial : ℚ)) *
    ∏ q ∈ (rootSet k).erase p, (Polynomial.X - Polynomial.C (q : ℚ))

private theorem denomPoly_eq_prod (k : ℕ) :
    denomPoly k =
      Polynomial.C (1 / ((2 * k).factorial : ℚ)) *
        ∏ p ∈ rootSet k, (Polynomial.X - Polynomial.C (p : ℚ)) := by
  rw [denomPoly, choosePoly_eq_prod]
  congr 1
  refine Finset.prod_bij (fun j _ ↦ -(k : ℤ) + (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j < 2 * k := Finset.mem_range.mp hj
    rw [rootSet, Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro p hp
    rw [rootSet, Finset.mem_Icc] at hp
    refine ⟨(p + (k : ℤ)).toNat, Finset.mem_range.mpr ?_, by omega⟩
    zify
    omega
  · intro j _
    have hc : (k : ℚ) - (j : ℚ) = -((-(k : ℤ) + (j : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [hc, Polynomial.C_neg, ← sub_eq_add_neg]

private theorem eval_denomPoly_nat (n k : ℕ) :
    (denomPoly k).eval (n : ℚ) = (Nat.choose (n + k) (2 * k) : ℚ) := by
  rw [denomPoly, eval_choosePoly]
  have harg : (n : ℚ) + (k : ℚ) = (((n + k : ℕ) : ℤ) : ℚ) := by push_cast; ring
  rw [harg, ringChoose_rat_of_nonneg (by omega), Int.toNat_natCast]

private theorem X_sub_mul_lagrangeBase {k : ℕ} {p : ℤ} (hp : p ∈ rootSet k) :
    (Polynomial.X - Polynomial.C (p : ℚ)) * lagrangeBase k p = denomPoly k := by
  rw [lagrangeBase, denomPoly_eq_prod]
  calc
    (Polynomial.X - Polynomial.C (p : ℚ)) *
        (Polynomial.C (1 / ((2 * k).factorial : ℚ)) *
          ∏ q ∈ (rootSet k).erase p, (Polynomial.X - Polynomial.C (q : ℚ)))
      = Polynomial.C (1 / ((2 * k).factorial : ℚ)) *
          ((Polynomial.X - Polynomial.C (p : ℚ)) *
            ∏ q ∈ (rootSet k).erase p, (Polynomial.X - Polynomial.C (q : ℚ))) := by ring
    _ = Polynomial.C (1 / ((2 * k).factorial : ℚ)) *
          ∏ q ∈ rootSet k, (Polynomial.X - Polynomial.C (q : ℚ)) := by
        rw [Finset.mul_prod_erase (rootSet k) (fun q : ℤ ↦ Polynomial.X - Polynomial.C (q : ℚ)) hp]

private theorem natDegree_lagrangeBase {k : ℕ} {p : ℤ} (hp : p ∈ rootSet k) :
    (lagrangeBase k p).natDegree < 2 * k := by
  have hmul := X_sub_mul_lagrangeBase hp
  have hden_ne : denomPoly k ≠ 0 := choosePoly_ne_zero (k : ℚ) (2 * k)
  have hden_deg : (denomPoly k).natDegree = 2 * k := natDegree_choosePoly (k : ℚ) (2 * k)
  have hlin : (Polynomial.X - Polynomial.C (p : ℚ)).Monic := Polynomial.monic_X_sub_C _
  have hlag_ne : lagrangeBase k p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hden_ne hmul.symm
  rw [← hmul, Polynomial.natDegree_mul hlin.ne_zero hlag_ne,
    Polynomial.natDegree_X_sub_C] at hden_deg
  omega

private theorem eval_lagrangeBase_ne {k : ℕ} {p q : ℤ} (hq : q ∈ rootSet k) (hqp : q ≠ p) :
    (lagrangeBase k p).eval (q : ℚ) = 0 := by
  simp only [lagrangeBase, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hqp, hq⟩) (sub_self (q : ℚ)), mul_zero]

private theorem prod_range_succ_nat_rat (m : ℕ) :
    ∏ j ∈ Finset.range m, ((j + 1 : ℕ) : ℚ) = (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private theorem prod_range_neg_succ_rat (m : ℕ) :
    ∏ j ∈ Finset.range m, (-((j + 1 : ℕ) : ℚ)) = (-1 : ℚ) ^ m * (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

private theorem eval_lagrangeBase_self {k : ℕ} (hk : 1 ≤ k) {p : ℤ} (hp : p ∈ rootSet k) :
    (lagrangeBase k p).eval (p : ℚ) =
      (-1 : ℚ) ^ ((k : ℤ) + 1 + p) /
        (2 * (k : ℚ) * (Nat.choose (2 * k - 1) (k + p).toNat : ℚ)) := by
  rw [rootSet, Finset.mem_Icc] at hp
  simp only [lagrangeBase, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  let S₁ : Finset ℤ := Finset.Icc (-(k : ℤ)) (p - 1)
  let S₂ : Finset ℤ := Finset.Icc (p + 1) ((k : ℤ) - 1)
  have herase : (rootSet k).erase p = S₁ ∪ S₂ := by
    ext q; simp only [rootSet, S₁, S₂, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    simp only [S₁, S₂, Finset.mem_Icc] at hq1 hq2; omega
  set a := (p + k).toNat
  set b := (k - 1 - p).toNat
  have hprod1 : ∏ q ∈ S₁, ((p : ℚ) - (q : ℚ)) = (a.factorial : ℚ) := by
    rw [← prod_range_succ_nat_rat a]
    refine Finset.prod_bij (fun q _ ↦ (p - 1 - q).toNat) ?_ ?_ ?_ ?_
    · intro q hq; simp only [S₁, Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega
    · intro q₁ hq₁ q₂ hq₂ h; simp only [S₁, Finset.mem_Icc] at hq₁ hq₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨p - 1 - (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro q hq; simp only [S₁, Finset.mem_Icc] at hq
      have harg : (p - 1 - q).toNat + 1 = (p - q).toNat := by omega
      rw [harg]
      have hcast : (((p - q).toNat : ℕ) : ℚ) = (p : ℚ) - (q : ℚ) := by
        have h1 : (((p - q).toNat : ℕ) : ℤ) = p - q := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      exact hcast.symm
  have hprod2 : ∏ q ∈ S₂, ((p : ℚ) - (q : ℚ)) = (-1 : ℚ) ^ b * (b.factorial : ℚ) := by
    rw [← prod_range_neg_succ_rat b]
    refine Finset.prod_bij (fun q _ ↦ (q - (p + 1)).toNat) ?_ ?_ ?_ ?_
    · intro q hq; simp only [S₂, Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega
    · intro q₁ hq₁ q₂ hq₂ h; simp only [S₂, Finset.mem_Icc] at hq₁ hq₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨p + 1 + (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro q hq; simp only [S₂, Finset.mem_Icc] at hq
      have harg : (q - (p + 1)).toNat + 1 = (q - p).toNat := by omega
      rw [harg]
      have hcast : (((q - p).toNat : ℕ) : ℚ) = (q : ℚ) - (p : ℚ) := by
        have h1 : (((q - p).toNat : ℕ) : ℤ) = q - p := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [hcast]
      ring
  rw [herase, Finset.prod_union hdisj, hprod1, hprod2]
  have hab : a + b = 2 * k - 1 := by omega
  have ha_le : a ≤ 2 * k - 1 := by omega
  have hsub_ab : 2 * k - 1 - a = b := by omega
  have hch := choose_rat_eq_factorial_div ha_le
  rw [hsub_ab] at hch
  have h2k_fac : ((2 * k).factorial : ℚ) = (2 * (k : ℚ)) * ((2 * k - 1).factorial : ℚ) := by
    have hsucc : 2 * k = (2 * k - 1) + 1 := by omega
    rw [hsucc, Nat.factorial_succ]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * k by omega)]
    ring
  have hsign : (-1 : ℚ) ^ b = (-1 : ℚ) ^ ((k : ℤ) + 1 + p) := by
    have hb_eq : (b : ℤ) = (k : ℤ) - 1 - p := Int.toNat_of_nonneg (by omega)
    have hexp : (k : ℤ) + 1 + p = (b : ℤ) + 2 * (p + 1) := by omega
    rw [hexp, zpow_add₀ (by norm_num), zpow_mul, zpow_ofNat, neg_one_sq, one_zpow, mul_one,
      zpow_natCast]
  have hkp : (k + p).toNat = a := by dsimp only [a]; congr 1; omega
  rw [hkp, hch, h2k_fac, hsign]
  field_simp

private theorem partial_fraction_eval {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (Q : ℚ[X]) (hdeg : Q.natDegree < 2 * k) :
    Q.eval (n : ℚ) / (Nat.choose (n + k) (2 * k) : ℚ) =
      ∑ p ∈ rootSet k,
        (1 / ((n : ℚ) - (p : ℚ))) *
          ((-1 : ℚ) ^ ((k : ℤ) + 1 + p) * 2 * (k : ℚ) *
            (Nat.choose (2 * k - 1) (k + p).toNat : ℚ) * Q.eval (p : ℚ)) := by
  have hbase_ne : ∀ p ∈ rootSet k, (lagrangeBase k p).eval (p : ℚ) ≠ 0 := by
    intro p hp
    rw [eval_lagrangeBase_self hk hp]
    have hpow_ne : (-1 : ℚ) ^ ((k : ℤ) + 1 + p) ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hch_pos : 0 < Nat.choose (2 * k - 1) (k + p).toNat := by
      have hp' := Finset.mem_Icc.mp hp
      exact Nat.choose_pos (by omega)
    exact div_ne_zero hpow_ne (by positivity)
  let R : ℚ[X] :=
    ∑ p ∈ rootSet k,
      Polynomial.C (Q.eval (p : ℚ) / (lagrangeBase k p).eval (p : ℚ)) * lagrangeBase k p
  have hR_deg : R.natDegree < 2 * k := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le (rootSet k) _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun p hp ↦ ?_⟩
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (natDegree_lagrangeBase hp)
  have hQR : Q = R := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq Q R
      (f := fun p : rootSet k ↦ (p.1 : ℚ))
      (fun a b h ↦ Subtype.ext (Int.cast_injective h)) ?_ ?_
    · intro ⟨q, hq⟩
      simp only [R, eval_finsetSum, eval_mul, eval_C]
      rw [Finset.sum_eq_single q]
      · exact (div_mul_cancel₀ _ (hbase_ne q hq)).symm
      · intro p hp hpq
        rw [eval_lagrangeBase_ne hq hpq.symm, mul_zero]
      · intro hnotmem
        exact absurd hq hnotmem
    · rw [Fintype.card_coe, card_rootSet]
      exact max_lt hdeg hR_deg
  have hden_ne : (Nat.choose (n + k) (2 * k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hnp_ne : ∀ p ∈ rootSet k, (n : ℚ) - (p : ℚ) ≠ 0 := by
    intro p hp
    have hp' := Finset.mem_Icc.mp hp
    have hlt : (p : ℚ) < (n : ℚ) := by exact_mod_cast (show p < (n : ℤ) by omega)
    linarith
  have hQn : Q.eval (n : ℚ) = R.eval (n : ℚ) := congrArg (Polynomial.eval (n : ℚ)) hQR
  rw [hQn]
  simp only [R, eval_finsetSum, eval_mul, eval_C, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hlag_n : (lagrangeBase k p).eval (n : ℚ) =
      (Nat.choose (n + k) (2 * k) : ℚ) / ((n : ℚ) - (p : ℚ)) := by
    have hsub_eval : (n : ℚ) - (p : ℚ) = (Polynomial.X - Polynomial.C (p : ℚ)).eval (n : ℚ) := by
      simp
    rw [eq_div_iff (hnp_ne p hp), mul_comm, hsub_eval, ← eval_mul, X_sub_mul_lagrangeBase hp,
      eval_denomPoly_nat]
  rw [hlag_n, eval_lagrangeBase_self hk hp]
  have hpow_ne : (-1 : ℚ) ^ ((k : ℤ) + 1 + p) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hpow_sq : ((-1 : ℚ) ^ ((k : ℤ) + 1 + p)) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
    norm_num
  have hch_ne : (Nat.choose (2 * k - 1) (k + p).toNat : ℚ) ≠ 0 := by
    have hp' := Finset.mem_Icc.mp hp
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hk_ne : (k : ℚ) ≠ 0 := by positivity
  have hnp_ne' := hnp_ne p hp
  field_simp
  rw [hpow_sq, mul_one]

end PartialFractions

section PartialFractionExpansionAB

private noncomputable def numPolyA (k : ℕ) : ℚ[X] :=
  Polynomial.C ((-1 : ℚ) ^ k) *
    ∑ t ∈ Finset.Icc 1 k,
      Polynomial.C ((-1 : ℚ) ^ t) * (choosePoly ((t : ℚ) - 1) t * choosePoly 1 t)

private noncomputable def numPolyB (k : ℕ) : ℚ[X] :=
  ∑ t ∈ Finset.Icc 1 k,
    Polynomial.C ((-1 : ℚ) ^ t) * choosePoly ((t : ℚ) - 1) t *
      ∑ r' ∈ Finset.range k,
        Polynomial.C ((-1 : ℚ) ^ r' * (Nat.choose (r' + t - 1) t : ℚ)) *
          (choosePoly (k : ℚ) (k - 1 - r') * choosePoly (r' : ℚ) (k - t))

private theorem eval_numPolyA_nat {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (numPolyA k).eval (n : ℚ) / (Nat.choose (n + k) (2 * k) : ℚ) = coalescenceTermA n k := by
  simp only [numPolyA, coalescenceTermA, eval_mul, eval_C, eval_finsetSum]
  rw [mul_div_right_comm]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
  rw [eval_choosePoly, eval_choosePoly]
  have harg1 : (n : ℚ) + ((t : ℚ) - 1) = (((n + t - 1 : ℕ) : ℤ) : ℚ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n + t)]; ring
  have harg2 : (n : ℚ) + 1 = (((n + 1 : ℕ) : ℤ) : ℚ) := by push_cast; ring
  rw [harg1, harg2, ringChoose_rat_of_nonneg (by omega), ringChoose_rat_of_nonneg (by omega),
    Int.toNat_natCast, Int.toNat_natCast]
  ring

private theorem eval_numPolyB_nat {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (numPolyB k).eval (n : ℚ) / (Nat.choose (n + k) (2 * k) : ℚ) = coalescenceTermB n k := by
  simp only [numPolyB, coalescenceTermB, eval_finsetSum, eval_mul, eval_C]
  rw [one_div_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
  rw [eval_choosePoly]
  have harg1 : (n : ℚ) + ((t : ℚ) - 1) = (((n + t - 1 : ℕ) : ℤ) : ℚ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n + t)]; ring
  rw [harg1, ringChoose_rat_of_nonneg (by omega), Int.toNat_natCast]
  congr 1
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  rw [eval_choosePoly, eval_choosePoly]
  have harg2 : (n : ℚ) + (k : ℚ) = (((n + k : ℕ) : ℤ) : ℚ) := by push_cast; ring
  have harg3 : (n : ℚ) + (r' : ℚ) = (((n + r' : ℕ) : ℤ) : ℚ) := by push_cast; ring
  rw [harg2, harg3, ringChoose_rat_of_nonneg (by omega), ringChoose_rat_of_nonneg (by omega),
    Int.toNat_natCast, Int.toNat_natCast]
  ring

private theorem natDegree_numPolyA_sub_lt {k : ℕ} (hk : 1 ≤ k) :
    (numPolyA k - Polynomial.C (Nat.choose (2 * k) k : ℚ) * denomPoly k).natDegree < 2 * k := by
  set Q := numPolyA k - Polynomial.C (Nat.choose (2 * k) k : ℚ) * denomPoly k
  have hdeg_le : Q.natDegree ≤ 2 * k := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_sum_le (Finset.Icc 1 k) _) ?_
      rw [Finset.fold_max_le]
      refine ⟨by omega, fun t ht ↦ ?_⟩
      obtain ⟨_, htk⟩ := Finset.mem_Icc.mp ht
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      rw [natDegree_choosePoly, natDegree_choosePoly]
      omega
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [denomPoly, natDegree_choosePoly]
  have hcoeff_top : Q.coeff (2 * k) = 0 := by
    simp only [Q, numPolyA, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    have hcoeff_finset_sum :
        (∑ t ∈ Finset.Icc 1 (k - 1),
          Polynomial.C ((-1 : ℚ) ^ t) * (choosePoly ((t : ℚ) - 1) t * choosePoly 1 t)).coeff
          (2 * k) =
        ∑ t ∈ Finset.Icc 1 (k - 1),
          (Polynomial.C ((-1 : ℚ) ^ t) *
            (choosePoly ((t : ℚ) - 1) t * choosePoly 1 t)).coeff (2 * k) := by
      simpa only [Polynomial.lcoeff_apply] using
        map_sum (Polynomial.lcoeff ℚ (2 * k))
          (fun t : ℕ ↦ Polynomial.C ((-1 : ℚ) ^ t) * (choosePoly ((t : ℚ) - 1) t * choosePoly 1 t))
          (Finset.Icc 1 (k - 1))
    rw [hsplit, Finset.sum_insert hnotmem, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      hcoeff_finset_sum]
    have hrest :
        (∑ t ∈ Finset.Icc 1 (k - 1),
          (Polynomial.C ((-1 : ℚ) ^ t) *
            (choosePoly ((t : ℚ) - 1) t * choosePoly 1 t)).coeff (2 * k)) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      obtain ⟨_, htk1⟩ := Finset.mem_Icc.mp ht
      rw [Polynomial.coeff_C_mul]
      have hdeg_t : (choosePoly ((t : ℚ) - 1) t * choosePoly 1 t).natDegree < 2 * k := by
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        rw [natDegree_choosePoly, natDegree_choosePoly]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_t, mul_zero]
    rw [hrest, add_zero]
    have hprod_top :
        (choosePoly ((k : ℚ) - 1) k * choosePoly 1 k).coeff (2 * k) =
          1 / ((k.factorial : ℚ) * (k.factorial : ℚ)) := by
      have hdeg1 : (choosePoly ((k : ℚ) - 1) k).natDegree = k := natDegree_choosePoly _ k
      have hdeg2 : (choosePoly 1 k).natDegree = k := natDegree_choosePoly _ k
      have hdeg_prod : (choosePoly ((k : ℚ) - 1) k * choosePoly 1 k).natDegree = 2 * k := by
        rw [Polynomial.natDegree_mul (choosePoly_ne_zero _ k) (choosePoly_ne_zero _ k),
          hdeg1, hdeg2]
        omega
      rw [← hdeg_prod, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul,
        leadingCoeff_choosePoly, leadingCoeff_choosePoly]
      ring
    rw [hprod_top, denomPoly, coeff_choosePoly_top,
      choose_rat_eq_factorial_div (show k ≤ 2 * k by omega)]
    have hs : 2 * k - k = k := by omega
    rw [hs]
    have h2k_neg : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℚ) ^ k * ((-1 : ℚ) ^ k * (1 / ((k.factorial : ℚ) * (k.factorial : ℚ)))) -
          ((2 * k).factorial : ℚ) / ((k.factorial : ℚ) * (k.factorial : ℚ)) *
            (1 / ((2 * k).factorial : ℚ))
        = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) * (1 / ((k.factorial : ℚ) * (k.factorial : ℚ))) -
            ((2 * k).factorial : ℚ) / ((k.factorial : ℚ) * (k.factorial : ℚ)) *
              (1 / ((2 * k).factorial : ℚ)) := by ring
      _ = 0 := by rw [h2k_neg]; field_simp; ring
  by_cases hQ0 : Q = 0
  · rw [hQ0, Polynomial.natDegree_zero]
    omega
  · refine lt_of_le_of_ne hdeg_le ?_
    intro h_eq
    have hlc : Q.leadingCoeff = 0 := by rw [← Polynomial.coeff_natDegree, h_eq, hcoeff_top]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ0 hlc

private theorem natDegree_numPolyB_lt {k : ℕ} (hk : 1 ≤ k) :
    (numPolyB k).natDegree < 2 * k := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le (Finset.Icc 1 k) _) ?_
  rw [Finset.fold_max_lt]
  refine ⟨by omega, fun t ht ↦ ?_⟩
  obtain ⟨_, htk⟩ := Finset.mem_Icc.mp ht
  refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
  have h1 : (Polynomial.C ((-1 : ℚ) ^ t) * choosePoly ((t : ℚ) - 1) t).natDegree ≤ t :=
    le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_choosePoly _ t).le
  have h2 :
      (∑ r' ∈ Finset.range k,
        Polynomial.C ((-1 : ℚ) ^ r' * (Nat.choose (r' + t - 1) t : ℚ)) *
          (choosePoly (k : ℚ) (k - 1 - r') * choosePoly (r' : ℚ) (k - t))).natDegree ≤
      2 * k - 1 - t := by
    refine le_trans (Polynomial.natDegree_sum_le (Finset.range k) _) ?_
    rw [Finset.fold_max_le]
    refine ⟨by omega, fun r' hr' ↦ ?_⟩
    rw [Finset.mem_range] at hr'
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [natDegree_choosePoly, natDegree_choosePoly]
    omega
  omega

private theorem eval_numPolyA_root {k : ℕ} {p : ℤ} (hp : p ∈ rootSet k) :
    (numPolyA k).eval (p : ℚ) = if p = -1 ∨ p = 0 then 0 else -((-1 : ℚ) ^ k) := by
  rw [rootSet, Finset.mem_Icc] at hp
  simp only [numPolyA, eval_mul, eval_C, eval_finsetSum, eval_choosePoly]
  have hid2 := lemma_identity2 p
  have hterm0 :
      (-1 : ℚ) ^ (0 : ℕ) * Ring.choose ((p + (0 : ℕ) - 1 : ℤ) : ℚ) 0 *
        Ring.choose ((p + 1 : ℤ) : ℚ) 0 = 1 := by
    simp
  have htail :
      ∀ t, k + 1 ≤ t →
        (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
          Ring.choose ((p + 1 : ℤ) : ℚ) t = 0 := by
    intro t ht
    by_cases hp0 : 0 ≤ p
    · have h0 : Ring.choose ((p + 1 : ℤ) : ℚ) t = 0 := by
        rw [ringChoose_rat_of_nonneg (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [h0, mul_zero]
    · have h0 : Ring.choose ((p + t - 1 : ℤ) : ℚ) t = 0 := by
        rw [ringChoose_rat_of_nonneg (by omega), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [h0, mul_zero, zero_mul]
  have hsum_eq :
      1 + ∑ t ∈ Finset.Icc 1 k,
        (-1 : ℚ) ^ t * Ring.choose ((p : ℚ) + ((t : ℚ) - 1)) t *
          Ring.choose ((p : ℚ) + 1) t =
      ∑ t ∈ Finset.range (Int.natAbs p + 2),
        (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
          Ring.choose ((p + 1 : ℤ) : ℚ) t := by
    have hcast_sum :
        (∑ t ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ t * Ring.choose ((p : ℚ) + ((t : ℚ) - 1)) t *
            Ring.choose ((p : ℚ) + 1) t) =
        ∑ t ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
            Ring.choose ((p + 1 : ℤ) : ℚ) t := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ha1 : (p : ℚ) + ((t : ℚ) - 1) = ((p + t - 1 : ℤ) : ℚ) := by push_cast; ring
      have ha2 : (p : ℚ) + 1 = ((p + 1 : ℤ) : ℚ) := by push_cast; ring
      rw [ha1, ha2]
    rw [hcast_sum]
    have hrange_k1 :
        1 + ∑ t ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
            Ring.choose ((p + 1 : ℤ) : ℚ) t =
        ∑ t ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
            Ring.choose ((p + 1 : ℤ) : ℚ) t := by
      rw [Finset.sum_range_succ', hterm0, add_comm]
      congr 1
      refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
      · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_Icc] at ht₁ ht₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; rw [Finset.mem_Icc] at ht
        have ht1 : t - 1 + 1 = t := by omega
        rw [ht1]
    rw [hrange_k1]
    by_cases hle : Int.natAbs p + 2 ≤ k + 1
    · rw [← Finset.sum_range_add_sum_Ico _ hle]
      have hzero :
          (∑ t ∈ Finset.Ico (Int.natAbs p + 2) (k + 1),
            (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
              Ring.choose ((p + 1 : ℤ) : ℚ) t) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        have habs : Int.natAbs p ≤ k := by omega
        by_cases hp0 : 0 ≤ p
        · have hp_le : p < Int.natAbs p + 2 := by omega
          have h0 : Ring.choose ((p + 1 : ℤ) : ℚ) t = 0 := by
            rw [ringChoose_rat_of_nonneg (by omega), Nat.choose_eq_zero_of_lt (by omega),
              Nat.cast_zero]
          rw [h0, mul_zero]
        · have h0 : Ring.choose ((p + t - 1 : ℤ) : ℚ) t = 0 := by
            rw [ringChoose_rat_of_nonneg (by omega), Nat.choose_eq_zero_of_lt (by omega),
              Nat.cast_zero]
          rw [h0, mul_zero, zero_mul]
      rw [hzero, add_zero]
    · rw [← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ Int.natAbs p + 2 by omega)]
      have hzero :
          (∑ t ∈ Finset.Ico (k + 1) (Int.natAbs p + 2),
            (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
              Ring.choose ((p + 1 : ℤ) : ℚ) t) = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        exact htail t ht.1
      rw [hzero, add_zero]
  rw [hid2] at hsum_eq
  simp_rw [← mul_assoc]
  split_ifs at hsum_eq ⊢ with hcond
  · have hsum0 :
        (∑ t ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ t * Ring.choose ((p : ℚ) + ((t : ℚ) - 1)) t *
            Ring.choose ((p : ℚ) + 1) t) = 0 := by linarith
    rw [hsum0, mul_zero]
  · have hsumm1 :
        (∑ t ∈ Finset.Icc 1 k,
          (-1 : ℚ) ^ t * Ring.choose ((p : ℚ) + ((t : ℚ) - 1)) t *
            Ring.choose ((p : ℚ) + 1) t) = -1 := by linarith
    rw [hsumm1]
    ring

private theorem eval_numPolyB_root {k : ℕ} (hk : 1 ≤ k) {p : ℤ} (hp : p ∈ rootSet k) :
    (numPolyB k).eval (p : ℚ) =
      if p = -1 ∨ p = 0 then 0
      else if 0 < p then -((-1 : ℚ) ^ (k + p).toNat)
      else (-1 : ℚ) ^ (k + p).toNat := by
  rw [rootSet, Finset.mem_Icc] at hp
  simp only [numPolyB, eval_finsetSum, eval_mul, eval_C, eval_choosePoly]
  have hid3 := lemma_identity3 hk hp.1 hp.2
  have hid4 := lemma_identity4 hk hp.1 hp.2
  have hpart0 :
      ((-1 : ℚ) ^ (0 : ℕ) * Ring.choose ((p + (0 : ℕ) - 1 : ℤ) : ℚ) 0 *
        ∑ r' ∈ Finset.range k,
          (-1 : ℚ) ^ r' * Ring.choose ((r' + (0 : ℕ) - 1 : ℤ) : ℚ) 0 *
            (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
            Ring.choose ((p + r' : ℤ) : ℚ) (k - 0)) =
      ∑ r' ∈ Finset.range k,
        (-1 : ℚ) ^ r' * (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
          Ring.choose ((p + r' : ℤ) : ℚ) k := by
    simp only [pow_zero, Ring.choose_zero_right, tsub_zero, one_mul, mul_one]
  have hpart1 :
      (∑ j ∈ Finset.range k,
        (-1 : ℚ) ^ (j + 1) * Ring.choose ((p + (j + 1 : ℕ) - 1 : ℤ) : ℚ) (j + 1) *
          ∑ r' ∈ Finset.range k,
            (-1 : ℚ) ^ r' * Ring.choose ((r' + (j + 1 : ℕ) - 1 : ℤ) : ℚ) (j + 1) *
              (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
              Ring.choose ((p + r' : ℤ) : ℚ) (k - (j + 1))) =
      ∑ t ∈ Finset.Icc 1 k,
        (-1 : ℚ) ^ t * Ring.choose ((p : ℚ) + ((t : ℚ) - 1)) t *
          ∑ r' ∈ Finset.range k,
            (-1 : ℚ) ^ r' * (Nat.choose (r' + t - 1) t : ℚ) *
              (Ring.choose ((p : ℚ) + (k : ℚ)) (k - 1 - r') *
                Ring.choose ((p : ℚ) + (r' : ℚ)) (k - t)) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro t ht; rw [Finset.mem_Icc] at ht
      exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_range] at hj
      have ha1 : (p : ℚ) + (((j + 1 : ℕ) : ℚ) - 1) = ((p + (j + 1 : ℕ) - 1 : ℤ) : ℚ) := by
        push_cast; ring
      rw [ha1]
      congr 1
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      have ha2 : ((r' + (j + 1 : ℕ) - 1 : ℤ) : ℚ) =
          (((r' + (j + 1) - 1 : ℕ) : ℤ) : ℚ) := by
        congr 1
        omega
      have ha3 : (p : ℚ) + (k : ℚ) = ((p + k : ℤ) : ℚ) := by push_cast; ring
      have ha4 : (p : ℚ) + (r' : ℚ) = ((p + r' : ℤ) : ℚ) := by push_cast; ring
      rw [ha2, ringChoose_rat_of_nonneg (by omega), Int.toNat_natCast, ha3,
        ringChoose_rat_of_nonneg (by omega : 0 ≤ p + (k : ℤ)), ha4]
      ring
  have hsplit3 :
      (∑ t ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ t * Ring.choose ((p + t - 1 : ℤ) : ℚ) t *
          ∑ r' ∈ Finset.range k,
            (-1 : ℚ) ^ r' * Ring.choose ((r' + t - 1 : ℤ) : ℚ) t *
              (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
              Ring.choose ((p + r' : ℤ) : ℚ) (k - t)) =
      (∑ r' ∈ Finset.range k,
        (-1 : ℚ) ^ r' * (Nat.choose (p + k).toNat (k - 1 - r') : ℚ) *
          Ring.choose ((p + r' : ℤ) : ℚ) k) +
      (∑ t ∈ Finset.Icc 1 k,
        (-1 : ℚ) ^ t * Ring.choose ((p : ℚ) + ((t : ℚ) - 1)) t *
          ∑ r' ∈ Finset.range k,
            (-1 : ℚ) ^ r' * (Nat.choose (r' + t - 1) t : ℚ) *
              (Ring.choose ((p : ℚ) + (k : ℚ)) (k - 1 - r') *
                Ring.choose ((p : ℚ) + (r' : ℚ)) (k - t))) := by
    rw [Finset.sum_range_succ', add_comm, hpart0, hpart1]
  rw [hsplit3, hid4] at hid3
  by_cases hpm1 : p = -1
  · subst hpm1
    rw [ite_eq_left rfl, ite_eq_right (by omega : ¬(0 < (-1 : ℤ))),
      ite_eq_left (by omega : (-1 : ℤ) < 0)] at hid3
    rw [ite_eq_left (Or.inl rfl)]
    have hk1 : (((k : ℤ) + (-1 : ℤ)).toNat) = k - 1 := by omega
    rw [hk1] at hid3
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hpow : (-1 : ℚ) ^ (m + 1) = -((-1 : ℚ) ^ (m + 1 - 1)) := by simp [pow_succ]
    linarith
  · by_cases hp0 : p = 0
    · subst hp0
      rw [ite_eq_right hpm1, ite_eq_right (by omega : ¬(0 < (0 : ℤ))),
        ite_eq_right (by omega : ¬((0 : ℤ) < 0))] at hid3
      rw [ite_eq_left (Or.inr rfl)]
      linarith
    · rw [ite_eq_right hpm1] at hid3
      rw [ite_eq_right (by omega : ¬(p = -1 ∨ p = 0))]
      by_cases hpos : 0 < p
      · rw [ite_eq_left hpos] at hid3 ⊢
        linarith
      · have hneg : p < 0 := by omega
        rw [ite_eq_right hpos] at hid3 ⊢
        rw [ite_eq_left hneg] at hid3
        linarith

private theorem sum_rootSet_split {k : ℕ} (hk : 1 ≤ k) (f : ℤ → ℚ) :
    ∑ p ∈ rootSet k, f p =
      (∑ p ∈ Finset.Icc (-(k : ℤ)) (-2), f p) + f (-1) + f 0 +
        (∑ p ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), f p) := by
  have h1 : rootSet k =
      Finset.Icc (-(k : ℤ)) (-2) ∪ {-1, 0} ∪ Finset.Icc (1 : ℤ) ((k : ℤ) - 1) := by
    ext p; simp only [rootSet, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]; omega
  have hd1 : Disjoint (Finset.Icc (-(k : ℤ)) (-2)) ({-1, 0} : Finset ℤ) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2; omega
  have hd2 : Disjoint (Finset.Icc (-(k : ℤ)) (-2) ∪ {-1, 0})
      (Finset.Icc (1 : ℤ) ((k : ℤ) - 1)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    omega
  rw [h1, Finset.sum_union hd2, Finset.sum_union hd1,
    Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0)]
  ring

private theorem sum_neg_roots_reindex {k : ℕ} (hk : 1 ≤ k) (g : ℤ → ℚ) :
    (∑ p ∈ Finset.Icc (-(k : ℤ)) (-2), g p) =
      ∑ i ∈ Finset.Icc 1 (k - 1), g (-((i : ℤ) + 1)) := by
  refine Finset.sum_bij (fun p _ ↦ (-p - 1).toNat) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_Icc] at hp ⊢; omega
  · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_Icc] at hp₁ hp₂; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi
    exact ⟨-((i : ℤ) + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro p hp; simp only [Finset.mem_Icc] at hp
    congr 1; omega

private theorem sum_pos_roots_reindex {k : ℕ} (hk : 1 ≤ k) (g : ℤ → ℚ) :
    (∑ p ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), g p) =
      ∑ i ∈ Finset.Icc 1 (k - 1), g (i : ℤ) := by
  refine Finset.sum_bij (fun p _ ↦ p.toNat) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_Icc] at hp ⊢; omega
  · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_Icc] at hp₁ hp₂; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi
    exact ⟨(i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro p hp; simp only [Finset.mem_Icc] at hp
    congr 1; omega

/-- Partial-fraction expansion of $A(n, k)$ (`\label{section:coalescence}`, line 1324). -/
theorem coalescenceTermA_eq_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    coalescenceTermA n k =
      (Nat.choose (2 * k) k : ℚ) +
        2 * (k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1),
          (-1 : ℚ) ^ i * (Nat.choose (2 * k - 1) (k + i) : ℚ) *
            (1 / ((n : ℚ) - (i : ℚ)) - 1 / ((n : ℚ) + (i : ℚ) + 1)) := by
  let Q := numPolyA k - Polynomial.C (Nat.choose (2 * k) k : ℚ) * denomPoly k
  have hpf := partial_fraction_eval hk hkn Q (natDegree_numPolyA_sub_lt hk)
  have hQn : Q.eval (n : ℚ) / (Nat.choose (n + k) (2 * k) : ℚ) =
      coalescenceTermA n k - (Nat.choose (2 * k) k : ℚ) := by
    simp only [Q, eval_sub, eval_mul, eval_C, eval_denomPoly_nat]
    have hden_ne : (Nat.choose (n + k) (2 * k) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [sub_div, eval_numPolyA_nat hk hkn, mul_div_cancel_right₀ _ hden_ne]
  have hQp : ∀ p ∈ rootSet k, Q.eval (p : ℚ) = (numPolyA k).eval (p : ℚ) := by
    intro p hp
    simp only [Q, eval_sub, eval_mul, eval_C, denomPoly, eval_choosePoly]
    have hp' := Finset.mem_Icc.mp hp
    have h0 : Ring.choose ((p : ℚ) + (k : ℚ)) (2 * k) = 0 := by
      have ha : (p : ℚ) + (k : ℚ) = ((p + k : ℤ) : ℚ) := by push_cast; ring
      rw [ha, ringChoose_rat_of_nonneg (by omega), Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero]
    rw [h0, mul_zero, sub_zero]
  rw [hQn, Finset.sum_congr rfl fun p hp ↦ by rw [hQp p hp, eval_numPolyA_root hp]] at hpf
  rw [sum_rootSet_split hk] at hpf
  simp only [or_true, ↓reduceIte, mul_zero, add_zero] at hpf
  simp only [true_or, ↓reduceIte, mul_zero, add_zero] at hpf
  rw [sum_neg_roots_reindex hk, sum_pos_roots_reindex hk] at hpf
  have hcombine :
      (∑ i ∈ Finset.Icc 1 (k - 1),
        (1 / ((n : ℚ) - ((-((i : ℤ) + 1) : ℤ) : ℚ))) *
          ((-1 : ℚ) ^ ((k : ℤ) + 1 + -((i : ℤ) + 1)) * 2 * (k : ℚ) *
            (Nat.choose (2 * k - 1) ((k : ℤ) + -((i : ℤ) + 1)).toNat : ℚ) *
            if -((i : ℤ) + 1) = -1 ∨ -((i : ℤ) + 1) = 0 then 0 else -((-1 : ℚ) ^ k))) +
      (∑ i ∈ Finset.Icc 1 (k - 1),
        (1 / ((n : ℚ) - ((i : ℤ) : ℚ))) *
          ((-1 : ℚ) ^ ((k : ℤ) + 1 + (i : ℤ)) * 2 * (k : ℚ) *
            (Nat.choose (2 * k - 1) ((k : ℤ) + (i : ℤ)).toNat : ℚ) *
            if (i : ℤ) = -1 ∨ (i : ℤ) = 0 then 0 else -((-1 : ℚ) ^ k))) =
      2 * (k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1),
        (-1 : ℚ) ^ i * (Nat.choose (2 * k - 1) (k + i) : ℚ) *
          (1 / ((n : ℚ) - (i : ℚ)) - 1 / ((n : ℚ) + (i : ℚ) + 1)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2k_sign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsign_neg :
        (-1 : ℚ) ^ ((k : ℤ) + 1 + -((i : ℤ) + 1)) * -((-1 : ℚ) ^ k) = -((-1 : ℚ) ^ i) := by
      have hexp : (k : ℤ) + 1 + -((i : ℤ) + 1) = (k : ℤ) - (i : ℤ) := by ring
      rw [hexp, negOnePow_zpow_sub, zpow_natCast, zpow_natCast]
      calc
        (-1 : ℚ) ^ k * (-1 : ℚ) ^ i * -((-1 : ℚ) ^ k)
          = -(((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ i) := by ring
        _ = -((-1 : ℚ) ^ i) := by rw [h2k_sign, one_mul]
    have hsign_pos :
        (-1 : ℚ) ^ ((k : ℤ) + 1 + (i : ℤ)) * -((-1 : ℚ) ^ k) = (-1 : ℚ) ^ i := by
      have hexp : (k : ℤ) + 1 + (i : ℤ) = (k : ℤ) + (i : ℤ) + 1 := by ring
      rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast,
        zpow_one]
      calc
        (-1 : ℚ) ^ k * (-1 : ℚ) ^ i * (-1) * -((-1 : ℚ) ^ k)
          = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ i := by ring
        _ = (-1 : ℚ) ^ i := by rw [h2k_sign, one_mul]
    have hch_neg :
        Nat.choose (2 * k - 1) ((k : ℤ) + -((i : ℤ) + 1)).toNat =
          Nat.choose (2 * k - 1) (k + i) := by
      have hidx : ((k : ℤ) + -((i : ℤ) + 1)).toNat = (2 * k - 1) - (k + i) := by omega
      rw [hidx, Nat.choose_symm (by omega : k + i ≤ 2 * k - 1)]
    have hch_pos :
        Nat.choose (2 * k - 1) ((k : ℤ) + (i : ℤ)).toNat = Nat.choose (2 * k - 1) (k + i) := by
      congr 1
    have hden_neg : (n : ℚ) - ((-((i : ℤ) + 1) : ℤ) : ℚ) = (n : ℚ) + (i : ℚ) + 1 := by
      push_cast; ring
    push_cast at hden_neg ⊢
    rw [hden_neg, hch_neg, hch_pos]
    calc
      1 / ((n : ℚ) + (i : ℚ) + 1) *
          ((-1 : ℚ) ^ ((k : ℤ) + 1 + -((i : ℤ) + 1)) * 2 * (k : ℚ) *
            (Nat.choose (2 * k - 1) (k + i) : ℚ) * -((-1 : ℚ) ^ k)) +
        1 / ((n : ℚ) - (i : ℚ)) *
          ((-1 : ℚ) ^ ((k : ℤ) + 1 + (i : ℤ)) * 2 * (k : ℚ) *
            (Nat.choose (2 * k - 1) (k + i) : ℚ) * -((-1 : ℚ) ^ k))
        = 2 * (k : ℚ) * (Nat.choose (2 * k - 1) (k + i) : ℚ) *
            (((-1 : ℚ) ^ ((k : ℤ) + 1 + -((i : ℤ) + 1)) * -((-1 : ℚ) ^ k)) *
              (1 / ((n : ℚ) + (i : ℚ) + 1)) +
            ((-1 : ℚ) ^ ((k : ℤ) + 1 + (i : ℤ)) * -((-1 : ℚ) ^ k)) *
              (1 / ((n : ℚ) - (i : ℚ)))) := by ring
      _ = 2 * (k : ℚ) *
            ((-1 : ℚ) ^ i * (Nat.choose (2 * k - 1) (k + i) : ℚ) *
              (1 / ((n : ℚ) - (i : ℚ)) - 1 / ((n : ℚ) + (i : ℚ) + 1))) := by
          rw [hsign_neg, hsign_pos]; ring
  linarith

/-- Partial-fraction expansion of $B(n, k)$ (`\label{section:coalescence}`, line 1347). -/
theorem coalescenceTermB_eq_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    coalescenceTermB n k =
      2 * (k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1),
        (Nat.choose (2 * k - 1) (k + i) : ℚ) *
          (1 / ((n : ℚ) - (i : ℚ)) - 1 / ((n : ℚ) + (i : ℚ) + 1)) := by
  have hpf := partial_fraction_eval hk hkn (numPolyB k) (natDegree_numPolyB_lt hk)
  rw [eval_numPolyB_nat hk hkn,
    Finset.sum_congr rfl fun p hp ↦ by rw [eval_numPolyB_root hk hp]] at hpf
  rw [sum_rootSet_split hk] at hpf
  simp only [or_true, ↓reduceIte, mul_zero, add_zero] at hpf
  simp only [true_or, ↓reduceIte, mul_zero, add_zero] at hpf
  rw [sum_neg_roots_reindex hk, sum_pos_roots_reindex hk] at hpf
  rw [hpf, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_Icc] at hi
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  have hsign_neg :
      (-1 : ℚ) ^ ((k : ℤ) + 1 + -((i : ℤ) + 1)) *
        (-1 : ℚ) ^ ((k : ℤ) + -((i : ℤ) + 1)).toNat = -1 := by
    have hidx : (((k : ℤ) + -((i : ℤ) + 1)).toNat : ℤ) = (k : ℤ) - (i : ℤ) - 1 := by omega
    rw [← zpow_natCast, hidx, ← zpow_add₀ (by norm_num)]
    have hexp : (k : ℤ) + 1 + -((i : ℤ) + 1) + ((k : ℤ) - (i : ℤ) - 1) =
        2 * ((k : ℤ) - (i : ℤ)) - 1 := by ring
    rw [hexp, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_mul, zpow_ofNat, neg_one_sq,
      one_zpow, one_mul]
    norm_num
  have hsign_pos :
      (-1 : ℚ) ^ ((k : ℤ) + 1 + (i : ℤ)) * -((-1 : ℚ) ^ ((k : ℤ) + (i : ℤ)).toNat) = 1 := by
    have hidx : (((k : ℤ) + (i : ℤ)).toNat : ℤ) = (k : ℤ) + (i : ℤ) := by omega
    rw [← zpow_natCast, hidx]
    have hexp : (k : ℤ) + 1 + (i : ℤ) = (k : ℤ) + (i : ℤ) + 1 := by ring
    rw [hexp, zpow_add₀ (by norm_num), zpow_one]
    have hsq : (-1 : ℚ) ^ ((k : ℤ) + (i : ℤ)) * (-1 : ℚ) ^ ((k : ℤ) + (i : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_ofNat]
      norm_num
    calc
      (-1 : ℚ) ^ ((k : ℤ) + (i : ℤ)) * (-1) * -((-1 : ℚ) ^ ((k : ℤ) + (i : ℤ)))
        = (-1 : ℚ) ^ ((k : ℤ) + (i : ℤ)) * (-1 : ℚ) ^ ((k : ℤ) + (i : ℤ)) := by ring
      _ = 1 := hsq
  have hch_neg :
      Nat.choose (2 * k - 1) ((k : ℤ) + -((i : ℤ) + 1)).toNat =
        Nat.choose (2 * k - 1) (k + i) := by
    have hidx : ((k : ℤ) + -((i : ℤ) + 1)).toNat = (2 * k - 1) - (k + i) := by omega
    rw [hidx, Nat.choose_symm (by omega : k + i ≤ 2 * k - 1)]
  have hch_pos :
      Nat.choose (2 * k - 1) ((k : ℤ) + (i : ℤ)).toNat = Nat.choose (2 * k - 1) (k + i) := by
    congr 1
  have hden_neg : (n : ℚ) - ((-((i : ℤ) + 1) : ℤ) : ℚ) = (n : ℚ) + (i : ℚ) + 1 := by
    push_cast; ring
  push_cast at hden_neg ⊢
  rw [hden_neg, hch_neg, hch_pos]
  calc
    1 / ((n : ℚ) + (i : ℚ) + 1) *
        ((-1 : ℚ) ^ ((k : ℤ) + 1 + -((i : ℤ) + 1)) * 2 * (k : ℚ) *
          (Nat.choose (2 * k - 1) (k + i) : ℚ) *
          (-1 : ℚ) ^ ((k : ℤ) + -((i : ℤ) + 1)).toNat) +
      1 / ((n : ℚ) - (i : ℚ)) *
        ((-1 : ℚ) ^ ((k : ℤ) + 1 + (i : ℤ)) * 2 * (k : ℚ) *
          (Nat.choose (2 * k - 1) (k + i) : ℚ) *
          -((-1 : ℚ) ^ ((k : ℤ) + (i : ℤ)).toNat))
      = 2 * (k : ℚ) * (Nat.choose (2 * k - 1) (k + i) : ℚ) *
          (((-1 : ℚ) ^ ((k : ℤ) + 1 + -((i : ℤ) + 1)) *
              (-1 : ℚ) ^ ((k : ℤ) + -((i : ℤ) + 1)).toNat) *
            (1 / ((n : ℚ) + (i : ℚ) + 1)) +
          ((-1 : ℚ) ^ ((k : ℤ) + 1 + (i : ℤ)) *
              -((-1 : ℚ) ^ ((k : ℤ) + (i : ℤ)).toNat)) *
            (1 / ((n : ℚ) - (i : ℚ)))) := by ring
    _ = 2 * (k : ℚ) *
          ((Nat.choose (2 * k - 1) (k + i) : ℚ) *
            (1 / ((n : ℚ) - (i : ℚ)) - 1 / ((n : ℚ) + (i : ℚ) + 1))) := by
        rw [hsign_neg, hsign_pos]; ring

end PartialFractionExpansionAB

section MainCoalescence

private theorem coalescenceProb_eq_of_card_coloredCycleSubset {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hcard : ∀ t r, 1 ≤ t → t ≤ k → 1 ≤ r → r ≤ n →
      Fintype.card (ColoredCycleSubset n r k t) =
        Nat.choose (n + t - 1) (r + k - 1) * Nat.choose r t * Nat.choose (k - 1) (t - 1) *
          (n.factorial / (n - r + 1))) :
    coalescenceProb n k =
      1 / (k : ℚ) +
        4 * (-1 : ℚ) ^ n / (Nat.choose (2 * k) k : ℚ) *
          ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ i % 2 ≠ n % 2),
            (Nat.choose (2 * k - 1) (k + i) : ℚ) *
              (1 / ((n : ℚ) + (i : ℚ) + 1) - 1 / ((n : ℚ) - (i : ℚ))) := by
  rw [coalescenceProb_eq_termA_sub_termB hk hkn hcard,
    coalescenceTermA_eq_sum hk hkn, coalescenceTermB_eq_sum hk hkn]
  have hch_ne : (Nat.choose (2 * k) k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hk_ne : (k : ℚ) ≠ 0 := by positivity
  have hcombine :
      ((Nat.choose (2 * k) k : ℚ) +
          2 * (k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1),
            (-1 : ℚ) ^ i * (Nat.choose (2 * k - 1) (k + i) : ℚ) *
              (1 / ((n : ℚ) - (i : ℚ)) - 1 / ((n : ℚ) + (i : ℚ) + 1)) -
        (-1 : ℚ) ^ n * (2 * (k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1),
          (Nat.choose (2 * k - 1) (k + i) : ℚ) *
            (1 / ((n : ℚ) - (i : ℚ)) - 1 / ((n : ℚ) + (i : ℚ) + 1)))) /
        ((k : ℚ) * (Nat.choose (2 * k) k : ℚ)) =
      1 / (k : ℚ) +
        2 / (Nat.choose (2 * k) k : ℚ) *
          ∑ i ∈ Finset.Icc 1 (k - 1),
            ((-1 : ℚ) ^ i - (-1 : ℚ) ^ n) * (Nat.choose (2 * k - 1) (k + i) : ℚ) *
              (1 / ((n : ℚ) - (i : ℚ)) - 1 / ((n : ℚ) + (i : ℚ) + 1)) := by
    rw [add_sub_assoc, add_div, mul_comm (k : ℚ) _, div_mul_cancel_left₀ hch_ne, ← one_div]
    congr 1
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
  rw [hcombine]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (k - 1)) (fun i ↦ i % 2 ≠ n % 2)]
  have hzero_same :
      (∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ ¬i % 2 ≠ n % 2),
        ((-1 : ℚ) ^ i - (-1 : ℚ) ^ n) * (Nat.choose (2 * k - 1) (k + i) : ℚ) *
          (1 / ((n : ℚ) - (i : ℚ)) - 1 / ((n : ℚ) + (i : ℚ) + 1))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hpar : i % 2 = n % 2 := not_ne_iff.mp (Finset.mem_filter.mp hi).2
    have hpow : (-1 : ℚ) ^ i = (-1 : ℚ) ^ n := by
      have hi_eq : i = 2 * (i / 2) + i % 2 := (Nat.div_add_mod i 2).symm
      have hn_eq : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      rw [hi_eq, hn_eq, pow_add, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow,
        one_mul, one_mul, hpar]
    rw [hpow, sub_self, zero_mul, zero_mul]
  rw [hzero_same, add_zero, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpar : i % 2 ≠ n % 2 := (Finset.mem_filter.mp hi).2
  have hpow : (-1 : ℚ) ^ i = -((-1 : ℚ) ^ n) := by
    have hi_eq : i = 2 * (i / 2) + i % 2 := (Nat.div_add_mod i 2).symm
    have hn_eq : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    rw [hi_eq, hn_eq, pow_add, pow_add, pow_mul, pow_mul, neg_one_sq, one_pow, one_pow,
      one_mul, one_mul]
    clear hi_eq hn_eq
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one n with h' | h' <;>
      simp_all
  rw [hpow]
  ring

/-- Exact count of `t`-colored `k`-subsets of `r`-colored `n`-cycles: for positive integers `t ≤
k ≤ n` and `r ≥ 1`, the total
number of such subsets is
`Nat.choose (n + t - 1) (r + k - 1) * Nat.choose r t * Nat.choose (k - 1) (t - 1) *
  (n! / (n - r + 1))`. -/
theorem corollary_coloredcyclesubset {n r k t : ℕ}
    (ht : 1 ≤ t) (htk : t ≤ k) :
    Fintype.card (ColoredCycleSubset n r k t) =
      Nat.choose (n + t - 1) (r + k - 1) * Nat.choose r t *
        Nat.choose (k - 1) (t - 1) * (n.factorial / (n - r + 1)) := by
  by_cases htr : t ≤ r
  · exact card_coloredCycleSubset_of_seq ht htk htr fun _ hs hn ↦
      corollary_seqcoloredcycle (ht.trans htr) hs hn
  · have hlt : r < t := Nat.lt_of_not_ge htr
    have hempty : IsEmpty (ColoredCycleSubset n r k t) := ⟨fun S ↦ by
      have hle : (S.subset.image S.cycle.color).card ≤ r := by
        simpa using Finset.card_le_univ (S.subset.image S.cycle.color)
      have hcard := S.card_image_color
      omega⟩
    rw [Fintype.card_of_isEmpty, Nat.choose_eq_zero_of_lt hlt, mul_zero, zero_mul, zero_mul]

/-- Exact coalescence probability formula: for positive integers
`k ≤ n`, the probability that `1, 2, ..., k` lie in the same cycle of a product of two uniform
random `n`-cycles equals
`1 / k + 4 * (-1) ^ n / Nat.choose (2 * k) k * ∑ i ∈ (Icc 1 (k - 1)).filter (i % 2 ≠ n % 2),
  Nat.choose (2 * k - 1) (k + i) * (1 / (n + i + 1) - 1 / (n - i))`. -/
theorem theorem_coalescence {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    coalescenceProb n k =
      1 / (k : ℚ) +
        4 * (-1 : ℚ) ^ n / (Nat.choose (2 * k) k : ℚ) *
          ∑ i ∈ (Finset.Icc 1 (k - 1)).filter (fun i ↦ i % 2 ≠ n % 2),
            (Nat.choose (2 * k - 1) (k + i) : ℚ) *
              (1 / ((n : ℚ) + (i : ℚ) + 1) - 1 / ((n : ℚ) - (i : ℚ))) :=
  coalescenceProb_eq_of_card_coloredCycleSubset hk hkn fun _ _ ht htk _ _ ↦
    corollary_coloredcyclesubset ht htk

/-- Specialization of `theorem_coalescence` at `k = 1`: a single element always lies in a cycle
of `σ₁ * σ₂`, so the coalescence probability is `1` for every `n ≥ 1`. -/
theorem coalescenceProb_one {n : ℕ} (hn : 1 ≤ n) : coalescenceProb n 1 = 1 := by
  rw [theorem_coalescence le_rfl hn]
  simp

end MainCoalescence

end Papers.arxiv_2409_01415
