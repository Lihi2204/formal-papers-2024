module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Hao Ling, Jonathan Scarlett, "Exact
   Error Exponents of Concatenated Codes for DNA Storage", arXiv:2409.01223,
   https://arxiv.org/abs/2409.01223, DOI: https://doi.org/10.1109/tit.2025.3581559. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2409_01223.CodebookSeparation

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Pairwise Intersection Lower Bounds for Multiset Outer Codebooks

This module formalizes the pairwise multiset intersection lower bound on `separationK2` in the
sub-exponential low-rate regime from Ling and Scarlett (`arXiv:2409.01223`) under standard Lean
axioms:

1. **Binary bit decomposition of codeword frequency vectors**: decomposing each molecule
   multiplicity `(C i).1.count x ∈ {0, …, M}` into binary bit-indicator vectors `codewordBitVec`,
   summing total mass `M * J'` across bit levels `0 ≤ ℓ ≤ Nat.log 2 M`, and selecting a bit level
   `ℓ` carrying at least a `1 / ((Real.logb 2 M + 1) * 2 ^ ℓ)` fraction of the total mass.
2. **Low-bit-level Cauchy–Schwarz collision bound**: when `2 ^ ℓ < M ^ (1 - (s + α) / 2)`,
   relating the `ℓ_1` and `ℓ_2` norms across `Fin Q` (`Q ≤ M ^ α`), expanding diagonal and
   off-diagonal inner products of `{0, 1}`-valued bit vectors, and averaging over distinct
   codeword pairs to extract a pair `(i, j)` with large `codewordInterCard`.
3. **High-multiplicity subset counting and binomial collision bound**: when
   `M ^ (1 - (s + α) / 2) ≤ 2 ^ ℓ`, analyzing the thresholded support sets `highMultSupport` via
   union-size comparison for `K' = 1` and disjoint `K'`-subset counting in `powersetCard K'` for
   `2 ≤ K'` whenever `(2 : ℝ) ^ (M ^ s) / 2 < J / 2`.
4. **Non-asymptotic and asymptotic `separationK2` bounds**: combining both bit-level regimes into
   the finite-`M` bound `separationK2_ge_min_subexponential`, the exact `J = ⌊exp (M ^ s)⌋₊`
   eventual bound `eventually_separationK2_ge_min_exp_rpow`, and the asymptotic scaling bounds
   `exists_pos_eventually_separationK2_ge_rpow_div_sq_logb` and
   `eventually_log_separationK2_div_ge`.

## Main declarations

- `Papers.arxiv_2409_01223.codewordBitVec`,
  `Papers.arxiv_2409_01223.count_eq_sum_two_pow_codewordBitVec`,
  `Papers.arxiv_2409_01223.codebook_total_eq_sum_two_pow_codewordBitVec`,
  `Papers.arxiv_2409_01223.exists_bit_level_sum_ge`.
- `Papers.arxiv_2409_01223.exists_pair_codewordInterCard_ge_case1`.
- `Papers.arxiv_2409_01223.highMultSupport`,
  `Papers.arxiv_2409_01223.exists_pair_highMultSupport_inter_ge`,
  `Papers.arxiv_2409_01223.exists_pair_codewordInterCard_ge_case2`.
- `Papers.arxiv_2409_01223.separationK2_ge_min_subexponential_strong`,
  `Papers.arxiv_2409_01223.separationK2_ge_min_subexponential`,
  `Papers.arxiv_2409_01223.eventually_separationK2_ge_min_exp_rpow`,
  `Papers.arxiv_2409_01223.eventually_half_rpow_div_sq_logb_le_separationK2`,
  `Papers.arxiv_2409_01223.exists_pos_eventually_separationK2_ge_rpow_div_sq_logb`,
  `Papers.arxiv_2409_01223.eventually_log_separationK2_div_ge`,
  `Papers.arxiv_2409_01223.exists_witness_separationK2_subexponential`.

## Source correspondence

- `main.tex` (`arXiv:2409.01223`):
  - `\label{thm:large_intersection_multiset}`: `separationK2_ge_min_subexponential`,
    `eventually_separationK2_ge_min_exp_rpow`.
  - `\label{eq:exists_l}`: `exists_bit_level_sum_ge`.
  - `\label{eq:cauchy_schwartz}`, `\label{eq:exists_i_j_l}`:
    `exists_pair_codewordInterCard_ge_case1`.
  - `\label{eq:sum_abs_Bi}`, `\label{eq:J_upper_bound}`:
    `exists_pair_highMultSupport_inter_ge`, `exists_pair_codewordInterCard_ge_case2`.
  - `\label{eq:large_intersection_multiset_asymp}`:
    `eventually_half_rpow_div_sq_logb_le_separationK2`,
    `exists_pos_eventually_separationK2_ge_rpow_div_sq_logb`,
    `eventually_log_separationK2_div_ge`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_01223

open Filter
open scoped BigOperators Finset Topology

/-! ### 1. Binary Bit Decomposition of Outer Codeword Multiplicities -/

section BitDecomposition

private lemma two_pow_le_of_testBit {c ℓ : ℕ} (h : c.testBit ℓ = true) : 2 ^ ℓ ≤ c := by
  by_contra hlt
  exact Bool.false_ne_true (Nat.testBit_eq_false_of_lt (not_le.mp hlt) ▸ h)

private lemma nat_eq_sum_two_pow_testBit :
    ∀ (n c : ℕ), c < 2 ^ n → c = ∑ ℓ ∈ Finset.range n, 2 ^ ℓ * (if c.testBit ℓ then 1 else 0)
  | 0, c, hc => by simp at hc; simp [hc]
  | n + 1, c, hc => by
      rw [Finset.sum_range_succ']
      have ih := nat_eq_sum_two_pow_testBit n (c / 2) (by rw [pow_succ] at hc; omega)
      have hsum : (∑ k ∈ Finset.range n, 2 ^ (k + 1) * (if c.testBit (k + 1) then 1 else 0)) =
          2 * (c / 2) := by
        rw [show (∑ k ∈ Finset.range n, 2 ^ (k + 1) * (if c.testBit (k + 1) then 1 else 0)) =
          2 * ∑ k ∈ Finset.range n, 2 ^ k * (if (c / 2).testBit k then 1 else 0) by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.testBit_succ, pow_succ]; ring, ← ih]
      have hzero : 2 ^ 0 * (if c.testBit 0 then 1 else 0) = c % 2 := by
        rw [Nat.testBit_zero]
        rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with h | h <;> simp [h]
      omega

private lemma nat_log_two_le_logb {M : ℕ} (hM : 1 ≤ M) :
    (Nat.log 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 M ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

private lemma logb_two_nonneg {M : ℕ} (hM : 1 ≤ M) : 0 ≤ Real.logb 2 (M : ℝ) :=
  (Nat.cast_nonneg _).trans (nat_log_two_le_logb hM)

private lemma one_le_logb_two {M : ℕ} (hM : 2 ≤ M) : 1 ≤ Real.logb 2 (M : ℝ) :=
  (one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    (Real.log_le_log (by positivity) (by exact_mod_cast hM))

/-- Binary bit-indicator vector associated with an outer codeword `A : OuterCodeword Q M` at bit
level `ℓ`: entry `x` equals `1` if the `ℓ`-th binary bit of `A.1.count x` is `1`, else `0`. -/
def codewordBitVec {Q M : ℕ} (A : OuterCodeword Q M) (ℓ : ℕ) (x : Fin Q) : ℕ :=
  if (A.1.count x).testBit ℓ then 1 else 0

/-- Definitional unfolding of `codewordBitVec`. -/
theorem codewordBitVec_def {Q M : ℕ} (A : OuterCodeword Q M) (ℓ : ℕ) :
    codewordBitVec A ℓ = fun x ↦ if (A.1.count x).testBit ℓ then 1 else 0 := by rfl

/-- Pointwise evaluation of `codewordBitVec`. -/
@[simp, grind =]
theorem codewordBitVec_apply {Q M : ℕ} (A : OuterCodeword Q M) (ℓ : ℕ) (x : Fin Q) :
    codewordBitVec A ℓ x = if (A.1.count x).testBit ℓ then 1 else 0 := by rfl

/-- Each coordinate of `codewordBitVec` is at most `1`. -/
theorem codewordBitVec_le_one {Q M : ℕ} (A : OuterCodeword Q M) (ℓ : ℕ) (x : Fin Q) :
    codewordBitVec A ℓ x ≤ 1 := by
  rw [codewordBitVec_apply]; split_ifs <;> omega

/-- Since `codewordBitVec` takes values in `{0, 1}`, squaring preserves every entry. -/
theorem codewordBitVec_sq {Q M : ℕ} (A : OuterCodeword Q M) (ℓ : ℕ) (x : Fin Q) :
    codewordBitVec A ℓ x ^ 2 = codewordBitVec A ℓ x := by
  rw [codewordBitVec_apply]; split_ifs <;> simp

/-- If `codewordBitVec A ℓ x = 1`, molecule `x` appears with multiplicity at least `2 ^ ℓ`
in `A`. -/
theorem two_pow_le_count_of_codewordBitVec_eq_one {Q M : ℕ} {A : OuterCodeword Q M} {ℓ : ℕ}
    {x : Fin Q} (hx : codewordBitVec A ℓ x = 1) : 2 ^ ℓ ≤ A.1.count x := by
  rw [codewordBitVec_apply] at hx; split_ifs at hx with hbit; exact two_pow_le_of_testBit hbit

/-- The sum of molecule multiplicities of `A : OuterCodeword Q M` over `Fin Q` equals `M`. -/
theorem sum_count_outerCodeword {Q M : ℕ} (A : OuterCodeword Q M) :
    ∑ x : Fin Q, A.1.count x = M := by
  calc
    ∑ x : Fin Q, A.1.count x = ∑ x ∈ A.1.toFinset, A.1.count x :=
      (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
        Multiset.count_eq_zero.mpr (by simpa using hx)).symm
    _ = A.1.card := Multiset.toFinset_sum_count_eq A.1
    _ = M := A.2

/-- Binary expansion of the multiplicity `A.1.count x` across bit levels `0 ≤ ℓ ≤ Nat.log 2 M`. -/
theorem count_eq_sum_two_pow_codewordBitVec {Q M : ℕ} (hM : 1 ≤ M)
    (A : OuterCodeword Q M) (x : Fin Q) :
    A.1.count x = ∑ ℓ ∈ Finset.range (Nat.log 2 M + 1), 2 ^ ℓ * codewordBitVec A ℓ x := by
  have _ := hM
  have hlt : A.1.count x < 2 ^ (Nat.log 2 M + 1) :=
    ((Multiset.count_le_card x A.1).trans_eq A.2).trans_lt
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M)
  simpa only [codewordBitVec_apply] using nat_eq_sum_two_pow_testBit (Nat.log 2 M + 1) _ hlt

/-- Binary bit-level decomposition of the total molecule count `M * J'` of `C`. -/
theorem codebook_total_eq_sum_two_pow_codewordBitVec {Q M J' : ℕ} (hM : 1 ≤ M)
    (C : OuterCodebook Q M J') :
    M * J' = ∑ ℓ ∈ Finset.range (Nat.log 2 M + 1),
      2 ^ ℓ * ∑ i : Fin J', ∑ x : Fin Q, codewordBitVec (C i) ℓ x := by
  calc
    M * J' = ∑ i : Fin J', ∑ x : Fin Q, (C i).1.count x := by
      rw [Finset.sum_congr rfl fun i _ ↦ sum_count_outerCodeword (C i)]; simp [Nat.mul_comm]
    _ = ∑ i : Fin J', ∑ x : Fin Q,
          ∑ ℓ ∈ Finset.range (Nat.log 2 M + 1), 2 ^ ℓ * codewordBitVec (C i) ℓ x :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
        count_eq_sum_two_pow_codewordBitVec hM (C i) x
    _ = ∑ ℓ ∈ Finset.range (Nat.log 2 M + 1),
          2 ^ ℓ * ∑ i : Fin J', ∑ x : Fin Q, codewordBitVec (C i) ℓ x := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- At every bit level `ℓ`, `2 ^ ℓ` times the total bit-vector mass across `C` is at most
`M * J'`. -/
theorem two_pow_mul_sum_codewordBitVec_le {Q M J' : ℕ} (C : OuterCodebook Q M J') (ℓ : ℕ) :
    2 ^ ℓ * (∑ i : Fin J', ∑ x : Fin Q, codewordBitVec (C i) ℓ x) ≤ M * J' := by
  calc
    2 ^ ℓ * (∑ i : Fin J', ∑ x : Fin Q, codewordBitVec (C i) ℓ x)
      = ∑ i : Fin J', ∑ x : Fin Q, 2 ^ ℓ * codewordBitVec (C i) ℓ x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin J', ∑ x : Fin Q, (C i).1.count x :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦ by
            by_cases hx : ((C i).1.count x).testBit ℓ <;>
              simp [codewordBitVec_apply, hx, two_pow_le_of_testBit]
    _ = M * J' := by
          rw [Finset.sum_congr rfl fun i _ ↦ sum_count_outerCodeword (C i)]; simp [Nat.mul_comm]

/-- Averaging over `0 ≤ ℓ ≤ Nat.log 2 M` yields a bit level `ℓ` with `2 ^ ℓ ≤ M` and total
bit-vector `ℓ_1` mass at least `(M * J') / ((Real.logb 2 M + 1) * 2 ^ ℓ)`. -/
theorem exists_bit_level_sum_ge {Q M J' : ℕ} (hM : 1 ≤ M) (C : OuterCodebook Q M J') :
    ∃ ℓ ∈ Finset.range (Nat.log 2 M + 1),
      2 ^ ℓ ≤ M ∧
        ((M : ℝ) * J') / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ) ≤
          ∑ i : Fin J', ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ) := by
  rcases Nat.eq_zero_or_pos J' with rfl | hJ'
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa using hM, by simp⟩
  · by_contra! hlt
    have hlog_pos : 0 < Real.logb 2 (M : ℝ) + 1 := by linarith [logb_two_nonneg hM]
    have hterm : ∀ ℓ ∈ Finset.range (Nat.log 2 M + 1),
        (2 : ℝ) ^ ℓ * (∑ i : Fin J', ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ)) <
          ((M : ℝ) * J') / (Real.logb 2 (M : ℝ) + 1) := by
      intro ℓ hℓ
      have h2ℓ_le : 2 ^ ℓ ≤ M :=
        (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))).trans
          (Nat.pow_log_le_self 2 (by omega))
      calc
        (2 : ℝ) ^ ℓ * (∑ i : Fin J', ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ))
          < (2 : ℝ) ^ ℓ * (((M : ℝ) * J') / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ)) :=
            mul_lt_mul_of_pos_left (hlt ℓ hℓ h2ℓ_le) (by positivity)
        _ = ((M : ℝ) * J') / (Real.logb 2 (M : ℝ) + 1) := by field_simp
    have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ hterm
    have htot : ((M : ℝ) * J') = ∑ ℓ ∈ Finset.range (Nat.log 2 M + 1),
        (2 : ℝ) ^ ℓ * (∑ i : Fin J', ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ)) := by
      exact_mod_cast codebook_total_eq_sum_two_pow_codewordBitVec hM C
    rw [← htot, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have hcard_le : ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := by
      push_cast; linarith [nat_log_two_le_logb hM]
    have hle := (mul_le_mul_of_nonneg_right hcard_le
      (by positivity : 0 ≤ ((M : ℝ) * J') / (Real.logb 2 (M : ℝ) + 1))).trans_eq
      (mul_div_cancel₀ _ hlog_pos.ne')
    linarith

end BitDecomposition

/-! ### 2. Low-Bit-Level Cauchy–Schwarz Collision Bound -/

section Case1

private lemma sq_sum_bitVec_eq_diag_add_offDiag {Q M J' : ℕ}
    (C : OuterCodebook Q M J') (ℓ : ℕ) (x : Fin Q) :
    (∑ i : Fin J', (codewordBitVec (C i) ℓ x : ℝ)) ^ 2 =
      (∑ i : Fin J', (codewordBitVec (C i) ℓ x : ℝ)) +
        ∑ i : Fin J', ∑ j ∈ Finset.univ.erase i,
          (codewordBitVec (C i) ℓ x : ℝ) * (codewordBitVec (C j) ℓ x : ℝ) := by
  rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  have hsq : (codewordBitVec (C i) ℓ x : ℝ) * (codewordBitVec (C i) ℓ x : ℝ) =
      ((codewordBitVec (C i) ℓ x ^ 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hsq, codewordBitVec_sq]

private lemma exists_offDiag_ge_of_sum_ge {J' : ℕ} (hJ' : 2 ≤ J')
    (g : Fin J' → Fin J' → ℝ) {B : ℝ}
    (hsum : (J' : ℝ) * ((J' : ℝ) - 1) * B ≤
      ∑ i : Fin J', ∑ j ∈ Finset.univ.erase i, g i j) :
    ∃ i j : Fin J', i ≠ j ∧ B ≤ g i j := by
  by_contra! hlt
  have hinner : ∀ i ∈ (Finset.univ : Finset (Fin J')),
      ∑ j ∈ Finset.univ.erase i, g i j < ((J' : ℝ) - 1) * B := by
    intro i _
    have hcard : (Finset.univ.erase i).card = J' - 1 := by simp
    have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by omega)
    calc
      ∑ j ∈ Finset.univ.erase i, g i j < ∑ _j ∈ Finset.univ.erase i, B :=
        Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ hlt i j (Finset.ne_of_mem_erase hj).symm
      _ = ((J' : ℝ) - 1) * B := by simp [hcard, Nat.cast_sub (by omega : 1 ≤ J')]
  have houter := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hinner
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at houter
  linarith

private lemma two_pow_mul_inner_bitVec_le_interCard {Q M : ℕ}
    (A B : OuterCodeword Q M) (ℓ : ℕ) :
    (2 : ℝ) ^ ℓ * (∑ x : Fin Q, (codewordBitVec A ℓ x : ℝ) * (codewordBitVec B ℓ x : ℝ)) ≤
      (codewordInterCard A B : ℝ) := by
  have hnat : 2 ^ ℓ * (∑ x : Fin Q, codewordBitVec A ℓ x * codewordBitVec B ℓ x) ≤
      codewordInterCard A B := by
    rw [codewordInterCard_eq_sum_min_count, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hA : (A.1.count x).testBit ℓ <;> by_cases hB : (B.1.count x).testBit ℓ <;>
      simp [codewordBitVec_apply, hA, hB, two_pow_le_of_testBit]
  exact_mod_cast hnat

/-- Low-bit-level collision bound: if bit level `ℓ` satisfies
`(2 : ℝ) ^ ℓ < (M : ℝ) ^ (1 - (s + α) / 2)` and carries at least
`(M * J') / ((Real.logb 2 M + 1) * 2 ^ ℓ)` of the total `ℓ_1` mass across `C` (`1 ≤ Q ≤ M ^ α`,
`2 ≤ J'`), then some distinct pair `(i, j)` has `codewordInterCard (C i) (C j)` at least
`((M : ℝ) ^ (1 + (s - α) / 2) * J') / ((Real.logb 2 M + 1) ^ 2 * (J' - 1)) - M / (J' - 1)`. -/
theorem exists_pair_codewordInterCard_ge_case1 {Q M J' : ℕ} {α s : ℝ} {ℓ : ℕ}
    (hM : 1 ≤ M) (hQ1 : 1 ≤ Q) (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α) (hJ' : 2 ≤ J')
    (C : OuterCodebook Q M J')
    (hsum_ge : ((M : ℝ) * J') / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ) ≤
      ∑ i : Fin J', ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ))
    (hcase1 : (2 : ℝ) ^ ℓ < (M : ℝ) ^ (1 - (s + α) / 2)) :
    ∃ i j : Fin J', i ≠ j ∧
      ((M : ℝ) ^ (1 + (s - α) / 2) * (J' : ℝ)) / ((Real.logb 2 M + 1) ^ 2 * ((J' : ℝ) - 1)) -
          (M : ℝ) / ((J' : ℝ) - 1) ≤
        (codewordInterCard (C i) (C j) : ℝ) := by
  let S : ℝ := ∑ i : Fin J', ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMα_pos : (0 : ℝ) < (M : ℝ) ^ α := (by positivity : (0 : ℝ) < Q).trans_le hQ
  have hlog_pos : 0 < Real.logb 2 (M : ℝ) + 1 := by linarith [logb_two_nonneg hM]
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hJ1_pos : (0 : ℝ) < (J' : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J' : ℝ) := by exact_mod_cast hJ'
    linarith
  have hcs : S ^ 2 / (M : ℝ) ^ α ≤
      ∑ x : Fin Q, (∑ i : Fin J', (codewordBitVec (C i) ℓ x : ℝ)) ^ 2 := by
    have hcheb : (∑ x : Fin Q, ∑ i : Fin J', (codewordBitVec (C i) ℓ x : ℝ)) ^ 2 ≤
        (Q : ℝ) * ∑ x : Fin Q, (∑ i : Fin J', (codewordBitVec (C i) ℓ x : ℝ)) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin Q)))
        (f := fun x : Fin Q ↦ ∑ i : Fin J', (codewordBitVec (C i) ℓ x : ℝ))
    have hnn : 0 ≤ ∑ x : Fin Q, (∑ i : Fin J', (codewordBitVec (C i) ℓ x : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [div_le_iff₀ hMα_pos,
      show S = ∑ x, ∑ i, (codewordBitVec (C i) ℓ x : ℝ) from Finset.sum_comm]
    exact hcheb.trans (by nlinarith)
  have hexpand : (∑ x : Fin Q, (∑ i : Fin J', (codewordBitVec (C i) ℓ x : ℝ)) ^ 2) =
      S + ∑ i : Fin J', ∑ j ∈ Finset.univ.erase i,
        ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ) * (codewordBitVec (C j) ℓ x : ℝ) := by
    rw [Finset.sum_congr rfl fun x _ ↦ sq_sum_bitVec_eq_diag_add_offDiag C ℓ x,
      Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hS_le : S ≤ ((M : ℝ) * J') / (2 : ℝ) ^ ℓ := by
    rw [le_div_iff₀ h2_pos, mul_comm]
    dsimp [S]
    exact_mod_cast two_pow_mul_sum_codewordBitVec_le C ℓ
  have hdiv_sq : ((M : ℝ) ^ (2 - α) * (J' : ℝ) ^ 2) /
      ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ) ^ 2 ≤ S ^ 2 / (M : ℝ) ^ α := by
    have hS_sq := pow_le_pow_left₀ (by positivity) hsum_ge 2
    have hrew : ((M : ℝ) ^ (2 - α) * (J' : ℝ) ^ 2) /
        ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ) ^ 2 =
        (((M : ℝ) * J') / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ)) ^ 2 / (M : ℝ) ^ α := by
      have hlog_ne : Real.logb 2 (M : ℝ) + 1 ≠ 0 := hlog_pos.ne'
      have hMα_ne : (M : ℝ) ^ α ≠ 0 := hMα_pos.ne'
      rw [Real.rpow_sub hM_pos, Real.rpow_two]
      field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right hS_sq hMα_pos.le
  let B0 : ℝ := ((M : ℝ) ^ (2 - α) * (J' : ℝ)) /
      (((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ) ^ 2 * ((J' : ℝ) - 1)) -
    (M : ℝ) / ((2 : ℝ) ^ ℓ * ((J' : ℝ) - 1))
  have hB0_mul : (J' : ℝ) * ((J' : ℝ) - 1) * B0 ≤
      ∑ i : Fin J', ∑ j ∈ Finset.univ.erase i,
        ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ) * (codewordBitVec (C j) ℓ x : ℝ) := by
    have heq : (J' : ℝ) * ((J' : ℝ) - 1) * B0 =
        ((M : ℝ) ^ (2 - α) * (J' : ℝ) ^ 2) / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ) ^ 2 -
          ((M : ℝ) * J') / (2 : ℝ) ^ ℓ := by
      have hJ_ne : (J' : ℝ) ≠ 0 := by positivity
      have hJ1_ne : (J' : ℝ) - 1 ≠ 0 := hJ1_pos.ne'
      dsimp [B0]; field_simp
    linarith [hcs, hexpand, hS_le, hdiv_sq]
  obtain ⟨i, j, hij, hpair⟩ := exists_offDiag_ge_of_sum_ge hJ' _ hB0_mul
  refine ⟨i, j, hij, ?_⟩
  have hrpow_le : (M : ℝ) ^ (1 + (s - α) / 2) ≤ (M : ℝ) ^ (2 - α) / (2 : ℝ) ^ ℓ := by
    rw [show 1 + (s - α) / 2 = (2 - α) - (1 - (s + α) / 2) by ring, Real.rpow_sub hM_pos]
    exact div_le_div_of_nonneg_left (by positivity) h2_pos hcase1.le
  have hstep1 : ((M : ℝ) ^ (1 + (s - α) / 2) * (J' : ℝ)) /
        ((Real.logb 2 (M : ℝ) + 1) ^ 2 * ((J' : ℝ) - 1)) -
      (M : ℝ) / ((J' : ℝ) - 1) ≤ (2 : ℝ) ^ ℓ * B0 := by
    have hmul_2l : (2 : ℝ) ^ ℓ * B0 =
        (((M : ℝ) ^ (2 - α) / (2 : ℝ) ^ ℓ) * (J' : ℝ)) /
          ((Real.logb 2 (M : ℝ) + 1) ^ 2 * ((J' : ℝ) - 1)) - (M : ℝ) / ((J' : ℝ) - 1) := by
      have hJ1_ne : (J' : ℝ) - 1 ≠ 0 := hJ1_pos.ne'
      have hlog_ne : Real.logb 2 (M : ℝ) + 1 ≠ 0 := hlog_pos.ne'
      dsimp [B0]; field_simp
    rw [hmul_2l]
    exact sub_le_sub_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrpow_le (by positivity)) (by positivity)) _
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hpair h2_pos.le).trans
    (two_pow_mul_inner_bitVec_le_interCard (C i) (C j) ℓ))

end Case1

/-! ### 3. High-Multiplicity Subset Counting and Binomial Collision Bound -/

section Case2

/-- High-multiplicity support `B_i` of `A : OuterCodeword Q M` at bit level `ℓ`: the set of
molecules `x : Fin Q` occurring at least `2 ^ ℓ` times in `A`. -/
def highMultSupport {Q M : ℕ} (A : OuterCodeword Q M) (ℓ : ℕ) : Finset (Fin Q) :=
  Finset.univ.filter fun x ↦ 2 ^ ℓ ≤ A.1.count x

/-- Definitional unfolding of `highMultSupport`. -/
theorem highMultSupport_def {Q M : ℕ} (A : OuterCodeword Q M) (ℓ : ℕ) :
    highMultSupport A ℓ = Finset.univ.filter fun x ↦ 2 ^ ℓ ≤ A.1.count x := by rfl

/-- Membership characterization for `highMultSupport`. -/
@[simp, grind =]
theorem mem_highMultSupport_iff {Q M : ℕ} (A : OuterCodeword Q M) (ℓ : ℕ) (x : Fin Q) :
    x ∈ highMultSupport A ℓ ↔ 2 ^ ℓ ≤ A.1.count x := by
  rw [highMultSupport_def]; simp

/-- The `ℓ_1` norm of `codewordBitVec A ℓ` is at most `(highMultSupport A ℓ).card`. -/
theorem sum_codewordBitVec_le_card_highMultSupport {Q M : ℕ}
    (A : OuterCodeword Q M) (ℓ : ℕ) :
    ∑ x : Fin Q, codewordBitVec A ℓ x ≤ (highMultSupport A ℓ).card := by
  rw [Finset.card_eq_sum_ones, highMultSupport_def, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [codewordBitVec_apply]
  split_ifs with hbit hle
  · exact le_rfl
  · exact absurd (two_pow_le_of_testBit hbit) hle
  · exact Nat.zero_le _
  · exact le_rfl

/-- Lower bound on the sum of `(highMultSupport (C i) ℓ).card` inherited from a bit-level `ℓ_1`
lower bound. -/
theorem sum_card_highMultSupport_ge {Q M J' : ℕ} {ℓ : ℕ} {C : OuterCodebook Q M J'}
    (hsum_ge : ((M : ℝ) * J') / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ) ≤
      ∑ i : Fin J', ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ)) :
    ((M : ℝ) * J') / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ) ≤
      ∑ i : Fin J', ((highMultSupport (C i) ℓ).card : ℝ) :=
  hsum_ge.trans (by exact_mod_cast Finset.sum_le_sum fun i _ ↦
    sum_codewordBitVec_le_card_highMultSupport (C i) ℓ)

private lemma sub_add_one_le_choose (b : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (b : ℤ) - (k : ℤ) + 1 ≤ (b.choose k : ℤ) := by
  by_cases hbk : b < k
  · exact (by omega : (b : ℤ) - (k : ℤ) + 1 ≤ 0).trans (Nat.cast_nonneg _)
  · let A₀ : Finset ℕ := Finset.range (k - 1)
    let R : Finset ℕ := Finset.Ico (k - 1) b
    have hmap : ∀ x ∈ R, insert x A₀ ∈ (Finset.range b).powersetCard k := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hx
      have hx_not : x ∉ A₀ := by simp [A₀, hx1]
      rw [Finset.mem_powersetCard]
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hy with rfl | hyA
        · exact Finset.mem_range.mpr hx2
        · exact Finset.mem_range.mpr ((Finset.mem_range.mp hyA).trans_le (by omega))
      · rw [Finset.card_insert_of_notMem hx_not, Finset.card_range]; omega
    have hinj : Set.InjOn (fun x ↦ insert x A₀) (R : Set ℕ) := by
      intro x hx y _ hxy
      have hx_not : x ∉ A₀ := by simp [A₀, (Finset.mem_Ico.mp hx).1]
      have hx_in : x ∈ insert y A₀ := by
        have hself : x ∈ (fun z ↦ insert z A₀) x := Finset.mem_insert_self x A₀
        rwa [hxy] at hself
      rcases Finset.mem_insert.mp hx_in with rfl | hxA
      · rfl
      · exact absurd hxA hx_not
    have hle := Finset.card_le_card_of_injOn (fun x ↦ insert x A₀) hmap hinj
    rw [Finset.card_powersetCard, Finset.card_range, Nat.card_Ico] at hle
    omega

private lemma choose_le_pow_div_two (q : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (q.choose k : ℝ) ≤ (q : ℝ) ^ k / 2 := by
  have hfact : 2 ≤ k.factorial := by simpa using Nat.factorial_le hk
  have hnat : 2 * q.choose k ≤ q ^ k :=
    (Nat.mul_le_mul_right _ hfact).trans
      ((Nat.descFactorial_eq_factorial_mul_choose q k).symm ▸ Nat.descFactorial_le_pow q k)
  have hreal : (2 : ℝ) * (q.choose k : ℝ) ≤ (q : ℝ) ^ k := by exact_mod_cast hnat
  linarith

private lemma exists_pair_highMultSupport_inter_ge_one {Q M J' : ℕ} {α : ℝ} {ℓ : ℕ}
    (hM : 1 ≤ M) (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α)
    (hJ1 : (M : ℝ) ^ α * (Real.logb 2 M + 1) < (J' : ℝ))
    (h2l : 2 ^ ℓ ≤ M) {C : OuterCodebook Q M J'}
    (hsum_B : ((M : ℝ) * J') / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ) ≤
      ∑ i : Fin J', ((highMultSupport (C i) ℓ).card : ℝ)) :
    ∃ i j : Fin J', i ≠ j ∧
      1 ≤ (highMultSupport (C i) ℓ ∩ highMultSupport (C j) ℓ).card := by
  let B : Fin J' → Finset (Fin Q) := fun i ↦ highMultSupport (C i) ℓ
  have hlog_pos : 0 < Real.logb 2 (M : ℝ) + 1 := by linarith [logb_two_nonneg hM]
  have h2l_real : (2 : ℝ) ^ ℓ ≤ (M : ℝ) := by exact_mod_cast h2l
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsum_gt : ((Finset.univ.biUnion B).card : ℝ) < ∑ i : Fin J', ((B i).card : ℝ) := by
    have hbi_le : ((Finset.univ.biUnion B).card : ℝ) ≤ (Q : ℝ) := by
      exact_mod_cast (by simpa using Finset.card_le_univ (Finset.univ.biUnion B) :
        (Finset.univ.biUnion B).card ≤ Q)
    have hdiv_le : (J' : ℝ) / (Real.logb 2 (M : ℝ) + 1) ≤
        ((M : ℝ) * J') / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ) := by
      rw [show (J' : ℝ) / (Real.logb 2 (M : ℝ) + 1) =
        ((M : ℝ) * J') / ((Real.logb 2 (M : ℝ) + 1) * (M : ℝ)) by field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left h2l_real hlog_pos.le)
    exact (hbi_le.trans hQ).trans_lt (((lt_div_iff₀ hlog_pos).mpr hJ1).trans_le
      (hdiv_le.trans hsum_B))
  by_contra! hdisj
  have hpair : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin J')) B := by
    intro i _ j _ hij
    exact Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (hdisj i j hij)))
  have heq : ((Finset.univ.biUnion B).card : ℝ) = ∑ i : Fin J', ((B i).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion hpair
  linarith

private lemma exists_pair_highMultSupport_inter_ge_of_two_le {Q M J' : ℕ} {α s : ℝ} {ℓ : ℕ}
    (hM : 2 ≤ M) (hα : α ∈ Set.Ioo 1 2) (hs : s ∈ Set.Ioc 0 (2 - α))
    (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α) (hJ2 : (2 : ℝ) ^ ((M : ℝ) ^ s) / 2 < (J' : ℝ))
    (hcase2 : (M : ℝ) ^ (1 - (s + α) / 2) ≤ (2 : ℝ) ^ ℓ) {C : OuterCodebook Q M J'}
    (hsum_B : ((M : ℝ) * J') / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ) ≤
      ∑ i : Fin J', ((highMultSupport (C i) ℓ).card : ℝ))
    (hK2 : 2 ≤ ⌈(1 / (2 * α)) *
      ((M : ℝ) ^ (1 + (s - α) / 2) / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ))⌉₊) :
    ∃ i j : Fin J', i ≠ j ∧
      ⌈(1 / (2 * α)) *
        ((M : ℝ) ^ (1 + (s - α) / 2) / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ))⌉₊ ≤
          (highMultSupport (C i) ℓ ∩ highMultSupport (C j) ℓ).card := by
  let B : Fin J' → Finset (Fin Q) := fun i ↦ highMultSupport (C i) ℓ
  let κ : ℝ := (1 / (2 * α)) *
    ((M : ℝ) ^ (1 + (s - α) / 2) / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ))
  let K' : ℕ := ⌈κ⌉₊
  change 2 ≤ K' at hK2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hα_pos : 0 < α := by linarith [hα.1]
  have hlog_ge_one : 1 ≤ Real.logb 2 (M : ℝ) := one_le_logb_two hM
  have hlog_pos : 0 < Real.logb 2 (M : ℝ) := by linarith
  have hlog1_pos : 0 < Real.logb 2 (M : ℝ) + 1 := by linarith
  have hκ_pos : 0 < κ := by positivity
  have h1_lt_κ : 1 < κ := by
    by_contra hle
    have hceil_le : K' ≤ 1 := Nat.ceil_le.mpr (by simpa using not_lt.mp hle)
    omega
  have hK_le_frac : (K' : ℝ) ≤
      (1 / α) * ((M : ℝ) ^ (1 + (s - α) / 2) / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ)) := by
    have hlt : (K' : ℝ) < κ + 1 := Nat.ceil_lt_add_one hκ_pos.le
    have h2κ : 2 * κ = (1 / α) *
        ((M : ℝ) ^ (1 + (s - α) / 2) / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ)) := by
      dsimp [κ]; ring
    linarith
  have hK_le_M_div : (K' : ℝ) ≤ (M : ℝ) / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ) := by
    have hrpow_ge_one : 1 ≤ (M : ℝ) ^ ((α - s) / 2) :=
      Real.one_le_rpow hM_one (by linarith [hα.1, hs.2])
    have hKα_le : (K' : ℝ) * α ≤
        (M : ℝ) ^ (1 + (s - α) / 2) / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ) :=
      (mul_le_mul_of_nonneg_right hK_le_frac hα_pos.le).trans_eq (by field_simp)
    have hM_split : (M : ℝ) ^ (1 + (s - α) / 2) * (M : ℝ) ^ ((α - s) / 2) = (M : ℝ) := by
      rw [← Real.rpow_add hM_pos, show (1 + (s - α) / 2) + (α - s) / 2 = 1 by ring, Real.rpow_one]
    calc
      (K' : ℝ) ≤ (K' : ℝ) * α * 1 := by nlinarith [hα.1, (Nat.cast_nonneg K' : (0 : ℝ) ≤ K')]
      _ ≤ (K' : ℝ) * α * (M : ℝ) ^ ((α - s) / 2) :=
          mul_le_mul_of_nonneg_left hrpow_ge_one (by positivity)
      _ ≤ ((M : ℝ) ^ (1 + (s - α) / 2) / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ)) *
            (M : ℝ) ^ ((α - s) / 2) :=
          mul_le_mul_of_nonneg_right hKα_le (by positivity)
      _ = (M : ℝ) / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ) := by
          rw [div_mul_eq_mul_div, hM_split]
  have hJ_le_sum_choose : J' ≤ ∑ i : Fin J', (B i).card.choose K' := by
    have hJK_real : (J' : ℝ) * (K' : ℝ) ≤ ∑ i : Fin J', ((B i).card : ℝ) :=
      ((mul_le_mul_of_nonneg_left hK_le_M_div (by positivity)).trans_eq (by ring)).trans hsum_B
    have hJK_z : (J' : ℤ) * (K' : ℤ) ≤ ∑ i : Fin J', ((B i).card : ℤ) := by
      exact_mod_cast hJK_real
    have hz1 : (J' : ℤ) ≤ ∑ i : Fin J', (((B i).card : ℤ) - (K' : ℤ) + 1) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    exact_mod_cast hz1.trans (Finset.sum_le_sum fun i _ ↦ sub_add_one_le_choose _ (by omega))
  by_contra! hinter_lt
  let P : Fin J' → Finset (Finset (Fin Q)) := fun i ↦ (B i).powersetCard K'
  have hP_disj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin J')) P := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun S hSi hSj ↦ ?_
    obtain ⟨hSBi, hScard⟩ := Finset.mem_powersetCard.mp hSi
    exact (hinter_lt i j hij).not_ge (hScard.symm.trans_le (Finset.card_le_card
      (Finset.subset_inter hSBi (Finset.mem_powersetCard.mp hSj).1)))
  have hJ_le_Qchoose : J' ≤ Q.choose K' := by
    refine hJ_le_sum_choose.trans ?_
    have hsub : Finset.univ.biUnion P ⊆ (Finset.univ : Finset (Fin Q)).powersetCard K' := by
      intro S hS
      rcases Finset.mem_biUnion.mp hS with ⟨i, _, hSi⟩
      exact Finset.powersetCard_mono (Finset.subset_univ _) hSi
    calc
      (∑ i : Fin J', (B i).card.choose K') = (Finset.univ.biUnion P).card := by
        rw [Finset.card_biUnion hP_disj]; simp [P, Finset.card_powersetCard]
      _ ≤ Q.choose K' := (Finset.card_le_card hsub).trans_eq (by simp [Finset.card_powersetCard])
  have hK_mul_le_Ms : (K' : ℝ) * α * Real.logb 2 (M : ℝ) ≤ (M : ℝ) ^ s := by
    have hrpow_div : (M : ℝ) ^ (1 + (s - α) / 2) / (2 : ℝ) ^ ℓ ≤ (M : ℝ) ^ s := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hcase2).trans_eq ?_
      rw [← Real.rpow_sub hM_pos, show (1 + (s - α) / 2) - (1 - (s + α) / 2) = s by ring]
    have hK_le_Ms_div : (K' : ℝ) ≤ (M : ℝ) ^ s / (α * Real.logb 2 (M : ℝ)) := by
      calc
        (K' : ℝ) ≤ ((M : ℝ) ^ (1 + (s - α) / 2) / (2 : ℝ) ^ ℓ) /
            (α * (Real.logb 2 (M : ℝ) + 1)) := by
              have hα_ne : α ≠ 0 := hα_pos.ne'
              have hlog1_ne : Real.logb 2 (M : ℝ) + 1 ≠ 0 := hlog1_pos.ne'
              exact hK_le_frac.trans_eq (by field_simp)
        _ ≤ (M : ℝ) ^ s / (α * (Real.logb 2 (M : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hrpow_div (by positivity)
        _ ≤ (M : ℝ) ^ s / (α * Real.logb 2 (M : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left (by linarith) hα_pos.le)
    exact ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_right hK_le_Ms_div
      (by positivity))).trans_eq (div_mul_cancel₀ _ (by positivity))
  have hQpow_le : (Q : ℝ) ^ K' ≤ (2 : ℝ) ^ ((M : ℝ) ^ s) := by
    calc
      (Q : ℝ) ^ K' ≤ ((M : ℝ) ^ α) ^ K' := pow_le_pow_left₀ (by positivity) hQ K'
      _ = (M : ℝ) ^ (α * (K' : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      _ = ((2 : ℝ) ^ Real.logb 2 (M : ℝ)) ^ (α * (K' : ℝ)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hM_pos]
      _ = (2 : ℝ) ^ ((K' : ℝ) * α * Real.logb 2 (M : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]; ring_nf
      _ ≤ (2 : ℝ) ^ ((M : ℝ) ^ s) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hK_mul_le_Ms
  have hJ_real : (J' : ℝ) ≤ (Q.choose K' : ℝ) := by exact_mod_cast hJ_le_Qchoose
  linarith [choose_le_pow_div_two Q hK2]

/-- High-multiplicity subset intersection bound: when `(M : ℝ) ^ (1 - (s + α) / 2) ≤ (2 : ℝ) ^ ℓ`,
`2 ^ ℓ ≤ M`, `(M : ℝ) ^ α * (Real.logb 2 M + 1) < J'`, and `(2 : ℝ) ^ ((M : ℝ) ^ s) / 2 < J'`,
there exist distinct codewords `C i`, `C j` whose `highMultSupport` sets share at least
`⌈(1 / (2 * α)) * (M ^ (1 + (s - α) / 2) / ((Real.logb 2 M + 1) * 2 ^ ℓ))⌉₊` elements. -/
theorem exists_pair_highMultSupport_inter_ge {Q M J' : ℕ} {α s : ℝ} {ℓ : ℕ}
    (hM : 2 ≤ M) (hα : α ∈ Set.Ioo 1 2) (hs : s ∈ Set.Ioc 0 (2 - α))
    (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α)
    (hJ1 : (M : ℝ) ^ α * (Real.logb 2 M + 1) < (J' : ℝ))
    (hJ2 : (2 : ℝ) ^ ((M : ℝ) ^ s) / 2 < (J' : ℝ))
    {C : OuterCodebook Q M J'} (h2l : 2 ^ ℓ ≤ M)
    (hsum_ge : ((M : ℝ) * J') / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ) ≤
      ∑ i : Fin J', ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ))
    (hcase2 : (M : ℝ) ^ (1 - (s + α) / 2) ≤ (2 : ℝ) ^ ℓ) :
    ∃ i j : Fin J', i ≠ j ∧
      ⌈(1 / (2 * α)) *
        ((M : ℝ) ^ (1 + (s - α) / 2) / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ))⌉₊ ≤
          (highMultSupport (C i) ℓ ∩ highMultSupport (C j) ℓ).card := by
  have hsum_B := sum_card_highMultSupport_ge hsum_ge
  let κ : ℝ := (1 / (2 * α)) *
    ((M : ℝ) ^ (1 + (s - α) / 2) / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ))
  have hα_pos : 0 < α := by linarith [hα.1]
  have hlog1_pos : 0 < Real.logb 2 (M : ℝ) + 1 := by linarith [one_le_logb_two hM]
  have hK_pos : 1 ≤ ⌈κ⌉₊ := Nat.ceil_pos.mpr (by positivity)
  rcases eq_or_lt_of_le hK_pos with hK1 | hK2
  · obtain ⟨i, j, hij, h1⟩ :=
      exists_pair_highMultSupport_inter_ge_one (by omega) hQ hJ1 h2l hsum_B
    exact ⟨i, j, hij, hK1 ▸ h1⟩
  · exact exists_pair_highMultSupport_inter_ge_of_two_le hM hα hs hQ hJ2 hcase2 hsum_B hK2

/-- High-bit-level collision bound: under the hypotheses of
`exists_pair_highMultSupport_inter_ge`, some distinct pair `(i, j)` satisfies
`(1 / (2 * α)) * (M ^ (1 + (s - α) / 2) / (Real.logb 2 M + 1)) ≤
  codewordInterCard (C i) (C j)`. -/
theorem exists_pair_codewordInterCard_ge_case2 {Q M J' : ℕ} {α s : ℝ} {ℓ : ℕ}
    (hM : 2 ≤ M) (hα : α ∈ Set.Ioo 1 2) (hs : s ∈ Set.Ioc 0 (2 - α))
    (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α)
    (hJ1 : (M : ℝ) ^ α * (Real.logb 2 M + 1) < (J' : ℝ))
    (hJ2 : (2 : ℝ) ^ ((M : ℝ) ^ s) / 2 < (J' : ℝ))
    {C : OuterCodebook Q M J'} (h2l : 2 ^ ℓ ≤ M)
    (hsum_ge : ((M : ℝ) * J') / ((Real.logb 2 M + 1) * (2 : ℝ) ^ ℓ) ≤
      ∑ i : Fin J', ∑ x : Fin Q, (codewordBitVec (C i) ℓ x : ℝ))
    (hcase2 : (M : ℝ) ^ (1 - (s + α) / 2) ≤ (2 : ℝ) ^ ℓ) :
    ∃ i j : Fin J', i ≠ j ∧
      (1 / (2 * α)) * ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 M + 1)) ≤
        (codewordInterCard (C i) (C j) : ℝ) := by
  obtain ⟨i, j, hij, hcard⟩ :=
    exists_pair_highMultSupport_inter_ge hM hα hs hQ hJ1 hJ2 h2l hsum_ge hcase2
  refine ⟨i, j, hij, ?_⟩
  let κ : ℝ := (1 / (2 * α)) *
    ((M : ℝ) ^ (1 + (s - α) / 2) / ((Real.logb 2 (M : ℝ) + 1) * (2 : ℝ) ^ ℓ))
  have hinter_nat : 2 ^ ℓ * (highMultSupport (C i) ℓ ∩ highMultSupport (C j) ℓ).card ≤
      codewordInterCard (C i) (C j) := by
    rw [codewordInterCard_eq_sum_min_count]
    calc
      2 ^ ℓ * (highMultSupport (C i) ℓ ∩ highMultSupport (C j) ℓ).card
        = ∑ _x ∈ highMultSupport (C i) ℓ ∩ highMultSupport (C j) ℓ, 2 ^ ℓ := by
            simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ highMultSupport (C i) ℓ ∩ highMultSupport (C j) ℓ,
            min ((C i).1.count x) ((C j).1.count x) :=
            Finset.sum_le_sum fun x hx ↦ le_min
              ((mem_highMultSupport_iff _ _ _).mp (Finset.mem_inter.mp hx).1)
              ((mem_highMultSupport_iff _ _ _).mp (Finset.mem_inter.mp hx).2)
      _ ≤ ∑ x : Fin Q, min ((C i).1.count x) ((C j).1.count x) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  have hcard_real : (⌈κ⌉₊ : ℝ) ≤
      ((highMultSupport (C i) ℓ ∩ highMultSupport (C j) ℓ).card : ℝ) :=
    Nat.cast_le.mpr hcard
  calc
    (1 / (2 * α)) * ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 (M : ℝ) + 1))
      = (2 : ℝ) ^ ℓ * κ := by dsimp [κ]; field_simp
    _ ≤ (2 : ℝ) ^ ℓ * ((highMultSupport (C i) ℓ ∩ highMultSupport (C j) ℓ).card : ℝ) :=
        mul_le_mul_of_nonneg_left ((Nat.le_ceil κ).trans hcard_real) (by positivity)
    _ ≤ (codewordInterCard (C i) (C j) : ℝ) := by exact_mod_cast hinter_nat

end Case2

/-! ### 4. Multiset Codebook Separation Lower Bounds (`K_2`) -/

section SeparationBounds

private lemma four_lt_J_div_two {M J : ℕ} {α : ℝ} (hM : 2 ≤ M) (hα : 1 < α)
    (hJ1 : (M : ℝ) ^ α * (Real.logb 2 M + 1) < ((J / 2 : ℕ) : ℝ)) :
    4 < J / 2 := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMα : (2 : ℝ) ≤ (M : ℝ) ^ α :=
    ((Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow (by positivity) hM2 zero_le_one)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hα.le)
  have hlog : 2 ≤ Real.logb 2 (M : ℝ) + 1 := by linarith [one_le_logb_two hM]
  have h4 : (4 : ℝ) < ((J / 2 : ℕ) : ℝ) := by nlinarith
  exact_mod_cast h4

/-- Strengthened non-asymptotic lower bound on `separationK2 Q M J` retaining the
`(J' / (J' - 1))` averaging factor in the low-bit-level term (`J' = J / 2`). -/
theorem separationK2_ge_min_subexponential_strong {Q M J : ℕ} {α s : ℝ}
    (hM : 2 ≤ M) (hα : α ∈ Set.Ioo 1 2) (hs : s ∈ Set.Ioc 0 (2 - α))
    (hQ1 : 1 ≤ Q) (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α)
    (hJ1 : (M : ℝ) ^ α * (Real.logb 2 M + 1) < ((J / 2 : ℕ) : ℝ))
    (hJ2 : (2 : ℝ) ^ ((M : ℝ) ^ s) / 2 < ((J / 2 : ℕ) : ℝ)) :
    min (((M : ℝ) ^ (1 + (s - α) / 2) * ((J / 2 : ℕ) : ℝ)) /
            ((Real.logb 2 M + 1) ^ 2 * (((J / 2 : ℕ) : ℝ) - 1)) -
          (M : ℝ) / (((J / 2 : ℕ) : ℝ) - 1))
        ((1 / (2 * α)) * ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 M + 1))) ≤
      (separationK2 Q M J : ℝ) := by
  have h4 := four_lt_J_div_two hM hα.1 hJ1
  rw [← Nat.ceil_le]
  refine le_separationK2_of_forall (by omega : 0 < Q) fun C ↦ ?_
  obtain ⟨ℓ, _, h2l, hsum_ge⟩ := exists_bit_level_sum_ge (by omega : 1 ≤ M) C
  by_cases hcase : (2 : ℝ) ^ ℓ < (M : ℝ) ^ (1 - (s + α) / 2)
  · obtain ⟨i, j, hij, hge⟩ :=
      exists_pair_codewordInterCard_ge_case1 (by omega) hQ1 hQ (by omega) C hsum_ge hcase
    exact ⟨i, j, hij, Nat.ceil_le.mpr ((min_le_left _ _).trans hge)⟩
  · obtain ⟨i, j, hij, hge⟩ :=
      exists_pair_codewordInterCard_ge_case2 hM hα hs hQ hJ1 hJ2 h2l hsum_ge (not_lt.mp hcase)
    exact ⟨i, j, hij, Nat.ceil_le.mpr ((min_le_right _ _).trans hge)⟩

/-- Non-asymptotic lower bound on `separationK2 Q M J` in the sub-exponential low-rate regime when
multisets are allowed (`2 ≤ M`, `α ∈ (1, 2)`, `s ∈ (0, 2 - α]`). -/
theorem separationK2_ge_min_subexponential {Q M J : ℕ} {α s : ℝ}
    (hM : 2 ≤ M) (hα : α ∈ Set.Ioo 1 2) (hs : s ∈ Set.Ioc 0 (2 - α))
    (hQ1 : 1 ≤ Q) (hQ : (Q : ℝ) ≤ (M : ℝ) ^ α)
    (hJ1 : (M : ℝ) ^ α * (Real.logb 2 M + 1) < ((J / 2 : ℕ) : ℝ))
    (hJ2 : (2 : ℝ) ^ ((M : ℝ) ^ s) / 2 < ((J / 2 : ℕ) : ℝ)) :
    min ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 M + 1) ^ 2 -
          (M : ℝ) / (((J / 2 : ℕ) : ℝ) - 1))
        ((1 / (2 * α)) * ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 M + 1))) ≤
      (separationK2 Q M J : ℝ) := by
  refine (min_le_min_right _ ?_).trans
    (separationK2_ge_min_subexponential_strong hM hα hs hQ1 hQ hJ1 hJ2)
  have h4 : (4 : ℝ) < ((J / 2 : ℕ) : ℝ) := by exact_mod_cast four_lt_J_div_two hM hα.1 hJ1
  have hratio : 1 ≤ ((J / 2 : ℕ) : ℝ) / (((J / 2 : ℕ) : ℝ) - 1) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hratio
    (by positivity : 0 ≤ (M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 (M : ℝ) + 1) ^ 2)
  rw [mul_one, div_mul_div_comm] at hmul
  linarith

private lemma div_pow_le_exp {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x / n) ^ n ≤ Real.exp x := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc
    (x / n) ^ n ≤ (Real.exp (x / n)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / n)]) n
    _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; field_simp

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have hsq : ((3 : ℝ) / 2) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((1 : ℝ) / 2)]) 2
  rw [← Real.exp_nat_mul] at hsq
  have hexp1 : (2 : ℝ) < Real.exp 1 := by norm_num at hsq; linarith
  exact (Real.log_lt_log (by positivity) hexp1).trans_eq (Real.log_exp 1)

private lemma logb_two_add_one_le_mul_self {M : ℕ} (hM : 2 ≤ M) :
    Real.logb 2 (M : ℝ) + 1 ≤ (2 / Real.log 2) * (M : ℝ) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 : Real.logb 2 (M : ℝ) ≤ (M : ℝ) / Real.log 2 :=
    div_le_div_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < M)]) hlog2_pos.le
  have h2 : (1 : ℝ) ≤ (M : ℝ) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (by linarith [log_two_lt_one])
  linarith [
    show (M : ℝ) / Real.log 2 + (M : ℝ) / Real.log 2 = (2 / Real.log 2) * (M : ℝ) by ring]

private lemma eventually_exp_rpow_growth {α s : ℝ}
    (hα : α ∈ Set.Ioo 1 2) (hs : s ∈ Set.Ioc 0 (2 - α)) :
    ∀ᶠ M : ℕ in atTop,
      2 ≤ M ∧
      2 * (M : ℝ) ^ α * (Real.logb 2 M + 1) < (⌊Real.exp ((M : ℝ) ^ s)⌋₊ : ℝ) ∧
      (M : ℝ) ^ α * (Real.logb 2 M + 1) < ((⌊Real.exp ((M : ℝ) ^ s)⌋₊ / 2 : ℕ) : ℝ) ∧
      (2 : ℝ) ^ ((M : ℝ) ^ s) / 2 < ((⌊Real.exp ((M : ℝ) ^ s)⌋₊ / 2 : ℕ) : ℝ) ∧
      2 * (M : ℝ) ^ ((α - s) / 2) * (Real.logb 2 M + 1) ^ 2 + 2 ≤
        ((⌊Real.exp ((M : ℝ) ^ s)⌋₊ / 2 : ℕ) : ℝ) := by
  let n : ℕ := ⌈4 / s⌉₊ + 1
  have hs_pos : 0 < s := hs.1
  have hns_ge_4 : 4 ≤ (n : ℝ) * s := ((div_lt_iff₀ hs_pos).mp
    (by dsimp [n]; push_cast; linarith [Nat.le_ceil (4 / s)] : 4 / s < (n : ℝ))).le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1_sub_log2 : 0 < 1 - Real.log 2 := sub_pos.mpr log_two_lt_one
  let cA : ℝ := 2 / Real.log 2
  let cB : ℝ := 4 / (Real.log 2) ^ 2
  let Cpoly : ℝ := (2 * cA + 4 * cB + 10) * (n : ℝ) ^ n
  rw [Filter.eventually_atTop]
  refine ⟨max (⌈Cpoly⌉₊ + 2) (⌈(4 / (1 - Real.log 2)) ^ (1 / s)⌉₊ + 2), fun M hM_max ↦ ?_⟩
  have hM_ge1 : ⌈Cpoly⌉₊ + 2 ≤ M := (le_max_left _ _).trans hM_max
  have hM_ge2 : ⌈(4 / (1 - Real.log 2)) ^ (1 / s)⌉₊ + 2 ≤ M := (le_max_right _ _).trans hM_max
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  have hM_gt_C : Cpoly < (M : ℝ) := by
    have hcast : (⌈Cpoly⌉₊ : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast hM_ge1
    linarith [Nat.le_ceil Cpoly]
  let y : ℝ := Real.exp ((M : ℝ) ^ s)
  have hy_lb_M4 : (M : ℝ) ^ (4 : ℕ) / (n : ℝ) ^ n ≤ y := by
    calc
      (M : ℝ) ^ (4 : ℕ) / (n : ℝ) ^ n = (M : ℝ) ^ (4 : ℝ) / (n : ℝ) ^ n := by norm_cast
      _ ≤ (M : ℝ) ^ ((n : ℝ) * s) / (n : ℝ) ^ n :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hM_one hns_ge_4)
            (by positivity)
      _ = (((M : ℝ) ^ s) / n) ^ n := by
          rw [div_pow, ← Real.rpow_natCast ((M : ℝ) ^ s) n, ← Real.rpow_mul hM_pos.le, mul_comm]
      _ ≤ y := div_pow_le_exp (by positivity) (by omega)
  have hlogb_ub : Real.logb 2 (M : ℝ) + 1 ≤ cA * (M : ℝ) := logb_two_add_one_le_mul_self hM2
  have hlog1_pos : 0 < Real.logb 2 (M : ℝ) + 1 := by linarith [one_le_logb_two hM2]
  have hM3_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (3 : ℕ) := one_le_pow₀ hM_one
  have hprodA : (M : ℝ) ^ α * (Real.logb 2 (M : ℝ) + 1) ≤ cA * (M : ℝ) ^ (3 : ℕ) := by
    have hMα : (M : ℝ) ^ α ≤ (M : ℝ) ^ (2 : ℕ) :=
      (Real.rpow_le_rpow_of_exponent_le hM_one hα.2.le).trans_eq (by norm_cast)
    exact (mul_le_mul hMα hlogb_ub hlog1_pos.le (by positivity)).trans_eq (by ring)
  have hprodB : (M : ℝ) ^ ((α - s) / 2) * (Real.logb 2 (M : ℝ) + 1) ^ 2 ≤
      cB * (M : ℝ) ^ (3 : ℕ) := by
    have hMαs : (M : ℝ) ^ ((α - s) / 2) ≤ (M : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hM_one (by linarith [hα.2, hs.1])).trans_eq
        (Real.rpow_one _)
    have hsq : (Real.logb 2 (M : ℝ) + 1) ^ 2 ≤ cB * (M : ℝ) ^ (2 : ℕ) :=
      (pow_le_pow_left₀ hlog1_pos.le hlogb_ub 2).trans_eq (by dsimp [cA, cB]; ring)
    exact (mul_le_mul hMαs hsq (by positivity) hM_pos.le).trans_eq (by ring)
  have hy_gt_poly : 2 * (cA * (M : ℝ) ^ (3 : ℕ)) + 4 * (cB * (M : ℝ) ^ (3 : ℕ)) +
      10 * (M : ℝ) ^ (3 : ℕ) < y := by
    have hmul : Cpoly * (M : ℝ) ^ (3 : ℕ) < (M : ℝ) ^ (4 : ℕ) :=
      (mul_lt_mul_of_pos_right hM_gt_C (by positivity)).trans_eq (by ring)
    have hdiv : (2 * cA + 4 * cB + 10) * (M : ℝ) ^ (3 : ℕ) <
        (M : ℝ) ^ (4 : ℕ) / (n : ℝ) ^ n := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ n)]
      dsimp [Cpoly] at hmul; linarith
    exact (by ring : 2 * (cA * (M : ℝ) ^ (3 : ℕ)) + 4 * (cB * (M : ℝ) ^ (3 : ℕ)) +
      10 * (M : ℝ) ^ (3 : ℕ) = (2 * cA + 4 * cB + 10) * (M : ℝ) ^ (3 : ℕ)).trans_lt
      (hdiv.trans_le hy_lb_M4)
  let J : ℕ := ⌊y⌋₊
  have hy_sub1 : y - 1 < (J : ℝ) := Nat.sub_one_lt_floor y
  have hJdiv_lb : y / 2 - 1 < ((J / 2 : ℕ) : ℝ) := by
    have hdiv_nat : J ≤ 2 * (J / 2) + 1 := by omega
    have hdiv_real : (J : ℝ) ≤ 2 * ((J / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv_nat
    linarith
  have hcA_nn : 0 ≤ cA * (M : ℝ) ^ (3 : ℕ) := by dsimp [cA]; positivity
  have hcB_nn : 0 ≤ cB * (M : ℝ) ^ (3 : ℕ) := by dsimp [cB]; positivity
  have hMs_ge : 4 / (1 - Real.log 2) ≤ (M : ℝ) ^ s := by
    have hbase : (4 / (1 - Real.log 2)) ^ (1 / s) ≤ (M : ℝ) := by
      have hcast : (⌈(4 / (1 - Real.log 2)) ^ (1 / s)⌉₊ : ℝ) + 2 ≤ (M : ℝ) := by
        exact_mod_cast hM_ge2
      linarith [Nat.le_ceil ((4 / (1 - Real.log 2)) ^ (1 / s))]
    calc
      4 / (1 - Real.log 2) = ((4 / (1 - Real.log 2)) ^ (1 / s)) ^ s := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs_pos.ne', Real.rpow_one]
      _ ≤ (M : ℝ) ^ s := Real.rpow_le_rpow (by positivity) hbase hs_pos.le
  have h3 : (2 : ℝ) ^ ((M : ℝ) ^ s) / 2 < ((J / 2 : ℕ) : ℝ) := by
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) ^ s) :=
      Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by positivity)
    have hratio : 5 ≤ y / (2 : ℝ) ^ ((M : ℝ) ^ s) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_sub,
        show (M : ℝ) ^ s - Real.log 2 * (M : ℝ) ^ s = (M : ℝ) ^ s * (1 - Real.log 2) by ring]
      linarith [Real.add_one_le_exp ((M : ℝ) ^ s * (1 - Real.log 2)),
        (div_le_iff₀ h1_sub_log2).mp hMs_ge]
    have h5 := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((M : ℝ) ^ s))).mp hratio
    linarith
  exact ⟨hM2, by linarith, by linarith, h3, by linarith⟩

/-- Eventual lower bound on `separationK2 ⌊(M : ℝ) ^ α⌋₊ M ⌊Real.exp ((M : ℝ) ^ s)⌋₊` for
`α ∈ (1, 2)` and `s ∈ (0, 2 - α]` as `M → ∞`, establishing both the threshold inequality
`2 * M ^ α * (Real.logb 2 M + 1) < ⌊exp (M ^ s)⌋₊` and the two-branch minimum lower bound. -/
theorem eventually_separationK2_ge_min_exp_rpow {α s : ℝ}
    (hα : α ∈ Set.Ioo 1 2) (hs : s ∈ Set.Ioc 0 (2 - α)) :
    ∀ᶠ M : ℕ in atTop,
      2 * (M : ℝ) ^ α * (Real.logb 2 M + 1) < (⌊Real.exp ((M : ℝ) ^ s)⌋₊ : ℝ) ∧
      min ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 M + 1) ^ 2 -
            (M : ℝ) / ((⌊Real.exp ((M : ℝ) ^ s)⌋₊ : ℝ) / 2 - 1))
          ((1 / (2 * α)) * ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 M + 1))) ≤
        (separationK2 ⌊(M : ℝ) ^ α⌋₊ M ⌊Real.exp ((M : ℝ) ^ s)⌋₊ : ℝ) := by
  filter_upwards [eventually_exp_rpow_growth hα hs] with M ⟨hM2, hJ_gt, hJ1, hJ2, hJ_poly⟩
  refine ⟨hJ_gt, ?_⟩
  let Q : ℕ := ⌊(M : ℝ) ^ α⌋₊
  let J : ℕ := ⌊Real.exp ((M : ℝ) ^ s)⌋₊
  let J' : ℕ := J / 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  have hlog1_pos : 0 < Real.logb 2 (M : ℝ) + 1 := by linarith [one_le_logb_two hM2]
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hM_one (by linarith [hα.1]))
  have hQ_le : (Q : ℝ) ≤ (M : ℝ) ^ α := Nat.floor_le (by positivity)
  refine (min_le_min_right _ ?_).trans
    (separationK2_ge_min_subexponential_strong hM2 hα hs hQ1 hQ_le hJ1 hJ2)
  let X : ℝ := (M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 (M : ℝ) + 1) ^ 2
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have hJ'_ge2 : (2 : ℝ) ≤ (J' : ℝ) := by linarith [
    show (0 : ℝ) ≤ (M : ℝ) ^ ((α - s) / 2) * (Real.logb 2 (M : ℝ) + 1) ^ 2 by positivity]
  have hJhalf_le : (J : ℝ) / 2 - 1 ≤ (J' : ℝ) - 1 / 2 := by
    have hreal : (J : ℝ) ≤ 2 * (J' : ℝ) + 1 := by exact_mod_cast (by omega : J ≤ 2 * J' + 1)
    linarith
  have hJhalf_pos : 0 < (J : ℝ) / 2 - 1 := by
    have hreal : 2 * (J' : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.mul_div_le J 2
    linarith
  have hfrac_le : (M : ℝ) / ((J' : ℝ) - 1 / 2) ≤ (M : ℝ) / ((J : ℝ) / 2 - 1) :=
    div_le_div_of_nonneg_left hM_pos.le hJhalf_pos hJhalf_le
  have hMX : (M : ℝ) / X = (M : ℝ) ^ ((α - s) / 2) * (Real.logb 2 (M : ℝ) + 1) ^ 2 := by
    have hsplit : (M : ℝ) / (M : ℝ) ^ (1 + (s - α) / 2) = (M : ℝ) ^ ((α - s) / 2) := by
      calc
        (M : ℝ) / (M : ℝ) ^ (1 + (s - α) / 2)
          = (M : ℝ) ^ (1 : ℝ) / (M : ℝ) ^ (1 + (s - α) / 2) := by rw [Real.rpow_one]
        _ = (M : ℝ) ^ ((α - s) / 2) := by
            rw [← Real.rpow_sub hM_pos]; congr 1; ring
    dsimp [X]; rw [div_div_eq_mul_div, mul_div_right_comm, hsplit]
  have hnum_nonneg : (M : ℝ) / 2 ≤ X * ((J' : ℝ) - 1 / 2) := by
    have h2 : (M : ℝ) / X ≤ (J' : ℝ) - 1 / 2 := by
      rw [hMX]
      linarith [show (0 : ℝ) ≤ (M : ℝ) ^ ((α - s) / 2) * (Real.logb 2 (M : ℝ) + 1) ^ 2
        by positivity]
    linarith [(div_le_iff₀ hX_pos).mp h2]
  have hJ1_pos : 0 < (J' : ℝ) - 1 := by linarith
  have hJhalf_pos' : 0 < (J' : ℝ) - 1 / 2 := by linarith
  have halg : (X * (J' : ℝ)) / ((J' : ℝ) - 1) - (M : ℝ) / ((J' : ℝ) - 1) -
      (X - (M : ℝ) / ((J' : ℝ) - 1 / 2)) =
    (X * ((J' : ℝ) - 1 / 2) - (M : ℝ) / 2) / (((J' : ℝ) - 1) * ((J' : ℝ) - 1 / 2)) := by
    rw [eq_div_iff (mul_ne_zero hJ1_pos.ne' hJhalf_pos'.ne')]
    calc
      ((X * (J' : ℝ)) / ((J' : ℝ) - 1) - (M : ℝ) / ((J' : ℝ) - 1) -
          (X - (M : ℝ) / ((J' : ℝ) - 1 / 2))) * (((J' : ℝ) - 1) * ((J' : ℝ) - 1 / 2))
        = (X * (J' : ℝ) - (M : ℝ)) * ((J' : ℝ) - 1 / 2) -
            X * (((J' : ℝ) - 1) * ((J' : ℝ) - 1 / 2)) + (M : ℝ) * ((J' : ℝ) - 1) := by
            have h1 : ((X * (J' : ℝ)) / ((J' : ℝ) - 1) - (M : ℝ) / ((J' : ℝ) - 1)) *
                (((J' : ℝ) - 1) * ((J' : ℝ) - 1 / 2)) =
                (X * (J' : ℝ) - (M : ℝ)) * ((J' : ℝ) - 1 / 2) := by
              rw [← sub_div, ← mul_assoc, div_mul_cancel₀ _ hJ1_pos.ne']
            have h2 : ((M : ℝ) / ((J' : ℝ) - 1 / 2)) *
                (((J' : ℝ) - 1) * ((J' : ℝ) - 1 / 2)) = (M : ℝ) * ((J' : ℝ) - 1) := by
              rw [mul_comm ((J' : ℝ) - 1), ← mul_assoc, div_mul_cancel₀ _ hJhalf_pos'.ne']
            linarith
      _ = X * ((J' : ℝ) - 1 / 2) - (M : ℝ) / 2 := by ring
  have hdiff_nn : 0 ≤ (X * (J' : ℝ)) / ((J' : ℝ) - 1) - (M : ℝ) / ((J' : ℝ) - 1) -
      (X - (M : ℝ) / ((J' : ℝ) - 1 / 2)) := by
    rw [halg]; exact div_nonneg (by linarith) (by positivity)
  have hrew : ((M : ℝ) ^ (1 + (s - α) / 2) * (J' : ℝ)) /
      ((Real.logb 2 (M : ℝ) + 1) ^ 2 * ((J' : ℝ) - 1)) = (X * (J' : ℝ)) / ((J' : ℝ) - 1) := by
    dsimp [X]; rw [div_mul_eq_mul_div, div_div]
  rw [hrew]
  linarith

/-- Eventual polynomial-over-squared-logarithm lower bound on `separationK2 (Q M) M (J M)` for any
inner-code size sequence `1 ≤ Q M ≤ M ^ α` and message-set size sequence
`⌊exp (M ^ s)⌋₊ ≤ J M` (`α ∈ (1, 2)`, `s ∈ (0, 2 - α]`). -/
theorem eventually_half_rpow_div_sq_logb_le_separationK2 {α s : ℝ} {Q J : ℕ → ℕ}
    (hα : α ∈ Set.Ioo 1 2) (hs : s ∈ Set.Ioc 0 (2 - α))
    (hQ : ∀ᶠ M : ℕ in atTop, 1 ≤ Q M ∧ (Q M : ℝ) ≤ (M : ℝ) ^ α)
    (hJ : ∀ᶠ M : ℕ in atTop, ⌊Real.exp ((M : ℝ) ^ s)⌋₊ ≤ J M) :
    ∀ᶠ M : ℕ in atTop,
      (1 / 2 : ℝ) * ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 M + 1) ^ 2) ≤
        (separationK2 (Q M) M (J M) : ℝ) := by
  filter_upwards [eventually_exp_rpow_growth hα hs, hQ, hJ, Filter.eventually_ge_atTop 16] with
    M ⟨hM2, _, hJ0_1, hJ0_2, hJ0_poly⟩ ⟨hQ1, hQ_le⟩ hJM hM16
  have hJdiv_real : ((⌊Real.exp ((M : ℝ) ^ s)⌋₊ / 2 : ℕ) : ℝ) ≤ ((J M / 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_le_div_right hJM
  have hmin := separationK2_ge_min_subexponential hM2 hα hs hQ1 hQ_le
    (hJ0_1.trans_le hJdiv_real) (hJ0_2.trans_le hJdiv_real)
  have hlog1_pos : 0 < Real.logb 2 (M : ℝ) + 1 := by linarith [one_le_logb_two hM2]
  refine (le_min ?_ ?_).trans hmin
  · have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hsplit : (M : ℝ) / (M : ℝ) ^ ((α - s) / 2) = (M : ℝ) ^ (1 + (s - α) / 2) := by
      calc
        (M : ℝ) / (M : ℝ) ^ ((α - s) / 2) = (M : ℝ) ^ (1 : ℝ) / (M : ℝ) ^ ((α - s) / 2) := by
          rw [Real.rpow_one]
        _ = (M : ℝ) ^ (1 + (s - α) / 2) := by rw [← Real.rpow_sub hM_pos]; congr 1; ring
    have hsub_le : (M : ℝ) / (((J M / 2 : ℕ) : ℝ) - 1) ≤
        (1 / 2 : ℝ) * ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 (M : ℝ) + 1) ^ 2) := by
      calc
        (M : ℝ) / (((J M / 2 : ℕ) : ℝ) - 1)
          ≤ (M : ℝ) / (2 * (M : ℝ) ^ ((α - s) / 2) * (Real.logb 2 (M : ℝ) + 1) ^ 2) :=
            div_le_div_of_nonneg_left hM_pos.le (by positivity) (by linarith)
        _ = (1 / 2 : ℝ) * (((M : ℝ) / (M : ℝ) ^ ((α - s) / 2)) /
              (Real.logb 2 (M : ℝ) + 1) ^ 2) := by field_simp
        _ = (1 / 2 : ℝ) * ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 (M : ℝ) + 1) ^ 2) := by
            rw [hsplit]
    linarith
  · have hlog16 : 4 ≤ Real.logb 2 (M : ℝ) := by
      have h16_le : ((2 : ℝ) ^ (4 : ℕ)) ≤ (M : ℝ) := by norm_num; exact_mod_cast hM16
      have hlog := Real.log_le_log (by positivity) h16_le
      rw [Real.log_pow, Nat.cast_ofNat] at hlog
      exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
    have hα_pos : 0 < α := by linarith [hα.1]
    have hratio : (1 / 2 : ℝ) ≤ (Real.logb 2 (M : ℝ) + 1) / (2 * α) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [hα.2])
    exact (mul_le_mul_of_nonneg_right hratio (by positivity)).trans_eq (by field_simp)

/-- Existence of an explicit positive constant `c₀ > 0` witnessing the asymptotic lower bound
`c₀ * (M ^ (1 + (s - α) / 2) / (Real.logb 2 M + 1) ^ 2) ≤ separationK2 (Q M) M (J M)`. -/
theorem exists_pos_eventually_separationK2_ge_rpow_div_sq_logb {α s : ℝ} {Q J : ℕ → ℕ}
    (hα : α ∈ Set.Ioo 1 2) (hs : s ∈ Set.Ioc 0 (2 - α))
    (hQ : ∀ᶠ M : ℕ in atTop, 1 ≤ Q M ∧ (Q M : ℝ) ≤ (M : ℝ) ^ α)
    (hJ : ∀ᶠ M : ℕ in atTop, ⌊Real.exp ((M : ℝ) ^ s)⌋₊ ≤ J M) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ M : ℕ in atTop,
      c₀ * ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 M + 1) ^ 2) ≤
        (separationK2 (Q M) M (J M) : ℝ) :=
  ⟨1 / 2, by norm_num, eventually_half_rpow_div_sq_logb_le_separationK2 hα hs hQ hJ⟩

/-- Eventual logarithmic lower bound on `separationK2 (Q M) M (J M) / M` in the sub-exponential
multiset regime (`α ∈ (1, 2)`, `s ∈ (0, 2 - α]`). -/
theorem eventually_log_separationK2_div_ge {α s : ℝ} {Q J : ℕ → ℕ}
    (hα : α ∈ Set.Ioo 1 2) (hs : s ∈ Set.Ioc 0 (2 - α))
    (hQ : ∀ᶠ M : ℕ in atTop, 1 ≤ Q M ∧ (Q M : ℝ) ≤ (M : ℝ) ^ α)
    (hJ : ∀ᶠ M : ℕ in atTop, ⌊Real.exp ((M : ℝ) ^ s)⌋₊ ≤ J M) :
    ∀ᶠ M : ℕ in atTop,
      0 < separationK2 (Q M) M (J M) ∧
      ((s - α) / 2) * Real.log M - Real.log 2 - 2 * Real.log (Real.logb 2 M + 1) ≤
        Real.log ((separationK2 (Q M) M (J M) : ℝ) / M) := by
  filter_upwards [eventually_half_rpow_div_sq_logb_le_separationK2 hα hs hQ hJ,
    Filter.eventually_ge_atTop 2] with M hK2 hM2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlog1_pos : 0 < Real.logb 2 (M : ℝ) + 1 := by linarith [one_le_logb_two hM2]
  have hK2_pos_real : (0 : ℝ) < (separationK2 (Q M) M (J M) : ℝ) :=
    lt_of_lt_of_le (by positivity) hK2
  refine ⟨by exact_mod_cast hK2_pos_real, ?_⟩
  have hsplit : (M : ℝ) ^ (1 + (s - α) / 2) / (M : ℝ) = (M : ℝ) ^ ((s - α) / 2) := by
    calc
      (M : ℝ) ^ (1 + (s - α) / 2) / (M : ℝ)
        = (M : ℝ) ^ (1 + (s - α) / 2) / (M : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (M : ℝ) ^ ((s - α) / 2) := by rw [← Real.rpow_sub hM_pos]; congr 1; ring
  have hdiv : (1 / 2 : ℝ) * ((M : ℝ) ^ ((s - α) / 2) / (Real.logb 2 (M : ℝ) + 1) ^ 2) ≤
      (separationK2 (Q M) M (J M) : ℝ) / (M : ℝ) := by
    calc
      (1 / 2 : ℝ) * ((M : ℝ) ^ ((s - α) / 2) / (Real.logb 2 (M : ℝ) + 1) ^ 2)
        = ((1 / 2 : ℝ) * ((M : ℝ) ^ (1 + (s - α) / 2) / (Real.logb 2 (M : ℝ) + 1) ^ 2)) /
            (M : ℝ) := by rw [← hsplit]; ring
      _ ≤ (separationK2 (Q M) M (J M) : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right hK2 hM_pos.le
  have hlog := Real.log_le_log (by positivity) hdiv
  have hrew : Real.log ((1 / 2 : ℝ) * ((M : ℝ) ^ ((s - α) / 2) /
      (Real.logb 2 (M : ℝ) + 1) ^ 2)) =
        ((s - α) / 2) * Real.log (M : ℝ) - Real.log 2 -
          2 * Real.log (Real.logb 2 (M : ℝ) + 1) := by
    rw [one_div, Real.log_mul (by positivity) (by positivity), Real.log_inv,
      Real.log_div (by positivity) (by positivity), Real.log_rpow hM_pos, Real.log_pow]
    push_cast; ring
  linarith

/-- Non-vacuity witness at `α = 3 / 2 ∈ (1, 2)` and `s = 1 / 4 ∈ (0, 2 - α]` exhibiting finite
parameters `(Q, M, J)` that jointly satisfy all hypotheses of `separationK2_ge_min_subexponential`
with `0 < separationK2 Q M J`. -/
theorem exists_witness_separationK2_subexponential :
    ∃ Q M J : ℕ,
      2 ≤ M ∧ 1 ≤ Q ∧ (Q : ℝ) ≤ (M : ℝ) ^ (3 / 2 : ℝ) ∧
      (M : ℝ) ^ (3 / 2 : ℝ) * (Real.logb 2 M + 1) < ((J / 2 : ℕ) : ℝ) ∧
      (2 : ℝ) ^ ((M : ℝ) ^ (1 / 4 : ℝ)) / 2 < ((J / 2 : ℕ) : ℝ) ∧
      0 < separationK2 Q M J := by
  have hα : (3 / 2 : ℝ) ∈ Set.Ioo 1 2 := by constructor <;> norm_num
  have hs : (1 / 4 : ℝ) ∈ Set.Ioc 0 (2 - 3 / 2) := by constructor <;> norm_num
  have hQ_ev : ∀ᶠ M : ℕ in atTop,
      1 ≤ ⌊(M : ℝ) ^ (3 / 2 : ℝ)⌋₊ ∧ (⌊(M : ℝ) ^ (3 / 2 : ℝ)⌋₊ : ℝ) ≤ (M : ℝ) ^ (3 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact ⟨Nat.le_floor (by simpa using Real.one_le_rpow hM1 (by norm_num)),
      Nat.floor_le (by positivity)⟩
  have hJ_ev : ∀ᶠ M : ℕ in atTop,
      ⌊Real.exp ((M : ℝ) ^ (1 / 4 : ℝ))⌋₊ ≤ ⌊Real.exp ((M : ℝ) ^ (1 / 4 : ℝ))⌋₊ :=
    Filter.Eventually.of_forall fun _ ↦ le_rfl
  obtain ⟨M, ⟨hM2, _, hJ1, hJ2, _⟩, ⟨hQ1, hQ_le⟩, hK2, _⟩ :=
    ((eventually_exp_rpow_growth hα hs).and
      (hQ_ev.and (eventually_log_separationK2_div_ge hα hs hQ_ev hJ_ev))).exists
  exact ⟨⌊(M : ℝ) ^ (3 / 2 : ℝ)⌋₊, M, ⌊Real.exp ((M : ℝ) ^ (1 / 4 : ℝ))⌋₊,
    hM2, hQ1, hQ_le, hJ1, hJ2, hK2⟩

end SeparationBounds

end Papers.arxiv_2409_01223
