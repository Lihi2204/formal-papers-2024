module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Kai Jin, Zelin Ye, "Simple
   $k$-crashing Plan with a Good Approximation Ratio", arXiv:2404.10514,
   https://arxiv.org/abs/2404.10514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_10514.KLIS.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Approximation Bound and Small Counterexample for the $k$-LIS Problem

This module formalizes Section 3 (`\label{sec:k-LIS}`, `main.tex:698-832`) of Luo, Jin, and Ye,
*Simple $k$-crashing Plan with a Good Approximation Ratio* (`arXiv:2404.10514`).

## Main results

- `KLIS.sum_card_remSubseq_ge` and `KLIS.mul_greedy_add_prefix_ge`: Lemma 3 (`\label{lemma:Lower}`,
  Equations `(\ref{eqn:bound_r_extended})` and `(\ref{eqn:relation_A_L_extended})`,
  `main.tex:765-793`).
- `KLIS.k2_bound_r`, `KLIS.k2_relation_A_L_1`, `KLIS.k2_relation_A_L_2`, and
  `KLIS.k2_approx_three_fourths`: Equations `(\ref{eqn:bound_r})`, `(\ref{eqn:relation_A_L-1})`,
  `(\ref{eqn:relation_A_L-2})`, and the `3/4`-approximation for `k = 2` (`main.tex:716-757`).
- `KLIS.mul_greedyPrefixLen_ge_geom_sum`: intermediate induction Equation `(\ref{eqn:kG})`
  (`main.tex:804-831`).
- `KLIS.greedy_totalLen_ge_mul` and `KLIS.greedy_approx_ratio`: Theorem 2 (`\label{eqn:ratio}`,
  `main.tex:795-800`): `g_k / |\OPT| ≥ 1 - ((k - 1) / k)^k > 1 - 1 / e`.
- `KLIS.klisCounterexample_isOpt`, `KLIS.klisCounterexample_isGreedy`, and
  `KLIS.klisCounterexample_suboptimal`: the `k = 2` counterexample
  `\omega = (3, 4, 5, 8, 9, 1, 6, 7, 8, 9)` (`main.tex:137, 698-699`), where greedy yields length
  `9` versus optimal length `10`.
-/

public section

namespace Papers.arxiv_2404_10514

namespace KLIS

section Approximation

variable {α : Type*} [LinearOrder α] {n k : ℕ}

/-- Lemma 3, part 1 (`\label{lemma:Lower}`, Equation `(\ref{eqn:bound_r_extended})`,
`main.tex:767, 775-781`), in `ℕ`:
`|\OPT| ≤ \sum_{i=1}^k |r_x(L_i)| + g_x` for any `x`. -/
theorem totalLen_le_sum_card_remSubseq_add {A L : Fin k → Finset (Fin n)}
    (hA : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hL : Pairwise fun i j ↦ Disjoint (L i) (L j)) (x : ℕ) :
    totalLen L ≤ (∑ i : Fin k, (remSubseq A x (L i)).card) + greedyPrefixLen A x := by
  have hsub : Finset.univ.biUnion L ⊆
      (Finset.univ.biUnion fun i : Fin k ↦ remSubseq A x (L i)) ∪ greedyUsed A x := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨i, _, hpi⟩ := hp
    by_cases hused : p ∈ greedyUsed A x
    · exact Finset.mem_union_right _ hused
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      exact (mem_remSubseq_iff A x (L i) p).mpr ⟨hpi, hused⟩
  have hdisj_rem : Pairwise fun i j ↦ Disjoint (remSubseq A x (L i)) (remSubseq A x (L j)) := by
    intro i j hij
    exact (hL hij).mono (remSubseq_subset A x (L i)) (remSubseq_subset A x (L j))
  calc
    totalLen L
      = (Finset.univ.biUnion L).card := totalLen_eq_card_biUnion hL
    _ ≤ ((Finset.univ.biUnion fun i : Fin k ↦ remSubseq A x (L i)) ∪ greedyUsed A x).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion fun i : Fin k ↦ remSubseq A x (L i)).card + (greedyUsed A x).card :=
        Finset.card_union_le _ _
    _ = (∑ i : Fin k, (remSubseq A x (L i)).card) + greedyPrefixLen A x := by
        rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_rem hij),
          card_greedyUsed_eq_greedyPrefixLen hA x]

/-- Lemma 3, part 1 (`\label{lemma:Lower}`, Equation `(\ref{eqn:bound_r_extended})`,
`main.tex:767`) in `ℝ`: `\sum_{i=1}^k |r_x(L_i)| ≥ |\OPT| - g_x`. -/
theorem sum_card_remSubseq_ge {ω : Fin n → α} {A L : Fin k → Finset (Fin n)}
    (hA : IsGreedyKLIS ω k A) (hL : IsKLISSolution ω k L) (x : ℕ) :
    (totalLen L : ℝ) - (greedyPrefixLen A x : ℝ) ≤
      ∑ i : Fin k, ((remSubseq A x (L i)).card : ℝ) := by
  have h := totalLen_le_sum_card_remSubseq_add hA.isSol.disjoint hL.disjoint x
  have hR : (totalLen L : ℝ) ≤
      (∑ i : Fin k, ((remSubseq A x (L i)).card : ℝ)) + (greedyPrefixLen A x : ℝ) := by
    exact_mod_cast h
  linarith

/-- Lemma 3, part 2 (`\label{lemma:Lower}`, Equation `(\ref{eqn:relation_A_L_extended})`,
`main.tex:768, 783-793`): for each round `x < k` (representing `x + 1 ∈ {1, ..., k}`),
`k * |A_{x+1}| + g_x ≥ |\OPT|`. -/
theorem mul_greedy_add_prefix_ge {ω : Fin n → α} {A L : Fin k → Finset (Fin n)}
    (hA : IsGreedyKLIS ω k A) (hL : IsKLISSolution ω k L) {x : ℕ} (hx : x < k) :
    totalLen L ≤ k * (A ⟨x, hx⟩).card + greedyPrefixLen A x := by
  have h1 := totalLen_le_sum_card_remSubseq_add hA.isSol.disjoint hL.disjoint x
  have h2 : ∑ i : Fin k, (remSubseq A x (L i)).card ≤ k * (A ⟨x, hx⟩).card := by
    calc
      ∑ i : Fin k, (remSubseq A x (L i)).card
        ≤ ∑ _i : Fin k, (A ⟨x, hx⟩).card :=
          Finset.sum_le_sum fun i _ ↦ card_remSubseq_le_greedy hA hx (hL.inc i)
      _ = k * (A ⟨x, hx⟩).card := by simp
  omega

/-- Section 3.1 warm-up Equation `(\ref{eqn:bound_r})` (`main.tex:719`) for `k = 2`:
`|r_1(L_1)| + |r_1(L_2)| ≥ |L_1| + |L_2| - |A_1|`. -/
theorem k2_bound_r {ω : Fin n → α} {A L : Fin 2 → Finset (Fin n)}
    (hA : IsGreedyKLIS ω 2 A) (hL : IsKLISSolution ω 2 L) :
    ((L 0).card : ℝ) + (L 1).card - (A 0).card ≤
      ((remSubseq A 1 (L 0)).card : ℝ) + (remSubseq A 1 (L 1)).card := by
  have h := sum_card_remSubseq_ge hA hL 1
  have htot : (totalLen L : ℝ) = (L 0).card + (L 1).card := by
    rw [totalLen_eq_sum, Fin.sum_univ_two]; push_cast; rfl
  have hrem : (∑ i : Fin 2, ((remSubseq A 1 (L i)).card : ℝ)) =
      ((remSubseq A 1 (L 0)).card : ℝ) + (remSubseq A 1 (L 1)).card := by
    rw [Fin.sum_univ_two]
  have hg1 : greedyPrefixLen A 1 = (A 0).card := by
    rw [greedyPrefixLen_succ A (by decide : 0 < 2), greedyPrefixLen_zero, zero_add]
    rfl
  rw [htot, hrem, hg1] at h
  exact h

/-- Section 3.1 warm-up Equation `(\ref{eqn:relation_A_L-1})` (`main.tex:736`) for `k = 2`:
`2|A_1| ≥ |L_1| + |L_2|`. -/
theorem k2_relation_A_L_1 {ω : Fin n → α} {A L : Fin 2 → Finset (Fin n)}
    (hA : IsGreedyKLIS ω 2 A) (hL : IsKLISSolution ω 2 L) :
    (L 0).card + (L 1).card ≤ 2 * (A 0).card := by
  have h := mul_greedy_add_prefix_ge hA hL (by decide : 0 < 2)
  rw [totalLen_eq_sum, Fin.sum_univ_two, greedyPrefixLen_zero, Nat.add_zero] at h
  exact h

/-- Section 3.1 warm-up Equation `(\ref{eqn:relation_A_L-2})` (`main.tex:737`) for `k = 2`:
`2|A_2| + |A_1| ≥ |L_1| + |L_2|`. -/
theorem k2_relation_A_L_2 {ω : Fin n → α} {A L : Fin 2 → Finset (Fin n)}
    (hA : IsGreedyKLIS ω 2 A) (hL : IsKLISSolution ω 2 L) :
    (L 0).card + (L 1).card ≤ 2 * (A 1).card + (A 0).card := by
  have h := mul_greedy_add_prefix_ge hA hL (by decide : 1 < 2)
  have hg1 : greedyPrefixLen A 1 = (A 0).card := by
    rw [greedyPrefixLen_succ A (by decide : 0 < 2), greedyPrefixLen_zero, zero_add]
    rfl
  rw [totalLen_eq_sum, Fin.sum_univ_two, hg1] at h
  exact h

/-- Section 3.1 `3/4`-approximation for `k = 2` (`main.tex:740-741`):
`|A_1| + |A_2| ≥ (3/4)(|L_1| + |L_2|)`. -/
theorem k2_approx_three_fourths {ω : Fin n → α} {A L : Fin 2 → Finset (Fin n)}
    (hA : IsGreedyKLIS ω 2 A) (hL : IsKLISSolution ω 2 L) :
    (3 : ℝ) / 4 * (((L 0).card : ℝ) + (L 1).card) ≤ ((A 0).card : ℝ) + (A 1).card := by
  have h1 : ((L 0).card : ℝ) + (L 1).card ≤ 2 * (A 0).card := by
    exact_mod_cast k2_relation_A_L_1 hA hL
  have h2 : ((L 0).card : ℝ) + (L 1).card ≤ 2 * (A 1).card + (A 0).card := by
    exact_mod_cast k2_relation_A_L_2 hA hL
  linarith

/-- Induction formula Equation `(\ref{eqn:kG})` (`main.tex:804-831`): for `1 ≤ k` and every
`x ≤ k`, `k * g_x ≥ (\sum_{i=0}^{x-1} ((k - 1) / k)^i) * |\OPT|`. -/
theorem mul_greedyPrefixLen_ge_geom_sum {ω : Fin n → α} {A L : Fin k → Finset (Fin n)}
    (hk : 1 ≤ k) (hA : IsGreedyKLIS ω k A) (hL : IsKLISSolution ω k L)
    (x : ℕ) (hx : x ≤ k) :
    (∑ i ∈ Finset.range x, (((k : ℝ) - 1) / (k : ℝ)) ^ i) * (totalLen L : ℝ) ≤
      (k : ℝ) * (greedyPrefixLen A x : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hr_nonneg : (0 : ℝ) ≤ ((k : ℝ) - 1) / (k : ℝ) := by
    apply div_nonneg
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    · exact hkpos.le
  induction x with
  | zero => simp
  | succ m ih =>
    have hmlt : m < k := Nat.lt_of_succ_le hx
    have ihm := ih (Nat.le_of_succ_le hx)
    have hstep : (totalLen L : ℝ) ≤
        (k : ℝ) * ((A ⟨m, hmlt⟩).card : ℝ) + (greedyPrefixLen A m : ℝ) := by
      exact_mod_cast mul_greedy_add_prefix_ge hA hL hmlt
    have hgm : (greedyPrefixLen A (m + 1) : ℝ) =
        (greedyPrefixLen A m : ℝ) + ((A ⟨m, hmlt⟩).card : ℝ) := by
      rw [greedyPrefixLen_succ A hmlt]
      push_cast
      rfl
    have hgeom : (∑ i ∈ Finset.range (m + 1), (((k : ℝ) - 1) / (k : ℝ)) ^ i) =
        1 + (((k : ℝ) - 1) / (k : ℝ)) *
          (∑ i ∈ Finset.range m, (((k : ℝ) - 1) / (k : ℝ)) ^ i) := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ']
    have hdecomp : (k : ℝ) * (greedyPrefixLen A (m + 1) : ℝ) =
        ((k : ℝ) * ((A ⟨m, hmlt⟩).card : ℝ) + (greedyPrefixLen A m : ℝ)) +
          (((k : ℝ) - 1) / (k : ℝ)) * ((k : ℝ) * (greedyPrefixLen A m : ℝ)) := by
      rw [hgm]
      field_simp [hk_ne]
      ring
    rw [hdecomp, hgeom, add_mul, one_mul, mul_assoc]
    have hmul_ih := mul_le_mul_of_nonneg_left ihm hr_nonneg
    linarith

/-- Strict exponential inequality for `k ≥ 1`: `1 - ((k - 1) / k)^k > 1 - 1 / e`
(`main.tex:798`). -/
theorem one_sub_exp_inv_lt_one_sub_pow {k : ℕ} (hk : 1 ≤ k) :
    1 - (Real.exp 1)⁻¹ < 1 - (((k : ℝ) - 1) / (k : ℝ)) ^ k := by
  suffices h : (((k : ℝ) - 1) / (k : ℝ)) ^ k < (Real.exp 1)⁻¹ by linarith
  rw [← Real.exp_neg]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hbase : ((k : ℝ) - 1) / (k : ℝ) = 1 - (k : ℝ)⁻¹ := by
    field_simp [hk_ne]
  rw [hbase]
  rcases eq_or_lt_of_le hk with rfl | hgt1
  · simp [Real.exp_pos]
  · have hnonneg : (0 : ℝ) ≤ 1 - (k : ℝ)⁻¹ := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hinv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    have hlt1 : 1 - (k : ℝ)⁻¹ < Real.exp (-(k : ℝ)⁻¹) :=
      Real.one_sub_lt_exp_neg (inv_ne_zero hk_ne)
    have hpow : (1 - (k : ℝ)⁻¹) ^ k < (Real.exp (-(k : ℝ)⁻¹)) ^ k :=
      pow_lt_pow_left₀ hlt1 hnonneg (by omega)
    have hexp_pow : (Real.exp (-(k : ℝ)⁻¹)) ^ k = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hk_ne]
    rwa [hexp_pow] at hpow

/-- Division-free form of Theorem 2 (`\label{eqn:ratio}`, `main.tex:795-832`): for every `k ≥ 1`,
every greedy $k$-LIS solution `A`, and every feasible $k$-LIS solution `L`,
`g_k ≥ (1 - ((k - 1) / k)^k) * |\OPT|`. -/
theorem greedy_totalLen_ge_mul {ω : Fin n → α} {A L : Fin k → Finset (Fin n)}
    (hk : 1 ≤ k) (hA : IsGreedyKLIS ω k A) (hL : IsKLISSolution ω k L) :
    (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ k) * (totalLen L : ℝ) ≤ (totalLen A : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hkg := mul_greedyPrefixLen_ge_geom_sum hk hA hL k le_rfl
  rw [greedyPrefixLen_full] at hkg
  have hgeom : (∑ i ∈ Finset.range k, (((k : ℝ) - 1) / (k : ℝ)) ^ i) =
      (k : ℝ) * (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ k) := by
    let r : ℝ := ((k : ℝ) - 1) / (k : ℝ)
    have hmul : ∀ m : ℕ, (1 - r) * (∑ i ∈ Finset.range m, r ^ i) = 1 - r ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have h1r : 1 - r = (k : ℝ)⁻¹ := by
      dsimp only [r]
      field_simp [hk_ne]
      ring
    have hstep : (k : ℝ)⁻¹ * (∑ i ∈ Finset.range k, r ^ i) = 1 - r ^ k := by
      have hm := hmul k
      rwa [h1r] at hm
    calc
      ∑ i ∈ Finset.range k, r ^ i
        = (k : ℝ) * ((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, r ^ i) := by
          rw [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
      _ = (k : ℝ) * (1 - r ^ k) := by rw [hstep]
  rw [hgeom, mul_assoc] at hkg
  exact le_of_mul_le_mul_left hkg hkpos

/-- Theorem 2 (`\label{eqn:ratio}`, `main.tex:795-800`): for any `k ≥ 1` and any nonempty optimal
(or feasible) $k$-LIS solution `L` (`0 < |\OPT|`), the greedy algorithm achieves
`g_k / |\OPT| ≥ 1 - ((k - 1) / k)^k > 1 - 1 / e`. -/
theorem greedy_approx_ratio {ω : Fin n → α} {A L : Fin k → Finset (Fin n)}
    (hk : 1 ≤ k) (hA : IsGreedyKLIS ω k A) (hL : IsKLISSolution ω k L)
    (hpos : 0 < totalLen L) :
    1 - (Real.exp 1)⁻¹ < 1 - (((k : ℝ) - 1) / (k : ℝ)) ^ k ∧
    1 - (((k : ℝ) - 1) / (k : ℝ)) ^ k ≤ (totalLen A : ℝ) / (totalLen L : ℝ) := by
  refine ⟨one_sub_exp_inv_lt_one_sub_pow hk, ?_⟩
  have hposR : (0 : ℝ) < (totalLen L : ℝ) := by exact_mod_cast hpos
  exact (le_div_iff₀ hposR).mpr (greedy_totalLen_ge_mul hk hA hL)

end Approximation

/-!
## Section 3 Counterexample (`main.tex:137, 698-699`)

For `\omega = (3, 4, 5, 8, 9, 1, 6, 7, 8, 9)` and `k = 2`:
- Optimal `2`-LIS: `{(3, 4, 5, 8, 9), (1, 6, 7, 8, 9)}` with total length `10`.
- Greedy `2`-LIS: `{(3, 4, 5, 6, 7, 8, 9), (8, 9)}` with total length `9`.
-/

section SmallCounterexample

/-- The length-10 counterexample sequence `\omega = (3, 4, 5, 8, 9, 1, 6, 7, 8, 9)` from
Section 3 (`main.tex:137, 698-699`). -/
def klisCounterexampleSeq : Fin 10 → ℕ :=
  ![3, 4, 5, 8, 9, 1, 6, 7, 8, 9]

/-- Optimal 2-LIS solution `{(3, 4, 5, 8, 9), (1, 6, 7, 8, 9)}` of `klisCounterexampleSeq`. -/
def klisCounterexampleOpt : Fin 2 → Finset (Fin 10)
  | 0 => {0, 1, 2, 3, 4}
  | 1 => {5, 6, 7, 8, 9}

/-- Greedy 2-LIS solution `{(3, 4, 5, 6, 7, 8, 9), (8, 9)}` of `klisCounterexampleSeq`. -/
def klisCounterexampleGreedy : Fin 2 → Finset (Fin 10)
  | 0 => {0, 1, 2, 6, 7, 8, 9}
  | 1 => {3, 4}

/-- Any strictly increasing subsequence of `klisCounterexampleSeq` has length at most `7`. -/
private theorem klisCounterexample_inc_card_le_seven {S : Finset (Fin 10)}
    (hS : IsIncreasingSubseq klisCounterexampleSeq S) : S.card ≤ 7 := by
  rw [isIncreasingSubseq_iff] at hS
  by_cases h5 : (5 : Fin 10) ∈ S
  · have hsub : S ⊆ {5, 6, 7, 8, 9} := by
      intro p hp
      have h0 : p ≠ 0 := fun h ↦ by
        subst h
        have hlt := hS 0 hp 5 h5 (by decide)
        simp [klisCounterexampleSeq] at hlt
      have h1 : p ≠ 1 := fun h ↦ by
        subst h
        have hlt := hS 1 hp 5 h5 (by decide)
        simp [klisCounterexampleSeq] at hlt
      have h2 : p ≠ 2 := fun h ↦ by
        subst h
        have hlt := hS 2 hp 5 h5 (by decide)
        simp [klisCounterexampleSeq] at hlt
      have h3 : p ≠ 3 := fun h ↦ by
        subst h
        have hlt := hS 3 hp 5 h5 (by decide)
        simp [klisCounterexampleSeq] at hlt
      have h4 : p ≠ 4 := fun h ↦ by
        subst h
        have hlt := hS 4 hp 5 h5 (by decide)
        simp [klisCounterexampleSeq] at hlt
      fin_cases p <;> simp_all
    exact (Finset.card_le_card hsub).trans (by decide)
  · have hinj : Set.InjOn klisCounterexampleSeq (S : Set (Fin 10)) := by
      intro p hp q hq heq
      rcases lt_trichotomy p q with hlt | rfl | hgt
      · exact absurd heq (ne_of_lt (hS p hp q hq hlt))
      · rfl
      · exact absurd heq.symm (ne_of_lt (hS q hq p hp hgt))
    have himg : S.image klisCounterexampleSeq ⊆ {3, 4, 5, 6, 7, 8, 9} := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      have hp5 : p ≠ 5 := fun h ↦ h5 (h ▸ hp)
      fin_cases p <;> simp_all [klisCounterexampleSeq]
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card himg).trans (by decide)

/-- `klisCounterexampleOpt` is an optimal 2-LIS solution of total length `10`
(`main.tex:698`). -/
theorem klisCounterexample_isOpt :
    IsOptimalKLIS klisCounterexampleSeq 2 klisCounterexampleOpt ∧
    totalLen klisCounterexampleOpt = 10 := by
  have htot : totalLen klisCounterexampleOpt = 10 := by
    rw [totalLen_eq_sum, Fin.sum_univ_two]
    decide
  have hsol : IsKLISSolution klisCounterexampleSeq 2 klisCounterexampleOpt := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · rw [isIncreasingSubseq_iff]
        intro p hp q hq hpq
        fin_cases p <;> fin_cases q <;> simp_all [klisCounterexampleOpt, klisCounterexampleSeq]
      · rw [isIncreasingSubseq_iff]
        intro p hp q hq hpq
        fin_cases p <;> fin_cases q <;> simp_all [klisCounterexampleOpt, klisCounterexampleSeq]
    · fin_cases i <;> fin_cases j <;> simp_all [klisCounterexampleOpt]
  refine ⟨⟨hsol, fun L' hL' ↦ ?_⟩, htot⟩
  rw [htot]
  exact hL'.totalLen_le

/-- `klisCounterexampleGreedy` is a valid greedy 2-LIS execution of total length `9`
(`main.tex:699`). -/
theorem klisCounterexample_isGreedy :
    IsGreedyKLIS klisCounterexampleSeq 2 klisCounterexampleGreedy ∧
    totalLen klisCounterexampleGreedy = 9 := by
  have htot : totalLen klisCounterexampleGreedy = 9 := by
    rw [totalLen_eq_sum, Fin.sum_univ_two]
    decide
  have hsol : IsKLISSolution klisCounterexampleSeq 2 klisCounterexampleGreedy := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · rw [isIncreasingSubseq_iff]
        intro p hp q hq hpq
        fin_cases p <;> fin_cases q <;> simp_all [klisCounterexampleGreedy, klisCounterexampleSeq]
      · rw [isIncreasingSubseq_iff]
        intro p hp q hq hpq
        fin_cases p <;> fin_cases q <;> simp_all [klisCounterexampleGreedy, klisCounterexampleSeq]
    · fin_cases i <;> fin_cases j <;> simp_all [klisCounterexampleGreedy]
  refine ⟨⟨hsol, fun i S hSinc hSdisj ↦ ?_⟩, htot⟩
  fin_cases i
  · exact (klisCounterexample_inc_card_le_seven hSinc).trans (by decide)
  · have hused1 : greedyUsed klisCounterexampleGreedy 1 = {0, 1, 2, 6, 7, 8, 9} := by
      rw [greedyUsed_succ _ (by decide : 0 < 2), greedyUsed_zero, Finset.empty_union]
      rfl
    rw [hused1] at hSdisj
    have hsub345 : S ⊆ {3, 4, 5} := by
      intro p hp
      have hnot := Finset.disjoint_left.mp hSdisj hp
      fin_cases p <;> simp_all
    by_cases h5 : (5 : Fin 10) ∈ S
    · rw [isIncreasingSubseq_iff] at hSinc
      have hsub5 : S ⊆ {5} := by
        intro p hp
        have hp345 := hsub345 hp
        have h3 : p ≠ 3 := fun h ↦ by
          subst h
          have hlt := hSinc 3 hp 5 h5 (by decide)
          simp [klisCounterexampleSeq] at hlt
        have h4 : p ≠ 4 := fun h ↦ by
          subst h
          have hlt := hSinc 4 hp 5 h5 (by decide)
          simp [klisCounterexampleSeq] at hlt
        fin_cases p <;> simp_all
      exact (Finset.card_le_card hsub5).trans (by decide)
    · have hsub34 : S ⊆ {3, 4} := by
        intro p hp
        have hp345 := hsub345 hp
        have hp5 : p ≠ 5 := fun h ↦ h5 (h ▸ hp)
        fin_cases p <;> simp_all
      exact (Finset.card_le_card hsub34).trans (by decide)

/-- Section 3 counterexample (`main.tex:137, 698-699`): Algorithm 2 is not optimal for `k = 2`
(`9 < 10`), also witnessing joint non-vacuity of Section 3.1 hypotheses. -/
theorem klisCounterexample_suboptimal :
    totalLen klisCounterexampleGreedy < totalLen klisCounterexampleOpt := by
  rw [klisCounterexample_isGreedy.2, klisCounterexample_isOpt.2]
  norm_num

end SmallCounterexample

end KLIS

end Papers.arxiv_2404_10514
