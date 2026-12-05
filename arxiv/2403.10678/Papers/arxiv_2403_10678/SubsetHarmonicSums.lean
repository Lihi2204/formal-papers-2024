module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciprian Demeter, Ruixiang Zhang, "On the
   $N$-set occupancy problem", arXiv:2403.10678v1, https://arxiv.org/abs/2403.10678v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2403_10678.PermutationAttempt

import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subset harmonic distance sums and red/blue edge coloring bounds

This module formalizes the second half of the discussion around `Proposition \ref{Lippr}` in
Section 4 of *On the $N$-set occupancy problem* (Demeter–Zhang, arXiv:2403.10678), using standard
Lean axioms:

* `subset_harmonic_double_sum_sim`: Section 4 equation `\eqref{12}`, proving
  `∑_{n ≠ m ∈ S} 1 / |n - m| ~ N log N` for every dense subset `S ⊆ Fin N` with `|S| ≥ c N`.
* `mem_sdiff_dyadicSlopeSet_zero_iff` and `mem_sdiff_dyadicSlopeSet_zero_iff_exists`:
  characterizations of the red edges `⋃_{j ≥ 1} A_j(n)` versus blue edges `A_0(n)` in `K_N`.
* `harmonic_blue_red_sum_le`: total harmonic bounds `≤ B₁ N` on blue edges and `≤ 2 B₂ N` on red
  edges under `(1)` and `(2)` (Section 4, lines 407–409).
* `exists_twoColoring_no_monochromatic_clique_log`: Erdős's lower-bound Ramsey two-coloring of
  `K_N` avoiding monochromatic cliques of order `k ~ log N` (Section 4, line 410).
-/

public section

namespace Papers.arxiv_2403_10678

private lemma one_le_abs_sub_fin {N : ℕ} {n m : Fin N} (hnm : n ≠ m) :
    (1 : ℝ) ≤ |(n : ℝ) - m| := by
  have hne : (n : ℤ) ≠ m := by exact_mod_cast Fin.val_ne_of_ne hnm
  have h1 : (1 : ℤ) ≤ |(n : ℤ) - m| := Int.one_le_abs (sub_ne_zero.mpr hne)
  exact_mod_cast h1

private lemma abs_sub_fin_pos {N : ℕ} {n m : Fin N} (hnm : n ≠ m) :
    0 < |(n : ℝ) - m| :=
  lt_of_lt_of_le zero_lt_one (one_le_abs_sub_fin hnm)

private lemma sum_inv_two_pow_range (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (2 : ℝ) ^ k = 2 - 2 / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hk]
    ring

private lemma sum_inv_two_pow_Icc_le (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (2 : ℝ) ^ j ≤ 2 / (2 : ℝ) ^ a := by
  by_cases hba : b < a
  · rw [Finset.Icc_eq_empty_of_lt hba, Finset.sum_empty]
    positivity
  · have hab : a ≤ b := not_lt.mp hba
    have hshift :
        ∑ j ∈ Finset.Icc a b, (1 : ℝ) / (2 : ℝ) ^ j =
          ∑ k ∈ Finset.range (b + 1 - a), (1 : ℝ) / (2 : ℝ) ^ (a + k) := by
      refine Finset.sum_bij (fun j _ ↦ j - a) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Nat.add_sub_cancel' hj.1]
    rw [hshift]
    have hmul :
        ∑ k ∈ Finset.range (b + 1 - a), (1 : ℝ) / (2 : ℝ) ^ (a + k) =
          (1 / (2 : ℝ) ^ a) * ∑ k ∈ Finset.range (b + 1 - a), (1 : ℝ) / (2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add]
      ring
    rw [hmul, sum_inv_two_pow_range]
    have hle2 : 2 - 2 / (2 : ℝ) ^ (b + 1 - a) ≤ 2 := by
      have : 0 ≤ 2 / (2 : ℝ) ^ (b + 1 - a) := by positivity
      linarith
    calc (1 / (2 : ℝ) ^ a) * (2 - 2 / (2 : ℝ) ^ (b + 1 - a))
        ≤ (1 / (2 : ℝ) ^ a) * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = 2 / (2 : ℝ) ^ a := by ring

private lemma harmonic_sum_succ_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / d ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hIco : Finset.Ico 1 (1 + 1) = ({1} : Finset ℕ) := by
      ext d
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hIco, Finset.sum_singleton]
    simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv_pos : 0 < (k : ℝ) / ((k : ℝ) + 1) := div_pos hkpos hk1pos
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hkpos.ne' hk1pos.ne'] at hlog
    have hstep : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have hid : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [hk1pos.ne']; ring
      linarith
    push_cast
    linarith

private lemma abs_sub_lt_of_div_eq {N M : ℕ} (hM : 0 < M) {n m : Fin N}
    (hdiv : n.val / M = m.val / M) : |(n : ℝ) - m| < (M : ℝ) := by
  let q := n.val / M
  have hqm : m.val / M = q := hdiv.symm
  have hnd : n.val = M * q + n.val % M := (Nat.div_add_mod n.val M).symm
  have hmd : m.val = M * q + m.val % M := by
    rw [← hqm]
    exact (Nat.div_add_mod m.val M).symm
  have hnmod : n.val % M < M := Nat.mod_lt n.val hM
  have hmmod : m.val % M < M := Nat.mod_lt m.val hM
  have hlt1 : n.val < m.val + M := by omega
  have hlt2 : m.val < n.val + M := by omega
  have hr1 : (n : ℝ) - m < (M : ℝ) := by
    have : (n : ℝ) < (m : ℝ) + (M : ℝ) := by exact_mod_cast hlt1
    linarith
  have hr2 : -(M : ℝ) < (n : ℝ) - m := by
    have : (m : ℝ) < (n : ℝ) + (M : ℝ) := by exact_mod_cast hlt2
    linarith
  exact abs_lt.mpr ⟨hr2, hr1⟩

private lemma sum_offDiag_eq {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α → ℝ) :
    ∑ p ∈ S.offDiag, f p.1 p.2 = ∑ n ∈ S, ∑ m ∈ S.erase n, f n m := by
  have hbij :
      ∑ p ∈ S.offDiag, f p.1 p.2 =
        ∑ x ∈ S.sigma (fun n ↦ S.erase n), f x.1 x.2 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_offDiag] at hp
      exact Finset.mem_sigma.mpr ⟨hp.1, Finset.mem_erase.mpr ⟨hp.2.2.symm, hp.2.1⟩⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact Prod.ext heq.1 heq.2
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_erase] at hx
      exact ⟨(x.1, x.2), Finset.mem_offDiag.mpr ⟨hx.1, hx.2.2, hx.2.1.symm⟩, rfl⟩
    · intro _ _
      rfl
  rw [hbij, Finset.sum_sigma']

/-- Asymptotic double harmonic distance sum on dense subsets (Section 4, equation `\eqref{12}`):
for every `c > 0`, there exist `0 < c₁`, `0 < c₂`, and `N₀ ≥ 2` such that every subset
`S ⊆ Fin N` (`N ≥ N₀`) with `c * N ≤ S.card` satisfies
`c₁ * N * log N ≤ ∑_{n ≠ m ∈ S} 1 / |n - m| ≤ c₂ * N * log N`. -/
theorem subset_harmonic_double_sum_sim {c : ℝ} (hc : 0 < c) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : Finset (Fin N), c * (N : ℝ) ≤ (S.card : ℝ) →
        c₁ * (N : ℝ) * Real.log N ≤
            ∑ n ∈ S, ∑ m ∈ S.erase n, 1 / |(n : ℝ) - m| ∧
          ∑ n ∈ S, ∑ m ∈ S.erase n, 1 / |(n : ℝ) - m| ≤
            c₂ * (N : ℝ) * Real.log N := by
  let j₁ : ℕ := Nat.ceil (4 / c ^ 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₁ : ℝ := c ^ 2 / (16 * Real.log 2)
  let N₀ : ℕ := max 3 (2 ^ (2 * j₁ + 2))
  refine ⟨c₁, by positivity, 4, by norm_num, N₀, le_trans (by omega) (le_max_left 3 _), ?_⟩
  intro N hN S hScard
  have hN3 : 3 ≤ N := (le_max_left 3 _).trans hN
  have hN_pow : 2 ^ (2 * j₁ + 2) ≤ N := (le_max_right 3 _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    have hlog3 : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hupper : ∑ n ∈ S, ∑ m ∈ S.erase n, 1 / |(n : ℝ) - m| ≤ 4 * (N : ℝ) * Real.log N := by
    have hsub :
        ∑ n ∈ S, ∑ m ∈ S.erase n, 1 / |(n : ℝ) - m| ≤
          ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, 1 / |(n : ℝ) - m| := by
      have h1 : ∀ n ∈ S, ∑ m ∈ S.erase n, 1 / |(n : ℝ) - m| ≤
          ∑ m ∈ Finset.univ.erase n, 1 / |(n : ℝ) - m| := fun n _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset_erase _ (Finset.subset_univ _))
          (fun _ _ _ ↦ by positivity)
      exact (Finset.sum_le_sum h1).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
    have hdouble := double_sum_inv_dist_eq N (by omega)
    have hIco : ∑ d ∈ Finset.Ico 1 N, (1 : ℝ) / d ≤
        ∑ d ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / d :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right (Nat.le_succ N))
        (fun _ _ _ ↦ by positivity)
    have hH : ∑ d ∈ Finset.Ico 1 N, (1 : ℝ) / d ≤ 2 * Real.log (N : ℝ) := by
      have hsucc := harmonic_sum_succ_le_one_add_log N (by omega)
      linarith
    have htail : 0 ≤ 2 * ((N : ℝ) - 1) := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    calc ∑ n ∈ S, ∑ m ∈ S.erase n, 1 / |(n : ℝ) - m|
        ≤ ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, 1 / |(n : ℝ) - m| := hsub
      _ = 2 * (N : ℝ) * (∑ d ∈ Finset.Ico 1 N, (1 : ℝ) / d) - 2 * ((N : ℝ) - 1) := hdouble
      _ ≤ 2 * (N : ℝ) * (2 * Real.log N) - 0 := by
          refine sub_le_sub (mul_le_mul_of_nonneg_left hH (by positivity)) htail
      _ = 4 * (N : ℝ) * Real.log N := by ring
  refine ⟨?_, hupper⟩
  let j₂ : ℕ := Nat.log 2 N
  have hj_le : 2 * j₁ + 2 ≤ j₂ := Nat.le_log_of_pow_le one_lt_two hN_pow
  have hj₂_pow : 2 ^ j₂ ≤ N := Nat.pow_log_le_self 2 (by omega)
  let bucket : ℕ → ℕ → Finset (Fin N) := fun j r ↦ S.filter (fun n : Fin N ↦ n.val / 2 ^ j = r)
  let K : ℕ → ℕ := fun j ↦ (N - 1) / 2 ^ j + 1
  let P : ℕ → Finset (Fin N × Fin N) := fun j ↦
    (Finset.range (K j)).biUnion (fun r ↦ (bucket j r).offDiag)
  have hj_bound : ∀ j ∈ Finset.Icc j₁ j₂,
      (c ^ 2 / 4) * (N : ℝ) ≤ ((P j).card : ℝ) * (1 / (2 : ℝ) ^ j) := by
    intro j hj
    have hj_mem := Finset.mem_Icc.mp hj
    have hMj_pos : 0 < 2 ^ j := pow_pos (by norm_num) j
    have hMj_le : 2 ^ j ≤ N := (Nat.pow_le_pow_right (by norm_num) hj_mem.2).trans hj₂_pow
    have hpart : S = (Finset.range (K j)).biUnion (bucket j) := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_range, bucket, Finset.mem_filter]
      constructor
      · intro hn
        have hn_le : n.val ≤ N - 1 := Nat.le_pred_of_lt n.isLt
        have hq_lt : n.val / 2 ^ j < K j :=
          Nat.lt_succ_of_le (Nat.div_le_div_right hn_le)
        exact ⟨n.val / 2 ^ j, hq_lt, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩
        exact hn
    have hdisj_b : ((Finset.range (K j)) : Set ℕ).PairwiseDisjoint (bucket j) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      rw [Finset.mem_filter] at hn₁ hn₂
      exact hne (hn₁.2.symm.trans hn₂.2)
    have hS_sum : (S.card : ℝ) = ∑ r ∈ Finset.range (K j), ((bucket j r).card : ℝ) := by
      conv_lhs => rw [hpart, Finset.card_biUnion (fun a ha b hb hab ↦ hdisj_b ha hb hab)]
      push_cast
      rfl
    have hdisj_p :
        ((Finset.range (K j)) : Set ℕ).PairwiseDisjoint (fun r ↦ (bucket j r).offDiag) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rw [Finset.mem_offDiag, Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.1.2.symm.trans hp₂.1.2)
    have hP_card :
        ((P j).card : ℝ) =
          (∑ r ∈ Finset.range (K j), ((bucket j r).card : ℝ) ^ 2) - (S.card : ℝ) := by
      have hnat : (P j).card = ∑ r ∈ Finset.range (K j), (bucket j r).offDiag.card := by
        dsimp only [P]
        exact Finset.card_biUnion (fun a ha b hb hab ↦ hdisj_p ha hb hab)
      rw [hnat, Nat.cast_sum, hS_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
      push_cast
      ring
    have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range (K j))
      (f := fun r ↦ ((bucket j r).card : ℝ))
    rw [← hS_sum, Finset.card_range] at hCS
    have hK_pos : (0 : ℝ) < (K j : ℝ) := by dsimp only [K]; positivity
    have hK_le : (K j : ℝ) ≤ 2 * (N : ℝ) / (2 : ℝ) ^ j := by
      have hdiv_le : (((N - 1) / 2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ j := by
        have h1 : (((N - 1) / 2 ^ j : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
          Nat.cast_div_le
        have h2 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.sub_le N 1
        have h3 : ((N - 1 : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ j := by
          push_cast
          exact div_le_div_of_nonneg_right h2 (by positivity)
        exact h1.trans h3
      have hone_le : 1 ≤ (N : ℝ) / (2 : ℝ) ^ j := by
        rw [one_le_div (by positivity)]
        exact_mod_cast hMj_le
      dsimp only [K]
      push_cast
      rw [mul_div_assoc]
      linarith
    have hcN_sq : (c * (N : ℝ)) ^ 2 ≤ (S.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hScard 2
    have hCS2 : (c * (N : ℝ)) ^ 2 ≤
        (2 * (N : ℝ) / (2 : ℝ) ^ j) * ∑ r ∈ Finset.range (K j), ((bucket j r).card : ℝ) ^ 2 := by
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (K j), ((bucket j r).card : ℝ) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact hcN_sq.trans (hCS.trans (mul_le_mul_of_nonneg_right hK_le hsum_nn))
    have hcoef_pos : 0 < 2 * (N : ℝ) / (2 : ℝ) ^ j := by positivity
    have hsum_sq_ge : (c ^ 2 / 2) * (N : ℝ) * (2 : ℝ) ^ j ≤
        ∑ r ∈ Finset.range (K j), ((bucket j r).card : ℝ) ^ 2 := by
      rw [← div_le_iff₀' hcoef_pos] at hCS2
      refine hCS2.trans_eq' ?_
      have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp [hNpos.ne', h2j]
    have h2j₁ : 4 / c ^ 2 ≤ (2 : ℝ) ^ j₁ := by
      have h1 : 4 / c ^ 2 ≤ (j₁ : ℝ) := Nat.le_ceil _
      have h2 : (j₁ : ℝ) ≤ (2 : ℝ) ^ j₁ := by exact_mod_cast (Nat.lt_two_pow_self (n := j₁)).le
      exact h1.trans h2
    have h2j_ge : 4 / c ^ 2 ≤ (2 : ℝ) ^ j :=
      h2j₁.trans (pow_le_pow_right₀ (by norm_num) hj_mem.1)
    have hScard_le : (S.card : ℝ) ≤ (c ^ 2 / 4) * (N : ℝ) * (2 : ℝ) ^ j := by
      have hSN : (S.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S).trans (by simp)
      have hN_le : (N : ℝ) ≤ (c ^ 2 / 4) * (N : ℝ) * (2 : ℝ) ^ j := by
        have h1 : 1 ≤ (c ^ 2 / 4) * (2 : ℝ) ^ j := by
          have := mul_le_mul_of_nonneg_left h2j_ge (by positivity : 0 ≤ c ^ 2 / 4)
          have hid : c ^ 2 / 4 * (4 / c ^ 2) = 1 := by field_simp [hc.ne']
          linarith
        calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
          _ ≤ (N : ℝ) * ((c ^ 2 / 4) * (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left h1 hNpos.le
          _ = (c ^ 2 / 4) * (N : ℝ) * (2 : ℝ) ^ j := by ring
      exact hSN.trans hN_le
    have hP_ge : (c ^ 2 / 4) * (N : ℝ) * (2 : ℝ) ^ j ≤ ((P j).card : ℝ) := by
      rw [hP_card]; linarith
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    calc (c ^ 2 / 4) * (N : ℝ)
        = ((c ^ 2 / 4) * (N : ℝ) * (2 : ℝ) ^ j) * (1 / (2 : ℝ) ^ j) := by
            field_simp [h2j_pos.ne']
      _ ≤ ((P j).card : ℝ) * (1 / (2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right hP_ge (by positivity)
  have hswap :
      ∑ j ∈ Finset.Icc j₁ j₂, ((P j).card : ℝ) * (1 / (2 : ℝ) ^ j) ≤
        2 * ∑ p ∈ S.offDiag, 1 / |(p.1 : ℝ) - p.2| := by
    have hP_sub : ∀ j : ℕ, P j ⊆ S.offDiag := by
      intro j p hp
      obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hp
      rw [Finset.mem_offDiag] at hpr ⊢
      exact ⟨(Finset.mem_filter.mp hpr.1).1, (Finset.mem_filter.mp hpr.2.1).1, hpr.2.2⟩
    have hrew : ∀ j ∈ Finset.Icc j₁ j₂,
        ((P j).card : ℝ) * (1 / (2 : ℝ) ^ j) =
          ∑ p ∈ S.offDiag, if p ∈ P j then (1 : ℝ) / (2 : ℝ) ^ j else 0 := by
      intro j _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hP_sub j)]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.mem_offDiag] at hp
    have hd_pos : 0 < |(p.1 : ℝ) - p.2| := abs_sub_fin_pos hp.2.2
    let Jp := (Finset.Icc j₁ j₂).filter (fun j ↦ |(p.1 : ℝ) - p.2| < (2 : ℝ) ^ j)
    have hterm_le :
        (∑ j ∈ Finset.Icc j₁ j₂, if p ∈ P j then (1 : ℝ) / (2 : ℝ) ^ j else 0) ≤
          ∑ j ∈ Jp, (1 : ℝ) / (2 : ℝ) ^ j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      obtain ⟨r, _, hpr⟩ := Finset.mem_biUnion.mp hj.2
      rw [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_filter] at hpr
      have hdiv : p.1.val / 2 ^ j = p.2.val / 2 ^ j := hpr.1.2.trans hpr.2.1.2.symm
      simpa using abs_sub_lt_of_div_eq (pow_pos (by norm_num) j) hdiv
    refine hterm_le.trans ?_
    by_cases hJp : Jp.Nonempty
    · let j₀ := Jp.min' hJp
      have hj₀_mem : j₀ ∈ Jp := Finset.min'_mem Jp hJp
      have hj₀_spec : |(p.1 : ℝ) - p.2| < (2 : ℝ) ^ j₀ := (Finset.mem_filter.mp hj₀_mem).2
      have hJp_sub : Jp ⊆ Finset.Icc j₀ j₂ := by
        intro j hj
        have hj1 : j₀ ≤ j := Finset.min'_le Jp j hj
        have hj2 : j ≤ j₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
        exact Finset.mem_Icc.mpr ⟨hj1, hj2⟩
      calc ∑ j ∈ Jp, (1 : ℝ) / (2 : ℝ) ^ j
          ≤ ∑ j ∈ Finset.Icc j₀ j₂, (1 : ℝ) / (2 : ℝ) ^ j :=
              Finset.sum_le_sum_of_subset_of_nonneg hJp_sub (fun _ _ _ ↦ by positivity)
        _ ≤ 2 / (2 : ℝ) ^ j₀ := sum_inv_two_pow_Icc_le j₀ j₂
        _ ≤ 2 / |(p.1 : ℝ) - p.2| := div_le_div_of_nonneg_left (by norm_num) hd_pos hj₀_spec.le
        _ = 2 * (1 / |(p.1 : ℝ) - p.2|) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJp, Finset.sum_empty]
      positivity
  have hsum_lb :
      (c ^ 2 / 4) * (N : ℝ) * ((j₂ + 1 - j₁ : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Icc j₁ j₂, ((P j).card : ℝ) * (1 / (2 : ℝ) ^ j) := by
    calc (c ^ 2 / 4) * (N : ℝ) * ((j₂ + 1 - j₁ : ℕ) : ℝ)
        = ∑ _j ∈ Finset.Icc j₁ j₂, (c ^ 2 / 4) * (N : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.Icc j₁ j₂, ((P j).card : ℝ) * (1 / (2 : ℝ) ^ j) :=
            Finset.sum_le_sum hj_bound
  have hcard_Icc_ge : Real.log (N : ℝ) / (2 * Real.log 2) ≤ ((j₂ + 1 - j₁ : ℕ) : ℝ) := by
    have hlt_pow : N < 2 ^ (j₂ + 1) := Nat.lt_pow_succ_log_self one_lt_two N
    have hlog_lt : Real.log (N : ℝ) ≤ ((j₂ : ℝ) + 1) * Real.log 2 := by
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ (j₂ + 1) := by exact_mod_cast hlt_pow.le
      calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (j₂ + 1)) := Real.log_le_log hNpos h1
        _ = ((j₂ : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have hnat_ge : j₂ + 1 ≤ 2 * (j₂ + 1 - j₁) := by omega
    have hreal_ge : ((j₂ : ℝ) + 1) / 2 ≤ ((j₂ + 1 - j₁ : ℕ) : ℝ) := by
      have : ((j₂ + 1 : ℕ) : ℝ) ≤ 2 * ((j₂ + 1 - j₁ : ℕ) : ℝ) := by exact_mod_cast hnat_ge
      push_cast at this
      linarith
    have hdiv2 : Real.log (N : ℝ) / (2 * Real.log 2) ≤ ((j₂ : ℝ) + 1) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hdiv2.trans hreal_ge
  have hfinal_2 :
      2 * (c₁ * (N : ℝ) * Real.log (N : ℝ)) ≤ 2 * ∑ p ∈ S.offDiag, 1 / |(p.1 : ℝ) - p.2| := by
    have h1 : 2 * (c₁ * (N : ℝ) * Real.log (N : ℝ)) =
        (c ^ 2 / 4) * (N : ℝ) * (Real.log (N : ℝ) / (2 * Real.log 2)) := by
      dsimp only [c₁]; field_simp [hlog2_pos.ne']; ring
    have h2 : (c ^ 2 / 4) * (N : ℝ) * (Real.log (N : ℝ) / (2 * Real.log 2)) ≤
        (c ^ 2 / 4) * (N : ℝ) * ((j₂ + 1 - j₁ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hcard_Icc_ge (by positivity)
    exact h1.trans_le (h2.trans (hsum_lb.trans hswap))
  rw [sum_offDiag_eq S (fun a b ↦ 1 / |(a : ℝ) - b|)] at hfinal_2
  linarith

/-- Characterization of red edges `(Finset.univ.erase n) \ A_0(n)` (Section 4, lines 407–409):
an index `m` lies in `(Finset.univ.erase n) \ dyadicSlopeSet π 0 n` iff `m ≠ n` and
`1 < |π n - π m| / |(n : ℝ) - m|`. -/
theorem mem_sdiff_dyadicSlopeSet_zero_iff {N : ℕ} {π : Fin N → ℝ} {n m : Fin N} :
    m ∈ Finset.univ.erase n \ dyadicSlopeSet π 0 n ↔
      (m ≠ n ∧ 1 < |π n - π m| / |(n : ℝ) - m|) := by
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
    mem_dyadicSlopeSet_zero, not_and, not_le]
  exact ⟨fun h ↦ ⟨h.1, h.2 h.1⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2⟩⟩

/-- Equivalence between the red edges `(Finset.univ.erase n) \ dyadicSlopeSet π 0 n` and the
union `⋃_{j ≥ 1} dyadicSlopeSet π j n`. -/
theorem mem_sdiff_dyadicSlopeSet_zero_iff_exists {N : ℕ} {π : Fin N → ℝ} {n m : Fin N} :
    m ∈ Finset.univ.erase n \ dyadicSlopeSet π 0 n ↔
      ∃ j : ℕ, 1 ≤ j ∧ m ∈ dyadicSlopeSet π j n := by
  rw [mem_sdiff_dyadicSlopeSet_zero_iff]
  constructor
  · rintro ⟨hmn, hgt⟩
    let s : ℝ := |π n - π m| / |(n : ℝ) - m|
    let J : ℕ := Nat.ceil s
    have hsJ : s ≤ (2 : ℝ) ^ (J + 1) := by
      have h1 : s ≤ (J : ℝ) := Nat.le_ceil s
      have h2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
      have h3 : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ (J + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ J)
      exact h1.trans (h2.trans h3)
    have hex : ∃ k : ℕ, s ≤ (2 : ℝ) ^ (k + 1) := ⟨J, hsJ⟩
    classical
    let k := Nat.find hex
    have hk_spec : s ≤ (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
    have hk_gt : (2 : ℝ) ^ k < s := by
      rcases hk : k with _ | k'
      · rw [pow_zero]; exact hgt
      · have hlt : k' < Nat.find hex := by omega
        exact lt_of_not_ge (Nat.find_min hex hlt)
    exact ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k),
      mem_dyadicSlopeSet_succ.mpr ⟨hmn, hk_gt, hk_spec⟩⟩
  · rintro ⟨j, hj, hm⟩
    have hm' := (mem_dyadicSlopeSet_of_pos hj).mp hm
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
    exact ⟨hm'.1, lt_of_le_of_lt h1pow hm'.2.1⟩

/-- Blue and red harmonic edge-sum bounds (Section 4, lines 407–409): if `π : Fin N → ℝ`
satisfies `(1)` (`∑_{m ∈ A_0(n)} 1 / |n - m| ≤ B₁`) and `(2)` (`∑_{m ∈ A_j(n)} 1 / |n - m| ≤ B₂`
for all `j ≥ 1`) with `0 ≤ B₂`, then
`∑ n, ∑ m ∈ dyadicSlopeSet π 0 n, 1 / |n - m| ≤ B₁ * N` and
`∑ n, ∑ m ∈ Finset.univ.erase n \ dyadicSlopeSet π 0 n, 1 / |π n - π m| ≤ 2 * B₂ * N`. -/
theorem harmonic_blue_red_sum_le {N : ℕ} (π : Fin N → ℝ) {B₁ B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (h1 : ∀ n : Fin N, ∑ m ∈ dyadicSlopeSet π 0 n, 1 / |(n : ℝ) - m| ≤ B₁)
    (h2 : ∀ (n : Fin N) (j : ℕ), 1 ≤ j →
      ∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m| ≤ B₂) :
    (∑ n : Fin N, ∑ m ∈ dyadicSlopeSet π 0 n, 1 / |(n : ℝ) - m| ≤ B₁ * (N : ℝ)) ∧
    (∑ n : Fin N, ∑ m ∈ Finset.univ.erase n \ dyadicSlopeSet π 0 n, 1 / |π n - π m| ≤
      2 * B₂ * (N : ℝ)) := by
  have hblue : ∑ n : Fin N, ∑ m ∈ dyadicSlopeSet π 0 n, 1 / |(n : ℝ) - m| ≤ B₁ * (N : ℝ) := by
    calc ∑ n : Fin N, ∑ m ∈ dyadicSlopeSet π 0 n, 1 / |(n : ℝ) - m|
        ≤ ∑ _n : Fin N, B₁ := Finset.sum_le_sum fun n _ ↦ h1 n
      _ = B₁ * (N : ℝ) := by simp [mul_comm]
  refine ⟨hblue, ?_⟩
  let allPairs : Finset (Fin N × Fin N) := Finset.univ ×ˢ Finset.univ
  let J : ℕ := allPairs.sup (fun p ↦ Nat.ceil (|π p.1 - π p.2| / |(p.1 : ℝ) - p.2|)) + 1
  have hslope_le : ∀ n m : Fin N, |π n - π m| / |(n : ℝ) - m| ≤ (2 : ℝ) ^ J := by
    intro n m
    have hmem : (n, m) ∈ allPairs := Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hceil : Nat.ceil (|π n - π m| / |(n : ℝ) - m|) ≤ J :=
      (Finset.le_sup (f := fun p : Fin N × Fin N ↦
        Nat.ceil (|π p.1 - π p.2| / |(p.1 : ℝ) - p.2|)) hmem).trans (Nat.le_succ _)
    have h1 : |π n - π m| / |(n : ℝ) - m| ≤ (J : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
    exact h1.trans h2
  have hred_n : ∀ n : Fin N,
      ∑ m ∈ Finset.univ.erase n \ dyadicSlopeSet π 0 n, 1 / |π n - π m| ≤ 2 * B₂ := by
    intro n
    have hpart :
        Finset.univ.erase n \ dyadicSlopeSet π 0 n =
          (Finset.Icc 1 J).biUnion (fun j ↦ dyadicSlopeSet π j n) := by
      ext m
      rw [mem_sdiff_dyadicSlopeSet_zero_iff, Finset.mem_biUnion]
      constructor
      · rintro ⟨hmn, hgt⟩
        let s : ℝ := |π n - π m| / |(n : ℝ) - m|
        have hsJ : s ≤ (2 : ℝ) ^ J := hslope_le n m
        have hex : ∃ k : ℕ, s ≤ (2 : ℝ) ^ (k + 1) := ⟨J - 1, by
          have : J - 1 + 1 = J := by dsimp only [J]; omega
          simpa [this] using hsJ⟩
        classical
        let k := Nat.find hex
        have hk_spec : s ≤ (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
        have hk_gt : (2 : ℝ) ^ k < s := by
          rcases hk : k with _ | k'
          · rw [pow_zero]; exact hgt
          · have hlt : k' < Nat.find hex := by omega
            exact lt_of_not_ge (Nat.find_min hex hlt)
        have hk_lt : k + 1 ≤ J := by
          by_contra hlt
          have hJ_le : J ≤ k := by omega
          have hpow : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hJ_le
          linarith
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, hk_lt⟩,
          mem_dyadicSlopeSet_succ.mpr ⟨hmn, hk_gt, hk_spec⟩⟩
      · rintro ⟨j, hj, hm⟩
        have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
        have hm' := (mem_dyadicSlopeSet_of_pos hjpos).mp hm
        have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
        exact ⟨hm'.1, lt_of_le_of_lt h1pow hm'.2.1⟩
    have hdisj :
        ((Finset.Icc 1 J : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun j ↦ dyadicSlopeSet π j n) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      have hj₁_pos : 0 < j₁ := by
        rename_i hj₁ _
        exact (Finset.mem_Icc.mp hj₁).1
      have hj₂_pos : 0 < j₂ := by
        rename_i _ hj₂
        exact (Finset.mem_Icc.mp hj₂).1
      have h1 := ((mem_dyadicSlopeSet_of_pos hj₁_pos).mp hm₁).2
      have h2 := ((mem_dyadicSlopeSet_of_pos hj₂_pos).mp hm₂).2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ (j₂ - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      · have : (2 : ℝ) ^ j₂ ≤ (2 : ℝ) ^ (j₁ - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    have hsum_eq :
        ∑ m ∈ Finset.univ.erase n \ dyadicSlopeSet π 0 n, 1 / |π n - π m| =
          ∑ j ∈ Finset.Icc 1 J, ∑ m ∈ dyadicSlopeSet π j n, 1 / |π n - π m| := by
      conv_lhs => rw [hpart, Finset.sum_biUnion (fun a ha b hb hab ↦ hdisj ha hb hab)]
    have hterm_j : ∀ j ∈ Finset.Icc 1 J,
        ∑ m ∈ dyadicSlopeSet π j n, 1 / |π n - π m| ≤ B₂ / (2 : ℝ) ^ (j - 1) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hpoint : ∀ m ∈ dyadicSlopeSet π j n,
          1 / |π n - π m| ≤ (1 / (2 : ℝ) ^ (j - 1)) * (1 / |(n : ℝ) - m|) := by
        intro m hm
        have hm' := (mem_dyadicSlopeSet_of_pos hj1).mp hm
        have hd_pos : 0 < |(n : ℝ) - m| := abs_sub_fin_pos hm'.1.symm
        have hlt : (2 : ℝ) ^ (j - 1) * |(n : ℝ) - m| < |π n - π m| :=
          (lt_div_iff₀ hd_pos).mp hm'.2.1
        have hpos_lhs : 0 < (2 : ℝ) ^ (j - 1) * |(n : ℝ) - m| := by positivity
        calc 1 / |π n - π m|
            ≤ 1 / ((2 : ℝ) ^ (j - 1) * |(n : ℝ) - m|) :=
                one_div_le_one_div_of_le hpos_lhs hlt.le
          _ = (1 / (2 : ℝ) ^ (j - 1)) * (1 / |(n : ℝ) - m|) := by ring
      calc ∑ m ∈ dyadicSlopeSet π j n, 1 / |π n - π m|
          ≤ ∑ m ∈ dyadicSlopeSet π j n, (1 / (2 : ℝ) ^ (j - 1)) * (1 / |(n : ℝ) - m|) :=
              Finset.sum_le_sum hpoint
        _ = (1 / (2 : ℝ) ^ (j - 1)) * ∑ m ∈ dyadicSlopeSet π j n, 1 / |(n : ℝ) - m| :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (2 : ℝ) ^ (j - 1)) * B₂ :=
              mul_le_mul_of_nonneg_left (h2 n j hj1) (by positivity)
        _ = B₂ / (2 : ℝ) ^ (j - 1) := by ring
    have hgeom : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (2 : ℝ) ^ (j - 1) ≤ 2 := by
      have hshift :
          ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (2 : ℝ) ^ (j - 1) =
            ∑ k ∈ Finset.range J, (1 : ℝ) / (2 : ℝ) ^ k := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Icc] at hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_Icc] at hj₁ hj₂
          omega
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _
          rfl
      rw [hshift, sum_inv_two_pow_range]
      have : 0 ≤ 2 / (2 : ℝ) ^ J := by positivity
      linarith
    calc ∑ m ∈ Finset.univ.erase n \ dyadicSlopeSet π 0 n, 1 / |π n - π m|
        = ∑ j ∈ Finset.Icc 1 J, ∑ m ∈ dyadicSlopeSet π j n, 1 / |π n - π m| := hsum_eq
      _ ≤ ∑ j ∈ Finset.Icc 1 J, B₂ / (2 : ℝ) ^ (j - 1) := Finset.sum_le_sum hterm_j
      _ = B₂ * ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (2 : ℝ) ^ (j - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ B₂ * 2 := mul_le_mul_of_nonneg_left hgeom hB₂
      _ = 2 * B₂ := by ring
  calc ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n \ dyadicSlopeSet π 0 n, 1 / |π n - π m|
      ≤ ∑ _n : Fin N, 2 * B₂ := Finset.sum_le_sum fun n _ ↦ hred_n n
    _ = 2 * B₂ * (N : ℝ) := by simp [mul_comm]

/-- Erdős lower-bound Ramsey coloring remark (Section 4, line 410): for every `N ≥ 2`, there
exists a two-coloring of the edges of `K_N` avoiding monochromatic cliques of order `k`, with
`2 * Real.log N ≤ k ≤ 6 * Real.log N`. -/
theorem exists_twoColoring_no_monochromatic_clique_log {N : ℕ} (hN : 2 ≤ N) :
    ∃ (k : ℕ) (C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 2)),
      2 * Real.log (N : ℝ) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ 6 * Real.log (N : ℝ) ∧
      ¬ (⊤ : SimpleGraph (Fin k)).IsContained (C.labelGraph 0) ∧
      ¬ (⊤ : SimpleGraph (Fin k)).IsContained (C.labelGraph 1) := by
  let l : ℕ := Nat.log 2 N
  let k : ℕ := 2 * (l + 1)
  have hl1 : 1 ≤ l := Nat.le_log_of_pow_le one_lt_two (by simpa using hN)
  have hk3 : 3 ≤ k := by dsimp only [k]; omega
  have hk_div : k / 2 = l + 1 := Nat.mul_div_right _ (by norm_num)
  have hN_lt : N < SimpleGraph.cliqueRamsey k k := by
    have h1 : N < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self one_lt_two N
    have h2 : 2 ^ (k / 2) < SimpleGraph.cliqueRamsey k k :=
      SimpleGraph.two_pow_div_two_lt_cliqueRamsey hk3
    rw [hk_div] at h2
    exact h1.trans h2
  have hnot : ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k)) :=
    SimpleGraph.lt_cliqueRamsey_iff.mp hN_lt
  rw [SimpleGraph.isEdgeRamsey₂_iff] at hnot
  push Not at hnot
  obtain ⟨C, hC0, hC1⟩ := hnot
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hlog2_gt : 2 / 3 < Real.log 2 := by
    have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
      have hexp1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nsmul, nsmul_eq_mul]; norm_num
        _ ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 2
        _ < (2 : ℝ) ^ 3 := by norm_num
    have hlt := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlow : 2 * Real.log (N : ℝ) ≤ (k : ℝ) := by
    have h1 : N < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self one_lt_two N
    have h1_r : (N : ℝ) ≤ (2 : ℝ) ^ (l + 1) := by exact_mod_cast h1.le
    have hlogN : Real.log (N : ℝ) ≤ ((l : ℝ) + 1) * Real.log 2 := by
      calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (l + 1)) := Real.log_le_log hNpos h1_r
        _ = ((l : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have hk_cast : (k : ℝ) = 2 * ((l : ℝ) + 1) := by dsimp only [k]; push_cast; ring
    have hmul : ((l : ℝ) + 1) * Real.log 2 ≤ ((l : ℝ) + 1) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_lt.le (by positivity)
    linarith
  have hhi : (k : ℝ) ≤ 6 * Real.log (N : ℝ) := by
    have h2l : 2 ^ l ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2l_r : (2 : ℝ) ^ l ≤ (N : ℝ) := by exact_mod_cast h2l
    have hlogN : (l : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      calc (l : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ l) := by rw [Real.log_pow]
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h2l_r
    have hk_le_nat : k ≤ 4 * l := by dsimp only [k]; omega
    have hk_le : (k : ℝ) ≤ 4 * (l : ℝ) := by exact_mod_cast hk_le_nat
    have h6 : 4 * (l : ℝ) ≤ 6 * ((l : ℝ) * Real.log 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) l]
    linarith
  exact ⟨k, C, hlow, hhi, not_nonempty_iff.mpr hC0, not_nonempty_iff.mpr hC1⟩

end Papers.arxiv_2403_10678

