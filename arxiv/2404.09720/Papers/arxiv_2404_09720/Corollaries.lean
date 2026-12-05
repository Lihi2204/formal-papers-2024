module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Hongliang Lu, "A Stability
   Result for Almost Perfect Matchings", arXiv:2404.09720, https://arxiv.org/abs/2404.09720,
   DOI: https://doi.org/10.1002/jgt.70007. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09720/README.md.
-/

public import Papers.arxiv_2404_09720.Defs
public import Papers.arxiv_2404_09720.ExtremalFamilies
public import Papers.arxiv_2404_09720.IntroResults
public import Papers.arxiv_2404_09720.MainTheorem
public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.MatchingSaturation
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SetFamily.UpwardShift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Comparisons, Corollaries 1.4–1.5, Theorem 1.2, and Witnesses (*arXiv:2404.09720*)

This module formalizes the consequences of the main stability theorem (`main_stability_thm`) from
Mingyang Guo and Hongliang Lu, *"A Stability Result for Almost Perfect Matchings"*
(`arXiv:2404.09720`, *J. Graph Theory* 2026):

1. **Extremal family size comparisons**:
   - `card_extremalFamilyE1_lt_extremalFamilyE0_of_gt` (`k > ℓ + 3`, `1 ≤ ℓ`, large `s`);
   - `card_extremalFamilyE0_le_extremalFamilyE1_of_le` (`3 ≤ k ≤ ℓ + 3`, all `1 ≤ s`);
   - `card_extremalFamilyE1_le_extremalFamilyE0_at_mul_succ` (`3 ≤ k`, `n = k * s + k`, large `s`).
2. **Corollary 1.4 (`stability_exact_add_const`)**: exact edge bound when `n = k * (s + 1) + ℓ`.
3. **Corollary 1.5 (`isPermSubfamily_finMatchingClique_of_gt_extremal`)**: structural stability
   into `finMatchingClique n k s` above
   `max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s))`.
4. **Theorem 1.2 (`frankl_clique_stability`)**: Frankl's clique stability theorem for all `k ≥ 2`,
   combining the `k = 2` graph case (`exists_frankl_clique_stability_two`) and `k ≥ 3`.
5. **Joint non-vacuity and sharpness witnesses**: `exists_joint_stability_witnesses`,
   `exists_main_stability_tightness_witnesses`, `frankl_clique_stability_sharpness`, and
   `isPermSubfamily_finMatchingClique_witness` (proved under standard Lean axioms).
-/

public section

open Finset

namespace Papers.arxiv_2404_09720

/-! ### 1. Cardinality comparisons between `ℰ₀(n, k, s)` and `ℰ₁(n, k, s)` -/

section ExtremalComparisons

private lemma choose_add_sub_choose (m t r : ℕ) :
    (m + t).choose (r + 1) - m.choose (r + 1) = ∑ i ∈ Finset.range t, (m + i).choose r := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hle : m.choose (r + 1) ≤ (m + t).choose (r + 1) :=
      Nat.choose_le_choose (r + 1) (Nat.le_add_right m t)
    rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc, Nat.choose_succ_succ' (m + t) r]
    omega

private lemma choose_ks_sub_choose_ks (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) :
    (k * s + k - 2).choose (k - 1) - (k * s - 1).choose (k - 1) =
      ∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2) := by
  have hk_s : k ≤ k * s := Nat.le_mul_of_pos_right k hs
  have h := choose_add_sub_choose (k * s - 1) (k - 1) (k - 2)
  rwa [show k * s - 1 + (k - 1) = k * s + k - 2 by omega,
    show k - 2 + 1 = k - 1 by omega] at h

private lemma choose_ks_pred_sub_le (k s : ℕ) (hk : 3 ≤ k) (hs : 1 ≤ s) :
    (k * s + k - 3).choose (k - 2) - (k * s - 1).choose (k - 2) ≤
      (k - 2) * (k * s + k - 3).choose (k - 3) := by
  have hk_s : k ≤ k * s := Nat.le_mul_of_pos_right k hs
  have h := choose_add_sub_choose (k * s - 1) (k - 2) (k - 3)
  rw [show k * s - 1 + (k - 2) = k * s + k - 3 by omega,
    show k - 3 + 1 = k - 2 by omega] at h
  rw [h]
  calc ∑ i ∈ Finset.range (k - 2), (k * s - 1 + i).choose (k - 3)
      ≤ ∑ _i ∈ Finset.range (k - 2), (k * s + k - 3).choose (k - 3) :=
        Finset.sum_le_sum fun i hi ↦
          Nat.choose_le_choose (k - 3) (by have := Finset.mem_range.mp hi; omega)
    _ = (k - 2) * (k * s + k - 3).choose (k - 3) := by simp

private lemma choose_succ_le_two_mul (a j : ℕ) (h : 2 * j ≤ a + 1) :
    (a + 1).choose j ≤ 2 * a.choose j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp only [Nat.succ_eq_add_one] at h ⊢
    have hmul : a.choose j' * (j' + 1) ≤ a.choose (j' + 1) * (j' + 1) := calc
      a.choose j' * (j' + 1) ≤ a.choose j' * (a - j') := Nat.mul_le_mul_left _ (by omega)
      _ = a.choose (j' + 1) * (j' + 1) := (Nat.choose_succ_right_eq a j').symm
    have hch : a.choose j' ≤ a.choose (j' + 1) :=
      Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j')
    rw [Nat.choose_succ_succ' a j']
    omega

private lemma choose_add_le_two_pow_mul (m t j : ℕ) (h : 2 * j ≤ m + 1) :
    (m + t).choose j ≤ 2 ^ t * m.choose j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, pow_succ']
    calc (m + t + 1).choose j ≤ 2 * (m + t).choose j := choose_succ_le_two_mul (m + t) j (by omega)
      _ ≤ 2 * (2 ^ t * m.choose j) := Nat.mul_le_mul_left 2 ih
      _ = 2 * 2 ^ t * m.choose j := (Nat.mul_assoc 2 (2 ^ t) _).symm

private lemma mul_choose_lt_choose_pred {k c : ℕ} (hk : 4 ≤ k) :
    ∃ s₀ : ℕ, ∀ ⦃s : ℕ⦄, s₀ < s →
      c * (k * s + k - 3).choose (k - 3) < (k * s - 1).choose (k - 2) := by
  let r : ℕ := k - 2
  refine ⟨c * r * 2 ^ r + k + 2, fun s hs ↦ ?_⟩
  have hk_s : k ≤ k * s := Nat.le_mul_of_pos_right k (by omega)
  have h2k_s : 2 * k ≤ k * s := by
    calc 2 * k = k * 2 := Nat.mul_comm 2 k
      _ ≤ k * s := Nat.mul_le_mul_left k (by omega : 2 ≤ s)
  let m : ℕ := k * s - 1
  have hm_add : m + r = k * s + k - 3 := by omega
  have hpow : (m + r).choose (r - 1) ≤ 2 ^ r * m.choose (r - 1) :=
    choose_add_le_two_pow_mul m r (r - 1) (by omega)
  have hch_pos : 0 < m.choose (r - 1) := Nat.choose_pos (by omega : r - 1 ≤ m)
  have hmul_eq : r * m.choose r = m.choose (r - 1) * (m - (r - 1)) := by
    have h := Nat.choose_succ_right_eq m (r - 1)
    rw [show r - 1 + 1 = r by omega] at h; linarith
  have hm_gt : c * r * 2 ^ r < m - (r - 1) := by
    have hks_ge : 4 * s ≤ k * s := Nat.mul_le_mul_right s hk; omega
  have hstrict : r * (c * (m + r).choose (r - 1)) < r * m.choose r := calc
    r * (c * (m + r).choose (r - 1)) ≤ r * (c * (2 ^ r * m.choose (r - 1))) :=
        Nat.mul_le_mul_left r (Nat.mul_le_mul_left c hpow)
    _ = m.choose (r - 1) * (c * r * 2 ^ r) := by ring
    _ < m.choose (r - 1) * (m - (r - 1)) := Nat.mul_lt_mul_of_pos_left hm_gt hch_pos
    _ = r * m.choose r := hmul_eq.symm
  have hlt := Nat.lt_of_mul_lt_mul_left hstrict
  rwa [hm_add] at hlt

/-- For `k > ℓ + 3` and `1 ≤ ℓ`, `#(extremalFamilyE1 (k * (s + 1) + ℓ) k s) <
#(extremalFamilyE0 (k * (s + 1) + ℓ) k s)` for all sufficiently large `s`. -/
theorem card_extremalFamilyE1_lt_extremalFamilyE0_of_gt {k ℓ : ℕ} (hk : ℓ + 3 < k)
    (hℓ : 1 ≤ ℓ) :
    ∃ s₀ : ℕ, ∀ ⦃s : ℕ⦄, s₀ < s →
      #(extremalFamilyE1 (k * (s + 1) + ℓ) k s) < #(extremalFamilyE0 (k * (s + 1) + ℓ) k s) := by
  obtain ⟨s₀, hs₀⟩ := mul_choose_lt_choose_pred (c := (k - 2) ^ 2) (by omega : 4 ≤ k)
  refine ⟨max s₀ 1, fun s hs ↦ ?_⟩
  have hs1 : 1 ≤ s := by omega
  have hs₀' : s₀ < s := lt_of_le_of_lt (le_max_left _ _) hs
  let n : ℕ := k * (s + 1) + ℓ
  have hn_lo : k * s + k ≤ n := by dsimp [n]; rw [mul_add, mul_one]; omega
  have hk_s : k ≤ k * s := Nat.le_mul_of_pos_right k hs1
  have hE0 := card_extremalFamilyE0 (n := n) (k := k) (s := s) (by omega) hs1 hn_lo
  have hE1 := card_extremalFamilyE1 (n := n) (k := k) (s := s) (by omega) hs1 hn_lo
  have hsub1 : n - (k * s + k - 1) = ℓ + 1 := by dsimp [n]; rw [mul_add, mul_one]; omega
  have hsub2 : n - (k * s + k - 2) = ℓ + 2 := by dsimp [n]; rw [mul_add, mul_one]; omega
  have hch_le0 : (k * s - 1).choose (k - 1) ≤ (k * s + k - 2).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  let A : ℕ := (k * s - 1).choose (k - 2)
  let B : ℕ := (k * s + k - 3).choose (k - 2)
  have hAB : A ≤ B := Nat.choose_le_choose (k - 2) (by omega)
  have hsum1_ge : (k - 1) * A ≤ ∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2) := calc
    (k - 1) * A = ∑ _i ∈ Finset.range (k - 1), A := by simp
    _ ≤ ∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2) :=
        Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose (k - 2) (by omega)
  have hmul_B_sub_A : (k - 2) * (B - A) < A := calc
    (k - 2) * (B - A) ≤ (k - 2) * ((k - 2) * (k * s + k - 3).choose (k - 3)) :=
        Nat.mul_le_mul_left _ (choose_ks_pred_sub_le k s (by omega) hs1)
    _ = (k - 2) ^ 2 * (k * s + k - 3).choose (k - 3) := by ring
    _ < A := hs₀ hs₀'
  have hmul_B_lt : (k - 2) * B < (k - 1) * A := calc
    (k - 2) * B = (k - 2) * (B - A) + (k - 2) * A := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hAB]
    _ < A + (k - 2) * A := Nat.add_lt_add_right hmul_B_sub_A _
    _ = (k - 1) * A := by rw [show k - 1 = 1 + (k - 2) by omega, add_mul, one_mul]
  have hfinal : (ℓ + 2) * (k * s + k - 3).choose (k - 2) <
      ∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2) :=
    ((Nat.mul_le_mul_right B (by omega : ℓ + 2 ≤ k - 2)).trans_lt hmul_B_lt).trans_le hsum1_ge
  change #(extremalFamilyE1 n k s) < #(extremalFamilyE0 n k s)
  rw [hE0, hE1, hsub1, hsub2, Nat.add_sub_assoc hch_le0, choose_ks_sub_choose_ks k s (by omega) hs1]
  omega

/-- For `3 ≤ k`, `k ≤ ℓ + 3`, and `1 ≤ s`,
`#(extremalFamilyE0 (k * (s + 1) + ℓ) k s) ≤ #(extremalFamilyE1 (k * (s + 1) + ℓ) k s)`. -/
theorem card_extremalFamilyE0_le_extremalFamilyE1_of_le {k ℓ s : ℕ} (hk : 3 ≤ k)
    (hkℓ : k ≤ ℓ + 3) (hs : 1 ≤ s) :
    #(extremalFamilyE0 (k * (s + 1) + ℓ) k s) ≤ #(extremalFamilyE1 (k * (s + 1) + ℓ) k s) := by
  let n : ℕ := k * (s + 1) + ℓ
  have hn_lo : k * s + k ≤ n := by dsimp [n]; rw [mul_add, mul_one]; omega
  have hk_s : k ≤ k * s := Nat.le_mul_of_pos_right k hs
  have hE0 := card_extremalFamilyE0 (n := n) (k := k) (s := s) (by omega) hs hn_lo
  have hE1 := card_extremalFamilyE1 (n := n) (k := k) (s := s) (by omega) hs hn_lo
  have hsub1 : n - (k * s + k - 1) = ℓ + 1 := by dsimp [n]; rw [mul_add, mul_one]; omega
  have hsub2 : n - (k * s + k - 2) = ℓ + 2 := by dsimp [n]; rw [mul_add, mul_one]; omega
  have hch_le0 : (k * s - 1).choose (k - 1) ≤ (k * s + k - 2).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  let C : ℕ := (k * s + k - 3).choose (k - 2)
  have hC_pos : 1 ≤ C := Nat.choose_pos (by omega : k - 2 ≤ k * s + k - 3)
  have hterm_lt : ∀ i ∈ Finset.range (k - 2),
      (k * s - 1 + i).choose (k - 2) + 1 ≤ C := fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    let a : ℕ := k * s - 1 + i
    have hpos : 1 ≤ a.choose (k - 3) := Nat.choose_pos (by omega : k - 3 ≤ a)
    have hpas := Nat.choose_succ_succ' a (k - 3)
    rw [show k - 3 + 1 = k - 2 by omega] at hpas
    exact (by omega : a.choose (k - 2) + 1 ≤ (a + 1).choose (k - 2)).trans
      (Nat.choose_le_choose (k - 2) (by omega : a + 1 ≤ k * s + k - 3))
  have hsum_bd : (∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2)) + (k - 2) ≤
      (k - 1) * C := by
    rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ,
      show k * s - 1 + (k - 2) = k * s + k - 3 by omega]
    calc (∑ i ∈ Finset.range (k - 2), (k * s - 1 + i).choose (k - 2)) + C + (k - 2)
        = (∑ i ∈ Finset.range (k - 2), ((k * s - 1 + i).choose (k - 2) + 1)) + C := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          omega
      _ ≤ (∑ _i ∈ Finset.range (k - 2), C) + C :=
          Nat.add_le_add_right (Finset.sum_le_sum hterm_lt) C
      _ = (k - 2 + 1) * C := by simp [add_mul]
  let d : ℕ := (ℓ + 2) - (k - 1)
  have hsum_all :
      (∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2)) + (ℓ + 1) ≤
        (ℓ + 2) * (k * s + k - 3).choose (k - 2) := by
    rw [show ℓ + 1 = (k - 2) + d by omega, show ℓ + 2 = (k - 1) + d by omega, add_mul]
    calc (∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2)) + ((k - 2) + d)
        = ((∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2)) + (k - 2)) + d := by omega
      _ ≤ (k - 1) * C + d * C := Nat.add_le_add hsum_bd (Nat.le_mul_of_pos_right d hC_pos)
  change #(extremalFamilyE0 n k s) ≤ #(extremalFamilyE1 n k s)
  rw [hE0, hE1, hsub1, hsub2, Nat.add_sub_assoc hch_le0, choose_ks_sub_choose_ks k s (by omega) hs]
  omega

/-- For `3 ≤ k`, `#(extremalFamilyE1 (k * s + k) k s) ≤ #(extremalFamilyE0 (k * s + k) k s)`
for all sufficiently large `s` (with equality at `k = 3`). -/
theorem card_extremalFamilyE1_le_extremalFamilyE0_at_mul_succ {k : ℕ} (hk : 3 ≤ k) :
    ∃ s₀ : ℕ, ∀ ⦃s : ℕ⦄, s₀ < s →
      #(extremalFamilyE1 (k * s + k) k s) ≤ #(extremalFamilyE0 (k * s + k) k s) := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · refine ⟨0, fun s hs ↦ ?_⟩
    have hE0 := card_extremalFamilyE0 (n := 3 * s + 3) (k := 3) (s := s) (by decide) hs le_rfl
    have hE1 := card_extremalFamilyE1 (n := 3 * s + 3) (k := 3) (s := s) (by decide) hs le_rfl
    have htel := choose_ks_sub_choose_ks 3 s (by decide) hs
    rw [show 3 - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
      show 3 - 2 = 1 by rfl] at htel
    simp only [Nat.choose_one_right] at htel
    have hch_le : (3 * s - 1).choose 2 ≤ (3 * s + 3 - 2).choose 2 :=
      Nat.choose_le_choose 2 (by omega)
    rw [hE0, hE1, show 3 * s + 3 - (3 * s + 3 - 1) = 1 by omega,
      show 3 * s + 3 - (3 * s + 3 - 2) = 2 by omega,
      show 3 * s + 3 - 3 = 3 * s by omega, show 3 - 2 = 1 by rfl, Nat.choose_one_right,
      Nat.add_sub_assoc hch_le, htel]
    omega
  · obtain ⟨s₀, hs₀⟩ := mul_choose_lt_choose_pred (c := 2 * (k - 2)) hk4
    refine ⟨max s₀ 1, fun s hs ↦ ?_⟩
    have hs1 : 1 ≤ s := by omega
    have hs₀' : s₀ < s := lt_of_le_of_lt (le_max_left _ _) hs
    have hk_s : k ≤ k * s := Nat.le_mul_of_pos_right k hs1
    have hE0 := card_extremalFamilyE0 (n := k * s + k) (k := k) (s := s) (by omega) hs1 le_rfl
    have hE1 := card_extremalFamilyE1 (n := k * s + k) (k := k) (s := s) (by omega) hs1 le_rfl
    have hch_le0 : (k * s - 1).choose (k - 1) ≤ (k * s + k - 2).choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (by omega)
    let A : ℕ := (k * s - 1).choose (k - 2)
    let B : ℕ := (k * s + k - 3).choose (k - 2)
    have hAB : A ≤ B := Nat.choose_le_choose (k - 2) (by omega)
    have hsum1_ge : 3 * A ≤ ∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2) := calc
      3 * A ≤ (k - 1) * A := Nat.mul_le_mul_right A (by omega : 3 ≤ k - 1)
      _ = ∑ _i ∈ Finset.range (k - 1), A := by simp
      _ ≤ ∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2) :=
          Finset.sum_le_sum fun i _ ↦ Nat.choose_le_choose (k - 2) (by omega)
    have h2B_sub_A : 2 * (B - A) < A := calc
      2 * (B - A) ≤ 2 * ((k - 2) * (k * s + k - 3).choose (k - 3)) :=
          Nat.mul_le_mul_left 2 (choose_ks_pred_sub_le k s (by omega) hs1)
      _ = 2 * (k - 2) * (k * s + k - 3).choose (k - 3) := by ring
      _ < A := hs₀ hs₀'
    have h2B_le_3A : 2 * B ≤ 3 * A := calc
      2 * B = 2 * (B - A) + 2 * A := by rw [← Nat.mul_add, Nat.sub_add_cancel hAB]
      _ ≤ A + 2 * A := Nat.add_le_add_right h2B_sub_A.le _
      _ = 3 * A := by ring
    have hfinal : 2 * (k * s + k - 3).choose (k - 2) ≤
        ∑ i ∈ Finset.range (k - 1), (k * s - 1 + i).choose (k - 2) :=
      h2B_le_3A.trans hsum1_ge
    rw [hE0, hE1, show k * s + k - (k * s + k - 1) = 1 by omega,
      show k * s + k - (k * s + k - 2) = 2 by omega, Nat.add_sub_assoc hch_le0,
      choose_ks_sub_choose_ks k s (by omega) hs1]
    omega

end ExtremalComparisons

/-! ### 2. Corollaries 1.4–1.5 and Theorem 1.2 -/

section Corollaries

private lemma real_mul_succ_add_le (k s : ℕ) {β : ℝ} (hβ : 0 < β) (hk : 1 ≤ k) (c : ℕ)
    (hs : Nat.ceil (((c : ℝ) + 2) / (β * (k : ℝ))) < s) :
    ((k * s + k + c : ℕ) : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hs_real : ((c : ℝ) + 2) / (β * (k : ℝ)) < (s : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hs)
  have hlt : (c : ℝ) + 2 < β * ((k * s : ℕ) : ℝ) := by
    have := (div_lt_iff₀ (by positivity : 0 < β * (k : ℝ))).mp hs_real
    push_cast; linarith only [this]
  have hcast : ((k * s + k + c : ℕ) : ℝ) = ((k * s : ℕ) : ℝ) + (k : ℝ) + (c : ℝ) := by
    push_cast; rfl
  linarith only [hcast, hlt]

private lemma real_mul_succ_le (k s : ℕ) {β : ℝ} (hβ : 0 < β) (hk : 1 ≤ k)
    (hs : Nat.ceil ((2 : ℝ) / (β * (k : ℝ))) < s) :
    ((k * s + k : ℕ) : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 := by
  simpa using real_mul_succ_add_le k s hβ hk 0 (by simpa using hs)

/-- **Corollary 1.4**: for any integers `k ≥ 3` and `ℓ ≥ 1`, there exists `s₀ > 0` such that
every non-trivial `k`-uniform hypergraph `ℱ` on `n = k * (s + 1) + ℓ` vertices (`s > s₀`) with
`setMatchingNum ℱ ≤ s` has cardinality at most `#(extremalFamilyE0 n k s)` if `k > ℓ + 3`, and at
most `#(extremalFamilyE1 n k s)` if `k ≤ ℓ + 3`. -/
theorem stability_exact_add_const {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    ∃ s₀ : ℕ, 0 < s₀ ∧
      ∀ ⦃n s : ℕ⦄, s₀ < s → n = k * (s + 1) + ℓ →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          (ℱ : Set (Finset (Fin n))).Sized k →
          HasNoIsolatedVertex ℱ →
          setMatchingNum ℱ ≤ s →
          #ℱ ≤ if ℓ + 3 < k then #(extremalFamilyE0 n k s) else #(extremalFamilyE1 n k s) := by
  obtain ⟨β, hβ_pos, s₁, hs₁_pos, hmain⟩ := main_stability_thm hk
  let s₂ : ℕ := Nat.ceil (((ℓ : ℝ) + 2) / (β * (k : ℝ)))
  by_cases hcmp : ℓ + 3 < k
  · obtain ⟨s₃, hs₃⟩ := card_extremalFamilyE1_lt_extremalFamilyE0_of_gt hcmp hℓ
    refine ⟨max s₁ (max s₂ s₃), lt_of_lt_of_le hs₁_pos (le_max_left _ _), ?_⟩
    intro n s hs hn ℱ hsz hiso hm
    subst hn
    have hn_lo : k * s + k ≤ k * (s + 1) + ℓ := by rw [mul_add, mul_one]; omega
    have hn_hi : ((k * (s + 1) + ℓ : ℕ) : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 := by
      rw [show k * (s + 1) + ℓ = k * s + k + ℓ by rw [mul_add, mul_one]]
      exact real_mul_succ_add_le k s hβ_pos (by omega) ℓ
        (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs)
    have hmax := hmain (lt_of_le_of_lt (le_max_left _ _) hs) hn_lo hn_hi hsz hiso hm
    have hlt := hs₃ (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcmp h]
    exact hmax.trans (max_le le_rfl hlt.le)
  · refine ⟨max s₁ s₂, lt_of_lt_of_le hs₁_pos (le_max_left _ _), ?_⟩
    intro n s hs hn ℱ hsz hiso hm
    subst hn
    have hn_lo : k * s + k ≤ k * (s + 1) + ℓ := by rw [mul_add, mul_one]; omega
    have hn_hi : ((k * (s + 1) + ℓ : ℕ) : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 := by
      rw [show k * (s + 1) + ℓ = k * s + k + ℓ by rw [mul_add, mul_one]]
      exact real_mul_succ_add_le k s hβ_pos (by omega) ℓ (lt_of_le_of_lt (le_max_right _ _) hs)
    have hmax := hmain (lt_of_le_of_lt (le_max_left _ _) hs) hn_lo hn_hi hsz hiso hm
    have hs_pos : 1 ≤ s := Nat.succ_le_of_lt (lt_trans hs₁_pos
      (lt_of_le_of_lt (le_max_left _ _) hs))
    have hle := card_extremalFamilyE0_le_extremalFamilyE1_of_le hk (by omega : k ≤ ℓ + 3) hs_pos
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcmp]
    exact hmax.trans (max_le hle le_rfl)

private lemma isPermSubfamily_finMatchingClique_of_nonIsolated_card_le {n k s : ℕ}
    (hm : k * s + k - 1 ≤ n) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    {S : Finset (Fin n)} (hFS : ∀ F ∈ ℱ, F ⊆ S) (hScard : #S ≤ k * s + k - 1) :
    IsPermSubfamily ℱ (finMatchingClique n k s) := by
  classical
  let T : Finset (Fin n) := finInitialSegment n (k * (s + 1) - 1)
  have hTcard : #T = k * (s + 1) - 1 :=
    card_finInitialSegment_of_le (by rwa [mul_add, mul_one])
  have hST : #S ≤ #T := by rw [hTcard, mul_add, mul_one]; exact hScard
  obtain ⟨B, hBT, hBcard⟩ := exists_subset_card_eq hST
  have hcard_c : #(univ \ S) = #(univ \ B) := by
    rw [card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, hBcard]
  let e₁ : ↥S ≃ ↥B := Fintype.equivOfCardEq (by simp [hBcard])
  let e₂ : ↥(univ \ S) ≃ ↥(univ \ B) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_c])
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ if hx : x ∈ S then (e₁ ⟨x, hx⟩).1
        else (e₂ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).1
      invFun := fun y ↦ if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1
        else (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ S
        · simp [hx, (e₁ ⟨x, hx⟩).2]
        · simp [hx, (mem_sdiff.mp (e₂ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).2).2]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ B
        · simp [hy, (e₁.symm ⟨y, hy⟩).2]
        · simp [hy, (mem_sdiff.mp (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).2).2] }
  refine IsPermSubfamily.subset_of_perm σ fun A' hA' ↦ ?_
  obtain ⟨A, hAℱ, rfl⟩ := mem_image.mp hA'
  rw [mem_finMatchingClique]
  refine ⟨by rw [card_map, hsz hAℱ], fun y hy ↦ ?_⟩
  obtain ⟨x, hxA, rfl⟩ := mem_map.mp hy
  exact mem_finInitialSegment.mp (hBT (by simp [σ, hFS A hAℱ hxA]))

/-- **Corollary 1.5**: for every `k ≥ 3`, there exist `β > 0` and `s₀ > 0` such that whenever
`s > s₀`, `k * s + k ≤ n ≤ (1 + β) * k * s + k - 2`, and `ℱ` is a `k`-uniform hypergraph on `Fin n`
with `setMatchingNum ℱ ≤ s` and
`max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s)) < #ℱ`, `ℱ` is isomorphic up to vertex
permutation to a subfamily of `finMatchingClique n k s`. -/
theorem isPermSubfamily_finMatchingClique_of_gt_extremal {k : ℕ} (hk : 3 ≤ k) :
    ∃ β : ℝ, 0 < β ∧ ∃ s₀ : ℕ, 0 < s₀ ∧
      ∀ ⦃n s : ℕ⦄, s₀ < s → k * s + k ≤ n →
        (n : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          (ℱ : Set (Finset (Fin n))).Sized k →
          setMatchingNum ℱ ≤ s →
          max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s)) < #ℱ →
          IsPermSubfamily ℱ (finMatchingClique n k s) := by
  classical
  obtain ⟨β, hβ_pos, s₀, hs₀_pos, hmain⟩ := main_stability_thm hk
  refine ⟨β, hβ_pos, s₀, hs₀_pos, fun n s hs hn_lo hn_hi ℱ hsz hm hgt ↦ ?_⟩
  let S : Finset (Fin n) := univ.filter fun v ↦ ∃ F ∈ ℱ, v ∈ F
  have hFS : ∀ F ∈ ℱ, F ⊆ S := fun F hF v hv ↦ mem_filter.mpr ⟨mem_univ v, F, hF, hv⟩
  by_cases hScard : #S ≤ k * s + k - 1
  · exact isPermSubfamily_finMatchingClique_of_nonIsolated_card_le
      (by omega : k * s + k - 1 ≤ n) hsz hFS hScard
  · exfalso
    have hm_S : k * s + k ≤ #S := by omega
    have hS_n : #S ≤ n := by simpa only [Fintype.card_fin] using card_le_univ S
    have hS_hi : (#S : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 :=
      (Nat.cast_le.mpr hS_n).trans hn_hi
    let e : ↥S ≃ Fin (#S) := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let ℱ_S : Finset (Finset ↥S) := induceSubtype S ℱ
    let 𝒢 : Finset (Finset (Fin (#S))) := ℱ_S.image (Finset.map e.toEmbedding)
    have hsz_𝒢 : (𝒢 : Set (Finset (Fin (#S)))).Sized k := fun B hB ↦ by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      simpa only [card_map] using sized_induceSubtype S hsz hA
    have hiso_S : HasNoIsolatedVertex ℱ_S := by
      rw [hasNoIsolatedVertex_iff]
      intro v
      obtain ⟨F, hF, hvF⟩ := (mem_filter.mp v.2).2
      let A : Finset ↥S := F.subtype (· ∈ S)
      have hA_map : A.map ⟨Subtype.val, Subtype.val_injective⟩ = F := by
        ext x
        simp only [A, mem_map, Function.Embedding.coeFn_mk, mem_subtype, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hFS F hF hx, hx⟩⟩
      exact ⟨A, mem_induceSubtype.mpr (hA_map ▸ hF), mem_subtype.mpr hvF⟩
    have hiso_𝒢 : HasNoIsolatedVertex 𝒢 := (hasNoIsolatedVertex_image_equiv e ℱ_S).mpr hiso_S
    have hm_𝒢 : setMatchingNum 𝒢 ≤ s := by
      rw [setMatchingNum_image_equiv e ℱ_S]
      exact (setMatchingNum_induceSubtype_le S ℱ).trans hm
    have h𝒢_card : #𝒢 = #ℱ := by
      have hind_eq : induceSubfamily ℱ S = ℱ := by
        ext F; simp only [mem_induceSubfamily, and_iff_left_iff_imp]; exact hFS F
      calc #𝒢 = #ℱ_S := card_image_of_injective _ (Finset.map_injective e.toEmbedding)
        _ = #(induceSubfamily ℱ S) := card_induceSubtype S ℱ
        _ = #ℱ := by rw [hind_eq]
    have hbd := hmain hs hm_S hS_hi hsz_𝒢 hiso_𝒢 hm_𝒢
    have hmono : max (#(extremalFamilyE0 (#S) k s)) (#(extremalFamilyE1 (#S) k s)) ≤
        max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s)) :=
      max_le_max (card_extremalFamilyE0_mono hS_n) (card_extremalFamilyE1_mono hS_n)
    omega

/-- **Theorem 1.2 (`clique-sta`)**: for every `k ≥ 2`, there exists `s₀ > 0` such that for all
`s > s₀`, every non-trivial `k`-uniform hypergraph `ℱ` on `Fin (k * s + k)` with
`setMatchingNum ℱ ≤ s` satisfies `#ℱ ≤ #(extremalFamilyE0 (k * s + k) k s)`. -/
theorem frankl_clique_stability {k : ℕ} (hk : 2 ≤ k) :
    ∃ s₀ : ℕ, 0 < s₀ ∧
      ∀ ⦃s : ℕ⦄, s₀ < s →
        ∀ ⦃ℱ : Finset (Finset (Fin (k * s + k)))⦄,
          (ℱ : Set (Finset (Fin (k * s + k)))).Sized k →
          HasNoIsolatedVertex ℱ →
          setMatchingNum ℱ ≤ s →
          #ℱ ≤ #(extremalFamilyE0 (k * s + k) k s) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact exists_frankl_clique_stability_two
  · obtain ⟨β, hβ_pos, s₁, hs₁_pos, hmain⟩ := main_stability_thm hk3
    obtain ⟨s₂, hs₂⟩ := card_extremalFamilyE1_le_extremalFamilyE0_at_mul_succ hk3
    let s₃ : ℕ := Nat.ceil ((2 : ℝ) / (β * (k : ℝ)))
    refine ⟨max s₁ (max s₂ s₃), lt_of_lt_of_le hs₁_pos (le_max_left _ _), ?_⟩
    intro s hs ℱ hsz hiso hm
    have hn_hi := real_mul_succ_le k s hβ_pos (by omega)
      (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hs)
    have hmax := hmain (lt_of_le_of_lt (le_max_left _ _) hs) le_rfl hn_hi hsz hiso hm
    have hcmp := hs₂ (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs)
    exact hmax.trans (max_le le_rfl hcmp)

end Corollaries

/-! ### 3. Joint non-vacuity and sharpness witnesses -/

section Witnesses

private lemma s_le_setMatchingNum_initialSegment {n k s : ℕ} (hk : 2 ≤ k) (hn : k * s + k ≤ n) :
    ∀ {ℱ : Finset (Finset (Fin n))},
      (∀ A : Finset (Fin n), #A = k → (∀ x ∈ A, x.val < k * s + k - 2) → A ∈ ℱ) →
      s ≤ setMatchingNum ℱ := by
  intro ℱ hℱ
  let block : Fin s → Finset (Fin n) := fun i ↦
    univ.filter fun x : Fin n ↦ i.val * k ≤ x.val ∧ x.val < (i.val + 1) * k
  have hcard : ∀ i : Fin s, #(block i) = k := fun i ↦ by
    have him : (block i).image Fin.val = Finset.Ico (i.val * k) ((i.val + 1) * k) := by
      ext m
      simp only [block, mem_image, mem_filter, mem_univ, true_and, mem_Ico]
      refine ⟨fun ⟨x, hx, hxm⟩ ↦ hxm ▸ hx, fun hm ↦ ?_⟩
      have h1 : (i.val + 1) * k ≤ s * k := Nat.mul_le_mul_right k i.isLt
      rw [Nat.mul_comm s k] at h1
      exact ⟨⟨m, by omega⟩, hm, rfl⟩
    rw [← card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico, add_mul, one_mul,
      Nat.add_sub_cancel_left]
  have hdisj : ∀ i j : Fin s, i ≠ j → Disjoint (block i) (block j) := fun i j hij ↦ by
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hxi' := (mem_filter.mp hxi).2
    have hxj' := (mem_filter.mp hxj).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have h1 : (i.val + 1) * k ≤ j.val * k := Nat.mul_le_mul_right k hlt; omega
    · have h1 : (j.val + 1) * k ≤ i.val * k := Nat.mul_le_mul_right k hlt; omega
  have hinj : Function.Injective block := fun i j hEq ↦ by
    by_contra hij
    have h0 : Disjoint (block i) (block i) := hEq ▸ hdisj i j hij
    rw [disjoint_self, Finset.bot_eq_empty] at h0
    have hc := hcard i; rw [h0, card_empty] at hc; omega
  let M : Finset (Finset (Fin n)) := univ.image block
  have hM : IsSetMatching M ℱ := by
    rw [isSetMatching_iff]
    refine ⟨fun A hA ↦ ?_, fun A hA B hB hAB ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      refine hℱ (block i) (hcard i) fun x hx ↦ ?_
      have h1 : (i.val + 1) * k ≤ s * k := Nat.mul_le_mul_right k i.isLt
      rw [Nat.mul_comm s k] at h1
      have hx_lt := (mem_filter.mp hx).2.2; omega
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      obtain ⟨j, _, rfl⟩ := mem_image.mp hB
      exact hdisj i j fun h ↦ hAB (congrArg block h)
  calc s = #(univ : Finset (Fin s)) := (Fintype.card_fin s).symm
    _ = #M := (card_image_of_injective _ hinj).symm
    _ ≤ setMatchingNum ℱ := le_setMatchingNum_of_isSetMatching hM

private lemma exists_admissible_mul_succ {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) (s₀ s₁ : ℕ) :
    ∃ s : ℕ, s₀ < s ∧ s₁ < s ∧ 2 ≤ s ∧
      ((k * s + k : ℕ) : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 := by
  let s : ℕ := max (max s₀ s₁) (max (Nat.ceil ((2 : ℝ) / (β * (k : ℝ)))) 1) + 1
  have h1 : 1 < s := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _))
    (Nat.lt_succ_self _)
  exact ⟨s, lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (Nat.lt_succ_self _),
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (Nat.lt_succ_self _),
    by omega,
    real_mul_succ_le k s hβ hk (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
      (Nat.lt_succ_self _))⟩

/-- Exact matching number of `extremalFamilyE0 n k s` for `2 ≤ k`, `1 ≤ s`, and `k * s + k ≤ n`. -/
theorem setMatchingNum_extremalFamilyE0_eq {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hn : k * s + k ≤ n) :
    setMatchingNum (extremalFamilyE0 n k s) = s :=
  le_antisymm (setMatchingNum_extremalFamilyE0_le hk hs)
    (s_le_setMatchingNum_initialSegment hk hn fun _ hAk hlt ↦
      mem_extremalFamilyE0.mpr ⟨hAk, Or.inl hlt⟩)

/-- Exact matching number of `extremalFamilyE1 n k s` for `2 ≤ k`, `1 ≤ s`, and `k * s + k ≤ n`. -/
theorem setMatchingNum_extremalFamilyE1_eq {n k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hn : k * s + k ≤ n) :
    setMatchingNum (extremalFamilyE1 n k s) = s :=
  le_antisymm (setMatchingNum_extremalFamilyE1_le (by omega) hs)
    (s_le_setMatchingNum_initialSegment hk hn fun _ hAk hlt ↦
      mem_extremalFamilyE1.mpr ⟨hAk, Or.inl hlt⟩)

/-- Joint non-vacuity witness for `main_stability_thm`: for any `k ≥ 3`, `β > 0`, and `s₀ : ℕ`,
there exist `n` and `s > s₀` satisfying `k * s + k ≤ n ≤ (1 + β) * (k * s) + k - 2` such that
both `extremalFamilyE0 n k s` and `extremalFamilyE1 n k s` jointly satisfy all hypotheses of
`main_stability_thm`. -/
theorem exists_joint_stability_witnesses {k : ℕ} (hk : 3 ≤ k) {β : ℝ} (hβ : 0 < β) (s₀ : ℕ) :
    ∃ n s : ℕ, s₀ < s ∧ k * s + k ≤ n ∧
      (n : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 ∧
      (extremalFamilyE0 n k s : Set (Finset (Fin n))).Sized k ∧
      HasNoIsolatedVertex (extremalFamilyE0 n k s) ∧
      setMatchingNum (extremalFamilyE0 n k s) ≤ s ∧
      (extremalFamilyE1 n k s : Set (Finset (Fin n))).Sized k ∧
      HasNoIsolatedVertex (extremalFamilyE1 n k s) ∧
      setMatchingNum (extremalFamilyE1 n k s) ≤ s := by
  obtain ⟨s, hs_gt, _, hs2, hn_hi⟩ := exists_admissible_mul_succ (by omega : 1 ≤ k) hβ s₀ 0
  have hs_pos : 1 ≤ s := by omega
  exact ⟨k * s + k, s, hs_gt, le_rfl, hn_hi,
    sized_extremalFamilyE0 (k * s + k) k s,
    hasNoIsolatedVertex_extremalFamilyE0 (by omega) hs_pos le_rfl,
    setMatchingNum_extremalFamilyE0_le (by omega) hs_pos,
    sized_extremalFamilyE1 (k * s + k) k s,
    hasNoIsolatedVertex_extremalFamilyE1 (by omega) hs_pos le_rfl,
    setMatchingNum_extremalFamilyE1_le (by omega) hs_pos⟩

/-- Tightness witnesses for `main_stability_thm`: for any `k ≥ 3`, `β > 0`, and `s₀ : ℕ`, both
`extremalFamilyE0` and `extremalFamilyE1` satisfy all hypotheses of `main_stability_thm` with exact
matching number `s` and attain equality in `max (#(extremalFamilyE0 n k s))
(#(extremalFamilyE1 n k s))` on admissible `(n, s)` pairs with `s₀ < s`. -/
theorem exists_main_stability_tightness_witnesses {k : ℕ} (hk : 3 ≤ k) {β : ℝ} (hβ : 0 < β)
    (s₀ : ℕ) :
    (∃ n s : ℕ, s₀ < s ∧ k * s + k ≤ n ∧
      (n : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 ∧
      (extremalFamilyE0 n k s : Set (Finset (Fin n))).Sized k ∧
      HasNoIsolatedVertex (extremalFamilyE0 n k s) ∧
      setMatchingNum (extremalFamilyE0 n k s) = s ∧
      #(extremalFamilyE0 n k s) =
        max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s))) ∧
    (∃ n s : ℕ, s₀ < s ∧ k * s + k ≤ n ∧
      (n : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 ∧
      (extremalFamilyE1 n k s : Set (Finset (Fin n))).Sized k ∧
      HasNoIsolatedVertex (extremalFamilyE1 n k s) ∧
      setMatchingNum (extremalFamilyE1 n k s) = s ∧
      #(extremalFamilyE1 n k s) =
        max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s))) := by
  constructor
  · obtain ⟨s₁, hs₁⟩ := card_extremalFamilyE1_le_extremalFamilyE0_at_mul_succ hk
    obtain ⟨s, hs_gt, hs₁_lt, hs2, hn_hi⟩ := exists_admissible_mul_succ (by omega : 1 ≤ k) hβ s₀ s₁
    have hs_pos : 1 ≤ s := by omega
    exact ⟨k * s + k, s, hs_gt, le_rfl, hn_hi,
      sized_extremalFamilyE0 (k * s + k) k s,
      hasNoIsolatedVertex_extremalFamilyE0 (by omega) hs_pos le_rfl,
      setMatchingNum_extremalFamilyE0_eq (by omega) hs_pos le_rfl,
      (max_eq_left (hs₁ hs₁_lt)).symm⟩
  · let s : ℕ := max s₀ (Nat.ceil (((k : ℝ) + 2) / (β * (k : ℝ)))) + 1
    let n : ℕ := k * (s + 1) + k
    have hs_gt : s₀ < s := Nat.lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _)
    have hs_pos : 1 ≤ s := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hs_gt)
    have hn_eq : n = k * s + k + k := by dsimp [n]; rw [mul_add, mul_one]
    have hn_lo : k * s + k ≤ n := by rw [hn_eq]; exact Nat.le_add_right _ _
    have hn_hi : (n : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 := by
      rw [hn_eq]
      exact real_mul_succ_add_le k s hβ (by omega) k
        (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_succ_self _))
    have hle := card_extremalFamilyE0_le_extremalFamilyE1_of_le hk (by omega : k ≤ k + 3) hs_pos
    exact ⟨n, s, hs_gt, hn_lo, hn_hi,
      sized_extremalFamilyE1 n k s,
      hasNoIsolatedVertex_extremalFamilyE1 (by omega) hs_pos hn_lo,
      setMatchingNum_extremalFamilyE1_eq (by omega) hs_pos hn_lo,
      (max_eq_right hle).symm⟩

/-- Sharpness and exact evaluation witness for `frankl_clique_stability`: for every `k ≥ 2` and
`s ≥ 1`, `extremalFamilyE0 (k * s + k) k s` is `k`-uniform, has no isolated vertex, has matching
number exactly `s`, and has cardinality
`(k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) - (k * s - 1).choose (k - 1) + 1`. -/
theorem frankl_clique_stability_sharpness {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) :
    (extremalFamilyE0 (k * s + k) k s : Set (Finset (Fin (k * s + k)))).Sized k ∧
      HasNoIsolatedVertex (extremalFamilyE0 (k * s + k) k s) ∧
      setMatchingNum (extremalFamilyE0 (k * s + k) k s) = s ∧
      #(extremalFamilyE0 (k * s + k) k s) =
        (k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) -
          (k * s - 1).choose (k - 1) + 1 := by
  have hcard := card_extremalFamilyE0 hk hs (n := k * s + k) le_rfl
  have hk_pos : 1 ≤ k * s + k := by nlinarith
  rw [show k * s + k - (k * s + k - 1) = 1 by omega] at hcard
  exact ⟨sized_extremalFamilyE0 (k * s + k) k s,
    hasNoIsolatedVertex_extremalFamilyE0 hk hs le_rfl,
    setMatchingNum_extremalFamilyE0_eq hk hs le_rfl, hcard⟩

/-- Non-vacuity witness for `isPermSubfamily_finMatchingClique_of_gt_extremal`: for every
`k ≥ 3`, `β > 0`, and `s₀ : ℕ`, there exist `n` and `s > s₀` satisfying the hypothesis regime such
that `finMatchingClique n k s` strictly exceeds
`max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s))` and satisfies all hypotheses of
Corollary 1.5. -/
theorem isPermSubfamily_finMatchingClique_witness {k : ℕ} (hk : 3 ≤ k) {β : ℝ} (hβ : 0 < β)
    (s₀ : ℕ) :
    ∃ n s : ℕ, s₀ < s ∧ k * s + k ≤ n ∧
      (n : ℝ) ≤ (1 + β) * ((k * s : ℕ) : ℝ) + (k : ℝ) - 2 ∧
      (finMatchingClique n k s : Set (Finset (Fin n))).Sized k ∧
      setMatchingNum (finMatchingClique n k s) ≤ s ∧
      max (#(extremalFamilyE0 n k s)) (#(extremalFamilyE1 n k s)) <
        #(finMatchingClique n k s) ∧
      IsPermSubfamily (finMatchingClique n k s) (finMatchingClique n k s) := by
  obtain ⟨s₁, hs₁⟩ := card_extremalFamilyE1_le_extremalFamilyE0_at_mul_succ hk
  obtain ⟨s, hs_gt, hs₁_lt, hs2, hn_hi⟩ := exists_admissible_mul_succ (by omega : 1 ≤ k) hβ s₀ s₁
  let n : ℕ := k * s + k
  have hcl_card : #(finMatchingClique n k s) = (k * (s + 1) - 1).choose k :=
    card_finMatchingClique n k s (by dsimp [n]; rw [mul_add, mul_one]; omega)
  have hpas : (k * (s + 1) - 1).choose k =
      (k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) := by
    have h1 : k * (s + 1) - 1 = (k * s + k - 2) + 1 := by rw [mul_add, mul_one]; omega
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, hk1, Nat.choose_succ_succ', ← hk1, add_comm]
  have hE0_card : #(extremalFamilyE0 n k s) =
      (k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) -
        (k * s - 1).choose (k - 1) + 1 := by
    have h := card_extremalFamilyE0 (n := n) (k := k) (s := s) (by omega) (by omega) le_rfl
    have hsub : n - (k * s + k - 1) = 1 := by dsimp [n]; omega
    rwa [hsub] at h
  have h2k_le_ks : 2 * k ≤ k * s := by
    calc 2 * k = k * 2 := Nat.mul_comm 2 k
      _ ≤ k * s := Nat.mul_le_mul_left k hs2
  have hch_gt1 : 1 < (k * s - 1).choose (k - 1) := by
    have hpas1 := Nat.choose_succ_succ' (k * s - 2) (k - 2)
    rw [show k * s - 2 + 1 = k * s - 1 by omega, show k - 2 + 1 = k - 1 by omega] at hpas1
    have h1 : 1 ≤ (k * s - 2).choose (k - 2) := Nat.choose_pos (by omega : k - 2 ≤ k * s - 2)
    have h2 : 1 ≤ (k * s - 2).choose (k - 1) := Nat.choose_pos (by omega : k - 1 ≤ k * s - 2)
    omega
  have hch_le : (k * s - 1).choose (k - 1) ≤ (k * s + k - 2).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hE0_lt : #(extremalFamilyE0 n k s) < #(finMatchingClique n k s) := by
    rw [hcl_card, hpas, hE0_card]; omega
  exact ⟨n, s, hs_gt, le_rfl, hn_hi,
    sized_finMatchingClique n k s,
    setMatchingNum_finMatchingClique_le n k s (by omega),
    max_lt hE0_lt ((hs₁ hs₁_lt).trans_lt hE0_lt),
    isPermSubfamily_refl _⟩

end Witnesses

end Papers.arxiv_2404_09720
