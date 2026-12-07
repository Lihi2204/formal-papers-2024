module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Marijn J. H. Heule,
   Bernardo Subercaseaux, "PackIt! Gamified Rectangle Packing", arXiv:2403.12195 (v2),
   https://arxiv.org/abs/2403.12195v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12195.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Row Perfect Packings for 2 × (n² / 2) (`arXiv:2403.12195v2`)

Constructively proves that every `2 × (n² / 2)` grid with `n ≥ 2` even admits a perfect PackIt!
packing under standard Lean axioms. First builds a general two-row horizontal packing compiler
taking any row assignment `Fin K → Bool` and turn-length assignment `Fin K → ℕ` summing to `N`
on each row; then instantiates it across the three cases of `gamma 2 (n ^ 2 / 2)`.

## Main declarations

- `admitsPerfectPacking_two_mul_half_sq`: for every even `n ≥ 2`,
  `AdmitsPerfectPacking 2 (n ^ 2 / 2)`.
- `admitsPerfectPacking_two_mul_half_sq_of_dvd`: divisibility variant with `2 ∣ n`.

## Source correspondence

- `results.tex` (lines 436--439): perfect packing existence for
  `2 × (n² / 2)` when `n ≥ 2` is even.
- `proof_2xn2.tex` (lines 1--157): constructive three-case proof
  based on the expansion gap `gamma 2 (n ^ 2 / 2)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_12195

open Combinatorics.Grid

/-! ### Section 1: General Two-Row Packing Builder -/

private def twoRowOffset {K : ℕ} (row : Fin K → Bool) (len : Fin K → ℕ) (t : Fin K) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 < t.1 ∧ row j = row t), len j

private def twoRowMove {K : ℕ} (row : Fin K → Bool) (len : Fin K → ℕ)
    (hlen_pos : ∀ t : Fin K, 1 ≤ len t) (t : Fin K) : GenIntRect 2 :=
  mkGridRect (if row t then 1 else 0) (twoRowOffset row len t) 1 (len t) (by omega) (hlen_pos t)

private lemma twoRowOffset_add_len_le {N K : ℕ} (row : Fin K → Bool) (len : Fin K → ℕ)
    (hrow0 : (∑ t : Fin K, if row t = false then len t else 0) = N)
    (hrow1 : (∑ t : Fin K, if row t = true then len t else 0) = N) (t : Fin K) :
    twoRowOffset row len t + len t ≤ N := by
  let S : Finset (Fin K) :=
    Finset.univ.filter (fun j : Fin K ↦ j.1 < t.1 ∧ row j = row t)
  let T : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦ row j = row t)
  have ht_not : t ∉ S := by simp [S]
  have hsub : insert t S ⊆ T := by
    rw [Finset.insert_subset_iff]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, fun j hj ↦ ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
  calc
    twoRowOffset row len t + len t = len t + ∑ j ∈ S, len j := add_comm _ _
    _ = ∑ j ∈ insert t S, len j := (Finset.sum_insert ht_not).symm
    _ ≤ ∑ j ∈ T, len j := Finset.sum_le_sum_of_subset hsub
    _ = ∑ j : Fin K, (if row j = row t then len j else 0) := by
      simp only [T, Finset.sum_filter]
    _ = N := by
      cases row t
      · simp [hrow0]
      · simp [hrow1]

private lemma twoRowMove_fits {N K : ℕ} (row : Fin K → Bool) (len : Fin K → ℕ)
    (hlen_pos : ∀ t : Fin K, 1 ≤ len t)
    (hrow0 : (∑ t : Fin K, if row t = false then len t else 0) = N)
    (hrow1 : (∑ t : Fin K, if row t = true then len t else 0) = N) (t : Fin K) :
    rectFits 2 N (twoRowMove row len hlen_pos t) := by
  rw [twoRowMove, rectFits_mkGridRect_iff]
  exact ⟨by cases row t <;> simp, twoRowOffset_add_len_le row len hrow0 hrow1 t⟩

private lemma twoRowOffset_add_len_le_of_lt {K : ℕ} (row : Fin K → Bool) (len : Fin K → ℕ)
    {j t : Fin K} (hjt : j.1 < t.1) (hrow : row j = row t) :
    twoRowOffset row len j + len j ≤ twoRowOffset row len t := by
  let Sj : Finset (Fin K) :=
    Finset.univ.filter (fun u : Fin K ↦ u.1 < j.1 ∧ row u = row j)
  let St : Finset (Fin K) :=
    Finset.univ.filter (fun u : Fin K ↦ u.1 < t.1 ∧ row u = row t)
  have hj_not : j ∉ Sj := by simp [Sj]
  have hsub : insert j Sj ⊆ St := by
    rw [Finset.insert_subset_iff]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt, hrow⟩, fun u hu ↦ ?_⟩
    have hu' := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.1.trans hjt, hu'.2.trans hrow⟩
  calc
    twoRowOffset row len j + len j = len j + ∑ u ∈ Sj, len u := add_comm _ _
    _ = ∑ u ∈ insert j Sj, len u := (Finset.sum_insert hj_not).symm
    _ ≤ ∑ u ∈ St, len u := Finset.sum_le_sum_of_subset hsub

private lemma twoRowMove_disjoint {K : ℕ} (row : Fin K → Bool) (len : Fin K → ℕ)
    (hlen_pos : ∀ t : Fin K, 1 ≤ len t) {j t : Fin K} (hjt : j.1 < t.1) :
    Disjoint (twoRowMove row len hlen_pos t).toFinset
      (twoRowMove row len hlen_pos j).toFinset := by
  rw [Finset.disjoint_left]
  intro x hxt hxj
  rw [GenIntRect.mem_toFinset] at hxt hxj
  have hx0t := hxt 0
  have hx1t := hxt 1
  have hx0j := hxj 0
  have hx1j := hxj 1
  simp only [twoRowMove, mkGridRect_lower_zero, mkGridRect_upper_zero,
    mkGridRect_lower_one, mkGridRect_upper_one] at hx0t hx1t hx0j hx1j
  by_cases hrow : row j = row t
  · have hle := twoRowOffset_add_len_le_of_lt row len hjt hrow
    have hj_pos := hlen_pos j
    have ht_pos := hlen_pos t
    omega
  · cases hjr : row j <;> cases htr : row t <;> simp_all <;> omega

private lemma admitsPerfectPacking_of_two_row {N K : ℕ} (row : Fin K → Bool) (len : Fin K → ℕ)
    (hlen : ∀ t : Fin K, 1 ≤ len t ∧ (len t = t.1 + 1 ∨ len t = t.1 + 2))
    (hrow0 : (∑ t : Fin K, if row t = false then len t else 0) = N)
    (hrow1 : (∑ t : Fin K, if row t = true then len t else 0) = N) :
    AdmitsPerfectPacking 2 N := by
  have hlen_pos : ∀ t : Fin K, 1 ≤ len t := fun t ↦ (hlen t).1
  let empty : Matrix (Fin 2) (Fin N) Bool := Matrix.of fun _ _ ↦ false
  let moves : List (GenIntRect 2) := List.ofFn (twoRowMove row len hlen_pos)
  have hlen_m : moves.length = K := List.length_ofFn
  have hval : IsValidSequenceFrom 2 N empty 1 moves := by
    intro i hi
    have hik : i < K := hlen_m ▸ hi
    have hget : moves[i]'hi = twoRowMove row len hlen_pos ⟨i, hik⟩ := by
      simp [moves]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hget]
      exact twoRowMove_fits row len hlen_pos hrow0 hrow1 ⟨i, hik⟩
    · rw [hget, twoRowMove, card_toFinset_mkGridRect, one_mul]
      rcases (hlen ⟨i, hik⟩).2 with h1 | h2
      · exact Or.inl (by dsimp at h1; omega)
      · exact Or.inr (by dsimp at h2; omega)
    · rw [Finset.disjoint_left]
      intro x hxR hxU
      rw [mem_usedAfter_iff, matrixUsedCells_false] at hxU
      rcases hxU with hxEmpty | ⟨S, hSm, hxS⟩
      · simp at hxEmpty
      · rcases List.mem_iff_getElem.mp hSm with ⟨j, hj, rfl⟩
        have hji : j < i := by
          rw [List.length_take] at hj
          omega
        have hjk : j < K := hji.trans hik
        have hget_j : (moves.take i)[j]'hj = twoRowMove row len hlen_pos ⟨j, hjk⟩ := by
          rw [List.getElem_take]
          simp [moves]
        rw [hget] at hxR
        rw [hget_j] at hxS
        exact Finset.disjoint_left.mp
          (twoRowMove_disjoint row len hlen_pos hji) hxR hxS
  have hcov : usedAfter empty moves = gridBoxFinset 2 N := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · refine usedAfter_subset_gridBoxFinset empty moves fun R hR ↦ ?_
      rcases List.mem_iff_getElem.mp hR with ⟨i, hi, rfl⟩
      exact (hval i hi).2.1
    · rw [card_gridBoxFinset, card_usedAfter_of_valid hval, matrixUsedCells_false,
        Finset.card_empty, zero_add]
      let e : Fin moves.length ≃ Fin K := (Fin.castOrderIso hlen_m).toEquiv
      have hsum_moves :
          (∑ i : Fin moves.length, (moves[i.1]).toFinset.card) = ∑ t : Fin K, len t := by
        refine Fintype.sum_equiv e _ len fun i ↦ ?_
        have hget_i : moves[i.1] = twoRowMove row len hlen_pos (e i) := by
          simp only [moves, List.getElem_ofFn, e]
          rfl
        rw [hget_i, twoRowMove, card_toFinset_mkGridRect, one_mul]
      have hsum_rows :
          (∑ t : Fin K, len t) =
            (∑ t : Fin K, if row t = false then len t else 0) +
              (∑ t : Fin K, if row t = true then len t else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        cases row t <;> simp
      rw [hsum_moves, hsum_rows, hrow0, hrow1]
      omega
  rw [admitsPerfectPacking_iff]
  exact ⟨moves, (isPerfectPacking_iff).mpr ((isPerfectPackingFrom_iff).mpr ⟨hval, hcov⟩)⟩

/-! ### Section 2: Sum and Triangular Helpers -/

private lemma sum_fin_add_one (k : ℕ) : (∑ t : Fin k, (t.1 + 1)) = tri k := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) k, ← tri_eq_sum_range]

private lemma sum_fin_ite_lt {k M : ℕ} (hM : M ≤ k) (f : ℕ → ℕ) :
    (∑ t : Fin k, if t.1 < M then f t.1 else 0) = ∑ i ∈ Finset.range M, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < M then f i else 0) k, ← Finset.sum_filter]
  have hfil : (Finset.range k).filter (fun i ↦ i < M) = Finset.range M := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfil]

private lemma sum_fin_ite_lt_add_one {k M : ℕ} (hM : M ≤ k) :
    (∑ t : Fin k, if t.1 < M then t.1 + 1 else 0) = tri M := by
  rw [sum_fin_ite_lt hM (fun i ↦ i + 1), ← tri_eq_sum_range]

private lemma sum_fin_ite_lt_one {k M : ℕ} (hM : M ≤ k) :
    (∑ t : Fin k, if t.1 < M then (1 : ℕ) else 0) = M := by
  rw [sum_fin_ite_lt hM (fun _ ↦ 1)]
  simp

private lemma sum_fin_ite_eq {k a : ℕ} (ha : a < k) (c : ℕ) :
    (∑ t : Fin k, if t.1 = a then c else 0) = c := by
  have heq : (∑ t : Fin k, if t.1 = a then c else 0) =
      ∑ t : Fin k, if t = ⟨a, ha⟩ then c else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [Fin.ext_iff]
  rw [heq]
  simp

private lemma sum_row_true_of_total {N k : ℕ} (row : Fin k → Bool) (len : Fin k → ℕ)
    (htot : (∑ t : Fin k, len t) = 2 * N)
    (hrow0 : (∑ t : Fin k, if row t = false then len t else 0) = N) :
    (∑ t : Fin k, if row t = true then len t else 0) = N := by
  have hsum :
      (∑ t : Fin k, if row t = false then len t else 0) +
        (∑ t : Fin k, if row t = true then len t else 0) = ∑ t : Fin k, len t := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by cases row t <;> simp
  omega

private lemma sum_len_lt_eq {k g N : ℕ} (hgk : g ≤ k) (htri_g : tri k + g = 2 * N) :
    (∑ t : Fin k, (t.1 + 1 + if t.1 < g then 1 else 0)) = 2 * N := by
  have h1 :
      (∑ t : Fin k, (t.1 + 1 + if t.1 < g then 1 else 0)) =
        (∑ t : Fin k, (t.1 + 1)) + (∑ t : Fin k, if t.1 < g then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
  rw [h1, sum_fin_add_one, sum_fin_ite_lt_one hgk, htri_g]

private lemma sum_row_false_punctured {k : ℕ} (a b M₁ M₂ : ℕ) (ha : a < k) (hM₁ : M₁ ≤ k)
    (hM₂ : M₂ ≤ k) (row : Fin k → Bool) (len : Fin k → ℕ)
    (hpt : ∀ t : Fin k,
      (if row t = false then len t else 0) + (if t.1 = a then b else 0) =
        (if t.1 < M₁ then t.1 + 1 else 0) + (if t.1 < M₂ then 1 else 0)) :
    (∑ t : Fin k, if row t = false then len t else 0) + b = tri M₁ + M₂ := by
  have hsum :
      (∑ t : Fin k, if row t = false then len t else 0) +
          (∑ t : Fin k, if t.1 = a then b else 0) =
        (∑ t : Fin k, if t.1 < M₁ then t.1 + 1 else 0) +
          (∑ t : Fin k, if t.1 < M₂ then 1 else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ hpt t
  rwa [sum_fin_ite_eq ha, sum_fin_ite_lt_add_one hM₁, sum_fin_ite_lt_one hM₂] at hsum

private lemma le_K_two_mul_half_sq {n : ℕ} (hn_even : Even n) (hn_ge : 2 ≤ n) :
    n ≤ K 2 (n ^ 2 / 2) := by
  rcases even_iff_two_dvd.mp hn_even with ⟨m, hm⟩
  have hN : 2 * (n ^ 2 / 2) = n ^ 2 := by
    have : n ^ 2 = 2 * (2 * m * m) := by rw [hm]; ring
    omega
  rw [K_def, ← tri_le_iff_le_tau, hN]
  have h2t := two_mul_tri n
  nlinarith

/-! ### Section 3: Three Cases for `2 × (n² / 2)` -/

private lemma case_gamma_le_half {n : ℕ} (hn_even : Even n) (hn_ge : 2 ≤ n)
    (hg_le : gamma 2 (n ^ 2 / 2) ≤ n / 2) :
    AdmitsPerfectPacking 2 (n ^ 2 / 2) := by
  set N := n ^ 2 / 2
  set k := K 2 N
  set g := gamma 2 N
  rcases even_iff_two_dvd.mp hn_even with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by omega
  have h2N : 2 * N = n ^ 2 := by
    have : n ^ 2 = 2 * (2 * m * m) := by rw [hm]; ring
    omega
  have hnk : n ≤ k := le_K_two_mul_half_sq hn_even hn_ge
  have hgk : g ≤ k := gamma_le_K 2 N
  have htri_g : tri k + g = 2 * N := tri_K_add_gamma 2 N
  by_cases hge : g = n / 2
  · let row : Fin k → Bool := fun t ↦ decide (n - 1 ≤ t.1)
    let len : Fin k → ℕ := fun t ↦ (t.1 + 1) + (if t.1 < g then 1 else 0)
    have hlen : ∀ t : Fin k, 1 ≤ len t ∧ (len t = t.1 + 1 ∨ len t = t.1 + 2) := by
      intro t
      dsimp only [len]
      split_ifs <;> omega
    have htot : (∑ t : Fin k, len t) = 2 * N := sum_len_lt_eq hgk htri_g
    have hrow0 : (∑ t : Fin k, if row t = false then len t else 0) = N := by
      have hgn : g ≤ n - 1 := by omega
      have hsplit :
          (∑ t : Fin k, if row t = false then len t else 0) =
            (∑ t : Fin k, if t.1 < n - 1 then t.1 + 1 else 0) +
              (∑ t : Fin k, if t.1 < g then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [row, len]
        simp only [decide_eq_false_iff_not]
        split_ifs <;> omega
      rw [hsplit, sum_fin_ite_lt_add_one (by omega : n - 1 ≤ k), sum_fin_ite_lt_one hgk]
      have h2t := two_mul_tri (n - 1)
      have hm2 : n / 2 = m := by omega
      have hnm : (n - 1) * ((n - 1) + 1) + 2 * (n / 2) = n ^ 2 := by
        rw [hm2, hm]
        zify [show 1 ≤ 2 * m by omega]
        ring
      omega
    exact admitsPerfectPacking_of_two_row row len hlen hrow0
      (sum_row_true_of_total row len htot hrow0)
  · have hg_lt : g < n / 2 := by omega
    let a := n / 2 + g - 1
    have hga : g ≤ a := by omega
    have han : a < n - 1 := by omega
    let row : Fin k → Bool := fun t ↦ decide (n ≤ t.1 ∨ t.1 = a)
    let len : Fin k → ℕ := fun t ↦ (t.1 + 1) + (if t.1 < g then 1 else 0)
    have hlen : ∀ t : Fin k, 1 ≤ len t ∧ (len t = t.1 + 1 ∨ len t = t.1 + 2) := by
      intro t
      dsimp only [len]
      split_ifs <;> omega
    have htot : (∑ t : Fin k, len t) = 2 * N := sum_len_lt_eq hgk htri_g
    have hrow0 : (∑ t : Fin k, if row t = false then len t else 0) = N := by
      have hsplit := sum_row_false_punctured a (a + 1) n g
        (by omega : a < k) hnk hgk row len fun t ↦ by
          dsimp only [row, len]
          simp only [decide_eq_false_iff_not]
          split_ifs <;> omega
      have h2t := two_mul_tri n
      have ha1 : a + 1 = m + g := by omega
      have hnm : n * (n + 1) + 2 * g = 2 * N + 2 * (a + 1) := by
        rw [h2N, ha1, hm]
        ring
      omega
    exact admitsPerfectPacking_of_two_row row len hlen hrow0
      (sum_row_true_of_total row len htot hrow0)

private lemma case_half_lt_gamma_lt_pred {n : ℕ} (hn_even : Even n) (hn_ge : 2 ≤ n)
    (hg_gt : n / 2 < gamma 2 (n ^ 2 / 2)) (hg_lt : gamma 2 (n ^ 2 / 2) < n - 1) :
    AdmitsPerfectPacking 2 (n ^ 2 / 2) := by
  set N := n ^ 2 / 2
  set k := K 2 N
  set g := gamma 2 N
  rcases even_iff_two_dvd.mp hn_even with ⟨m, hm⟩
  have h2N : 2 * N = n ^ 2 := by
    have : n ^ 2 = 2 * (2 * m * m) := by rw [hm]; ring
    omega
  have hnk : n ≤ k := le_K_two_mul_half_sq hn_even hn_ge
  have htri_g : tri k + g = 2 * N := tri_K_add_gamma 2 N
  let i := g - n / 2
  have hi_pos : 1 ≤ i := by omega
  have hig : i - 1 < g + 1 := by omega
  have hg1_le : g + 1 ≤ n - 1 := by omega
  let row : Fin k → Bool := fun t ↦ decide (t.1 = i - 1 ∨ n - 1 ≤ t.1)
  let len : Fin k → ℕ :=
    fun t ↦ (t.1 + 1) + (if t.1 < g + 1 ∧ t.1 ≠ i - 1 then 1 else 0)
  have hlen : ∀ t : Fin k, 1 ≤ len t ∧ (len t = t.1 + 1 ∨ len t = t.1 + 2) := by
    intro t
    dsimp only [len]
    split_ifs <;> omega
  have htot : (∑ t : Fin k, len t) = 2 * N := by
    have hsplit :
        (∑ t : Fin k, len t) + (∑ t : Fin k, if t.1 = i - 1 then 1 else 0) =
          (∑ t : Fin k, (t.1 + 1)) + (∑ t : Fin k, if t.1 < g + 1 then 1 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [len]
      split_ifs <;> omega
    rw [sum_fin_ite_eq (by omega : i - 1 < k), sum_fin_add_one,
      sum_fin_ite_lt_one (by omega : g + 1 ≤ k)] at hsplit
    omega
  have hrow0 : (∑ t : Fin k, if row t = false then len t else 0) = N := by
    have hsplit := sum_row_false_punctured (i - 1) ((i - 1) + 2) (n - 1) (g + 1)
      (by omega : i - 1 < k) (by omega : n - 1 ≤ k) (by omega : g + 1 ≤ k) row len fun t ↦ by
        dsimp only [row, len]
        simp only [decide_eq_false_iff_not]
        split_ifs <;> omega
    have h2t := two_mul_tri (n - 1)
    have hnm : (n - 1) * ((n - 1) + 1) + 2 * (g + 1) = n ^ 2 + 2 * (i - 1 + 2) := by
      have hi_eq : i = g - m := by omega
      rw [hi_eq, hm]
      zify [show 1 ≤ 2 * m by omega, show m ≤ g by omega, show 1 ≤ g - m by omega]
      ring
    omega
  exact admitsPerfectPacking_of_two_row row len hlen hrow0
    (sum_row_true_of_total row len htot hrow0)

private lemma case_pred_le_gamma {n : ℕ} (hn_even : Even n) (hn_ge : 2 ≤ n)
    (hg_gt : n / 2 < gamma 2 (n ^ 2 / 2)) (hg_ge : n - 1 ≤ gamma 2 (n ^ 2 / 2)) :
    AdmitsPerfectPacking 2 (n ^ 2 / 2) := by
  have hn_ne2 : n ≠ 2 := by
    rintro rfl
    have hk2 : K 2 2 = 2 := by
      rw [K_def, tau_eq_iff, tri_def, tri_def]
      norm_num
    have hg2 : gamma 2 (2 ^ 2 / 2) = 1 := by
      rw [show 2 ^ 2 / 2 = 2 by norm_num, gamma_def, hk2, tri_def]
    omega
  have hn_ne4 : n ≠ 4 := by
    rintro rfl
    have hk8 : K 2 8 = 5 := by
      rw [K_def, tau_eq_iff, tri_def, tri_def]
      norm_num
    have hg4 : gamma 2 (4 ^ 2 / 2) = 1 := by
      rw [show 4 ^ 2 / 2 = 8 by norm_num, gamma_def, hk8, tri_def]
    omega
  set N := n ^ 2 / 2
  set k := K 2 N
  set g := gamma 2 N
  rcases even_iff_two_dvd.mp hn_even with ⟨m, hm⟩
  have hm_ge : 3 ≤ m := by omega
  have h2N : 2 * N = n ^ 2 := by
    have : n ^ 2 = 2 * (2 * m * m) := by rw [hm]; ring
    omega
  have hnk : n ≤ k := le_K_two_mul_half_sq hn_even hn_ge
  have hgk : g ≤ k := gamma_le_K 2 N
  have htri_g : tri k + g = 2 * N := tri_K_add_gamma 2 N
  let i := n / 2 - 2
  have hi_pos : 1 ≤ i := by omega
  have hin : i - 1 < n - 1 := by omega
  let row : Fin k → Bool := fun t ↦ decide (t.1 = i - 1 ∨ n - 1 ≤ t.1)
  let len : Fin k → ℕ := fun t ↦ (t.1 + 1) + (if t.1 < g then 1 else 0)
  have hlen : ∀ t : Fin k, 1 ≤ len t ∧ (len t = t.1 + 1 ∨ len t = t.1 + 2) := by
    intro t
    dsimp only [len]
    split_ifs <;> omega
  have htot : (∑ t : Fin k, len t) = 2 * N := sum_len_lt_eq hgk htri_g
  have hrow0 : (∑ t : Fin k, if row t = false then len t else 0) = N := by
    have hsplit := sum_row_false_punctured (i - 1) (i + 1) (n - 1) (n - 1)
      (by omega : i - 1 < k) (by omega : n - 1 ≤ k) (by omega : n - 1 ≤ k) row len fun t ↦ by
        dsimp only [row, len]
        simp only [decide_eq_false_iff_not]
        split_ifs <;> omega
    have h2t := two_mul_tri (n - 1)
    have hnm : (n - 1) * ((n - 1) + 1) + 2 * (n - 1) = n ^ 2 + 2 * (i + 1) := by
      have hi_eq : i = m - 2 := by omega
      rw [hi_eq, hm]
      zify [show 1 ≤ 2 * m by omega, show 2 ≤ m by omega]
      ring
    omega
  exact admitsPerfectPacking_of_two_row row len hlen hrow0
    (sum_row_true_of_total row len htot hrow0)

/-! ### Section 4: Main Theorem -/

/-- For every even `n ≥ 2`, the `2 × (n ^ 2 / 2)` grid admits a perfect PackIt! packing. -/
theorem admitsPerfectPacking_two_mul_half_sq {n : ℕ} (hn_even : Even n) (hn_ge : 2 ≤ n) :
    AdmitsPerfectPacking 2 (n ^ 2 / 2) := by
  by_cases hg1 : gamma 2 (n ^ 2 / 2) ≤ n / 2
  · exact case_gamma_le_half hn_even hn_ge hg1
  · have hg_gt : n / 2 < gamma 2 (n ^ 2 / 2) := Nat.lt_of_not_le hg1
    by_cases hg2 : gamma 2 (n ^ 2 / 2) < n - 1
    · exact case_half_lt_gamma_lt_pred hn_even hn_ge hg_gt hg2
    · exact case_pred_le_gamma hn_even hn_ge hg_gt (Nat.le_of_not_lt hg2)

/-- Divisibility variant of `admitsPerfectPacking_two_mul_half_sq` with `2 ∣ n`. -/
theorem admitsPerfectPacking_two_mul_half_sq_of_dvd {n : ℕ} (h2 : 2 ∣ n) (hn : 2 ≤ n) :
    AdmitsPerfectPacking 2 (n ^ 2 / 2) :=
  admitsPerfectPacking_two_mul_half_sq (even_iff_two_dvd.mpr h2) hn

end Papers.arxiv_2403_12195
