module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuqiang Liu, Guihai Yu, Lihua Feng,
   Yongjiang Wu, "Snevily's Conjecture about $\mathcal{L}$-intersecting Families on Set Systems
   and its Analogue on Vector Spaces", arXiv:2403.04139 (v1), https://arxiv.org/abs/2403.04139.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04139.Defs
public import Papers.arxiv_2403_04139.SetBackground
public import Papers.arxiv_2403_04139.SetLemmas
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Boundary Counterexamples, Binomial Estimates, and Lemma 2.9 (`arXiv:2403.04139v1`)

This module formalizes the boundary counterexamples at `n = #L` (`k = 1, l₁ = 0`) for Theorem 1.9,
Theorem 1.10, and Lemma 2.9, develops the binomial inequalities and ground-set restriction lemmas
used across Section 2, and proves the repaired cross-intersecting Lemma 2.9.

## Main declarations

- `Papers.arxiv_2403_04139.thm1_9_counterexample`,
  `Papers.arxiv_2403_04139.thm1_10_counterexample`,
  `Papers.arxiv_2403_04139.lem2_9_counterexample`: formal boundary counterexamples at `n = #L`
  (`k = 1, l₁ = 0`) when `#A ∉ L` replaces Snevily's `max L < min |A|`.
- `Papers.arxiv_2403_04139.lem2_9`: repaired cross-intersecting bound
  `#(univ.image A) = m ∧ m ≤ (Fintype.card α).choose #L` under `#L < Fintype.card α`
  (`\label{lem2.9}`, `main.tex:583-589`).

## Source correspondence

- `main.tex` (`arXiv:2403.04139v1`), lines 221--239 and 583--659:
  `\label{thm1.9}`, and `\label{lem2.9}`.

## Formalization Notes

- `\label{lem2.9}` (`main.tex:583-589`) omits `#L < n`: on `Fin 3` with `L = {0, 2, 3}` (`s = 3,
  l₁ = 0`) and `A = B = ![{0}, {1}, {2}]` (`k = 1, m = 3`), all hypotheses (i)--(iii) and
  `(1 ^ 2).choose 1 * 3 + 0 = 3 ≤ 3` hold, yet `#(univ.image A) = 3 > 1 = (3 : ℕ).choose 3`
  (`lem2_9_counterexample`). Adding `#L < Fintype.card α` repairs Lemma 2.9 (`lem2_9`).
-/

public section

namespace Papers.arxiv_2403_04139

open Finset

section BoundaryCounterexamples

/-- Counterexample to the literal statement of `\label{thm1.9}` (`main.tex:221-226`) at `n = #L = 2`
(`k = 1, l₁ = 0`): on `Fin 2`, `L = {0, 2}` and `𝒜 = {{0}, {1}}` satisfy `#A = 1 ∉ L`,
`((maxSubsetSize 𝒜) ^ 2).choose (l₁ + 1) * #L + l₁ = 2 ≤ 2`, and `Set.IsIntersectingOf L 𝒜`, yet
`#𝒜 = 2 > 1 = (2 : ℕ).choose #L`. -/
theorem thm1_9_counterexample :
    ∃ (L : Finset ℕ) (hL : L.Nonempty) (𝒜 : Finset (Finset (Fin 2))),
      Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin 2))) ∧
      (∀ A ∈ 𝒜, #A ∉ L) ∧
      ((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card (Fin 2) ∧
      (Fintype.card (Fin 2)).choose #L < #𝒜 := by
  refine ⟨{0, 2}, insert_nonempty 0 {2}, {{0}, {1}}, ?_, ?_, ?_, ?_⟩
  · rw [Set.isIntersectingOf_iff]
    decide
  · decide
  · rw [maxSubsetSize_def]
    decide
  · decide

/-- Counterexample to the literal statement of `\label{thm1.10}` (`main.tex:233-239`) for `t = 3` at
`n = #L = 4` (`k = 1, l₁ = 0`): on `Fin 4`, `L = {0, 2, 3, 4}` and `𝒜 = {{0}, {1}, {2}, {3}}`
satisfy `#A = 1 ∉ L`, `((maxSubsetSize 𝒜) ^ 2).choose (l₁ + 1) * #L + l₁ = 4 ≤ 4`, and `3`-wise
`L`-intersection, yet `#𝒜 = 4 > 2 = (3 - 1) * (4 : ℕ).choose #L`. -/
theorem thm1_10_counterexample :
    ∃ (L : Finset ℕ) (hL : L.Nonempty) (𝒜 : Finset (Finset (Fin 4))),
      IsTWiseIntersectingOf 3 (L : Set ℕ) 𝒜 ∧
      (∀ A ∈ 𝒜, #A ∉ L) ∧
      ((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card (Fin 4) ∧
      (3 - 1) * (Fintype.card (Fin 4)).choose #L < #𝒜 := by
  let fam : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}}
  have hfam_card1 : ∀ E ∈ fam, #E = 1 := by decide
  refine ⟨{0, 2, 3, 4}, insert_nonempty 0 {2, 3, 4}, fam, ?_, ?_, ?_, ?_⟩
  · rw [isTWiseIntersectingOf_iff]
    intro 𝒮 h𝒮 hcard hne
    have hcard_le1 : #(𝒮.inf' hne id) ≤ 1 := by
      obtain ⟨E, hE⟩ := hne
      exact (card_le_card (inf'_le id hE)).trans_eq (hfam_card1 E (h𝒮 hE))
    have hnot1 : #(𝒮.inf' hne id) ≠ 1 := by
      intro h1
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(𝒮.inf' hne id))
      rw [mem_inf'] at hx
      have hsub_x : 𝒮 ⊆ {{x}} := by
        intro E hE
        have hxE : x ∈ E := hx E hE
        have hE1 : #E = 1 := hfam_card1 E (h𝒮 hE)
        rw [mem_singleton]
        exact eq_singleton_iff_unique_mem.mpr
          ⟨hxE, fun y hy ↦ card_le_one.mp hE1.le y hy x hxE⟩
      have hle1 : #𝒮 ≤ 1 := (card_le_card hsub_x).trans_eq (card_singleton _)
      omega
    have h0 : #(𝒮.inf' hne id) = 0 := by omega
    rw [mem_coe, h0]
    decide
  · decide
  · rw [maxSubsetSize_def]
    decide
  · decide

/-- Counterexample to the literal statement of `\label{lem2.9}` (`main.tex:583-589`) at `n = #L = 3`
(`m = 3, k = 1, l₁ = 0`): on `Fin 3`, `L = {0, 2, 3}` and `A = B = ![{0}, {1}, {2}]` satisfy all
assumptions (i)--(iii) (`k + 1 = 2 ≤ m = 3` and `{0} ∩ {1} = ∅ = ⋂_i A i`) and
`(1 ^ 2).choose 1 * 3 + 0 = 3 ≤ 3`, yet `#(univ.image A) = 3 > 1 = (3 : ℕ).choose #L`. -/
theorem lem2_9_counterexample :
    ∃ (L : Finset ℕ) (hL : L.Nonempty) (A B : Fin 3 → Finset (Fin 3)),
      let k := maxSubsetSize (univ.image B)
      IsCrossPairIntersectingOf (L : Set ℕ) A B ∧
      (∀ i : Fin 3, A i ⊆ B i ∧ #(A i) ∉ L) ∧
      (∀ i : Fin 3, (i : ℕ) < k + 1 → A i = B i) ∧
      (univ.filter fun i : Fin 3 ↦ (i : ℕ) < k + 1).inf A = univ.inf A ∧
      (k ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card (Fin 3) ∧
      (Fintype.card (Fin 3)).choose #L < #(univ.image A) := by
  let vec : Fin 3 → Finset (Fin 3) := ![{0}, {1}, {2}]
  refine ⟨{0, 2, 3}, insert_nonempty 0 {2, 3}, vec, vec, ?_⟩
  dsimp only
  have hk : maxSubsetSize (univ.image vec) = 1 := by
    rw [maxSubsetSize_def]
    decide
  rw [hk, isCrossPairIntersectingOf_iff]
  refine ⟨?_, ?_, fun _ _ ↦ rfl, ?_, ?_, ?_⟩ <;> decide

end BoundaryCounterexamples

section BinomialAndRestrictionHelpers

/-- Unimodality consequence: if `1 ≤ s` and `s < n`, then `n ≤ n.choose s`. -/
theorem self_le_choose_of_pos_of_lt {n s : ℕ} (hs : 1 ≤ s) (hsn : s < n) :
    n ≤ n.choose s := by
  by_cases h2s : 2 * s ≤ n
  · simpa using choose_le_choose_of_le_half hs h2s
  · have hr_pos : 1 ≤ n - s := by omega
    have h2r : 2 * (n - s) ≤ n := by omega
    calc n = n.choose 1 := (Nat.choose_one_right n).symm
      _ ≤ n.choose (n - s) := choose_le_choose_of_le_half hr_pos h2r
      _ = n.choose s := Nat.choose_symm hsn.le

/-- If `a ≤ b` and `a + b ≤ n`, then `n.choose a ≤ n.choose b`. -/
theorem choose_le_choose_of_add_le {n a b : ℕ} (hab : a ≤ b) (hsum : a + b ≤ n) :
    n.choose a ≤ n.choose b := by
  by_cases h2b : 2 * b ≤ n
  · exact choose_le_choose_of_le_half hab h2b
  · have h2r : 2 * (n - b) ≤ n := by omega
    have har : a ≤ n - b := by omega
    calc n.choose a ≤ n.choose (n - b) := choose_le_choose_of_le_half har h2r
      _ = n.choose b := Nat.choose_symm (by omega)

/-- If `2 ≤ k`, `k + 2 ≤ s`, and `k ^ 2 * s ≤ n`, then
`∑ j ∈ range (k + 1), n.choose j ≤ n.choose s`. -/
theorem sum_choose_le_choose_of_large_s {n k s : ℕ} (hk : 2 ≤ k) (hks : k + 2 ≤ s)
    (hn : k ^ 2 * s ≤ n) :
    ∑ j ∈ range (k + 1), n.choose j ≤ n.choose s := by
  have hk2 : 4 * s ≤ n := by
    have : 4 ≤ k ^ 2 := by nlinarith
    exact (Nat.mul_le_mul_right s this).trans hn
  have h2k : 2 * k ≤ n := by omega
  have hsum1 : ∑ j ∈ range (k + 1), n.choose j ≤ (k + 1) * n.choose k := by
    calc ∑ j ∈ range (k + 1), n.choose j
      _ ≤ ∑ _ ∈ range (k + 1), n.choose k :=
        sum_le_sum fun j hj ↦ choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (mem_range.mp hj)) h2k
      _ = (k + 1) * n.choose k := by simp
  have hstep : (k + 1) * n.choose k ≤ n.choose (k + 1) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
    have hmul : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
      Nat.choose_succ_right_eq n k
    have hsq : (k + 1) * (k + 1) ≤ n - k := by
      have hs4 : 4 ≤ s := by omega
      have hpoly : (k + 1) * (k + 1) + k ≤ k ^ 2 * 4 := by nlinarith
      have h4k : k ^ 2 * 4 ≤ k ^ 2 * s := Nat.mul_le_mul_left _ hs4
      have := hpoly.trans (h4k.trans hn)
      omega
    calc (k + 1) * ((k + 1) * n.choose k)
      _ = ((k + 1) * (k + 1)) * n.choose k := by ring
      _ ≤ (n - k) * n.choose k := Nat.mul_le_mul_right _ hsq
      _ = (k + 1) * n.choose (k + 1) := by rw [mul_comm, ← hmul, mul_comm]
  have hmono : n.choose (k + 1) ≤ n.choose s :=
    choose_le_choose_of_add_le (by omega) (by omega)
  exact hsum1.trans (hstep.trans hmono)

/-- If `2 ≤ k`, `2 ≤ s`, `s ≤ k + 1`, and `k ^ 2 * s ≤ n`, then
`∑ j ∈ range s, n.choose j ≤ n.choose s`. -/
theorem sum_range_choose_le_choose {n k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hsk : s ≤ k + 1) (hn : k ^ 2 * s ≤ n) :
    ∑ j ∈ range s, n.choose j ≤ n.choose s := by
  have hsq_n : s * s + s ≤ n + 1 := by
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
    rcases r with _ | r
    · have : 4 ≤ k ^ 2 := by nlinarith
      omega
    · rcases r with _ | r
      · have : 4 ≤ k ^ 2 := by nlinarith
        omega
      · have hk_ge : r + 3 ≤ k := by omega
        change k ^ 2 * (r + 4) ≤ n at hn
        change (r + 4) * (r + 4) + (r + 4) ≤ n + 1
        have hk2_ge : (r + 3) ^ 2 * (r + 4) ≤ k ^ 2 * (r + 4) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk_ge 2)
        have hpoly : (r + 4) * (r + 4) + (r + 4) ≤ (r + 3) ^ 2 * (r + 4) + 1 := by nlinarith
        have := hk2_ge.trans hn
        omega
  have h2s : 2 * (s - 1) ≤ n := by
    have : 2 * s ≤ s * s := by nlinarith
    omega
  have hsum_le : ∑ j ∈ range s, n.choose j ≤ s * n.choose (s - 1) := by
    calc ∑ j ∈ range s, n.choose j
      _ ≤ ∑ _ ∈ range s, n.choose (s - 1) :=
        sum_le_sum fun j hj ↦ choose_le_choose_of_le_half (by have := mem_range.mp hj; omega) h2s
      _ = s * n.choose (s - 1) := by simp
  refine hsum_le.trans (Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < s))
  have hident : n.choose s * s = n.choose (s - 1) * (n - (s - 1)) := by
    have h1 := Nat.choose_succ_right_eq n (s - 1)
    rwa [show s - 1 + 1 = s by omega] at h1
  have hs2 : s * s ≤ n - (s - 1) := by omega
  calc s * (s * n.choose (s - 1))
    _ = (s * s) * n.choose (s - 1) := by ring
    _ ≤ (n - (s - 1)) * n.choose (s - 1) := Nat.mul_le_mul_right _ hs2
    _ = s * n.choose s := by rw [mul_comm, ← hident, mul_comm]

/-- Key Case-1 binomial inequality (`l₁ = 0`, `k ≥ s + 1`, `2 ≤ s`, `(s + 1)^2 * s ≤ n`):
`(s + 1) * ∑_{j < s} n.choose j + n * ∑_{j < s} (n - 1).choose j ≤ (s + 1) * n.choose s`. -/
theorem case1_combined_binomial_bound {n s : ℕ} (hs : 2 ≤ s) (hn : (s + 1) ^ 2 * s ≤ n) :
    (s + 1) * (∑ j ∈ range s, n.choose j) + n * (∑ j ∈ range s, (n - 1).choose j) ≤
      (s + 1) * n.choose s := by
  have hn_ge : s ^ 3 + 2 * s ^ 2 + s ≤ n := by
    have : (s + 1) ^ 2 * s = s ^ 3 + 2 * s ^ 2 + s := by ring
    omega
  have hn18 : 18 ≤ n := by nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
  have hsum_top : ∑ j ∈ range (r + 2), (m + 1).choose j ≤ 2 * (m + 1).choose (r + 1) := by
    rw [sum_range_succ]
    have h2r : 2 * r ≤ m + 1 := by nlinarith
    have hsub1 : ∑ j ∈ range (r + 1), (m + 1).choose j ≤ (r + 1) * (m + 1).choose r := by
      calc ∑ j ∈ range (r + 1), (m + 1).choose j
        _ ≤ ∑ _ ∈ range (r + 1), (m + 1).choose r :=
          sum_le_sum fun j hj ↦
            choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (mem_range.mp hj)) h2r
        _ = (r + 1) * (m + 1).choose r := by simp
    have hsub2 : (r + 1) * (m + 1).choose r ≤ (m + 1).choose (r + 1) := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos r)
      have hch := Nat.choose_succ_right_eq (m + 1) r
      have hr_add : (r + 1) * (r + 1) + r ≤ m + 1 := by nlinarith
      have hr_sq : (r + 1) * (r + 1) ≤ m + 1 - r := by omega
      calc (r + 1) * ((r + 1) * (m + 1).choose r)
        _ = ((r + 1) * (r + 1)) * (m + 1).choose r := by ring
        _ ≤ (m + 1 - r) * (m + 1).choose r := Nat.mul_le_mul_right _ hr_sq
        _ = (r + 1) * (m + 1).choose (r + 1) := by rw [mul_comm, ← hch, mul_comm]
    have := hsub1.trans hsub2
    omega
  have htop_id : (m + 1) * m.choose (r + 1) = (r + 2) * (m + 1).choose (r + 2) := by
    simpa [mul_comm] using Nat.add_one_mul_choose_eq m (r + 1)
  have hmid_id : (m + 1) * m.choose r = (r + 1) * (m + 1).choose (r + 1) := by
    simpa [mul_comm] using Nat.add_one_mul_choose_eq m r
  have h2r_m : 2 * r ≤ m := by nlinarith
  have hsum_m : (m + 1) * (∑ j ∈ range (r + 2), m.choose j) ≤
      (r + 2) * (m + 1).choose (r + 2) + (r + 1) ^ 2 * (m + 1).choose (r + 1) := by
    rw [sum_range_succ, Nat.mul_add, htop_id, add_comm]
    refine Nat.add_le_add_left ?_ _
    have hlow : ∑ j ∈ range (r + 1), m.choose j ≤ (r + 1) * m.choose r := by
      calc ∑ j ∈ range (r + 1), m.choose j
        _ ≤ ∑ _ ∈ range (r + 1), m.choose r :=
          sum_le_sum fun j hj ↦
            choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (mem_range.mp hj)) h2r_m
        _ = (r + 1) * m.choose r := by simp
    calc (m + 1) * ∑ j ∈ range (r + 1), m.choose j
      _ ≤ (m + 1) * ((r + 1) * m.choose r) := Nat.mul_le_mul_left _ hlow
      _ = (r + 1) * ((m + 1) * m.choose r) := by ring
      _ = (r + 1) * ((r + 1) * (m + 1).choose (r + 1)) := by rw [hmid_id]
      _ = (r + 1) ^ 2 * (m + 1).choose (r + 1) := by ring
  have hrem : (2 * (r + 3) + (r + 1) ^ 2) * (m + 1).choose (r + 1) ≤
      (m + 1).choose (r + 2) := by
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < r + 2)
    have hch := Nat.choose_succ_right_eq (m + 1) (r + 1)
    have hpoly_add : (r + 2) * (2 * (r + 3) + (r + 1) ^ 2) + (r + 1) ≤ m + 1 := by nlinarith
    have hpoly : (r + 2) * (2 * (r + 3) + (r + 1) ^ 2) ≤ m + 1 - (r + 1) := by omega
    calc (r + 2) * ((2 * (r + 3) + (r + 1) ^ 2) * (m + 1).choose (r + 1))
      _ = ((r + 2) * (2 * (r + 3) + (r + 1) ^ 2)) * (m + 1).choose (r + 1) := by ring
      _ ≤ (m + 1 - (r + 1)) * (m + 1).choose (r + 1) := Nat.mul_le_mul_right _ hpoly
      _ = (r + 2) * (m + 1).choose (r + 2) := by rw [mul_comm, ← hch, mul_comm]
  calc (r + 2 + 1) * (∑ j ∈ range (r + 2), (m + 1).choose j) +
        (m + 1) * (∑ j ∈ range (r + 2), m.choose j)
    _ ≤ (r + 3) * (2 * (m + 1).choose (r + 1)) +
        ((r + 2) * (m + 1).choose (r + 2) + (r + 1) ^ 2 * (m + 1).choose (r + 1)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hsum_top) hsum_m
    _ = (2 * (r + 3) + (r + 1) ^ 2) * (m + 1).choose (r + 1) +
        (r + 2) * (m + 1).choose (r + 2) := by ring
    _ ≤ (m + 1).choose (r + 2) + (r + 2) * (m + 1).choose (r + 2) :=
      Nat.add_le_add_right hrem _
    _ = (r + 2 + 1) * (m + 1).choose (r + 2) := by ring

/-- Key Case-2 binomial inequality (`1 ≤ l₁`, `l₁ + 1 ≤ k`, `2 ≤ s ≤ k + 1`,
`c = (k ^ 2).choose (l₁ + 1)`, `c * s + l₁ ≤ n`):
`c * ∑_{j < s} (n - l₁ - 1).choose j ≤ n.choose s`. -/
theorem case2_slice_binomial_bound {n k l₁ s : ℕ} (hl₁ : 1 ≤ l₁) (hkl : l₁ + 1 ≤ k)
    (hs : 2 ≤ s) (hsk : s ≤ k + 1)
    (hn : (k ^ 2).choose (l₁ + 1) * s + l₁ ≤ n) :
    (k ^ 2).choose (l₁ + 1) * (∑ j ∈ range s, (n - l₁ - 1).choose j) ≤ n.choose s := by
  set c : ℕ := (k ^ 2).choose (l₁ + 1)
  have hk2 : 2 ≤ k := by omega
  have hc_ge_k2 : k ^ 2 ≤ c := by
    refine self_le_choose_of_pos_of_lt (by omega) ?_
    have : k + 2 ≤ k ^ 2 := by nlinarith
    omega
  have hc_ge4 : 4 ≤ c := by
    have : 4 ≤ k ^ 2 := by nlinarith
    omega
  have hs2_le_n : s ^ 2 ≤ n := by
    have hs_le_c : s ≤ c := by
      have : k + 1 ≤ k ^ 2 := by nlinarith
      omega
    calc s ^ 2 = s * s := by ring
      _ ≤ c * s := Nat.mul_le_mul_right s hs_le_c
      _ ≤ n := by omega
  set N : ℕ := n - l₁
  have hcN : c * s ≤ N := by omega
  have hN_ge : 8 ≤ N := by nlinarith
  by_cases hl2 : 2 ≤ l₁
  · have hterm : ∀ j ∈ range s, c * (N - 1).choose j ≤ N.choose (j + 1) := by
      intro j hj
      have hj_lt : j < s := mem_range.mp hj
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos j)
      obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hident : (j + 1) * N.choose (j + 1) = N * (N - 1).choose j := by
        rw [hN']
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq N' j).symm
      calc (j + 1) * (c * (N - 1).choose j)
        _ = (c * (j + 1)) * (N - 1).choose j := by ring
        _ ≤ (c * s) * (N - 1).choose j :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (by omega))
        _ ≤ N * (N - 1).choose j := Nat.mul_le_mul_right _ hcN
        _ = (j + 1) * N.choose (j + 1) := hident.symm
    calc c * ∑ j ∈ range s, (n - l₁ - 1).choose j
      _ = ∑ j ∈ range s, c * (N - 1).choose j := mul_sum _ _ _
      _ ≤ ∑ j ∈ range s, N.choose (j + 1) := sum_le_sum hterm
      _ ≤ ∑ j ∈ range s, N.choose (j + 1) + N.choose 0 := Nat.le_add_right _ _
      _ = ∑ j ∈ range (s + 1), N.choose j := (sum_range_succ' _ _).symm
      _ ≤ ∑ j ∈ range (s + 1), (n - 2).choose j :=
        sum_le_sum fun j _ ↦ Nat.choose_le_choose j (by omega : N ≤ n - 2)
      _ ≤ n.choose s := lem2_5 (by omega) hs2_le_n
  · have hl₁_eq : l₁ = 1 := by omega
    subst hl₁_eq
    have hc_ge6 : 6 ≤ c := by
      have : (4 : ℕ).choose 2 ≤ (k ^ 2).choose 2 :=
        Nat.choose_le_choose 2 (by nlinarith : 4 ≤ k ^ 2)
      exact (show 6 ≤ (4 : ℕ).choose 2 by decide).trans this
    obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hNm : N - 1 = m := by omega
    have hcm : c * s ≤ m + 1 := by omega
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
    rw [hNm, hm, Nat.choose_succ_succ' (m + 1) (r + 1), sum_range_succ, Nat.mul_add]
    refine Nat.add_le_add ?_ ?_
    · rcases r with _ | r'
      · simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, mul_one,
          Nat.choose_one_right]
        omega
      · rw [sum_range_succ, Nat.mul_add]
        refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < r' + 2)
        have hident : (r' + 2) * (m + 1).choose (r' + 2) = (m + 1) * m.choose (r' + 1) := by
          simpa [mul_comm] using (Nat.add_one_mul_choose_eq m (r' + 1)).symm
        have hcm_split : c * (r' + 2) + c ≤ m + 1 := by
          have : c * (r' + 2) + c = c * (r' + 1 + 2) := by ring
          omega
        have h2r' : 2 * r' ≤ m := by
          have : 2 * (r' + 1 + 2) ≤ 6 * (r' + 1 + 2) := Nat.mul_le_mul_right _ (by decide)
          have : 6 * (r' + 1 + 2) ≤ c * (r' + 1 + 2) := Nat.mul_le_mul_right _ hc_ge6
          omega
        have hlow1 : ∑ j ∈ range (r' + 1), m.choose j ≤ (r' + 1) * m.choose r' := by
          calc ∑ j ∈ range (r' + 1), m.choose j
            _ ≤ ∑ _ ∈ range (r' + 1), m.choose r' :=
              sum_le_sum fun j hj ↦
                choose_le_choose_of_le_half (Nat.lt_succ_iff.mp (mem_range.mp hj)) h2r'
            _ = (r' + 1) * m.choose r' := by simp
        have hc_poly : (r' + 2) * (r' + 1) ^ 2 ≤ c := by
          have hk_ge : r' + 2 ≤ k := by omega
          have hchoose2 : 2 * c = k ^ 2 * (k ^ 2 - 1) := by
            have h2 := Nat.choose_two_right (k ^ 2)
            have heven : 2 ∣ k ^ 2 * (k ^ 2 - 1) := by
              rcases Nat.even_or_odd (k ^ 2) with ⟨u, hu⟩ | ⟨u, hu⟩
              · exact ⟨u * (k ^ 2 - 1), by rw [hu]; ring⟩
              · refine ⟨k ^ 2 * u, ?_⟩
                rw [hu, Nat.add_sub_cancel]
                ring
            dsimp only [c]
            rw [h2, Nat.mul_div_cancel' heven]
          have hk2_ge : (r' + 2) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk_ge 2
          have hsub_eq : (r' + 2) ^ 2 - 1 = (r' + 1) * (r' + 3) := by
            have : (r' + 2) ^ 2 = (r' + 1) * (r' + 3) + 1 := by ring
            omega
          have hsub_ge : (r' + 1) * (r' + 3) ≤ k ^ 2 - 1 := by
            rw [← hsub_eq]
            exact Nat.sub_le_sub_right hk2_ge 1
          have h2_le : 2 * ((r' + 2) * (r' + 1) ^ 2) ≤ 2 * c := by
            rw [hchoose2]
            calc 2 * ((r' + 2) * (r' + 1) ^ 2)
              _ = ((r' + 2) * 2) * ((r' + 1) * (r' + 1)) := by ring
              _ ≤ ((r' + 2) * (r' + 2)) * ((r' + 1) * (r' + 3)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
                  (Nat.mul_le_mul_left _ (by omega))
              _ = (r' + 2) ^ 2 * ((r' + 1) * (r' + 3)) := by ring
              _ ≤ k ^ 2 * (k ^ 2 - 1) := Nat.mul_le_mul hk2_ge hsub_ge
          omega
        have hm_ge : (r' + 2) * (r' + 1) ^ 2 ≤ m - r' := by
          have hr'_le : r' + 1 ≤ (r' + 2) * (r' + 1) ^ 2 := by
            calc r' + 1 = (r' + 1) * 1 := (mul_one _).symm
              _ ≤ (r' + 2) * (r' + 1) ^ 2 :=
                Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ (by omega))
          have h2c : c * 2 ≤ c * (r' + 2) := Nat.mul_le_mul_left c (by omega)
          omega
        have hstep_r' : (r' + 2) * (r' + 1) * m.choose r' ≤ m.choose (r' + 1) := by
          refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos r')
          have hch := Nat.choose_succ_right_eq m r'
          calc (r' + 1) * ((r' + 2) * (r' + 1) * m.choose r')
            _ = ((r' + 2) * (r' + 1) ^ 2) * m.choose r' := by ring
            _ ≤ (m - r') * m.choose r' := Nat.mul_le_mul_right _ hm_ge
            _ = (r' + 1) * m.choose (r' + 1) := by rw [mul_comm, ← hch, mul_comm]
        have htail : (r' + 2) * (c * ∑ j ∈ range (r' + 1), m.choose j) ≤
            c * m.choose (r' + 1) := by
          calc (r' + 2) * (c * ∑ j ∈ range (r' + 1), m.choose j)
            _ ≤ (r' + 2) * (c * ((r' + 1) * m.choose r')) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlow1)
            _ = c * ((r' + 2) * (r' + 1) * m.choose r') := by ring
            _ ≤ c * m.choose (r' + 1) := Nat.mul_le_mul_left c hstep_r'
        calc (r' + 2) * (c * ∑ j ∈ range (r' + 1), m.choose j + c * m.choose (r' + 1))
          _ = (r' + 2) * (c * ∑ j ∈ range (r' + 1), m.choose j) +
              (c * (r' + 2)) * m.choose (r' + 1) := by ring
          _ ≤ c * m.choose (r' + 1) + (c * (r' + 2)) * m.choose (r' + 1) :=
            Nat.add_le_add_right htail _
          _ = (c * (r' + 2) + c) * m.choose (r' + 1) := by ring
          _ ≤ (m + 1) * m.choose (r' + 1) := Nat.mul_le_mul_right _ hcm_split
          _ = (r' + 2) * (m + 1).choose (r' + 2) := hident.symm
    · refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < r + 2)
      have hident : (r + 2) * (m + 1).choose (r + 2) = (m + 1) * m.choose (r + 1) := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq m (r + 1)).symm
      calc (r + 2) * (c * m.choose (r + 1))
        _ = (c * (r + 2)) * m.choose (r + 1) := by ring
        _ ≤ (m + 1) * m.choose (r + 1) := Nat.mul_le_mul_right _ hcm
        _ = (r + 2) * (m + 1).choose (r + 2) := hident.symm

/-- Canonical restriction map sending `S : Finset α` to `{u : ↥(univ \ Z) | u.1 ∈ S}`. -/
def toSdiffSub {α : Type*} [Fintype α] [DecidableEq α] (Z S : Finset α) :
    Finset ↥(univ \ Z : Finset α) :=
  univ.filter fun u : ↥(univ \ Z : Finset α) ↦ u.1 ∈ S

/-- Definitional unfolding of `toSdiffSub`. -/
theorem toSdiffSub_def {α : Type*} [Fintype α] [DecidableEq α] (Z S : Finset α) :
    toSdiffSub Z S = univ.filter fun u : ↥(univ \ Z : Finset α) ↦ u.1 ∈ S := by rfl

@[simp]
theorem mem_toSdiffSub {α : Type*} [Fintype α] [DecidableEq α] {Z S : Finset α}
    {u : ↥(univ \ Z : Finset α)} :
    u ∈ toSdiffSub Z S ↔ u.1 ∈ S := by
  simp [toSdiffSub]

theorem card_toSdiffSub_of_subset {α : Type*} [Fintype α] [DecidableEq α] {Z S : Finset α}
    (hZS : Z ⊆ S) :
    #(toSdiffSub Z S) = #S - #Z := by
  have hbij : #(toSdiffSub Z S) = #(S \ Z) := by
    refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
    · intro u hu
      exact mem_sdiff.mpr ⟨mem_toSdiffSub.mp hu, (mem_sdiff.mp u.2).2⟩
    · intro u₁ _ u₂ _ h12; exact Subtype.ext h12
    · intro x hx
      have hx' := mem_sdiff.mp hx
      exact ⟨⟨x, mem_sdiff.mpr ⟨mem_univ x, hx'.2⟩⟩, mem_toSdiffSub.mpr hx'.1, rfl⟩
  rw [hbij, card_sdiff_of_subset hZS]

theorem injOn_toSdiffSub {α : Type*} [Fintype α] [DecidableEq α] {Z : Finset α}
    {ℱ : Finset (Finset α)} (hZ : ∀ A ∈ ℱ, Z ⊆ A) :
    Set.InjOn (toSdiffSub Z) (ℱ : Set (Finset α)) := by
  intro A₁ hA₁ A₂ hA₂ heq
  ext x
  by_cases hxZ : x ∈ Z
  · exact iff_of_true (hZ A₁ hA₁ hxZ) (hZ A₂ hA₂ hxZ)
  · exact by simpa using Finset.ext_iff.mp heq ⟨x, mem_sdiff.mpr ⟨mem_univ x, hxZ⟩⟩

/-- Restricting a `t`-wise `L`-intersecting family `ℱ` whose members all contain `Z` (with every
`t`-tuple intersection satisfying `#(𝒮.inf' hne id) ∈ L₀`) to `univ \ Z` yields a `t`-wise
`(L₀.image (· - #Z))`-intersecting family of equal cardinality. -/
theorem isTWiseIntersectingOf_image_toSdiffSub {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} {L₀ : Finset ℕ} {Z : Finset α} {ℱ : Finset (Finset α)}
    (hZ : ∀ A ∈ ℱ, Z ⊆ A)
    (htwise : ∀ ⦃𝒮 : Finset (Finset α)⦄, 𝒮 ⊆ ℱ → #𝒮 = t → ∀ hne : 𝒮.Nonempty,
      #(𝒮.inf' hne id) ∈ L₀) :
    IsTWiseIntersectingOf t ((L₀.image (· - #Z) : Finset ℕ) : Set ℕ)
      (ℱ.image (toSdiffSub Z)) := by
  rw [isTWiseIntersectingOf_iff]
  intro 𝒮' h𝒮' hcard' hne'
  have hinj := injOn_toSdiffSub hZ
  let 𝒮 : Finset (Finset α) := ℱ.filter fun A ↦ toSdiffSub Z A ∈ 𝒮'
  have himg_eq : 𝒮.image (toSdiffSub Z) = 𝒮' := by
    ext C
    simp only [𝒮, mem_image, mem_filter]
    refine ⟨fun ⟨A, ⟨_, hC⟩, heq⟩ ↦ heq ▸ hC, fun hC ↦ ?_⟩
    rcases mem_image.mp (h𝒮' hC) with ⟨A, hA, rfl⟩
    exact ⟨A, ⟨hA, hC⟩, rfl⟩
  have h𝒮_sub : 𝒮 ⊆ ℱ := filter_subset (fun A ↦ toSdiffSub Z A ∈ 𝒮') ℱ
  have h𝒮card : #𝒮 = t := by
    have hc := card_image_of_injOn (hinj.mono (coe_subset.mpr h𝒮_sub))
    rw [himg_eq, hcard'] at hc
    exact hc.symm
  have h𝒮ne : 𝒮.Nonempty := by
    rcases 𝒮.eq_empty_or_nonempty with h0 | hne
    · rw [h0, image_empty] at himg_eq
      exact False.elim (not_nonempty_empty (himg_eq ▸ hne'))
    · exact hne
  have hmemL₀ : #(𝒮.inf' h𝒮ne id) ∈ L₀ := htwise h𝒮_sub h𝒮card h𝒮ne
  have hZ_inf : Z ⊆ 𝒮.inf' h𝒮ne id :=
    le_inf' h𝒮ne id fun A hA ↦ hZ A (mem_filter.mp hA).1
  have hinf_eq : 𝒮'.inf' hne' id = toSdiffSub Z (𝒮.inf' h𝒮ne id) := by
    ext u
    rw [mem_inf', mem_toSdiffSub, mem_inf']
    constructor
    · intro hall A hA
      have hu := hall (toSdiffSub Z A) (himg_eq ▸ mem_image_of_mem (toSdiffSub Z) hA)
      exact mem_toSdiffSub.mp hu
    · intro hall C hC
      rcases mem_image.mp (himg_eq ▸ hC) with ⟨A, hA, rfl⟩
      exact mem_toSdiffSub.mpr (hall A hA)
  rw [mem_coe, hinf_eq, card_toSdiffSub_of_subset hZ_inf]
  exact mem_image_of_mem (· - #Z) hmemL₀

end BinomialAndRestrictionHelpers

section Lemma29

/-- **Lemma 2.9 (Repaired)** (`\label{lem2.9}`, `main.tex:583-589`): let `L : Finset ℕ` be a
nonempty set of `s = #L` nonnegative integers with `#L < Fintype.card α` (`s < n`), and let
`A, B : Fin m → Finset α` satisfy:
(i) `#(A i ∩ B j) ∈ L` for all `i ≠ j`,
(ii) `A i ⊆ B i` and `#(A i) ∉ L` for all `i : Fin m`, and
(iii) `A i = B i` for `(i : ℕ) < k + 1` and `(univ.filter (· < k + 1)).inf A = univ.inf A`, where
`k = maxSubsetSize (univ.image B)`.
If `(k ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card α`, then `A` is injective and
`#(univ.image A) = m ≤ (Fintype.card α).choose #L`. -/
theorem lem2_9 {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} {L : Finset ℕ} (hL : L.Nonempty)
    (hs_lt : #L < Fintype.card α) {A B : Fin m → Finset α}
    (hcross : IsCrossPairIntersectingOf (L : Set ℕ) A B)
    (hsub : ∀ i : Fin m, A i ⊆ B i) (hnotMem : ∀ i : Fin m, #(A i) ∉ L)
    (hAB_eq : ∀ i : Fin m, (i : ℕ) < maxSubsetSize (univ.image B) + 1 → A i = B i)
    (hinf_eq : (univ.filter fun i : Fin m ↦
        (i : ℕ) < maxSubsetSize (univ.image B) + 1).inf A = univ.inf A)
    (hn : ((maxSubsetSize (univ.image B)) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤
        Fintype.card α) :
    #(univ.image A) = m ∧ m ≤ (Fintype.card α).choose #L := by
  have hinj : Function.Injective A := injective_of_isCrossPairIntersectingOf hcross hsub hnotMem
  have himg : #(univ.image A) = m := by rw [card_image_of_injective _ hinj, card_fin]
  refine ⟨himg, ?_⟩
  set s : ℕ := #L
  set l₁ : ℕ := L.min' hL
  set n : ℕ := Fintype.card α
  set k : ℕ := maxSubsetSize (univ.image B)
  have hs_pos : 1 ≤ s := card_pos.mpr hL
  have hn_pos : 2 ≤ n := by omega
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  by_cases hm1 : m ≤ 1
  · exact hm1.trans (Nat.choose_pos hs_lt.le)
  have hm2 : 2 ≤ m := by omega
  by_cases hs1 : s = 1
  · have h27 : m ≤ ∑ j ∈ range (s + 1), (n - 1).choose j := (lem2_7 hcross hsub hnotMem).2
    rw [hs1, sum_range_succ, range_one, sum_singleton, Nat.choose_zero_right,
      Nat.choose_one_right] at h27
    rw [hs1, Nat.choose_one_right]
    omega
  have hs2 : 2 ≤ s := by omega
  have hB_le_k : ∀ i : Fin m, #(B i) ≤ k := fun i ↦
    card_le_maxSubsetSize (mem_image_of_mem B (mem_univ i))
  have hA_le_k : ∀ i : Fin m, #(A i) ≤ k := fun i ↦ (card_le_card (hsub i)).trans (hB_le_k i)
  have hA_gt_l₁ : ∀ i : Fin m, l₁ ≤ #(A i) := by
    intro i
    let j : Fin m := if (i : ℕ) = 0 then ⟨1, hm2⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      intro heq
      have hval : (i : ℕ) = (j : ℕ) := congrArg Fin.val heq
      by_cases hi0 : (i : ℕ) = 0 <;> simp [j, hi0] at hval
    have hmem : #(A i ∩ B j) ∈ L := mem_coe.mp (isCrossPairIntersectingOf_iff.mp hcross i j hij)
    exact (min'_le L _ hmem).trans (card_le_card inter_subset_left)
  have hA_ge_succ_of_pos : 1 ≤ l₁ → ∀ i : Fin m, l₁ + 1 ≤ #(A i) := by
    intro _ i
    have hle := hA_gt_l₁ i
    have hne_l₁ : #(A i) ≠ l₁ := fun heq ↦ hnotMem i (heq ▸ min'_mem L hL)
    omega
  rcases lt_or_ge k 2 with hk_lt2 | hk2
  · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have h0_eq : A ⟨0, by omega⟩ = A ⟨1, hm2⟩ := by
        have h0 : A ⟨0, by omega⟩ = ∅ := card_eq_zero.mp (by have := hA_le_k ⟨0, by omega⟩; omega)
        have h1 : A ⟨1, hm2⟩ = ∅ := card_eq_zero.mp (by have := hA_le_k ⟨1, hm2⟩; omega)
        exact h0.trans h1.symm
      have hidx := congrArg Fin.val (hinj h0_eq)
      simp at hidx
    · have hk1 : k = 1 := by omega
      rcases Nat.eq_zero_or_pos l₁ with hl0 | hl_pos
      · have h0_mem : 0 ∈ L := hl0 ▸ min'_mem L hL
        have hsub1 : univ.image A ⊆ powersetCard 1 univ := by
          intro E hE
          rcases mem_image.mp hE with ⟨i, _, rfl⟩
          have hle1 : #(A i) ≤ 1 := hk1 ▸ hA_le_k i
          have hne0 : #(A i) ≠ 0 := fun h0 ↦ hnotMem i (h0 ▸ h0_mem)
          exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
        calc m = #(univ.image A) := himg.symm
          _ ≤ #(powersetCard 1 (univ : Finset α)) := card_le_card hsub1
          _ = n := by simp [n]
          _ ≤ n.choose s := self_le_choose_of_pos_of_lt hs_pos hs_lt
      · have := (hA_ge_succ_of_pos hl_pos ⟨0, by omega⟩).trans (hA_le_k ⟨0, by omega⟩)
        omega
  have hk2_s_le_n : k ^ 2 * s ≤ n := by
    have h1 : k ^ 2 ≤ (k ^ 2).choose (l₁ + 1) := by
      have hl_le : l₁ ≤ k - 1 := by
        rcases Nat.eq_zero_or_pos l₁ with hl0 | hl_pos
        · omega
        · have := (hA_ge_succ_of_pos hl_pos ⟨0, by omega⟩).trans (hA_le_k ⟨0, by omega⟩)
          omega
      refine self_le_choose_of_pos_of_lt (by omega) ?_
      have : k + 2 ≤ k ^ 2 := by nlinarith
      omega
    exact (Nat.mul_le_mul_right s h1).trans (by omega)
  by_cases hks : k + 2 ≤ s
  · have hsub_le : univ.image A ⊆ univ.filter (fun E : Finset α ↦ #E ≤ k) := by
      intro E hE
      rcases mem_image.mp hE with ⟨i, _, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, hA_le_k i⟩
    calc m = #(univ.image A) := himg.symm
      _ ≤ #(univ.filter fun E : Finset α ↦ #E ≤ k) := card_le_card hsub_le
      _ = ∑ j ∈ range (k + 1), n.choose j := Finset.card_filter_card_le_eq_sum_choose k
      _ ≤ n.choose s := sum_choose_le_choose_of_large_s hk2 hks hk2_s_le_n
  have hsk : s ≤ k + 1 := by omega
  have hs2_le_n : s ^ 2 ≤ n := by
    obtain ⟨r, hr⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
    rw [hr] at hsk hk2_s_le_n ⊢
    rcases r with _ | r'
    · nlinarith
    · have hk_ge : r' + 2 ≤ k := by omega
      have h1 : (r' + 2) ^ 2 * (r' + 3) ≤ k ^ 2 * (r' + 3) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk_ge 2)
      have h2 : (r' + 3) ^ 2 ≤ (r' + 2) ^ 2 * (r' + 3) := by nlinarith
      exact h2.trans (h1.trans hk2_s_le_n)
  -- Case 1 (`univ.inf A ≠ ∅`):
  by_cases hZA : (univ.inf A).Nonempty
  · obtain ⟨z, hz⟩ := hZA
    have hzA : ∀ i : Fin m, z ∈ A i := fun i ↦ (Finset.mem_inf.mp hz) i (mem_univ i)
    have hzB : ∀ i : Fin m, z ∈ B i := fun i ↦ hsub i (hzA i)
    have hU_card : Fintype.card ↥(univ \ {z} : Finset α) = n - 1 := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ {z}), card_univ, card_singleton]
    have : Nonempty ↥(univ \ {z} : Finset α) := Fintype.card_pos_iff.mp (by rw [hU_card]; omega)
    let A' : Fin m → Finset ↥(univ \ {z} : Finset α) := fun i ↦ toSdiffSub {z} (A i)
    let B' : Fin m → Finset ↥(univ \ {z} : Finset α) := fun i ↦ toSdiffSub {z} (B i)
    let L' : Finset ℕ := (L.filter (1 ≤ ·)).image (· - 1)
    have hL'_le : #L' ≤ s := card_image_le.trans (card_filter_le L _)
    have hcross' : IsCrossPairIntersectingOf (L' : Set ℕ) A' B' := by
      rw [isCrossPairIntersectingOf_iff]
      intro i j hij
      have hmemL : #(A i ∩ B j) ∈ L :=
        mem_coe.mp (isCrossPairIntersectingOf_iff.mp hcross i j hij)
      have hz_inter : {z} ⊆ A i ∩ B j :=
        singleton_subset_iff.mpr (mem_inter.mpr ⟨hzA i, hzB j⟩)
      have hge1 : 1 ≤ #(A i ∩ B j) := by simpa using card_le_card hz_inter
      have heq_inter : A' i ∩ B' j = toSdiffSub {z} (A i ∩ B j) := by
        ext u; simp [A', B']
      rw [mem_coe, heq_inter, card_toSdiffSub_of_subset hz_inter, card_singleton]
      exact mem_image_of_mem (· - 1) (mem_filter.mpr ⟨hmemL, hge1⟩)
    have hsub' : ∀ i : Fin m, A' i ⊆ B' i := fun i u hu ↦
      mem_toSdiffSub.mpr (hsub i (mem_toSdiffSub.mp hu))
    have hnotMem' : ∀ i : Fin m, #(A' i) ∉ L' := by
      intro i hmem
      rcases mem_image.mp hmem with ⟨l, hl, heq⟩
      have hl_props := mem_filter.mp hl
      have hz_sub : {z} ⊆ A i := singleton_subset_iff.mpr (hzA i)
      have hAi_pos : 1 ≤ #(A i) := by simpa using card_le_card hz_sub
      rw [card_toSdiffSub_of_subset hz_sub, card_singleton] at heq
      have hAi_eq : #(A i) = l := by omega
      exact hnotMem i (hAi_eq ▸ hl_props.1)
    have h27 := (lem2_7 hcross' hsub' hnotMem').2
    rw [hU_card, show n - 1 - 1 = n - 2 by omega] at h27
    exact (h27.trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.add_le_add_right hL'_le 1)) fun _ _ _ ↦ Nat.zero_le _)).trans
      (lem2_5 hn_pos hs2_le_n)
  -- Case 2 (`univ.inf A = ∅`):
  have hZA_empty : univ.inf A = ∅ := not_nonempty_iff_eq_empty.mp hZA
  rcases Nat.eq_zero_or_pos l₁ with hl0 | hl_pos
  · have h0_mem : 0 ∈ L := hl0 ▸ min'_mem L hL
    by_cases hL_range : L = range s
    · have hA_ge_s : ∀ i : Fin m, s ≤ #(A i) := by
        intro i
        by_contra hlt
        exact hnotMem i (hL_range ▸ mem_range.mpr (by omega))
      have hex : ∀ i : Fin m, ∃ E : Finset α, E ⊆ A i ∧ #E = s :=
        fun i ↦ exists_subset_card_eq (hA_ge_s i)
      let A' : Fin m → Finset α := fun i ↦ (hex i).choose
      have hinjA' : Function.Injective A' := by
        intro i j hij
        by_contra hne
        have hsub_inter : A' i ⊆ A i ∩ B j :=
          subset_inter (hex i).choose_spec.1 (hij ▸ (hex j).choose_spec.1.trans (hsub j))
        have hs_le : s ≤ #(A i ∩ B j) := (hex i).choose_spec.2 ▸ card_le_card hsub_inter
        have hmem := mem_coe.mp (isCrossPairIntersectingOf_iff.mp hcross i j hne)
        rw [hL_range, mem_range] at hmem
        omega
      have hsub_pow : univ.image A' ⊆ powersetCard s univ := by
        intro E hE
        rcases mem_image.mp hE with ⟨i, _, rfl⟩
        exact mem_powersetCard.mpr ⟨subset_univ _, (hex i).choose_spec.2⟩
      calc m = #(univ.image A') := by rw [card_image_of_injective _ hinjA', card_fin]
        _ ≤ #(powersetCard s (univ : Finset α)) := card_le_card hsub_pow
        _ = n.choose s := by simp [n]
    · set L' : Finset ℕ := L ∩ range s
      have hL'_lt : #L' < s := by
        have hssub : L' ⊂ range s := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨inter_subset_right, fun heq ↦ hL_range ?_⟩
          exact (eq_of_subset_of_card_le (heq ▸ inter_subset_left) (by simp [s])).symm
        simpa using card_lt_card hssub
      let J₁ : Finset (Fin m) := univ.filter fun i : Fin m ↦ #(A i) ≤ s
      let J₂ : Finset (Fin m) := univ.filter fun i : Fin m ↦ s + 1 ≤ #(A i)
      have hpart_m : m = #J₁ + #J₂ := by
        have hunion : (univ : Finset (Fin m)) = J₁ ∪ J₂ := by
          ext i
          simp only [J₁, J₂, mem_univ, mem_union, mem_filter, true_and, true_iff]
          exact le_or_gt #(A i) s
        have hdisj : Disjoint J₁ J₂ := disjoint_left.mpr fun i h₁ h₂ ↦ by
          have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2; omega
        have hc := congrArg card hunion
        rw [card_fin, card_union_of_disjoint hdisj] at hc
        exact hc
      have hJ₁_le : #J₁ ≤ ∑ j ∈ range s, (n - 1).choose j := by
        let e₁ : ↥J₁ ≃ Fin #J₁ := Fintype.equivFinOfCardEq (Fintype.card_coe J₁)
        let A₁ : Fin #J₁ → Finset α := fun r ↦ A (e₁.symm r).1
        let B₁ : Fin #J₁ → Finset α := fun r ↦ B (e₁.symm r).1
        have hcross₁ : IsCrossPairIntersectingOf (L' : Set ℕ) A₁ B₁ := by
          rw [isCrossPairIntersectingOf_iff]
          intro r₁ r₂ hne
          have hne_idx : (e₁.symm r₁).1 ≠ (e₁.symm r₂).1 :=
            fun h ↦ hne (e₁.symm.injective (Subtype.ext h))
          have hmemL : #(A₁ r₁ ∩ B₁ r₂) ∈ L :=
            mem_coe.mp (isCrossPairIntersectingOf_iff.mp hcross _ _ hne_idx)
          have hlt_A : #(A₁ r₁ ∩ B₁ r₂) < #(A₁ r₁) := by
            refine lt_of_le_of_ne (card_le_card inter_subset_left) fun heq ↦ ?_
            exact hnotMem (e₁.symm r₁).1 (heq ▸ hmemL)
          have hle_s : #(A₁ r₁) ≤ s := (mem_filter.mp (e₁.symm r₁).2).2
          exact mem_coe.mpr (mem_inter.mpr ⟨hmemL, mem_range.mpr (hlt_A.trans_le hle_s)⟩)
        have hnot₁ : ∀ r : Fin #J₁, #(A₁ r) ∉ L' :=
          fun r h ↦ hnotMem _ (mem_inter.mp h).1
        have h27 : #J₁ ≤ ∑ j ∈ range (#L' + 1), (n - 1).choose j :=
          (lem2_7 hcross₁ (fun r ↦ hsub (e₁.symm r).1) hnot₁).2
        exact h27.trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (Nat.succ_le_of_lt hL'_lt)) fun _ _ _ ↦ Nat.zero_le _)
      rcases J₂.eq_empty_or_nonempty with hJ₂_empty | ⟨i₀, hi₀⟩
      · rw [hpart_m, hJ₂_empty, card_empty, add_zero]
        have hmono : ∑ j ∈ range s, (n - 1).choose j ≤ ∑ j ∈ range s, n.choose j :=
          sum_le_sum fun j _ ↦ Nat.choose_le_choose j (by omega : n - 1 ≤ n)
        exact (hJ₁_le.trans hmono).trans
          (sum_range_choose_le_choose hk2 hs2 hsk hk2_s_le_n)
      · have hsk_gt : s + 1 ≤ k := (mem_filter.mp hi₀).2.trans (hA_le_k i₀)
        have hn_cube : (s + 1) ^ 2 * s ≤ n := by
          have h1 : (s + 1) ^ 2 ≤ (k ^ 2).choose (l₁ + 1) := by
            rw [hl0, zero_add, Nat.choose_one_right]
            exact Nat.pow_le_pow_left hsk_gt 2
          exact (Nat.mul_le_mul_right s h1).trans (by omega)
        have hslice_h : ∀ h : α,
            #(univ.filter fun i : Fin m ↦ h ∈ A i) ≤ ∑ j ∈ range s, (n - 1).choose j := by
          intro h
          let Jh : Finset (Fin m) := univ.filter fun i : Fin m ↦ h ∈ A i
          let eh : ↥Jh ≃ Fin #Jh := Fintype.equivFinOfCardEq (Fintype.card_coe Jh)
          let Ah : Fin #Jh → Finset α := fun r ↦ A (eh.symm r).1
          let Bh : Fin #Jh → Finset α := fun r ↦ B (eh.symm r).1
          let Lstar : Finset ℕ := L.erase 0
          have hLstar_card : #Lstar = s - 1 := card_erase_of_mem h0_mem
          have hcross_h : IsCrossPairIntersectingOf (Lstar : Set ℕ) Ah Bh := by
            rw [isCrossPairIntersectingOf_iff]
            intro r₁ r₂ hne
            have hne_idx : (eh.symm r₁).1 ≠ (eh.symm r₂).1 :=
              fun heq ↦ hne (eh.symm.injective (Subtype.ext heq))
            have hmemL : #(Ah r₁ ∩ Bh r₂) ∈ L :=
              mem_coe.mp (isCrossPairIntersectingOf_iff.mp hcross _ _ hne_idx)
            have hh_mem : h ∈ Ah r₁ ∩ Bh r₂ := mem_inter.mpr
              ⟨(mem_filter.mp (eh.symm r₁).2).2,
                hsub _ ((mem_filter.mp (eh.symm r₂).2).2)⟩
            have hpos : 0 < #(Ah r₁ ∩ Bh r₂) := card_pos.mpr ⟨h, hh_mem⟩
            exact mem_coe.mpr (mem_erase.mpr ⟨hpos.ne', hmemL⟩)
          have hnot_h : ∀ r : Fin #Jh, #(Ah r) ∉ Lstar :=
            fun r hmL ↦ hnotMem _ (mem_of_mem_erase hmL)
          have h27 : #Jh ≤ ∑ j ∈ range (#Lstar + 1), (n - 1).choose j :=
            (lem2_7 hcross_h (fun r ↦ hsub _) hnot_h).2
          rwa [hLstar_card, show s - 1 + 1 = s by omega] at h27
        have hdouble : (s + 1) * #J₂ ≤ n * ∑ j ∈ range s, (n - 1).choose j := by
          calc (s + 1) * #J₂
            _ = ∑ _ ∈ J₂, (s + 1) := by simp [mul_comm]
            _ ≤ ∑ i ∈ J₂, #(A i) := sum_le_sum fun i hi ↦ (mem_filter.mp hi).2
            _ ≤ ∑ i : Fin m, #(A i) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ J₂) fun _ _ _ ↦ Nat.zero_le _
            _ = ∑ i : Fin m, ∑ h : α, (if h ∈ A i then (1 : ℕ) else 0) := by
              refine sum_congr rfl fun i _ ↦ by simp
            _ = ∑ h : α, #(univ.filter fun i : Fin m ↦ h ∈ A i) := by
              rw [sum_comm]
              refine sum_congr rfl fun h _ ↦ by simp
            _ ≤ ∑ _ : α, ∑ j ∈ range s, (n - 1).choose j := sum_le_sum fun h _ ↦ hslice_h h
            _ = n * ∑ j ∈ range s, (n - 1).choose j := by simp [n]
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos s)
        have hJ₁_choose : #J₁ ≤ ∑ j ∈ range s, n.choose j :=
          hJ₁_le.trans (sum_le_sum fun j _ ↦ Nat.choose_le_choose j (by omega : n - 1 ≤ n))
        have hmul_part : (s + 1) * m = (s + 1) * #J₁ + (s + 1) * #J₂ := by
          rw [← Nat.mul_add, ← hpart_m]
        calc (s + 1) * m
          _ = (s + 1) * #J₁ + (s + 1) * #J₂ := hmul_part
          _ ≤ (s + 1) * (∑ j ∈ range s, n.choose j) + n * (∑ j ∈ range s, (n - 1).choose j) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hJ₁_choose) hdouble
          _ ≤ (s + 1) * n.choose s := case1_combined_binomial_bound hs2 hn_cube
  · -- Subcase 2.2 (`1 ≤ l₁` and `univ.inf A = ∅`):
    have hkl : l₁ + 1 ≤ k :=
      (hA_ge_succ_of_pos hl_pos ⟨0, by omega⟩).trans (hA_le_k ⟨0, by omega⟩)
    let I₀ : Finset (Fin m) := univ.filter fun i : Fin m ↦ (i : ℕ) < k + 1
    let ℋ : Finset (Finset α) := I₀.image B
    have hI₀_AB : ∀ i ∈ I₀, A i = B i := fun i hi ↦ hAB_eq i (mem_filter.mp hi).2
    have hℋ_eq_A : ℋ = I₀.image A := image_congr (fun i hi ↦ (hI₀_AB i hi).symm)
    let idx0 : Fin m := ⟨0, by omega⟩
    let idx1 : Fin m := ⟨1, hm2⟩
    have i0_mem : idx0 ∈ I₀ := mem_filter.mpr ⟨mem_univ _, by simp [idx0]⟩
    have i1_mem : idx1 ∈ I₀ := mem_filter.mpr ⟨mem_univ _, by simp [idx1]; omega⟩
    have hℋ_ne : ℋ.Nonempty := ⟨B idx0, mem_image_of_mem B i0_mem⟩
    have hℋ2 : 2 ≤ #ℋ := by
      rw [hℋ_eq_A, card_image_of_injective _ hinj]
      have hpair : ({idx0, idx1} : Finset (Fin m)) ⊆ I₀ :=
        insert_subset_iff.mpr ⟨i0_mem, singleton_subset_iff.mpr i1_mem⟩
      have hne01 : idx0 ≠ idx1 := fun h ↦ by
        have hv := congrArg Fin.val h; simp [idx0, idx1] at hv
      exact (card_pair hne01).symm.trans_le (card_le_card hpair)
    have hℋ_card : #ℋ ≤ k + 1 := by
      calc #ℋ ≤ #I₀ := card_image_le
        _ ≤ #(range (k + 1)) := by
          refine Finset.card_le_card_of_injOn Fin.val
            (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2) ?_
          intro i _ j _ hij; exact Fin.ext hij
        _ = k + 1 := card_range (k + 1)
    have hℋ_inf : ℋ.inf' hℋ_ne id = ∅ := by
      have h1 : ℋ.inf' hℋ_ne id = ℋ.inf id := inf'_eq_inf hℋ_ne id
      rw [h1, hℋ_eq_A, inf_image, Function.id_comp, hinf_eq, hZA_empty]
    have hℋ_int : (ℋ : Set (Finset α)).Intersecting := by
      rw [hℋ_eq_A]
      intro E₁ hE₁ E₂ hE₂ hdisj
      rcases mem_image.mp (mem_coe.mp hE₁) with ⟨i, hi, rfl⟩
      rcases mem_image.mp (mem_coe.mp hE₂) with ⟨j, hj, rfl⟩
      by_cases hij : i = j
      · subst hij
        have h0 : A i = ∅ := disjoint_self.mp hdisj
        have := hA_ge_succ_of_pos hl_pos i
        rw [h0, card_empty] at this
        omega
      · have hmem : #(A i ∩ B j) ∈ L :=
          mem_coe.mp (isCrossPairIntersectingOf_iff.mp hcross i j hij)
        have hge : l₁ ≤ #(A i ∩ A j) := by
          rw [hI₀_AB j hj]
          exact min'_le L _ hmem
        rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty] at hge
        omega
    let M : Finset α := ℋ.biUnion id
    have hM_card : #M ≤ k ^ 2 := by
      have hcor : #M ≤ k + (#ℋ - 1) * (k - 1) :=
        cor2_4 hℋ2 (fun H hH ↦ by
          rcases mem_image.mp hH with ⟨i, _, rfl⟩; exact hB_le_k i) hℋ_int
      have hcalc : k + (#ℋ - 1) * (k - 1) ≤ k + k * (k - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (k - 1) (by omega)) k
      have hk_sq : k + k * (k - 1) = k ^ 2 := by
        rcases k with _ | k'
        · simp
        · simp only [Nat.add_sub_cancel]; ring
      exact hcor.trans (hcalc.trans_eq hk_sq)
    have hMA : ∀ i : Fin m, l₁ + 1 ≤ #(M ∩ A i) := by
      intro i
      refine lem2_2 hl_pos hℋ_ne hℋ_inf fun H hH ↦ ?_
      rcases mem_image.mp hH with ⟨j, hj, rfl⟩
      by_cases hij : i = j
      · subst hij
        rw [← hI₀_AB i hj, inter_self]
        exact (by omega : l₁ ≤ l₁ + 1).trans (hA_ge_succ_of_pos hl_pos i)
      · exact min'_le L _ (mem_coe.mp (isCrossPairIntersectingOf_iff.mp hcross i j hij))
    have hcover : (univ : Finset (Fin m)) ⊆
        (powersetCard (l₁ + 1) M).biUnion (fun T ↦ univ.filter fun i : Fin m ↦ T ⊆ A i) := by
      intro i _
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (hMA i)
      exact mem_biUnion.mpr ⟨T,
        mem_powersetCard.mpr ⟨hTsub.trans inter_subset_left, hTcard⟩,
        mem_filter.mpr ⟨mem_univ i, hTsub.trans inter_subset_right⟩⟩
    have hslice_T : ∀ T ∈ powersetCard (l₁ + 1) M,
        #(univ.filter fun i : Fin m ↦ T ⊆ A i) ≤ ∑ j ∈ range s, (n - l₁ - 1).choose j := by
      intro T hT
      have hTcard : #T = l₁ + 1 := (mem_powersetCard.mp hT).2
      have hU_card : Fintype.card ↥(univ \ T : Finset α) = n - l₁ - 1 := by
        rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ T), card_univ, hTcard]
        omega
      have hc_ge4 : 4 ≤ (k ^ 2).choose (l₁ + 1) := by
        have : k ^ 2 ≤ (k ^ 2).choose (l₁ + 1) := by
          refine self_le_choose_of_pos_of_lt (by omega) ?_
          have : k + 2 ≤ k ^ 2 := by nlinarith
          omega
        nlinarith
      have hc_mul : 4 * s ≤ (k ^ 2).choose (l₁ + 1) * s := Nat.mul_le_mul_right s hc_ge4
      have : Nonempty ↥(univ \ T : Finset α) :=
        Fintype.card_pos_iff.mp (by rw [hU_card]; omega)
      let JT : Finset (Fin m) := univ.filter fun i : Fin m ↦ T ⊆ A i
      let eT : ↥JT ≃ Fin #JT := Fintype.equivFinOfCardEq (Fintype.card_coe JT)
      let AT : Fin #JT → Finset ↥(univ \ T : Finset α) := fun r ↦ toSdiffSub T (A (eT.symm r).1)
      let BT : Fin #JT → Finset ↥(univ \ T : Finset α) := fun r ↦ toSdiffSub T (B (eT.symm r).1)
      let Lstar : Finset ℕ := (L.erase l₁).image (· - (l₁ + 1))
      have hLstar_le : #Lstar ≤ s - 1 :=
        card_image_le.trans_eq (card_erase_of_mem (min'_mem L hL))
      have hcrossT : IsCrossPairIntersectingOf (Lstar : Set ℕ) AT BT := by
        rw [isCrossPairIntersectingOf_iff]
        intro r₁ r₂ hne
        have hne_idx : (eT.symm r₁).1 ≠ (eT.symm r₂).1 :=
          fun heq ↦ hne (eT.symm.injective (Subtype.ext heq))
        have hmemL : #(A (eT.symm r₁).1 ∩ B (eT.symm r₂).1) ∈ L :=
          mem_coe.mp (isCrossPairIntersectingOf_iff.mp hcross _ _ hne_idx)
        have hT_sub : T ⊆ A (eT.symm r₁).1 ∩ B (eT.symm r₂).1 :=
          subset_inter (mem_filter.mp (eT.symm r₁).2).2
            ((mem_filter.mp (eT.symm r₂).2).2.trans (hsub _))
        have hgt : l₁ + 1 ≤ #(A (eT.symm r₁).1 ∩ B (eT.symm r₂).1) :=
          hTcard ▸ card_le_card hT_sub
        have heq_inter : AT r₁ ∩ BT r₂ = toSdiffSub T (A (eT.symm r₁).1 ∩ B (eT.symm r₂).1) := by
          ext u; simp [AT, BT]
        rw [mem_coe, heq_inter, card_toSdiffSub_of_subset hT_sub, hTcard]
        exact mem_image_of_mem (· - (l₁ + 1)) (mem_erase.mpr ⟨by omega, hmemL⟩)
      have hsubT : ∀ r : Fin #JT, AT r ⊆ BT r := fun r u hu ↦
        mem_toSdiffSub.mpr (hsub _ (mem_toSdiffSub.mp hu))
      have hnotT : ∀ r : Fin #JT, #(AT r) ∉ Lstar := by
        intro r hmem
        rcases mem_image.mp hmem with ⟨l, hl, heq⟩
        have hl_erase := mem_erase.mp hl
        have hl_ge : l₁ + 1 ≤ l := by
          have := min'_le L l hl_erase.2
          omega
        have hT_A : T ⊆ A (eT.symm r).1 := (mem_filter.mp (eT.symm r).2).2
        have hA_ge : l₁ + 1 ≤ #(A (eT.symm r).1) := hTcard ▸ card_le_card hT_A
        rw [card_toSdiffSub_of_subset hT_A, hTcard] at heq
        have hA_eq : #(A (eT.symm r).1) = l := by omega
        exact hnotMem _ (hA_eq ▸ hl_erase.2)
      have h27 : #JT ≤ ∑ j ∈ range (#Lstar + 1),
          (Fintype.card ↥(univ \ T : Finset α) - 1).choose j :=
        (lem2_7 hcrossT hsubT hnotT).2
      rw [hU_card] at h27
      calc #JT ≤ ∑ j ∈ range (#Lstar + 1), (n - l₁ - 1 - 1).choose j := h27
        _ ≤ ∑ j ∈ range s, (n - l₁ - 1 - 1).choose j :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ ↦ Nat.zero_le _
        _ ≤ ∑ j ∈ range s, (n - l₁ - 1).choose j :=
          sum_le_sum fun j _ ↦ Nat.choose_le_choose j (by omega)
    calc m = #(univ : Finset (Fin m)) := (card_fin m).symm
      _ ≤ #((powersetCard (l₁ + 1) M).biUnion
            (fun T ↦ univ.filter fun i : Fin m ↦ T ⊆ A i)) := card_le_card hcover
      _ ≤ ∑ T ∈ powersetCard (l₁ + 1) M, #(univ.filter fun i : Fin m ↦ T ⊆ A i) :=
        card_biUnion_le
      _ ≤ ∑ _ ∈ powersetCard (l₁ + 1) M, ∑ j ∈ range s, (n - l₁ - 1).choose j :=
        sum_le_sum hslice_T
      _ = (#M).choose (l₁ + 1) * ∑ j ∈ range s, (n - l₁ - 1).choose j := by
        simp [card_powersetCard]
      _ ≤ (k ^ 2).choose (l₁ + 1) * ∑ j ∈ range s, (n - l₁ - 1).choose j :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose (l₁ + 1) hM_card)
      _ ≤ n.choose s := case2_slice_binomial_bound hl_pos hkl hs2 hsk hn

end Lemma29

end Papers.arxiv_2403_04139
end
