module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wei, Yingyi Wu, Bin Xu, "A note on
   Rational Maps with three branching points on the Riemann sphere", arXiv:2401.06956,
   https://arxiv.org/abs/2401.06956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06956.PowerFactorization

import Mathlib.Data.Nat.Prime.Basic

/-!
# Exceptional Branching Data on the Riemann Sphere

Formalizes the exceptional sphere branching data applications of Theorem 1.1 and Corollaries
1.1–1.2 in Section 1 of `arXiv:2401.06956`: Propositions 1.1–1.5 (`Pro-1`, Zhu 2019, `P-n-1`,
`P-n-2`) and Corollary 1.4 (existence of an exceptional candidate branching datum on the Riemann
sphere in every composite degree $d \ge 2$).

## Main declarations

- `Papers.«arxiv-2401.06956».isExceptionalOnSphere_two_k_pair`: Proposition 1.1, Part 1 (`Pro-1`).
- `Papers.«arxiv-2401.06956».isExceptionalOnSphere_two_k_three_even`: Proposition 1.1, Part 2
  (`Pro-1`).
- `Papers.«arxiv-2401.06956».isExceptionalOnSphere_three_k_odd`: Proposition 1.2 (Zhu 2019).
- `Papers.«arxiv-2401.06956».isExceptionalOnSphere_r_k_ones`: Proposition 1.3 (Zhu 2019).
- `Papers.«arxiv-2401.06956».isExceptionalOnSphere_three_k_diff_parity`: Proposition 1.4 (`P-n-1`).
- `Papers.«arxiv-2401.06956».isExceptionalOnSphere_three_k_mod_three`: Proposition 1.5 (`P-n-2`).
- `Papers.«arxiv-2401.06956».exists_isExceptionalOnSphere_of_not_prime`: Corollary 1.4.

## Source correspondence

Corresponds to `arXiv:2401.06956v9` (`main.tex`, lines 265–321).
-/

@[expose] public section

namespace Papers.arxiv_2401_06956

open Multiset

/-! ### Auxiliary Candidate-Datum and Splitting-Obstruction Lemmas -/

private lemma isSphereCandidateDatum_triple {d : ℕ} {μ₁ μ₂ μ₃ : Multiset ℕ}
    (hd : 2 ≤ d)
    (h₁ : IsNontrivialPartition d μ₁)
    (h₂ : IsNontrivialPartition d μ₂)
    (h₃ : IsNontrivialPartition d μ₃)
    (hrh : (d - μ₁.card) + (d - μ₂.card) + (d - μ₃.card) = 2 * d - 2) :
    IsSphereCandidateDatum d {μ₁, μ₂, μ₃} := by
  rw [isSphereCandidateDatum_iff]
  have hall : ∀ μ ∈ ({μ₁, μ₂, μ₃} : Multiset (Multiset ℕ)), IsNontrivialPartition d μ := by
    intro μ hμ
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hμ
    rcases hμ with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
  refine ⟨hd, hall, ?_⟩
  rw [totalBranching_eq_sum_sub_card fun μ hμ ↦ ⟨(hall μ hμ).1, (hall μ hμ).2.1⟩]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  omega

private lemma isNontrivialPartition_replicate {r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k) :
    IsNontrivialPartition (r * k) (Multiset.replicate k r) :=
  ⟨by simp [mul_comm], fun a ha ↦ by rw [(Multiset.mem_replicate.mp ha).2]; omega,
    ⟨r, Multiset.mem_replicate.mpr ⟨Nat.ne_of_gt hk, rfl⟩, by omega⟩⟩

private lemma replicate_eq_map_mul (r k : ℕ) :
    Multiset.replicate k r = (Multiset.replicate k 1).map (r * ·) := by
  simp

private lemma one_le_card_filter_odd_of_odd_sum {s : Multiset ℕ} (h : Odd s.sum) :
    1 ≤ (s.filter Odd).card := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    simp at h
  | cons a t ih =>
    rw [Multiset.sum_cons] at h
    by_cases ha : Odd a
    · rw [Multiset.filter_cons_of_pos _ ha, Multiset.card_cons]
      omega
    · have hae : Even a := Nat.not_odd_iff_even.mp ha
      have ht : Odd t.sum := by
        rcases hae with ⟨m, rfl⟩
        rcases h with ⟨n, hn⟩
        exact ⟨n - m, by omega⟩
      rw [Multiset.filter_cons_of_neg _ ha]
      exact ih ht

private lemma card_filter_finset_sum {ι α : Type*} (p : α → Prop) [DecidablePred p]
    (s : Finset ι) (ν : ι → Multiset α) :
    ((∑ i ∈ s, ν i).filter p).card = ∑ i ∈ s, ((ν i).filter p).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.filter_add, Multiset.card_add, ih]

private lemma not_canSplitInto_of_card_filter_odd_lt {r k : ℕ} {μ : Multiset ℕ}
    (hodd : Odd k) (hcnt : (μ.filter Odd).card < r) :
    ¬ CanSplitInto r k μ := by
  classical
  rintro ⟨ν, hν, hsum⟩
  have hle : r ≤ (μ.filter Odd).card := by
    calc r = ∑ _ : Fin r, 1 := by simp
      _ ≤ ∑ i : Fin r, ((ν i).filter Odd).card :=
          Finset.sum_le_sum fun i _ ↦ one_le_card_filter_odd_of_odd_sum ((hν i).1.symm ▸ hodd)
      _ = ((∑ i : Fin r, ν i).filter Odd).card :=
          (card_filter_finset_sum Odd Finset.univ ν).symm
      _ = (μ.filter Odd).card := by rw [hsum]
  omega

private lemma sum_mod_three_eq_count_one_mod_three {s : Multiset ℕ}
    (hs : ∀ a ∈ s, a = 3 ∨ a = 1) :
    s.sum % 3 = (s.count 1) % 3 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ht : ∀ b ∈ t, b = 3 ∨ b = 1 := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    have hih := ih ht
    rcases hs a (Multiset.mem_cons_self a t) with rfl | rfl
    · rw [Multiset.sum_cons, Multiset.count_cons_of_ne (by decide : (1 : ℕ) ≠ 3)]
      omega
    · rw [Multiset.sum_cons, Multiset.count_cons_self]
      omega

/-! ### Proposition 1.1 (`Pro-1`, Zhu 2019) -/

/-- For $d = 2k$ ($k \ge 2$) and positive integers $k_1, k_2$ with $k_1 + k_2 = 2k$ and
$k_1 \neq k_2$, the candidate branching datum
$(2k, \{[k_1, k_2], [2, \dots, 2]_k, [2, \dots, 2]_k\})$ is exceptional on the Riemann sphere. -/
theorem isExceptionalOnSphere_two_k_pair {k k₁ k₂ : ℕ} (hk : 2 ≤ k)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hsum : k₁ + k₂ = 2 * k) (hne : k₁ ≠ k₂) :
    IsExceptionalOnSphere (2 * k)
      {{k₁, k₂}, Multiset.replicate k 2, Multiset.replicate k 2} := by
  refine ⟨?_, ?_⟩
  · have h1 : IsNontrivialPartition (2 * k) {k₁, k₂} := by
      refine ⟨by simpa using hsum, ?_, ?_⟩
      · intro a ha
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hk₁
        · exact hk₂
      · by_cases hlt : 1 < k₁
        · exact ⟨k₁, by simp, hlt⟩
        · exact ⟨k₂, by simp, by omega⟩
    have h2 : IsNontrivialPartition (2 * k) (Multiset.replicate k 2) :=
      isNontrivialPartition_replicate (le_refl 2) (by omega)
    exact isSphereCandidateDatum_triple (by omega) h1 h2 h2 (by simp; omega)
  · rintro ⟨f, hdeg, hD⟩
    have hD' : branchingDatum f =
        {{k₁, k₂}, (Multiset.replicate k 1).map (2 * ·), (Multiset.replicate k 1).map (2 * ·)} := by
      simpa [← replicate_eq_map_mul] using hD
    have hpair : ({k₁, k₂} : Multiset ℕ) = {k, k} :=
      (eq_two_and_pair_of_card_two f (le_refl 2) hk hdeg hD' (by simp)).2
    have hk₁_eq : k₁ = k := by
      have hmem : k₁ ∈ ({k, k} : Multiset ℕ) := hpair ▸ (by simp : k₁ ∈ ({k₁, k₂} : Multiset ℕ))
      simpa using hmem
    have hk₂_eq : k₂ = k := by
      have hmem : k₂ ∈ ({k, k} : Multiset ℕ) := hpair ▸ (by simp : k₂ ∈ ({k₁, k₂} : Multiset ℕ))
      simpa using hmem
    exact hne (hk₁_eq.trans hk₂_eq.symm)

/-- For $d = 2k$ ($k \ge 3$) and $j_1, j_2 < k$ with $j_1 + j_2 = k$ and $j_1 \neq j_2$, the
candidate branching datum
$(2k, \{[2, \dots, 2]_k, [2k - 2j_1, 2, \dots, 2_{j_1}], [2k - 2j_2, 2, \dots, 2_{j_2}]\})$ is
exceptional on the Riemann sphere. -/
theorem isExceptionalOnSphere_two_k_three_even {k j₁ j₂ : ℕ} (hk : 3 ≤ k)
    (hj₁ : j₁ < k) (hj₂ : j₂ < k) (hsum : j₁ + j₂ = k) (hne : j₁ ≠ j₂) :
    IsExceptionalOnSphere (2 * k)
      {Multiset.replicate k 2,
       (2 * k - 2 * j₁) ::ₘ Multiset.replicate j₁ 2,
       (2 * k - 2 * j₂) ::ₘ Multiset.replicate j₂ 2} := by
  have hd : 2 ≤ 2 * k := Nat.le_trans (by decide : 2 ≤ 2 * 3) (Nat.mul_le_mul_left 2 hk)
  have hkpos : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 3) hk
  refine ⟨?_, ?_⟩
  · have h1 : IsNontrivialPartition (2 * k) (Multiset.replicate k 2) :=
      isNontrivialPartition_replicate (le_refl 2) hkpos
    have hpart : ∀ j, j < k →
        IsNontrivialPartition (2 * k) ((2 * k - 2 * j) ::ₘ Multiset.replicate j 2) := fun j hj ↦ by
      refine ⟨by simp; omega, ?_, ⟨2 * k - 2 * j, Multiset.mem_cons_self _ _, by omega⟩⟩
      intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha'
      · omega
      · rw [(Multiset.mem_replicate.mp ha').2]; decide
    exact isSphereCandidateDatum_triple hd h1 (hpart j₁ hj₁) (hpart j₂ hj₂) (by simp; omega)
  · rintro ⟨f, hdeg, hD⟩
    have hmap_ev : ∀ j, (2 * k - 2 * j) ::ₘ Multiset.replicate j 2 =
        ((k - j) ::ₘ Multiset.replicate j 1).map (2 * ·) := fun j ↦ by
      simp [Nat.mul_sub]
    have hlt : 2 * j₁ < k ∨ 2 * j₂ < k := by omega
    rcases hlt with hlt₁ | hlt₂
    · have hD' : branchingDatum f =
          {(2 * k - 2 * j₁) ::ₘ Multiset.replicate j₁ 2,
           (Multiset.replicate k 1).map (2 * ·),
           ((k - j₂) ::ₘ Multiset.replicate j₂ 1).map (2 * ·)} := by
        rw [hD, ← replicate_eq_map_mul, ← hmap_ev j₂]
        simp only [Multiset.insert_eq_cons]
        exact Multiset.cons_swap _ _ _
      have hle := part_le_of_three_branchValues f (le_refl 2) hdeg hD'
        (2 * k - 2 * j₁) (Multiset.mem_cons_self _ _)
      omega
    · have hD' : branchingDatum f =
          {(2 * k - 2 * j₂) ::ₘ Multiset.replicate j₂ 2,
           (Multiset.replicate k 1).map (2 * ·),
           ((k - j₁) ::ₘ Multiset.replicate j₁ 1).map (2 * ·)} := by
        rw [hD, ← replicate_eq_map_mul, ← hmap_ev j₁]
        change _ ::ₘ _ ::ₘ _ ::ₘ 0 = _ ::ₘ _ ::ₘ _ ::ₘ 0
        rw [Multiset.cons_swap ((2 * k - 2 * j₁) ::ₘ Multiset.replicate j₁ 2)]
        exact Multiset.cons_swap _ _ _
      have hle := part_le_of_three_branchValues f (le_refl 2) hdeg hD'
        (2 * k - 2 * j₂) (Multiset.mem_cons_self _ _)
      omega

/-! ### Proposition 1.2 (Zhu 2019) -/

/-- For $d = 3k$ with $k \ge 3$ odd, the candidate branching datum
$(3k, \{[k - 2, 2, \dots, 2_{k+1}], [3, \dots, 3]_k, [3, \dots, 3]_k\})$ is exceptional on the
Riemann sphere (Zhu 2019). -/
theorem isExceptionalOnSphere_three_k_odd {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    IsExceptionalOnSphere (3 * k)
      {(k - 2) ::ₘ Multiset.replicate (k + 1) 2,
       Multiset.replicate k 3, Multiset.replicate k 3} := by
  refine ⟨?_, ?_⟩
  · have h1 : IsNontrivialPartition (3 * k) ((k - 2) ::ₘ Multiset.replicate (k + 1) 2) := by
      refine ⟨by simp; omega, ?_,
        ⟨2, Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩), by decide⟩⟩
      intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha'
      · omega
      · rw [(Multiset.mem_replicate.mp ha').2]; decide
    have h2 : IsNontrivialPartition (3 * k) (Multiset.replicate k 3) :=
      isNontrivialPartition_replicate (by decide) (by omega)
    exact isSphereCandidateDatum_triple (by omega) h1 h2 h2 (by simp; omega)
  · rintro ⟨f, hdeg, hD⟩
    have hD' : branchingDatum f =
        {(k - 2) ::ₘ Multiset.replicate (k + 1) 2,
         (Multiset.replicate k 1).map (3 * ·), (Multiset.replicate k 1).map (3 * ·)} := by
      simpa [← replicate_eq_map_mul] using hD
    have hsplit : CanSplitInto 3 k ((k - 2) ::ₘ Multiset.replicate (k + 1) 2) :=
      canSplitInto_of_three_branchValues f (by decide) hdeg hD'
    have hodd_sub : Odd (k - 2) := by
      rcases hodd with ⟨m, rfl⟩
      exact ⟨m - 1, by omega⟩
    have hrep : (Multiset.replicate (k + 1) 2).filter Odd = 0 := by
      rw [Multiset.filter_eq_nil]
      intro a ha
      rw [(Multiset.mem_replicate.mp ha).2]
      decide
    have hcnt : (((k - 2) ::ₘ Multiset.replicate (k + 1) 2).filter Odd).card < 3 := by
      rw [Multiset.filter_cons_of_pos _ hodd_sub, hrep]
      simp
    exact not_canSplitInto_of_card_filter_odd_lt hodd hcnt hsplit

/-! ### Proposition 1.3 (Zhu 2019) -/

/-- For $d = rk$ with $r, k \ge 2$ and positive integers $j_1, j_2$ satisfying $j_1 + j_2 = 2k$
and $j_1 \neq j_2$, the candidate branching datum
$(rk, \{[j_1, j_2, 1, \dots, 1_{(r-2)k}], [r, \dots, r]_k, [r, \dots, r]_k\})$ is exceptional on
the Riemann sphere (Zhu 2019). -/
theorem isExceptionalOnSphere_r_k_ones {r k j₁ j₂ : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hsum : j₁ + j₂ = 2 * k) (hne : j₁ ≠ j₂) :
    IsExceptionalOnSphere (r * k)
      {j₁ ::ₘ j₂ ::ₘ Multiset.replicate ((r - 2) * k) 1,
       Multiset.replicate k r, Multiset.replicate k r} := by
  have hrk_add : (r - 2) * k + 2 * k = r * k := by
    rw [← add_mul, Nat.sub_add_cancel hr]
  refine ⟨?_, ?_⟩
  · have hd : 2 ≤ r * k :=
      Nat.le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hr hk)
    have h1 : IsNontrivialPartition (r * k)
        (j₁ ::ₘ j₂ ::ₘ Multiset.replicate ((r - 2) * k) 1) := by
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha'
        · exact hj₁
        · rcases Multiset.mem_cons.mp ha' with rfl | ha''
          · exact hj₂
          · rw [(Multiset.mem_replicate.mp ha'').2]; decide
      · by_cases hlt : 1 < j₁
        · exact ⟨j₁, Multiset.mem_cons_self _ _, hlt⟩
        · exact ⟨j₂, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), by omega⟩
    have h2 : IsNontrivialPartition (r * k) (Multiset.replicate k r) :=
      isNontrivialPartition_replicate hr (by omega)
    exact isSphereCandidateDatum_triple hd h1 h2 h2 (by simp; omega)
  · rintro ⟨f, hdeg, hD⟩
    have hD' : branchingDatum f =
        {j₁ ::ₘ j₂ ::ₘ Multiset.replicate ((r - 2) * k) 1,
         (Multiset.replicate k 1).map (r * ·), (Multiset.replicate k 1).map (r * ·)} := by
      simpa [← replicate_eq_map_mul] using hD
    have hbound := part_le_of_three_branchValues f hr hdeg hD'
    have hle₁ : j₁ ≤ k := hbound j₁ (Multiset.mem_cons_self _ _)
    have hle₂ : j₂ ≤ k := hbound j₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    omega

/-! ### Proposition 1.4 (`P-n-1`) -/

/-- For $d = 3k$ with $k \ge 3$ odd and positive integers $j_1, j_2$ of opposite parity satisfying
$j_1 + j_2 = k$, the candidate branching datum
$(3k, \{[j_1, j_2, 2, \dots, 2_k], [3, \dots, 3]_k, [3, \dots, 3]_k\})$ is exceptional on the
Riemann sphere. -/
theorem isExceptionalOnSphere_three_k_diff_parity {k j₁ j₂ : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) (hsum : j₁ + j₂ = k)
    (hpar : (Odd j₁ ∧ Even j₂) ∨ (Even j₁ ∧ Odd j₂)) :
    IsExceptionalOnSphere (3 * k)
      {j₁ ::ₘ j₂ ::ₘ Multiset.replicate k 2,
       Multiset.replicate k 3, Multiset.replicate k 3} := by
  refine ⟨?_, ?_⟩
  · have h1 : IsNontrivialPartition (3 * k) (j₁ ::ₘ j₂ ::ₘ Multiset.replicate k 2) := by
      refine ⟨by simp; omega, ?_,
        ⟨2, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
          (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)), by decide⟩⟩
      intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha'
      · exact hj₁
      · rcases Multiset.mem_cons.mp ha' with rfl | ha''
        · exact hj₂
        · rw [(Multiset.mem_replicate.mp ha'').2]; decide
    have h2 : IsNontrivialPartition (3 * k) (Multiset.replicate k 3) :=
      isNontrivialPartition_replicate (by decide) (by omega)
    exact isSphereCandidateDatum_triple (by omega) h1 h2 h2 (by simp; omega)
  · rintro ⟨f, hdeg, hD⟩
    have hD' : branchingDatum f =
        {j₁ ::ₘ j₂ ::ₘ Multiset.replicate k 2,
         (Multiset.replicate k 1).map (3 * ·), (Multiset.replicate k 1).map (3 * ·)} := by
      simpa [← replicate_eq_map_mul] using hD
    have hsplit : CanSplitInto 3 k (j₁ ::ₘ j₂ ::ₘ Multiset.replicate k 2) :=
      canSplitInto_of_three_branchValues f (by decide) hdeg hD'
    have hrep : (Multiset.replicate k 2).filter Odd = 0 := by
      rw [Multiset.filter_eq_nil]
      intro a ha
      rw [(Multiset.mem_replicate.mp ha).2]
      decide
    have hcnt : ((j₁ ::ₘ j₂ ::ₘ Multiset.replicate k 2).filter Odd).card < 3 := by
      rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Multiset.filter_cons_of_pos _ h1,
          Multiset.filter_cons_of_neg _ (Nat.not_odd_iff_even.mpr h2), hrep]
        simp
      · rw [Multiset.filter_cons_of_neg _ (Nat.not_odd_iff_even.mpr h1),
          Multiset.filter_cons_of_pos _ h2, hrep]
        simp
    exact not_canSplitInto_of_card_filter_odd_lt hodd hcnt hsplit

/-! ### Proposition 1.5 (`P-n-2`) -/

/-- For $d = 3k$ with $k = 2 + 3l$ ($l \ge 1$), the candidate branching datum
$(3k, \{[3, \dots, 3_{k-1}, 1, 1, 1], [3, \dots, 3]_k, [3, \dots, 3]_k\})$ is exceptional on the
Riemann sphere. -/
theorem isExceptionalOnSphere_three_k_mod_three {l : ℕ} (hl : 1 ≤ l) :
    let k := 2 + 3 * l
    IsExceptionalOnSphere (3 * k)
      {Multiset.replicate (k - 1) 3 + Multiset.replicate 3 1,
       Multiset.replicate k 3, Multiset.replicate k 3} := by
  intro k
  have hk5 : 5 ≤ k :=
    Nat.le_trans (by decide : 5 ≤ 2 + 3 * 1) (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hl) 2)
  have hd : 2 ≤ 3 * k := Nat.le_trans (by decide : 2 ≤ 3 * 5) (Nat.mul_le_mul_left 3 hk5)
  have hkpos : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 5) hk5
  have hksub : k - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hk5))
  refine ⟨?_, ?_⟩
  · have h1 : IsNontrivialPartition (3 * k)
        (Multiset.replicate (k - 1) 3 + Multiset.replicate 3 1) := by
      refine ⟨by simp; omega, ?_,
        ⟨3, Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hksub, rfl⟩)), by decide⟩⟩
      intro a ha
      rcases Multiset.mem_add.mp ha with ha3 | ha1
      · rw [(Multiset.mem_replicate.mp ha3).2]; decide
      · rw [(Multiset.mem_replicate.mp ha1).2]; decide
    have h2 : IsNontrivialPartition (3 * k) (Multiset.replicate k 3) :=
      isNontrivialPartition_replicate (by decide) hkpos
    exact isSphereCandidateDatum_triple hd h1 h2 h2 (by simp; omega)
  · rintro ⟨f, hdeg, hD⟩
    have hD' : branchingDatum f =
        {Multiset.replicate (k - 1) 3 + Multiset.replicate 3 1,
         (Multiset.replicate k 1).map (3 * ·), (Multiset.replicate k 1).map (3 * ·)} := by
      simpa [← replicate_eq_map_mul] using hD
    obtain ⟨ν, hν, hsum⟩ := canSplitInto_of_three_branchValues f (by decide) hdeg hD'
    have h2le : ∀ i : Fin 3, 2 ≤ (ν i).count 1 := fun i ↦ by
      have hall : ∀ a ∈ ν i, a = 3 ∨ a = 1 := fun a ha ↦ by
        have hmem : a ∈ Multiset.replicate (k - 1) 3 + Multiset.replicate 3 1 := by
          rw [← hsum, Multiset.mem_sum]
          exact ⟨i, Finset.mem_univ i, ha⟩
        rcases Multiset.mem_add.mp hmem with h3 | h1
        · exact Or.inl (Multiset.mem_replicate.mp h3).2
        · exact Or.inr (Multiset.mem_replicate.mp h1).2
      have hmod := sum_mod_three_eq_count_one_mod_three hall
      have hsum_i : (ν i).sum = 2 + 3 * l := (hν i).1
      omega
    have hcount_sum : 6 ≤ (Multiset.replicate (k - 1) 3 + Multiset.replicate 3 1).count 1 := by
      rw [← hsum, Multiset.count_sum']
      calc 6 = ∑ _ : Fin 3, 2 := by decide
        _ ≤ ∑ i : Fin 3, (ν i).count 1 := Finset.sum_le_sum fun i _ ↦ h2le i
    have hcount_eq : (Multiset.replicate (k - 1) 3 + Multiset.replicate 3 1).count 1 = 3 := by
      simp [Multiset.count_replicate]
    omega

/-! ### Corollary 1.4 (Edmonds–Kulkarni–Stong 1984, Zhu 2019) -/

/-- For every composite degree $d \ge 2$, there exists at least one exceptional candidate
branching datum $(d, \mathcal{D})$ on the Riemann sphere. -/
theorem exists_isExceptionalOnSphere_of_not_prime {d : ℕ} (hd : 2 ≤ d) (hnp : ¬ Nat.Prime d) :
    ∃ D : Multiset (Multiset ℕ), IsExceptionalOnSphere d D := by
  obtain ⟨r, hr_dvd, hr2, hr_lt⟩ := Nat.exists_dvd_of_not_prime2 hd hnp
  obtain ⟨k, hdk⟩ := hr_dvd
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl <;> simp at hdk <;> omega
  rw [hdk]
  exact ⟨_, isExceptionalOnSphere_r_k_ones (j₁ := k + 1) (j₂ := k - 1)
    hr2 hk2 (by omega) (by omega) (by omega) (by omega)⟩

end Papers.arxiv_2401_06956
