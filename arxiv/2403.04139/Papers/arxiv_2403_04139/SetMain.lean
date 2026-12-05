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

public import Papers.arxiv_2403_04139.SetCrossMain

/-!
# Section 1 & Section 2 Main Set-System Theorems 1.9 and 1.10 (`arXiv:2403.04139v1`)

This module formalizes Theorem 1.10 and Theorem 1.9 of
`arXiv:2403.04139v1`, together with the unconditional verification of Theorem 1.9 under Snevily's
original Conjecture 1.7 hypothesis `∀ l ∈ L, ∀ A ∈ 𝒜, l < #A` (`thm1_9_snevily`) and a concrete
attainment witness on `Fin 9` (`exists_thm1_9_attainment_fin_nine`).

## Main declarations

- `Papers.arxiv_2403_04139.thm1_10`: repaired `t`-wise `L`-intersecting bound
  `#𝒜 ≤ (t - 1) * (Fintype.card α).choose #L` under `#L < Fintype.card α` (`\label{thm1.10}`,
  `main.tex:233-239`).
- `Papers.arxiv_2403_04139.thm1_9`: repaired `L`-intersecting bound
  `#𝒜 ≤ (Fintype.card α).choose #L` under `#L < Fintype.card α` (`\label{thm1.9}`,
  `main.tex:221-226`).
- `Papers.arxiv_2403_04139.thm1_9_snevily`: unconditional `#𝒜 ≤ (Fintype.card α).choose #L` under
  Snevily's strict inequality `∀ l ∈ L, ∀ A ∈ 𝒜, l < #A`.
- `Papers.arxiv_2403_04139.exists_thm1_9_attainment_fin_nine`: concrete sharpness witness on
  `Fin 9` attaining `(9 : ℕ).choose 2 = 36`.

## Source correspondence

- `main.tex` (`arXiv:2403.04139v1`), lines 221--239, 497--580, and
  665--691: `\label{thm1.9}` and `\label{thm1.10}`.

## Formalization Notes

- See `Papers.arxiv_2403_04139.thm1_9_counterexample` and
  `Papers.arxiv_2403_04139.thm1_10_counterexample` in `SetCrossMain.lean` for the `n = #L`
  (`k = 1, l₁ = 0`) boundary counterexamples repaired here via `#L < Fintype.card α`.
-/

public section

namespace Papers.arxiv_2403_04139

open Finset

section MainSetTheorems

/-- Extend a finite subset `𝒮₀ ⊆ 𝒜` of cardinality `c₀ ≤ t ≤ #𝒜` to a subset `𝒮 ⊆ 𝒜` of
cardinality `t` containing `𝒮₀`. -/
private lemma exists_superset_subset_card_eq {α : Type*}
    {𝒮₀ 𝒜 : Finset α} {t : ℕ} (hsub₀ : 𝒮₀ ⊆ 𝒜) (hc₀ : #𝒮₀ ≤ t) (ht : t ≤ #𝒜) :
    ∃ 𝒮 : Finset α, 𝒮₀ ⊆ 𝒮 ∧ 𝒮 ⊆ 𝒜 ∧ #𝒮 = t := by
  classical
  have hsdiff : t - #𝒮₀ ≤ #(𝒜 \ 𝒮₀) := by
    rw [card_sdiff_of_subset hsub₀]
    omega
  obtain ⟨R, hRsub, hRcard⟩ := exists_subset_card_eq hsdiff
  refine ⟨𝒮₀ ∪ R, subset_union_left, union_subset hsub₀ (hRsub.trans sdiff_subset), ?_⟩
  have hdisj : Disjoint 𝒮₀ R := disjoint_sdiff_self_right.mono_right hRsub
  rw [card_union_of_disjoint hdisj, hRcard]
  omega

/-- Direct bound `#𝒜 ≤ (t - 1) * n.choose s` in the large-`s` regime `k + 2 ≤ s`. -/
private lemma card_le_mul_choose_of_large_s {α : Type*} [Fintype α]
    {t s : ℕ} (ht : 2 ≤ t) {𝒜 : Finset (Finset α)} (hk2 : 2 ≤ maxSubsetSize 𝒜)
    (hks : maxSubsetSize 𝒜 + 2 ≤ s) (hn : (maxSubsetSize 𝒜) ^ 2 * s ≤ Fintype.card α) :
    #𝒜 ≤ (t - 1) * (Fintype.card α).choose s := by
  classical
  set k : ℕ := maxSubsetSize 𝒜
  have hsub_le : 𝒜 ⊆ univ.filter (fun A : Finset α ↦ #A ≤ k) :=
    fun A hA ↦ mem_filter.mpr ⟨mem_univ A, card_le_maxSubsetSize hA⟩
  calc #𝒜 ≤ #(univ.filter fun A : Finset α ↦ #A ≤ k) := card_le_card hsub_le
    _ = ∑ j ∈ range (k + 1), (Fintype.card α).choose j :=
          Finset.card_filter_card_le_eq_sum_choose k
    _ ≤ (Fintype.card α).choose s := sum_choose_le_choose_of_large_s hk2 hks hn
    _ = 1 * (Fintype.card α).choose s := (one_mul _).symm
    _ ≤ (t - 1) * (Fintype.card α).choose s := Nat.mul_le_mul_right _ (by omega)

/-- Case `0 ∈ L` (`L.min' hL = 0`) of Theorem 1.10. -/
private lemma thm1_10_zero_min {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} (ht : 2 ≤ t)
    {L : Finset ℕ} (hL : L.Nonempty) (hl0 : L.min' hL = 0) (hs_lt : #L < Fintype.card α)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsTWiseIntersectingOf t (L : Set ℕ) 𝒜)
    (hnotMem : ∀ A ∈ 𝒜, #A ∉ L)
    (hn : ((maxSubsetSize 𝒜) ^ 2).choose 1 * #L ≤ Fintype.card α) :
    #𝒜 ≤ (t - 1) * (Fintype.card α).choose #L := by
  set s : ℕ := #L
  set n : ℕ := Fintype.card α
  set k : ℕ := maxSubsetSize 𝒜
  have hs_pos : 1 ≤ s := card_pos.mpr hL
  have h0_mem : 0 ∈ L := hl0 ▸ min'_mem L hL
  have hA_pos : ∀ A ∈ 𝒜, 1 ≤ #A := by
    intro A hA
    by_contra h0
    have hA0 : #A = 0 := by omega
    exact hnotMem A hA (hA0 ▸ h0_mem)
  by_cases hcard_lt : #𝒜 ≤ t - 1
  · calc #𝒜 ≤ t - 1 := hcard_lt
      _ = (t - 1) * 1 := (mul_one _).symm
      _ ≤ (t - 1) * n.choose s := Nat.mul_le_mul_left _ (Nat.choose_pos hs_lt.le)
  have hcard_ge_t : t ≤ #𝒜 := by omega
  by_cases hs1 : s = 1
  · have hL_eq : L = {0} := eq_singleton_iff_unique_mem.mpr
      ⟨h0_mem, fun l hl ↦ by
        by_contra hne
        have hpair : #({0, l} : Finset ℕ) = 2 := card_pair (Ne.symm hne)
        have hsub : ({0, l} : Finset ℕ) ⊆ L :=
          insert_subset_iff.mpr ⟨h0_mem, singleton_subset_iff.mpr hl⟩
        have h2le : 2 ≤ s := hpair ▸ card_le_card hsub
        omega⟩
    have hslice_x : ∀ x : α, #(𝒜.filter fun A ↦ x ∈ A) ≤ t - 1 := by
      intro x
      by_contra hgt
      obtain ⟨𝒮, h𝒮sub, h𝒮card⟩ :=
        exists_subset_card_eq (by omega : t ≤ #(𝒜.filter fun A ↦ x ∈ A))
      have h𝒮ne : 𝒮.Nonempty := card_pos.mp (by omega)
      have hx_inf : x ∈ 𝒮.inf' h𝒮ne id := by
        rw [mem_inf']
        exact fun A hA ↦ (mem_filter.mp (h𝒮sub hA)).2
      have hmem0 : #(𝒮.inf' h𝒮ne id) ∈ L :=
        mem_coe.mp (isTWiseIntersectingOf_iff.mp h𝒜 (h𝒮sub.trans (filter_subset _ _)) h𝒮card h𝒮ne)
      rw [hL_eq, mem_singleton] at hmem0
      have := card_pos.mpr ⟨x, hx_inf⟩
      omega
    rw [hs1, Nat.choose_one_right]
    calc #𝒜 = ∑ _ ∈ 𝒜, 1 := by simp
      _ ≤ ∑ A ∈ 𝒜, #A := sum_le_sum hA_pos
      _ = ∑ A ∈ 𝒜, ∑ x : α, (if x ∈ A then (1 : ℕ) else 0) := by
        refine sum_congr rfl fun A _ ↦ by simp
      _ = ∑ x : α, #(𝒜.filter fun A ↦ x ∈ A) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ by simp
      _ ≤ ∑ _ : α, (t - 1) := sum_le_sum fun x _ ↦ hslice_x x
      _ = (t - 1) * n := by simp [n, mul_comm]
  have hs2 : 2 ≤ s := by omega
  by_cases hL_range : L = range s
  · have hA_ge_s : ∀ A ∈ 𝒜, s ≤ #A := by
      intro A hA
      by_contra hlt
      exact hnotMem A hA (hL_range ▸ mem_range.mpr (by omega))
    have hslice_S : ∀ S ∈ powersetCard s (univ : Finset α),
        #(𝒜.filter fun A ↦ S ⊆ A) ≤ t - 1 := by
      intro S hS
      have hScard : #S = s := (mem_powersetCard.mp hS).2
      by_contra hgt
      obtain ⟨𝒮, h𝒮sub, h𝒮card⟩ :=
        exists_subset_card_eq (by omega : t ≤ #(𝒜.filter fun A ↦ S ⊆ A))
      have h𝒮ne : 𝒮.Nonempty := card_pos.mp (by omega)
      have hS_inf : S ⊆ 𝒮.inf' h𝒮ne id :=
        le_inf' h𝒮ne id fun A hA ↦ (mem_filter.mp (h𝒮sub hA)).2
      have hs_le : s ≤ #(𝒮.inf' h𝒮ne id) := hScard ▸ card_le_card hS_inf
      have hmem := mem_coe.mp
        (isTWiseIntersectingOf_iff.mp h𝒜 (h𝒮sub.trans (filter_subset _ _)) h𝒮card h𝒮ne)
      rw [hL_range, mem_range] at hmem
      omega
    have hexS : ∀ A ∈ 𝒜, ∃ S ∈ powersetCard s (univ : Finset α), S ⊆ A := by
      intro A hA
      obtain ⟨S, hSA, hScard⟩ := exists_subset_card_eq (hA_ge_s A hA)
      exact ⟨S, mem_powersetCard.mpr ⟨subset_univ S, hScard⟩, hSA⟩
    let pickS : ↥𝒜 → Finset α := fun A ↦ (hexS A.1 A.2).choose
    calc #𝒜 = ∑ S ∈ powersetCard s (univ : Finset α),
          #(univ.filter fun A : ↥𝒜 ↦ pickS A = S) := by
          have hmaps : ∀ A : ↥𝒜, pickS A ∈ powersetCard s (univ : Finset α) :=
            fun A ↦ (hexS A.1 A.2).choose_spec.1
          have hbi : (univ : Finset ↥𝒜) =
              (powersetCard s (univ : Finset α)).biUnion
                (fun S ↦ univ.filter fun A : ↥𝒜 ↦ pickS A = S) := by
            ext A
            simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
            exact ⟨pickS A, hmaps A, rfl⟩
          have hc := congrArg card hbi
          rw [card_univ, Fintype.card_coe, card_biUnion] at hc
          · exact hc
          · intro S₁ _ S₂ _ hne
            exact disjoint_left.mpr fun A h₁ h₂ ↦
              hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
      _ ≤ ∑ S ∈ powersetCard s (univ : Finset α), #(𝒜.filter fun A ↦ S ⊆ A) := by
        refine sum_le_sum fun S _ ↦ ?_
        refine Finset.card_le_card_of_injOn Subtype.val (fun A hA ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h)
        have hpick : pickS A = S := (mem_filter.mp hA).2
        exact mem_filter.mpr ⟨A.2, hpick ▸ (hexS A.1 A.2).choose_spec.2⟩
      _ ≤ ∑ _ ∈ powersetCard s (univ : Finset α), (t - 1) := sum_le_sum hslice_S
      _ = (t - 1) * n.choose s := by simp [n, card_powersetCard, mul_comm]
  rcases lt_or_ge k 2 with hk_lt2 | hk2
  · obtain ⟨A₀, hA₀⟩ : 𝒜.Nonempty := card_pos.mp (by omega)
    have hk1 : k = 1 := by
      have := (hA_pos A₀ hA₀).trans (card_le_maxSubsetSize hA₀)
      omega
    have hsub1 : 𝒜 ⊆ powersetCard 1 univ := by
      intro A hA
      have hle1 : #A ≤ 1 := hk1 ▸ card_le_maxSubsetSize hA
      exact mem_powersetCard.mpr ⟨subset_univ A, by have := hA_pos A hA; omega⟩
    calc #𝒜 ≤ #(powersetCard 1 (univ : Finset α)) := card_le_card hsub1
      _ = n := by simp [n]
      _ ≤ n.choose s := self_le_choose_of_pos_of_lt hs_pos hs_lt
      _ = 1 * n.choose s := (one_mul _).symm
      _ ≤ (t - 1) * n.choose s := Nat.mul_le_mul_right _ (by omega)
  have hk2_s_le_n : k ^ 2 * s ≤ n := by simpa [Nat.choose_one_right] using hn
  by_cases hks : k + 2 ≤ s
  · exact card_le_mul_choose_of_large_s ht hk2 hks hk2_s_le_n
  have hsk : s ≤ k + 1 := by omega
  set L' : Finset ℕ := L ∩ range s
  have hL'_lt : #L' < s := by
    have hssub : L' ⊂ range s := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨inter_subset_right, fun heq ↦ hL_range ?_⟩
      exact (eq_of_subset_of_card_le (heq ▸ inter_subset_left) (by simp [s])).symm
    simpa using card_lt_card hssub
  let 𝒜₁ : Finset (Finset α) := 𝒜.filter fun A ↦ #A ≤ s
  let 𝒜₂ : Finset (Finset α) := 𝒜.filter fun A ↦ s + 1 ≤ #A
  have hpart : #𝒜 = #𝒜₁ + #𝒜₂ := by
    have hunion : 𝒜 = 𝒜₁ ∪ 𝒜₂ := by
      ext A
      simp only [𝒜₁, 𝒜₂, mem_union, mem_filter]
      exact ⟨fun hA ↦ (le_or_gt #A s).imp (fun h ↦ ⟨hA, h⟩) (fun h ↦ ⟨hA, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint 𝒜₁ 𝒜₂ := disjoint_left.mpr fun A h₁ h₂ ↦ by
      have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2; omega
    rw [← card_union_of_disjoint hdisj, ← hunion]
  have h𝒜₁_int : IsTWiseIntersectingOf t (L' : Set ℕ) 𝒜₁ := by
    rw [isTWiseIntersectingOf_iff]
    intro 𝒮 h𝒮 h𝒮card h𝒮ne
    have hmemL : #(𝒮.inf' h𝒮ne id) ∈ L :=
      mem_coe.mp (isTWiseIntersectingOf_iff.mp h𝒜 (h𝒮.trans (filter_subset _ _)) h𝒮card h𝒮ne)
    have ⟨A₀, hA₀⟩ := h𝒮ne
    have hA₀_mem := mem_filter.mp (h𝒮 hA₀)
    have hlt_A₀ : #(𝒮.inf' h𝒮ne id) < #A₀ := by
      refine lt_of_le_of_ne (card_le_card (inf'_le id hA₀)) fun heq ↦ ?_
      exact hnotMem A₀ hA₀_mem.1 (heq ▸ hmemL)
    exact mem_coe.mpr (mem_inter.mpr ⟨hmemL, mem_range.mpr (hlt_A₀.trans_le hA₀_mem.2)⟩)
  have h𝒜₁_le : #𝒜₁ ≤ (t - 1) * ∑ j ∈ range s, n.choose j := by
    have h15 := thm1_5_unrestricted ht h𝒜₁_int
    exact h15.trans (Nat.mul_le_mul_left (t - 1)
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt hL'_lt))
        fun _ _ _ ↦ Nat.zero_le _))
  rcases 𝒜₂.eq_empty_or_nonempty with h𝒜₂_empty | ⟨A_big, hA_big⟩
  · rw [hpart, h𝒜₂_empty, card_empty, add_zero]
    exact h𝒜₁_le.trans (Nat.mul_le_mul_left (t - 1)
      (sum_range_choose_le_choose hk2 hs2 hsk hk2_s_le_n))
  · have hsk_gt : s + 1 ≤ k :=
      (mem_filter.mp hA_big).2.trans (card_le_maxSubsetSize (mem_filter.mp hA_big).1)
    have hn_cube : (s + 1) ^ 2 * s ≤ n :=
      (Nat.mul_le_mul_right s (Nat.pow_le_pow_left hsk_gt 2)).trans hk2_s_le_n
    have hslice_h : ∀ h : α,
        #(𝒜.filter fun A ↦ h ∈ A) ≤ (t - 1) * ∑ j ∈ range s, (n - 1).choose j := by
      intro h
      let 𝒜h : Finset (Finset α) := 𝒜.filter fun A ↦ h ∈ A
      have hZh : ∀ A ∈ 𝒜h, ({h} : Finset α) ⊆ A :=
        fun A hA ↦ singleton_subset_iff.mpr (mem_filter.mp hA).2
      have hinj_h := injOn_toSdiffSub hZh
      have hint_h := isTWiseIntersectingOf_image_toSdiffSub (t := t) (L₀ := L.erase 0) hZh
        fun 𝒮 h𝒮 h𝒮card h𝒮ne ↦ by
          have hmemL : #(𝒮.inf' h𝒮ne id) ∈ L := mem_coe.mp
            (isTWiseIntersectingOf_iff.mp h𝒜 (h𝒮.trans (filter_subset _ _)) h𝒮card h𝒮ne)
          have hh_inf : h ∈ 𝒮.inf' h𝒮ne id := by
            rw [mem_inf']
            exact fun A hA ↦ (mem_filter.mp (h𝒮 hA)).2
          exact mem_erase.mpr ⟨(card_pos.mpr ⟨h, hh_inf⟩).ne', hmemL⟩
      have h15 := thm1_5_unrestricted ht hint_h
      have hU_card : Fintype.card ↥(univ \ ({h} : Finset α) : Finset α) = n - 1 := by
        rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ {h}), card_univ, card_singleton]
      have hLstar_lt : #((L.erase 0).image (· - #({h} : Finset α))) < s := by
        have h1 : #((L.erase 0).image (· - #({h} : Finset α))) ≤ #(L.erase 0) := card_image_le
        have h2 : #(L.erase 0) < s := card_erase_lt_of_mem h0_mem
        exact h1.trans_lt h2
      rw [card_image_of_injOn hinj_h, hU_card] at h15
      exact h15.trans (Nat.mul_le_mul_left (t - 1)
        (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt hLstar_lt))
          fun _ _ _ ↦ Nat.zero_le _))
    have hdouble : (s + 1) * #𝒜₂ ≤ n * ((t - 1) * ∑ j ∈ range s, (n - 1).choose j) := by
      calc (s + 1) * #𝒜₂
        _ = ∑ _ ∈ 𝒜₂, (s + 1) := by simp [mul_comm]
        _ ≤ ∑ A ∈ 𝒜₂, #A := sum_le_sum fun A hA ↦ (mem_filter.mp hA).2
        _ ≤ ∑ A ∈ 𝒜, #A :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
        _ = ∑ A ∈ 𝒜, ∑ h : α, (if h ∈ A then (1 : ℕ) else 0) := by
          refine sum_congr rfl fun A _ ↦ by simp
        _ = ∑ h : α, #(𝒜.filter fun A ↦ h ∈ A) := by
          rw [sum_comm]
          refine sum_congr rfl fun h _ ↦ by simp
        _ ≤ ∑ _ : α, (t - 1) * ∑ j ∈ range s, (n - 1).choose j :=
          sum_le_sum fun h _ ↦ hslice_h h
        _ = n * ((t - 1) * ∑ j ∈ range s, (n - 1).choose j) := by simp [n]
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos s)
    calc (s + 1) * #𝒜
      _ = (s + 1) * #𝒜₁ + (s + 1) * #𝒜₂ := by rw [hpart, Nat.mul_add]
      _ ≤ (s + 1) * ((t - 1) * ∑ j ∈ range s, n.choose j) +
          n * ((t - 1) * ∑ j ∈ range s, (n - 1).choose j) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h𝒜₁_le) hdouble
      _ = (t - 1) * ((s + 1) * (∑ j ∈ range s, n.choose j) +
          n * (∑ j ∈ range s, (n - 1).choose j)) := by ring
      _ ≤ (t - 1) * ((s + 1) * n.choose s) :=
        Nat.mul_le_mul_left (t - 1) (case1_combined_binomial_bound hs2 hn_cube)
      _ = (s + 1) * ((t - 1) * n.choose s) := by ring

/-- Empty-intersection positive-`l₁` case (`1 ≤ L.min' hL` and `⋂ 𝒜 = ∅`) of Theorem 1.10. -/
private lemma thm1_10_pos_min_inf_empty {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    (ht : 2 ≤ t) {L : Finset ℕ} (hL : L.Nonempty) (hl_pos : 1 ≤ L.min' hL)
    {𝒜 : Finset (Finset α)} (hcard_t : t ≤ #𝒜)
    (h𝒜ne : 𝒜.Nonempty) (hinf : 𝒜.inf' h𝒜ne id = ∅)
    (h𝒜 : IsTWiseIntersectingOf t (L : Set ℕ) 𝒜) (hnotMem : ∀ A ∈ 𝒜, #A ∉ L)
    (hn : ((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card α) :
    #𝒜 ≤ (t - 1) * (Fintype.card α).choose #L := by
  set s : ℕ := #L
  set l₁ : ℕ := L.min' hL
  set n : ℕ := Fintype.card α
  set k : ℕ := maxSubsetSize 𝒜
  have hpair_ge : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → l₁ ≤ #(A ∩ B) := by
    intro A hA B hB hAB
    have hsub2 : ({A, B} : Finset (Finset α)) ⊆ 𝒜 :=
      insert_subset_iff.mpr ⟨hA, singleton_subset_iff.mpr hB⟩
    have hcard2 : #({A, B} : Finset (Finset α)) = 2 := card_pair hAB
    obtain ⟨𝒮, hAB_𝒮, h𝒮_𝒜, h𝒮card⟩ :=
      exists_superset_subset_card_eq hsub2 (hcard2 ▸ ht) hcard_t
    have h𝒮ne : 𝒮.Nonempty := card_pos.mp (by omega)
    have hmemL : #(𝒮.inf' h𝒮ne id) ∈ L :=
      mem_coe.mp (isTWiseIntersectingOf_iff.mp h𝒜 h𝒮_𝒜 h𝒮card h𝒮ne)
    have hinf_sub : 𝒮.inf' h𝒮ne id ⊆ A ∩ B :=
      subset_inter (inf'_le id (hAB_𝒮 (mem_insert_self A {B})))
        (inf'_le id (hAB_𝒮 (mem_insert_of_mem (mem_singleton_self B))))
    exact (min'_le L _ hmemL).trans (card_le_card hinf_sub)
  have hA_ge : ∀ A ∈ 𝒜, l₁ + 1 ≤ #A := by
    intro A hA
    obtain ⟨B, hB⟩ : (𝒜.erase A).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem hA]; omega)
    have hge : l₁ ≤ #A := (hpair_ge A hA B (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm).trans
      (card_le_card inter_subset_left)
    have hne : #A ≠ l₁ := fun heq ↦ hnotMem A hA (heq ▸ min'_mem L hL)
    omega
  have ⟨A₀, hA₀⟩ := h𝒜ne
  have hkl : l₁ + 1 ≤ k := (hA_ge A₀ hA₀).trans (card_le_maxSubsetSize hA₀)
  have hk2 : 2 ≤ k := by omega
  have h𝒜_int : (𝒜 : Set (Finset α)).Intersecting := by
    intro A hA B hB hdisj
    by_cases hAB : A = B
    · subst hAB
      have h0 : A = ∅ := disjoint_self.mp hdisj
      have := hA_ge A hA
      rw [h0, card_empty] at this
      omega
    · have := hpair_ge A hA B hB hAB
      rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty] at this
      omega
  have hHelly := lem2_1 (d := k + 1) (fun A hA ↦ card_le_maxSubsetSize hA) le_rfl
  obtain ⟨ℋ, hℋ𝒜, hℋne, hℋcard, hℋinf⟩ :=
    (isHellyFamily_iff.mp hHelly).2 Subset.rfl h𝒜ne hinf
  have hℋ2 : 2 ≤ #ℋ := by
    by_contra hlt2
    have ⟨H₁, hH₁⟩ := hℋne
    obtain ⟨x, hx₁⟩ : H₁.Nonempty := card_pos.mp (by have := hA_ge H₁ (hℋ𝒜 hH₁); omega)
    have hx_inf : x ∈ ℋ.inf' hℋne id := by
      rw [mem_inf']
      intro H₂ hH₂
      have h12 : H₂ = H₁ := card_le_one.mp (by omega) H₂ hH₂ H₁ hH₁
      exact h12 ▸ hx₁
    rw [hℋinf] at hx_inf
    exact notMem_empty x hx_inf
  let M : Finset α := ℋ.biUnion id
  have hM_card : #M ≤ k ^ 2 := by
    have hcor : #M ≤ k + (#ℋ - 1) * (k - 1) :=
      cor2_4 hℋ2 (fun H hH ↦ card_le_maxSubsetSize (hℋ𝒜 hH)) (h𝒜_int.mono (coe_subset.mpr hℋ𝒜))
    have hcalc : k + (#ℋ - 1) * (k - 1) ≤ k + k * (k - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right (k - 1) (by omega)) k
    have hk_sq : k + k * (k - 1) = k ^ 2 := by
      rcases k with _ | k'
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    exact hcor.trans (hcalc.trans_eq hk_sq)
  have hMA : ∀ A ∈ 𝒜, l₁ + 1 ≤ #(M ∩ A) := by
    intro A hA
    refine lem2_2 hl_pos hℋne hℋinf fun H hH ↦ ?_
    by_cases hAH : A = H
    · subst hAH; rw [inter_self]; exact (by omega : l₁ ≤ l₁ + 1).trans (hA_ge A hA)
    · exact hpair_ge A hA H (hℋ𝒜 hH) hAH
  have hcover : 𝒜 ⊆ (powersetCard (l₁ + 1) M).biUnion (fun T ↦ 𝒜.filter fun A ↦ T ⊆ A) := by
    intro A hA
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (hMA A hA)
    exact mem_biUnion.mpr ⟨T,
      mem_powersetCard.mpr ⟨hTsub.trans inter_subset_left, hTcard⟩,
      mem_filter.mpr ⟨hA, hTsub.trans inter_subset_right⟩⟩
  by_cases hs1 : s = 1
  · have hL_eq : L = {l₁} := eq_singleton_iff_unique_mem.mpr
      ⟨min'_mem L hL, fun l hl ↦ by
        by_contra hne
        have hpair : #({l₁, l} : Finset ℕ) = 2 := card_pair (Ne.symm hne)
        have hsub : ({l₁, l} : Finset ℕ) ⊆ L :=
          insert_subset_iff.mpr ⟨min'_mem L hL, singleton_subset_iff.mpr hl⟩
        have h2le : 2 ≤ s := hpair ▸ card_le_card hsub
        omega⟩
    have hslice1 : ∀ T ∈ powersetCard (l₁ + 1) M, #(𝒜.filter fun A ↦ T ⊆ A) ≤ t - 1 := by
      intro T hT
      have hTcard : #T = l₁ + 1 := (mem_powersetCard.mp hT).2
      by_contra hgt
      obtain ⟨𝒮, h𝒮sub, h𝒮card⟩ :=
        exists_subset_card_eq (by omega : t ≤ #(𝒜.filter fun A ↦ T ⊆ A))
      have h𝒮ne : 𝒮.Nonempty := card_pos.mp (by omega)
      have hT_inf : T ⊆ 𝒮.inf' h𝒮ne id :=
        le_inf' h𝒮ne id fun A hA ↦ (mem_filter.mp (h𝒮sub hA)).2
      have hgt_l₁ : l₁ + 1 ≤ #(𝒮.inf' h𝒮ne id) := hTcard ▸ card_le_card hT_inf
      have hmemL := mem_coe.mp
        (isTWiseIntersectingOf_iff.mp h𝒜 (h𝒮sub.trans (filter_subset _ _)) h𝒮card h𝒮ne)
      rw [hL_eq, mem_singleton] at hmemL
      omega
    have hch_le_n : (k ^ 2).choose (l₁ + 1) ≤ n := by
      have h1 : (k ^ 2).choose (l₁ + 1) * 1 ≤ (k ^ 2).choose (l₁ + 1) * s := by rw [hs1]
      rw [mul_one] at h1
      omega
    rw [hs1, Nat.choose_one_right]
    calc #𝒜 ≤ #((powersetCard (l₁ + 1) M).biUnion (fun T ↦ 𝒜.filter fun A ↦ T ⊆ A)) :=
          card_le_card hcover
      _ ≤ ∑ T ∈ powersetCard (l₁ + 1) M, #(𝒜.filter fun A ↦ T ⊆ A) := card_biUnion_le
      _ ≤ ∑ _ ∈ powersetCard (l₁ + 1) M, (t - 1) := sum_le_sum hslice1
      _ = (#M).choose (l₁ + 1) * (t - 1) := by simp [card_powersetCard]
      _ ≤ (k ^ 2).choose (l₁ + 1) * (t - 1) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose (l₁ + 1) hM_card)
      _ ≤ n * (t - 1) := Nat.mul_le_mul_right _ hch_le_n
      _ = (t - 1) * n := mul_comm _ _
  have hs_pos : 1 ≤ s := card_pos.mpr hL
  have hs2 : 2 ≤ s := by omega
  by_cases hks : k + 2 ≤ s
  · have hk2_s_le_n : k ^ 2 * s ≤ n := by
      have hc_ge : k ^ 2 ≤ (k ^ 2).choose (l₁ + 1) := by
        refine self_le_choose_of_pos_of_lt (by omega) ?_
        have : k + 2 ≤ k ^ 2 := by nlinarith
        omega
      exact (Nat.mul_le_mul_right s hc_ge).trans (by omega)
    exact card_le_mul_choose_of_large_s ht hk2 hks hk2_s_le_n
  have hsk : s ≤ k + 1 := by omega
  have hslice_s : ∀ T ∈ powersetCard (l₁ + 1) M,
      #(𝒜.filter fun A ↦ T ⊆ A) ≤ (t - 1) * ∑ j ∈ range s, (n - l₁ - 1).choose j := by
    intro T hT
    have hTcard : #T = l₁ + 1 := (mem_powersetCard.mp hT).2
    let 𝒜T : Finset (Finset α) := 𝒜.filter fun A ↦ T ⊆ A
    have hZT : ∀ A ∈ 𝒜T, T ⊆ A := fun A hA ↦ (mem_filter.mp hA).2
    have hinjT := injOn_toSdiffSub hZT
    have hintT := isTWiseIntersectingOf_image_toSdiffSub (t := t) (L₀ := L.erase l₁) hZT
      fun 𝒮 h𝒮 h𝒮card h𝒮ne ↦ by
        have hmemL : #(𝒮.inf' h𝒮ne id) ∈ L := mem_coe.mp
          (isTWiseIntersectingOf_iff.mp h𝒜 (h𝒮.trans (filter_subset _ _)) h𝒮card h𝒮ne)
        have hT_inf : T ⊆ 𝒮.inf' h𝒮ne id :=
          le_inf' h𝒮ne id fun A hA ↦ (mem_filter.mp (h𝒮 hA)).2
        have hgt : l₁ + 1 ≤ #(𝒮.inf' h𝒮ne id) := hTcard ▸ card_le_card hT_inf
        exact mem_erase.mpr ⟨by omega, hmemL⟩
    have h15 := thm1_5_unrestricted ht hintT
    have hU_card : Fintype.card ↥(univ \ T : Finset α) = n - l₁ - 1 := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ T), card_univ, hTcard]
      omega
    have hLstar_lt : #((L.erase l₁).image (· - #T)) < s :=
      card_image_le.trans_lt (card_erase_lt_of_mem (min'_mem L hL))
    rw [card_image_of_injOn hinjT, hU_card] at h15
    exact h15.trans (Nat.mul_le_mul_left (t - 1)
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt hLstar_lt))
        fun _ _ _ ↦ Nat.zero_le _))
  calc #𝒜 ≤ #((powersetCard (l₁ + 1) M).biUnion (fun T ↦ 𝒜.filter fun A ↦ T ⊆ A)) :=
        card_le_card hcover
    _ ≤ ∑ T ∈ powersetCard (l₁ + 1) M, #(𝒜.filter fun A ↦ T ⊆ A) := card_biUnion_le
    _ ≤ ∑ _ ∈ powersetCard (l₁ + 1) M, (t - 1) * ∑ j ∈ range s, (n - l₁ - 1).choose j :=
      sum_le_sum hslice_s
    _ = (#M).choose (l₁ + 1) * ((t - 1) * ∑ j ∈ range s, (n - l₁ - 1).choose j) := by
      simp [card_powersetCard]
    _ = (t - 1) * ((#M).choose (l₁ + 1) * ∑ j ∈ range s, (n - l₁ - 1).choose j) := by ring
    _ ≤ (t - 1) * ((k ^ 2).choose (l₁ + 1) * ∑ j ∈ range s, (n - l₁ - 1).choose j) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_choose (l₁ + 1) hM_card))
    _ ≤ (t - 1) * n.choose s :=
      Nat.mul_le_mul_left _ (case2_slice_binomial_bound hl_pos hkl hs2 hsk hn)

/-- **Theorem 1.10 (Repaired)** (`\label{thm1.10}`, `main.tex:233-239`): let `2 ≤ t` and let
`L : Finset ℕ` be a nonempty set of `s = #L` nonnegative integers with `#L < Fintype.card α`. If
`𝒜` is a `t`-wise `L`-intersecting family of subsets of `α` such that `#A ∉ L` for every `A ∈ 𝒜`,
and `((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card α`, then
`#𝒜 ≤ (t - 1) * (Fintype.card α).choose #L`. -/
theorem thm1_10 {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} (ht : 2 ≤ t)
    {L : Finset ℕ} (hL : L.Nonempty) (hs_lt : #L < Fintype.card α)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsTWiseIntersectingOf t (L : Set ℕ) 𝒜)
    (hnotMem : ∀ A ∈ 𝒜, #A ∉ L)
    (hn : ((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card α) :
    #𝒜 ≤ (t - 1) * (Fintype.card α).choose #L := by
  set s : ℕ := #L
  set l₁ : ℕ := L.min' hL
  set n : ℕ := Fintype.card α
  set k : ℕ := maxSubsetSize 𝒜
  rcases Nat.eq_zero_or_pos l₁ with hl0 | hl_pos
  · exact thm1_10_zero_min ht hL hl0 hs_lt h𝒜 hnotMem (by simpa [hl0] using hn)
  by_cases hcard_lt : #𝒜 ≤ t - 1
  · calc #𝒜 ≤ t - 1 := hcard_lt
      _ = (t - 1) * 1 := (mul_one _).symm
      _ ≤ (t - 1) * n.choose s := Nat.mul_le_mul_left _ (Nat.choose_pos hs_lt.le)
  have hcard_t : t ≤ #𝒜 := by omega
  have h𝒜ne : 𝒜.Nonempty := card_pos.mp (by omega)
  let Z : Finset α := 𝒜.inf' h𝒜ne id
  set zcard : ℕ := #Z
  have hA_ge : ∀ A ∈ 𝒜, l₁ + 1 ≤ #A := by
    intro A hA
    obtain ⟨𝒮, hA_𝒮, h𝒮_𝒜, h𝒮card⟩ :=
      exists_superset_subset_card_eq (singleton_subset_iff.mpr hA)
        (by rw [card_singleton]; omega) hcard_t
    have h𝒮ne : 𝒮.Nonempty := card_pos.mp (by omega)
    have hmemL : #(𝒮.inf' h𝒮ne id) ∈ L :=
      mem_coe.mp (isTWiseIntersectingOf_iff.mp h𝒜 h𝒮_𝒜 h𝒮card h𝒮ne)
    have hle : l₁ ≤ #A := (min'_le L _ hmemL).trans
      (card_le_card (inf'_le id (hA_𝒮 (mem_singleton_self A))))
    have hne : #A ≠ l₁ := fun heq ↦ hnotMem A hA (heq ▸ min'_mem L hL)
    omega
  have ⟨A₀, hA₀⟩ := h𝒜ne
  have hkl : l₁ + 1 ≤ k := (hA_ge A₀ hA₀).trans (card_le_maxSubsetSize hA₀)
  have hk2 : 2 ≤ k := by omega
  rcases Nat.eq_zero_or_pos zcard with hz0 | hz_pos
  · exact thm1_10_pos_min_inf_empty ht hL hl_pos hcard_t h𝒜ne
      (card_eq_zero.mp hz0) h𝒜 hnotMem hn
  by_cases hz_lt : zcard < l₁
  · have hZA : ∀ A ∈ 𝒜, Z ⊆ A := fun A hA ↦ inf'_le id hA
    have hinjZ := injOn_toSdiffSub hZA
    let 𝒜' : Finset (Finset ↥(univ \ Z : Finset α)) := 𝒜.image (toSdiffSub Z)
    let L'' : Finset ℕ := L.image (· - zcard)
    have hL''_ne : L''.Nonempty := hL.image _
    have hL''_card : #L'' = s := by
      refine card_image_of_injOn fun x hx y hy hxy ↦ ?_
      have hx_ge : zcard ≤ x := hz_lt.le.trans (min'_le L x (mem_coe.mp hx))
      have hy_ge : zcard ≤ y := hz_lt.le.trans (min'_le L y (mem_coe.mp hy))
      omega
    have hmin'' : L''.min' hL''_ne = l₁ - zcard := by
      apply le_antisymm
      · exact min'_le L'' _ (mem_image_of_mem (· - zcard) (min'_mem L hL))
      · rw [le_min'_iff]
        intro y hy
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        have := min'_le L x hx
        omega
    have h𝒜'_ne : 𝒜'.Nonempty := Nonempty.image h𝒜ne (toSdiffSub Z)
    have h𝒜'_inf : 𝒜'.inf' h𝒜'_ne id = ∅ := by
      ext u
      simp only [𝒜', mem_inf', mem_image, notMem_empty, iff_false, id]
      intro hall
      have huZ : u.1 ∈ Z := by
        rw [mem_inf']
        exact fun A hA ↦ mem_toSdiffSub.mp (hall (toSdiffSub Z A) ⟨A, hA, rfl⟩)
      exact (mem_sdiff.mp u.2).2 huZ
    have h𝒜'_int : IsTWiseIntersectingOf t (L'' : Set ℕ) 𝒜' :=
      isTWiseIntersectingOf_image_toSdiffSub hZA
        fun 𝒮 h𝒮 h𝒮card h𝒮ne ↦ mem_coe.mp (isTWiseIntersectingOf_iff.mp h𝒜 h𝒮 h𝒮card h𝒮ne)
    have hnotMem' : ∀ C ∈ 𝒜', #C ∉ L'' := by
      intro C hC hmem
      rcases mem_image.mp hC with ⟨A, hA, rfl⟩
      rcases mem_image.mp hmem with ⟨l, hl, heq⟩
      rw [card_toSdiffSub_of_subset (hZA A hA)] at heq
      have hl_ge : zcard ≤ l := hz_lt.le.trans (min'_le L l hl)
      have hA_ge_z : zcard ≤ #A := card_le_card (hZA A hA)
      have hA_eq : #A = l := by omega
      exact hnotMem A hA (hA_eq ▸ hl)
    have hk'_le : maxSubsetSize 𝒜' ≤ k - zcard := by
      rw [maxSubsetSize_def]
      refine Finset.sup_le fun C hC ↦ ?_
      rcases mem_image.mp hC with ⟨A, hA, rfl⟩
      rw [card_toSdiffSub_of_subset (hZA A hA)]
      exact Nat.sub_le_sub_right (card_le_maxSubsetSize hA) zcard
    have hchoose_le : ((maxSubsetSize 𝒜') ^ 2).choose (l₁ - zcard + 1) ≤
        (k ^ 2).choose (l₁ + 1) := by
      have h1 : ((maxSubsetSize 𝒜') ^ 2).choose (l₁ - zcard + 1) ≤
          ((k - zcard) ^ 2).choose (l₁ - zcard + 1) :=
        Nat.choose_le_choose _ (Nat.pow_le_pow_left hk'_le 2)
      have h2 : ((k - zcard) ^ 2).choose (l₁ - zcard + 1) ≤
          (k ^ 2).choose ((l₁ - zcard + 1) + zcard) := by
        refine choose_le_choose_add_of_add_le ?_
        obtain ⟨d, hd⟩ : ∃ d, k = zcard + d := ⟨k - zcard, by omega⟩
        rw [hd, Nat.add_sub_cancel_left]
        have : 1 ≤ d := by omega
        nlinarith
      exact h1.trans ((show (l₁ - zcard + 1) + zcard = l₁ + 1 by omega) ▸ h2)
    have hU_card : Fintype.card ↥(univ \ Z : Finset α) = n - zcard := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ Z), card_univ]
    have hs_lt_U : #L'' < Fintype.card ↥(univ \ Z : Finset α) := by
      rw [hL''_card, hU_card]
      have hc_ge4 : 4 ≤ (k ^ 2).choose (l₁ + 1) := by
        have : k ^ 2 ≤ (k ^ 2).choose (l₁ + 1) := by
          refine self_le_choose_of_pos_of_lt (by omega) ?_
          have : k + 2 ≤ k ^ 2 := by nlinarith
          omega
        nlinarith
      have : 4 * s ≤ (k ^ 2).choose (l₁ + 1) * s := Nat.mul_le_mul_right s hc_ge4
      have : 1 ≤ s := card_pos.mpr hL
      omega
    have hnU : ((maxSubsetSize 𝒜') ^ 2).choose (L''.min' hL''_ne + 1) * #L'' +
        L''.min' hL''_ne ≤ Fintype.card ↥(univ \ Z : Finset α) := by
      rw [hmin'', hL''_card, hU_card]
      have := Nat.mul_le_mul_right s hchoose_le
      omega
    have hcard_𝒜' : #𝒜' = #𝒜 := card_image_of_injOn hinjZ
    have hres := thm1_10_pos_min_inf_empty ht hL''_ne (by rw [hmin'']; omega)
      (hcard_𝒜'.symm ▸ hcard_t) h𝒜'_ne h𝒜'_inf h𝒜'_int hnotMem' hnU
    rw [hcard_𝒜', hL''_card, hU_card] at hres
    exact hres.trans (Nat.mul_le_mul_left (t - 1) (Nat.choose_le_choose s (by omega)))
  push Not at hz_lt
  by_cases hs1 : s = 1
  · obtain ⟨Z₀, hZ₀Z, hZ₀card⟩ := exists_subset_card_eq hz_lt
    have hZ₀A : ∀ A ∈ 𝒜, Z₀ ⊆ A := fun A hA ↦ hZ₀Z.trans (inf'_le id hA)
    have hinjZ₀ := injOn_toSdiffSub hZ₀A
    have hL_eq : L = {l₁} := eq_singleton_iff_unique_mem.mpr
      ⟨min'_mem L hL, fun l hl ↦ by
        by_contra hne
        have hsub : ({l₁, l} : Finset ℕ) ⊆ L :=
          insert_subset_iff.mpr ⟨min'_mem L hL, singleton_subset_iff.mpr hl⟩
        have hpair : #({l₁, l} : Finset ℕ) = 2 := card_pair (Ne.symm hne)
        have h2le : 2 ≤ s := hpair ▸ card_le_card hsub
        omega⟩
    have hslice_u : ∀ u : ↥(univ \ Z₀ : Finset α),
        #((𝒜.image (toSdiffSub Z₀)).filter fun C ↦ u ∈ C) ≤ t - 1 := by
      intro u
      by_contra hgt
      obtain ⟨𝒮', h𝒮'sub, h𝒮'card⟩ :=
        exists_subset_card_eq (by omega : t ≤ #((𝒜.image (toSdiffSub Z₀)).filter fun C ↦ u ∈ C))
      let 𝒮 : Finset (Finset α) := 𝒜.filter fun A ↦ toSdiffSub Z₀ A ∈ 𝒮'
      have h𝒮_sub : 𝒮 ⊆ 𝒜 := filter_subset (fun A ↦ toSdiffSub Z₀ A ∈ 𝒮') 𝒜
      have himg_eq : 𝒮.image (toSdiffSub Z₀) = 𝒮' := by
        ext C; simp only [𝒮, mem_image, mem_filter]
        refine ⟨fun ⟨A, ⟨_, hC⟩, heq⟩ ↦ heq ▸ hC, fun hC ↦ ?_⟩
        rcases mem_image.mp (mem_filter.mp (h𝒮'sub hC)).1 with ⟨A, hA, rfl⟩
        exact ⟨A, ⟨hA, hC⟩, rfl⟩
      have h𝒮card : #𝒮 = t := by
        have hc := card_image_of_injOn (hinjZ₀.mono (coe_subset.mpr h𝒮_sub))
        rw [himg_eq, h𝒮'card] at hc; exact hc.symm
      have h𝒮ne : 𝒮.Nonempty := card_pos.mp (by omega)
      have hmemL : #(𝒮.inf' h𝒮ne id) ∈ L :=
        mem_coe.mp (isTWiseIntersectingOf_iff.mp h𝒜 h𝒮_sub h𝒮card h𝒮ne)
      have hins_sub : insert u.1 Z₀ ⊆ 𝒮.inf' h𝒮ne id := by
        refine insert_subset_iff.mpr ⟨?_,
          le_inf' h𝒮ne id fun A hA ↦ hZ₀A A (mem_filter.mp hA).1⟩
        rw [mem_inf']
        intro A hA
        have huC : u ∈ toSdiffSub Z₀ A := (mem_filter.mp (h𝒮'sub (mem_filter.mp hA).2)).2
        exact mem_toSdiffSub.mp huC
      have hgt_l₁ : l₁ + 1 ≤ #(𝒮.inf' h𝒮ne id) := by
        have hu_not : u.1 ∉ Z₀ := (mem_sdiff.mp u.2).2
        have hc : #(insert u.1 Z₀) = l₁ + 1 := by rw [card_insert_of_notMem hu_not, hZ₀card]
        exact hc ▸ card_le_card hins_sub
      rw [hL_eq, mem_singleton] at hmemL
      omega
    have hC_pos : ∀ C ∈ 𝒜.image (toSdiffSub Z₀), 1 ≤ #C := by
      intro C hC
      rcases mem_image.mp hC with ⟨A, hA, rfl⟩
      rw [card_toSdiffSub_of_subset (hZ₀A A hA), hZ₀card]
      have := hA_ge A hA
      omega
    have hU_card : Fintype.card ↥(univ \ Z₀ : Finset α) = n - l₁ := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ Z₀), card_univ, hZ₀card]
    rw [hs1, Nat.choose_one_right, ← card_image_of_injOn hinjZ₀]
    calc #(𝒜.image (toSdiffSub Z₀)) = ∑ _ ∈ 𝒜.image (toSdiffSub Z₀), 1 := by simp
      _ ≤ ∑ C ∈ 𝒜.image (toSdiffSub Z₀), #C := sum_le_sum hC_pos
      _ = ∑ C ∈ 𝒜.image (toSdiffSub Z₀),
            ∑ u ∈ (univ : Finset ↥(univ \ Z₀ : Finset α)),
              (if u ∈ C then (1 : ℕ) else 0) := by
        refine sum_congr rfl fun C _ ↦ ?_
        rw [Finset.sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ u ∈ (univ : Finset ↥(univ \ Z₀ : Finset α)),
            #((𝒜.image (toSdiffSub Z₀)).filter fun C ↦ u ∈ C) := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ ↦ by simp
      _ ≤ ∑ _ ∈ (univ : Finset ↥(univ \ Z₀ : Finset α)), (t - 1) :=
        sum_le_sum fun u _ ↦ hslice_u u
      _ = Fintype.card ↥(univ \ Z₀ : Finset α) * (t - 1) := by
        rw [sum_const, card_univ, smul_eq_mul]
      _ = (n - l₁) * (t - 1) := by rw [hU_card]
      _ ≤ n * (t - 1) := Nat.mul_le_mul_right _ (Nat.sub_le n l₁)
      _ = (t - 1) * n := mul_comm _ _
  have hs_pos : 1 ≤ s := card_pos.mpr hL
  have hs2 : 2 ≤ s := by omega
  by_cases hks : k + 2 ≤ s
  · have hk2_s_le_n : k ^ 2 * s ≤ n := by
      have hc_ge : k ^ 2 ≤ (k ^ 2).choose (l₁ + 1) := by
        refine self_le_choose_of_pos_of_lt (by omega) ?_
        have : k + 2 ≤ k ^ 2 := by nlinarith
        omega
      exact (Nat.mul_le_mul_right s hc_ge).trans (by omega)
    exact card_le_mul_choose_of_large_s ht hk2 hks hk2_s_le_n
  have hsk : s ≤ k + 1 := by omega
  by_cases hl2 : 2 ≤ l₁
  · obtain ⟨Z₀, hZ₀Z, hZ₀card⟩ := exists_subset_card_eq hz_lt
    have hZ₀A : ∀ A ∈ 𝒜, Z₀ ⊆ A := fun A hA ↦ hZ₀Z.trans (inf'_le id hA)
    have hinjZ₀ := injOn_toSdiffSub hZ₀A
    have hintZ₀ := isTWiseIntersectingOf_image_toSdiffSub (t := t) (L₀ := L) hZ₀A
      fun 𝒮 h𝒮 h𝒮card h𝒮ne ↦ mem_coe.mp (isTWiseIntersectingOf_iff.mp h𝒜 h𝒮 h𝒮card h𝒮ne)
    have hU_card : Fintype.card ↥(univ \ Z₀ : Finset α) = n - l₁ := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ Z₀), card_univ, hZ₀card]
    have hL''_le : #(L.image (· - #Z₀)) ≤ s := card_image_le
    have hs2_le_n : s ^ 2 ≤ n := by
      have hc_ge : s ≤ (k ^ 2).choose (l₁ + 1) := by
        have hk2_le : k ^ 2 ≤ (k ^ 2).choose (l₁ + 1) := by
          refine self_le_choose_of_pos_of_lt (by omega) ?_
          have : k + 2 ≤ k ^ 2 := by nlinarith
          omega
        have : k + 1 ≤ k ^ 2 := by nlinarith
        omega
      calc s ^ 2 = s * s := by ring
        _ ≤ (k ^ 2).choose (l₁ + 1) * s := Nat.mul_le_mul_right s hc_ge
        _ ≤ n := by omega
    have h15 := thm1_5_unrestricted ht hintZ₀
    rw [card_image_of_injOn hinjZ₀, hU_card] at h15
    calc #𝒜 ≤ (t - 1) * ∑ j ∈ range (#(L.image (· - #Z₀)) + 1), (n - l₁).choose j := h15
      _ ≤ (t - 1) * ∑ j ∈ range (s + 1), (n - l₁).choose j :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          fun _ _ _ ↦ Nat.zero_le _)
      _ ≤ (t - 1) * ∑ j ∈ range (s + 1), (n - 2).choose j :=
        Nat.mul_le_mul_left _ (sum_le_sum fun j _ ↦ Nat.choose_le_choose j (by omega))
      _ ≤ (t - 1) * n.choose s := Nat.mul_le_mul_left _ (lem2_5 (by omega) hs2_le_n)
  · have hl₁_eq : l₁ = 1 := by omega
    obtain ⟨z₀, hz₀⟩ : Z.Nonempty := card_pos.mp hz_pos
    have hz₀A : ∀ A ∈ 𝒜, ({z₀} : Finset α) ⊆ A :=
      fun A hA ↦ singleton_subset_iff.mpr (inf'_le id hA hz₀)
    have hinj0 := injOn_toSdiffSub hz₀A
    let 𝒜' : Finset (Finset ↥(univ \ ({z₀} : Finset α) : Finset α)) :=
      𝒜.image (toSdiffSub {z₀})
    let L'' : Finset ℕ := L.image (· - #({z₀} : Finset α))
    have hL''_ne : L''.Nonempty := hL.image _
    have hL''_card : #L'' = s := by
      dsimp only [L'']
      rw [card_singleton]
      refine card_image_of_injOn fun x hx y hy hxy ↦ ?_
      have hx1 : 1 ≤ x := hl₁_eq ▸ min'_le L x (mem_coe.mp hx)
      have hy1 : 1 ≤ y := hl₁_eq ▸ min'_le L y (mem_coe.mp hy)
      omega
    have hmin'' : L''.min' hL''_ne = 0 := by
      refine le_antisymm ?_ (Nat.zero_le _)
      have h1_mem : 1 ∈ L := hl₁_eq ▸ min'_mem L hL
      have h0_mem : 0 ∈ L'' := by
        simpa [L''] using mem_image_of_mem (· - 1) h1_mem
      exact min'_le L'' 0 h0_mem
    have h𝒜'_int : IsTWiseIntersectingOf t (L'' : Set ℕ) 𝒜' :=
      isTWiseIntersectingOf_image_toSdiffSub hz₀A
        fun 𝒮 h𝒮 h𝒮card h𝒮ne ↦ mem_coe.mp (isTWiseIntersectingOf_iff.mp h𝒜 h𝒮 h𝒮card h𝒮ne)
    have hnotMem' : ∀ C ∈ 𝒜', #C ∉ L'' := by
      intro C hC hmem
      rcases mem_image.mp hC with ⟨A, hA, rfl⟩
      rcases mem_image.mp hmem with ⟨l, hl, heq⟩
      rw [card_toSdiffSub_of_subset (hz₀A A hA), card_singleton] at heq
      have hl1 : 1 ≤ l := hl₁_eq ▸ min'_le L l hl
      have hA1 : 1 ≤ #A := by simpa using card_le_card (hz₀A A hA)
      have hA_eq : #A = l := by omega
      exact hnotMem A hA (hA_eq ▸ hl)
    have hk'_le : maxSubsetSize 𝒜' ≤ k - 1 := by
      rw [maxSubsetSize_def]
      refine Finset.sup_le fun C hC ↦ ?_
      rcases mem_image.mp hC with ⟨A, hA, rfl⟩
      rw [card_toSdiffSub_of_subset (hz₀A A hA), card_singleton]
      exact Nat.sub_le_sub_right (card_le_maxSubsetSize hA) 1
    have hc_ge6 : 6 ≤ (k ^ 2).choose 2 := by
      have hk4 : 4 ≤ k ^ 2 := by
        simpa using Nat.pow_le_pow_left hk2 2
      have : (4 : ℕ).choose 2 ≤ (k ^ 2).choose 2 := Nat.choose_le_choose 2 hk4
      exact (show 6 ≤ (4 : ℕ).choose 2 by decide).trans this
    have hU_card : Fintype.card ↥(univ \ ({z₀} : Finset α) : Finset α) = n - 1 := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ {z₀}), card_univ, card_singleton]
    have hs_lt_U : #L'' < Fintype.card ↥(univ \ ({z₀} : Finset α) : Finset α) := by
      rw [hL''_card, hU_card]
      have hn' : (k ^ 2).choose 2 * s + 1 ≤ n := by simpa [hl₁_eq] using hn
      have : 6 * s ≤ (k ^ 2).choose 2 * s := Nat.mul_le_mul_right s hc_ge6
      omega
    have hk'_le_c : (k - 1) ^ 2 ≤ (k ^ 2).choose 2 := by
      have h2 := Nat.choose_two_right (k ^ 2)
      have heven : 2 ∣ k ^ 2 * (k ^ 2 - 1) := by
        rcases Nat.even_or_odd (k ^ 2) with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact ⟨u * (k ^ 2 - 1), by rw [hu]; ring⟩
        · refine ⟨k ^ 2 * u, ?_⟩
          rw [hu, Nat.add_sub_cancel]; ring
      have h2c : 2 * (k ^ 2).choose 2 = k ^ 2 * (k ^ 2 - 1) := by
        rw [h2, Nat.mul_div_cancel' heven]
      obtain ⟨r, hkr⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      have hsub_eq : (r + 2) ^ 2 - 1 = (r + 1) * (r + 3) := by
        have : (r + 2) ^ 2 = (r + 1) * (r + 3) + 1 := by ring
        omega
      have hr2_ge : 2 ≤ (r + 2) ^ 2 := by
        have h4 : 4 ≤ (r + 2) ^ 2 := by
          simpa using Nat.pow_le_pow_left (by omega : 2 ≤ r + 2) 2
        omega
      have h2_le : 2 * (k - 1) ^ 2 ≤ 2 * (k ^ 2).choose 2 := by
        rw [h2c, hkr, show r + 2 - 1 = r + 1 by omega, hsub_eq]
        calc 2 * (r + 1) ^ 2
          _ = 2 * (r + 1) * (r + 1) := by ring
          _ ≤ (r + 2) ^ 2 * (r + 1) * (r + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hr2_ge) (by omega)
          _ = (r + 2) ^ 2 * ((r + 1) * (r + 3)) := by ring
      omega
    have hnU : ((maxSubsetSize 𝒜') ^ 2).choose 1 * #L'' ≤
        Fintype.card ↥(univ \ ({z₀} : Finset α) : Finset α) := by
      rw [Nat.choose_one_right, hL''_card, hU_card]
      have h1 : (maxSubsetSize 𝒜') ^ 2 ≤ (k ^ 2).choose 2 :=
        (Nat.pow_le_pow_left hk'_le 2).trans hk'_le_c
      have hn' : (k ^ 2).choose 2 * s + 1 ≤ n := by simpa [hl₁_eq] using hn
      have := Nat.mul_le_mul_right s h1
      omega
    have hres := thm1_10_zero_min ht hL''_ne hmin'' hs_lt_U h𝒜'_int hnotMem' hnU
    rw [card_image_of_injOn hinj0, hL''_card, hU_card] at hres
    exact hres.trans (Nat.mul_le_mul_left (t - 1) (Nat.choose_le_choose s (by omega)))

/-- **Theorem 1.9 (Repaired)** (`\label{thm1.9}`, `main.tex:221-226`): let `L : Finset ℕ` be a
nonempty set of `s = #L` nonnegative integers with `#L < Fintype.card α`. If `𝒜` is an
`L`-intersecting family of subsets of `α` such that `#A ∉ L` for every `A ∈ 𝒜`, and
`((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card α`, then
`#𝒜 ≤ (Fintype.card α).choose #L`. -/
theorem thm1_9 {α : Type*} [Fintype α] [DecidableEq α] {L : Finset ℕ} (hL : L.Nonempty)
    (hs_lt : #L < Fintype.card α) {𝒜 : Finset (Finset α)}
    (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α)))
    (hnotMem : ∀ A ∈ 𝒜, #A ∉ L)
    (hn : ((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card α) :
    #𝒜 ≤ (Fintype.card α).choose #L := by
  have h2 : IsTWiseIntersectingOf 2 (L : Set ℕ) 𝒜 := isTWiseIntersectingOf_two_iff.mpr h𝒜
  simpa using thm1_10 (le_refl 2) hL hs_lt h2 hnotMem hn

/-- **Theorem 1.9 (Under Snevily's Original Conjecture 1.7 Hypothesis)** (`main.tex:217,221-226`):
if `L : Finset ℕ` is nonempty and every `A ∈ 𝒜` satisfies `l < #A` for all `l ∈ L` (i.e.
`max L < min_{A ∈ 𝒜} |A|`), then `#𝒜 ≤ (Fintype.card α).choose #L` holds unconditionally under
`((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card α`. -/
theorem thm1_9_snevily {α : Type*} [Fintype α] [DecidableEq α] {L : Finset ℕ} (hL : L.Nonempty)
    {𝒜 : Finset (Finset α)}
    (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α)))
    (hgt : ∀ l ∈ L, ∀ A ∈ 𝒜, l < #A)
    (hn : ((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card α) :
    #𝒜 ≤ (Fintype.card α).choose #L := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  · have hsub : L ⊆ range #A₀ := fun l hl ↦ mem_range.mpr (hgt l hl A₀ hA₀)
    have h1 : #L ≤ #A₀ := (card_le_card hsub).trans_eq (card_range #A₀)
    have hA₀_le : #A₀ ≤ Fintype.card α := card_le_univ A₀
    rcases lt_or_eq_of_le (h1.trans hA₀_le) with hs_lt | heq
    · exact thm1_9 hL hs_lt h𝒜 (fun A hA hmem ↦ (hgt #A hmem A hA).false) hn
    · have hLA₀ : #L = #A₀ := by omega
      have hL_eq : L = range #A₀ := eq_of_subset_of_card_le hsub (by simp [hLA₀])
      have hpos : 0 < #A₀ := (Nat.zero_le _).trans_lt (hgt _ (min'_mem L hL) A₀ hA₀)
      have h0L : 0 ∈ L := hL_eq ▸ mem_range.mpr hpos
      have hsub_univ : 𝒜 ⊆ {univ} := by
        intro A hA
        have hA_pos : 0 < #A := hgt 0 h0L A hA
        have hA_le : #A ≤ Fintype.card α := card_le_univ A
        have hk_ge_s : #L ≤ maxSubsetSize 𝒜 := hLA₀ ▸ card_le_maxSubsetSize hA₀
        have hl0 : L.min' hL = 0 := le_antisymm (min'_le L 0 h0L) (Nat.zero_le _)
        have hn' : (maxSubsetSize 𝒜) ^ 2 * #L ≤ #L := by
          have htmp := hn
          rw [hl0, zero_add, Nat.choose_one_right, add_zero, ← heq] at htmp
          exact htmp
        have hcube : #L * #L ≤ (maxSubsetSize 𝒜) ^ 2 * #L :=
          Nat.mul_le_mul_right _
            ((Nat.le_self_pow (by decide : 2 ≠ 0) #L).trans (Nat.pow_le_pow_left hk_ge_s 2))
        have hs1 : #L = 1 := by
          by_contra hs_ne1
          have hs2 : 2 ≤ #L := by
            have := card_pos.mpr hL; omega
          have : #L < #L * #L := by
            calc #L = #L * 1 := (mul_one _).symm
              _ < #L * #L := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          omega
        exact mem_singleton.mpr (eq_univ_of_card A (by omega))
      rw [← heq, Nat.choose_self]
      exact (card_le_card hsub_univ).trans_eq (card_singleton univ)

/-- Non-vacuous positive witness for Theorems 1.9 and 1.10 on `Fin 9`: for `L = {0, 1}` (`#L = 2 <
9`), the `2`-uniform family `𝒜 = powersetCard 2 (univ : Finset (Fin 9))` (`k = 2, l₁ = 0`)
satisfies `(2 ^ 2).choose 1 * 2 + 0 = 8 ≤ 9`, `#A = 2 ∉ L`, and `#𝒜 = 36 = (9 : ℕ).choose 2`,
demonstrating sharpness of the upper bound `n.choose #L` in Theorem 1.9. -/
theorem exists_thm1_9_attainment_fin_nine :
    ∃ (L : Finset ℕ) (hL : L.Nonempty) (𝒜 : Finset (Finset (Fin 9))),
      #L = 2 ∧ #L < Fintype.card (Fin 9) ∧
      Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin 9))) ∧
      (∀ A ∈ 𝒜, #A ∉ L) ∧
      ((maxSubsetSize 𝒜) ^ 2).choose (L.min' hL + 1) * #L + L.min' hL ≤ Fintype.card (Fin 9) ∧
      #𝒜 = (Fintype.card (Fin 9)).choose #L := by
  let L : Finset ℕ := {0, 1}
  let 𝒜 : Finset (Finset (Fin 9)) := powersetCard 2 univ
  refine ⟨L, insert_nonempty 0 {1}, 𝒜, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · intro A hA B hB hAB
    have hA2 : #A = 2 := (mem_powersetCard.mp (mem_coe.mp hA)).2
    have hB2 : #B = 2 := (mem_powersetCard.mp (mem_coe.mp hB)).2
    have hnsub : ¬ A ⊆ B := fun hsub ↦ hAB (eq_of_subset_of_card_le hsub (by omega))
    have hlt : #(A ∩ B) < 2 := hA2 ▸ card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hnsub (inter_eq_left.mp h)⟩)
    rw [mem_coe]
    interval_cases #(A ∩ B) <;> decide
  · intro A hA
    rw [(mem_powersetCard.mp hA).2]
    decide
  · have hk : maxSubsetSize 𝒜 ≤ 2 := by
      rw [maxSubsetSize_def]
      exact Finset.sup_le fun A hA ↦ ((mem_powersetCard.mp hA).2).le
    have hmin : L.min' (insert_nonempty 0 {1}) = 0 := by decide
    have hL2 : #L = 2 := by decide
    rw [hmin, zero_add, Nat.choose_one_right, add_zero, hL2, Fintype.card_fin]
    have hk2 : (maxSubsetSize 𝒜) ^ 2 ≤ 4 := Nat.pow_le_pow_left hk 2
    omega

end MainSetTheorems

end Papers.arxiv_2403_04139
end
