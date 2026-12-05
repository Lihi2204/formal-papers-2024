module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, Yongtao Li,
   "Proof of Frankl's conjecture on cross-intersecting families", arXiv:2411.09490,
   https://arxiv.org/abs/2411.09490, DOI: https://doi.org/10.1016/j.jcta.2025.106062. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09490.RestrictedUniverse

import Mathlib.Data.Fintype.Order

/-!
# Unequal-Uniformity Cross-Intersecting Families with Restricted Universe and Intersecting Cliques

This module formalizes the unequal-uniformity restricted-universe cross-intersecting sum bounds,
the unequal-uniformity intersecting-clique sum theorem, its `s = 0` singleton-clique corollary,
and the shifted non-star intersecting corollary from Yongjiang Wu, Lihua Feng, and Yongtao Li,
*Proof of Frankl's conjecture on cross-intersecting families*
(`main.tex`, Sections 2 and 4):

1. **Restricted-universe cross-intersecting bound at uniformity `s + 1`**:
   for `s + 1 ≤ k`, `k + s < n`, and `2 * s + 1 < m`, any cross-intersecting pair of families
   `ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) k (s + 1)` and
   `𝒢 ⊆ restrictedCrossFamily (finInitialSegment n m) (s + 1) (s + 1)` satisfies
   `#ℱ + #𝒢 ≤ n.choose k - ∑ i ∈ range (s + 1), m.choose i * (n - m).choose (k - i)`, together with
   its general version over any finite ground type `α` and subset `M : Finset α` satisfying
   `2 * s + 1 < #M`.
2. **General unequal-uniformity restricted-universe cross-intersecting theorem**:
   for `s + 1 ≤ ℓ`, `ℓ ≤ k`, `k + ℓ ≤ n`, and `ℓ + s < m`, any cross-intersecting pair of families
   `ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) k (s + 1)` and
   `𝒢 ⊆ restrictedCrossFamily (finInitialSegment n m) ℓ (s + 1)` satisfies
   `#ℱ + #𝒢 ≤ n.choose k - ∑ i ∈ range (s + 1), m.choose i * (n - m).choose (k - i)`, proved by
   simultaneous left-compression and trace splitting on `Fin (n + 1)` from the `ℓ = s + 1` and
   `k = ℓ` base cases, together with its general `[Fintype α] [DecidableEq α]` formulation.
3. **Unequal-uniformity intersecting-clique theorem and shifted non-star corollary**:
   if `#M = ℓ + s`, `M.powersetCard ℓ ⊆ 𝒢`, and `𝒢` is intersecting, then every `G ∈ 𝒢` satisfies
   `s + 1 ≤ #(G ∩ M)`. Consequently, for `s + 1 ≤ ℓ ≤ k` and `k + ℓ ≤ Fintype.card α`, if `ℱ` is
   `k`-uniform, `𝒢` is `ℓ`-uniform and intersecting, `ℱ` and `𝒢` are cross-intersecting, and
   `M.powersetCard ℓ ⊆ 𝒢`, then
   `#ℱ + #𝒢 ≤ (ℓ + s).choose ℓ + (Fintype.card α).choose k -
   ∑ i ∈ range (s + 1), (ℓ + s).choose i * (Fintype.card α - (ℓ + s)).choose (k - i)`.
   Specializing to `s = 0` yields `#ℱ + #𝒢 ≤ (Fintype.card α).choose k -
   (Fintype.card α - ℓ).choose k + 1` whenever `𝒢` is nonempty and intersecting without requiring
   `ℱ` to be nonempty; specializing to `s = 1` via the shifted non-star clique property yields
   `#ℱ + #𝒢 ≤ ℓ + 1 + (Fintype.card α).choose k -
   ∑ i ∈ range 2, (ℓ + 1).choose i * (Fintype.card α - ℓ - 1).choose (k - i)` whenever `𝒢` is
   left-compressed, intersecting, and not a star family over any finite linearly ordered type `α`.
4. **Extremal attainment and `[Nontrivial]` sharpness witnesses**:
   exact attainment of the intersecting-clique bound for all valid parameters by
   `ℱ₀ = restrictedCrossFamily M k (s + 1)` and `𝒢₀ = M.powersetCard ℓ`, exact attainment of the
   shifted non-star corollary on `Fin n` for all `2 ≤ ℓ ≤ k` with `k + ℓ ≤ n` together with a
   concrete `[Nontrivial]` witness on `Fin 5` (`ℓ = 2`, `k = 3`, `#ℱ₀ + #𝒢₀ = 7 + 3 = 10`), and a
   `[Nontrivial]` counterexample on `Fin 6` (`ℓ = 2`, `k = 3`) showing that the shifted non-star
   bound fails (`15 > 13`) when `¬ Set.IsStarFamily` is omitted.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2411_09490`:

- `card_add_card_le_restrictedCrossFamily_succ_fin`,
  `card_add_card_le_choose_sub_sum_succ_fin`, `card_add_card_le_choose_sub_sum_succ`:
  restricted-universe cross-intersecting sum bounds at uniformity `ℓ = s + 1`.
- `card_add_card_le_restrictedCrossFamily_unequal_fin`,
  `card_add_card_le_choose_sub_sum_unequal_fin`, `card_add_card_le_choose_sub_sum_unequal`:
  general unequal-uniformity restricted-universe cross-intersecting sum theorem.
- `le_card_inter_of_intersecting_powersetCard_subset`: prefix-intersection lower bound for
  an intersecting family containing `M.powersetCard ℓ` with `#M = ℓ + s`.
- `card_add_card_le_of_intersecting_powersetCard_subset_fin`,
  `card_add_card_le_of_intersecting_powersetCard_subset`,
  `card_add_card_le_of_intersecting_powersetCard_subset_coe`: unequal-uniformity
  cross-intersecting sum theorem under an intersecting clique in `𝒢`.
- `card_add_card_le_choose_sub_add_one_of_intersecting_nonempty`,
  `card_add_card_le_choose_sub_add_one_of_intersecting_nonempty_fin`: `s = 0` specialization
  for nonempty intersecting `𝒢` without requiring `ℱ` to be nonempty.
- `card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily_fin`,
  `card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily`: shifted non-star
  intersecting cross-intersecting sum corollary on `Fin n` and general finite linear orders.
- `extremal_restrictedCrossFamily_powersetCard`,
  `extremal_restrictedCrossFamily_powersetCard_fin`,
  `exists_intersecting_powersetCard_subset_eq`,
  `extremal_isLeftCompressed_intersecting_not_isStarFamily_fin`,
  `exists_isLeftCompressed_intersecting_not_isStarFamily_eq_fin_five`,
  `exists_counterexample_without_not_isStarFamily_fin_six`: extremal attainment and
  `[Nontrivial]` hypothesis-sharpness witnesses.

## Source correspondence

From `main.tex` (`arXiv:2411.09490`):

- `\label{F87}`: imported from `PaperLib` as
  `Finset.card_add_card_le_choose_of_sized_crossIntersecting`,
  `Finset.card_add_card_le_choose_of_sized_crossIntersecting_fin`, and
  `Finset.card_add_card_le_choose_of_sized_of_crossIntersecting_coe`.
- `\label{s51}`:
  `Papers.arxiv_2411_09490.card_add_card_le_restrictedCrossFamily_succ_fin`,
  `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_succ_fin`,
  `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_succ`.
- `\label{main4}`:
  `Papers.arxiv_2411_09490.card_add_card_le_restrictedCrossFamily_unequal_fin`,
  `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_unequal_fin`,
  `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_sum_unequal`.
- `\label{main6}` (and Proof in `\label{se4}`, lines 531–567):
  `Papers.arxiv_2411_09490.le_card_inter_of_intersecting_powersetCard_subset`,
  `Papers.arxiv_2411_09490.card_add_card_le_of_intersecting_powersetCard_subset_fin`,
  `Papers.arxiv_2411_09490.card_add_card_le_of_intersecting_powersetCard_subset`,
  `Papers.arxiv_2411_09490.card_add_card_le_of_intersecting_powersetCard_subset_coe`,
  `Papers.arxiv_2411_09490.extremal_restrictedCrossFamily_powersetCard`,
  `Papers.arxiv_2411_09490.extremal_restrictedCrossFamily_powersetCard_fin`,
  `Papers.arxiv_2411_09490.exists_intersecting_powersetCard_subset_eq`.
- Remark on `s = 0` of `\label{main6}` (lines 185–186):
  `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_add_one_of_intersecting_nonempty`,
  `Papers.arxiv_2411_09490.card_add_card_le_choose_sub_add_one_of_intersecting_nonempty_fin`.
- `\label{cm6}` (and lines 188–190):
  `Papers.arxiv_2411_09490.card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily`,
  `Papers.arxiv_2411_09490.extremal_isLeftCompressed_intersecting_not_isStarFamily_fin`,
  `Papers.arxiv_2411_09490.exists_isLeftCompressed_intersecting_not_isStarFamily_eq_fin_five`,
  `Papers.arxiv_2411_09490.exists_counterexample_without_not_isStarFamily_fin_six`, and
  `Papers.arxiv_2411_09490.card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily_fin`
  (on `Fin n`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09490

open Finset

/-! ### 1. Restricted-universe cross-intersecting bound at uniformity `s + 1` -/

section RestrictedUniverseSucc

private lemma finTraceNotMemLast_subset_restrictedCrossFamily {n m k r : ℕ} (hm : m ≤ n)
    {ℱ : Finset (Finset (Fin (n + 1)))}
    (hℱ : ℱ ⊆ restrictedCrossFamily (finInitialSegment (n + 1) m) k r) :
    finTraceNotMemLast ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) k r := by
  rw [← finTraceNotMemLast_restrictedCrossFamily hm]
  exact finTraceNotMemLast_mono hℱ

private lemma finTraceMemLast_subset_restrictedCrossFamily {n m k r : ℕ} (hm : m ≤ n) (hk : 1 ≤ k)
    {ℱ : Finset (Finset (Fin (n + 1)))}
    (hℱ : ℱ ⊆ restrictedCrossFamily (finInitialSegment (n + 1) m) k r) :
    finTraceMemLast ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) (k - 1) r := by
  rw [← finTraceMemLast_restrictedCrossFamily hm hk]
  exact finTraceMemLast_mono hℱ

private lemma exists_fin_pair_restrictedCrossFamily {α : Type*} [Fintype α] [DecidableEq α]
    {k ℓ r : ℕ} (M : Finset α) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hℱM : ∀ A ∈ ℱ, r ≤ #(A ∩ M)) (h𝒢M : ∀ B ∈ 𝒢, r ≤ #(B ∩ M))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    ∃ ℱ' 𝒢' : Finset (Finset (Fin (Fintype.card α))),
      #ℱ' = #ℱ ∧ #𝒢' = #𝒢 ∧
      ℱ' ⊆ restrictedCrossFamily (finInitialSegment (Fintype.card α) #M) k r ∧
      𝒢' ⊆ restrictedCrossFamily (finInitialSegment (Fintype.card α) #M) ℓ r ∧
      Set.CrossIntersecting (ℱ' : Set (Finset (Fin (Fintype.card α))))
        (𝒢' : Set (Finset (Fin (Fintype.card α)))) := by
  obtain ⟨e, he⟩ := exists_equiv_fin_map_eq_finInitialSegment M
  refine ⟨ℱ.map e.finsetCongr.toEmbedding, 𝒢.map e.finsetCongr.toEmbedding,
    card_map _, card_map _, ?_, ?_, (crossIntersecting_map_finsetCongr_iff e).mpr hcross⟩
  · rw [← he, map_finsetCongr_subset_restrictedCrossFamily_iff]
    exact fun A hA ↦ mem_restrictedCrossFamily.mpr ⟨hℱ hA, hℱM A hA⟩
  · rw [← he, map_finsetCongr_subset_restrictedCrossFamily_iff]
    exact fun B hB ↦ mem_restrictedCrossFamily.mpr ⟨h𝒢 hB, h𝒢M B hB⟩

/-- Restricted-universe cross-intersecting sum bound on `Fin n` at uniformity `s + 1`: for
`s + 1 ≤ k`, `k + s < n`, and `2 * s + 1 < m`, if
`ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) k (s + 1)`,
`𝒢 ⊆ restrictedCrossFamily (finInitialSegment n m) (s + 1) (s + 1)`, and `ℱ, 𝒢` are
cross-intersecting, then `#ℱ + #𝒢 ≤ #(restrictedCrossFamily (finInitialSegment n m) k (s + 1))`. -/
theorem card_add_card_le_restrictedCrossFamily_succ_fin {n m k s : ℕ} (hsk : s + 1 ≤ k)
    (hkn : k + s < n) (hm : 2 * s + 1 < m) {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hℱ : ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) k (s + 1))
    (h𝒢 : 𝒢 ⊆ restrictedCrossFamily (finInitialSegment n m) (s + 1) (s + 1))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ #(restrictedCrossFamily (finInitialSegment n m) k (s + 1)) := by
  induction n generalizing k with
  | zero => omega
  | succ n' ih =>
    have hℱ_sz : (ℱ : Set (Finset (Fin (n' + 1)))).Sized k :=
      fun A hA ↦ (mem_restrictedCrossFamily.mp (hℱ hA)).1
    have h𝒢_sz : (𝒢 : Set (Finset (Fin (n' + 1)))).Sized (s + 1) :=
      fun B hB ↦ (mem_restrictedCrossFamily.mp (h𝒢 hB)).1
    by_cases hmn : m ≤ n'
    · rcases eq_or_lt_of_le (show k + (s + 1) ≤ n' + 1 by omega) with hbase | hgt
      · rw [card_restrictedCrossFamily_finInitialSegment_eq_choose hsk (by omega)]
        exact card_add_card_le_choose_of_sized_crossIntersecting_fin hsk (by omega) hℱ_sz h𝒢_sz
          hcross
      · rcases eq_or_lt_of_le hsk with rfl | hk_gt
        · rw [restrictedCrossFamily_self_eq_powersetCard, card_powersetCard]
          exact card_add_card_le_choose_of_powersetCard_subset_crossIntersecting le_rfl
            (by rw [card_finInitialSegment_of_le (by omega)]; omega)
            (by rwa [restrictedCrossFamily_self_eq_powersetCard] at hℱ)
            (by rwa [restrictedCrossFamily_self_eq_powersetCard] at h𝒢) hcross
        · have ih0 := ih hsk (by omega : k + s < n')
            (finTraceNotMemLast_subset_restrictedCrossFamily hmn hℱ)
            (finTraceNotMemLast_subset_restrictedCrossFamily hmn h𝒢)
            (crossIntersecting_finTraceNotMemLast hcross)
          have hℱ1_le : #(finTraceMemLast ℱ) ≤
              #(restrictedCrossFamily (finInitialSegment n' m) (k - 1) (s + 1)) :=
            card_le_card (finTraceMemLast_subset_restrictedCrossFamily hmn (by omega) hℱ)
          have h𝒢1_emp : finTraceMemLast 𝒢 = ∅ := eq_empty_iff_forall_notMem.mpr fun B hB ↦ by
            have hmem := finTraceMemLast_subset_restrictedCrossFamily hmn (by omega) h𝒢 hB
            obtain ⟨hBs, hBI⟩ := mem_restrictedCrossFamily.mp hmem
            have hle : #(B ∩ finInitialSegment n' m) ≤ #B := card_le_card inter_subset_left
            omega
          rw [card_restrictedCrossFamily_finInitialSegment_succ hmn (by omega)]
          exact card_add_card_le_of_finTrace_le ih0 (by rwa [h𝒢1_emp, card_empty, add_zero])
    · rw [card_restrictedCrossFamily_finInitialSegment_eq_choose hsk (by omega)]
      exact card_add_card_le_choose_of_sized_crossIntersecting_fin hsk (by omega) hℱ_sz h𝒢_sz
        hcross

/-- Restricted-universe cross-intersecting sum formula on `Fin n` at uniformity `s + 1`: for
`s + 1 ≤ k`, `k + s < n`, and `2 * s + 1 < m`, if `ℱ` is `k`-uniform, `𝒢` is `(s + 1)`-uniform,
`ℱ` and `𝒢` are cross-intersecting, every `A ∈ ℱ` satisfies `s + 1 ≤ #(A ∩ finInitialSegment n m)`,
and every `B ∈ 𝒢` satisfies `s + 1 ≤ #(B ∩ finInitialSegment n m)`, then
`#ℱ + #𝒢 ≤ n.choose k - ∑ i ∈ range (s + 1), m.choose i * (n - m).choose (k - i)`. -/
theorem card_add_card_le_choose_sub_sum_succ_fin {n m k s : ℕ} (hsk : s + 1 ≤ k)
    (hkn : k + s < n) (hm : 2 * s + 1 < m) {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized (s + 1))
    (hℱI : ∀ A ∈ ℱ, s + 1 ≤ #(A ∩ finInitialSegment n m))
    (h𝒢I : ∀ B ∈ 𝒢, s + 1 ≤ #(B ∩ finInitialSegment n m))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ n.choose k - ∑ i ∈ range (s + 1), m.choose i * (n - m).choose (k - i) := by
  rw [← card_restrictedCrossFamily_finInitialSegment hsk]
  exact card_add_card_le_restrictedCrossFamily_succ_fin hsk hkn hm
    (fun A hA ↦ mem_restrictedCrossFamily.mpr ⟨hℱ hA, hℱI A hA⟩)
    (fun B hB ↦ mem_restrictedCrossFamily.mpr ⟨h𝒢 hB, h𝒢I B hB⟩) hcross

/-- Restricted-universe cross-intersecting sum formula at uniformity `s + 1` on any finite type
`α`: for `s + 1 ≤ k`, `k + s < Fintype.card α`, and `M : Finset α` with `2 * s + 1 < #M`, if `ℱ` is
`k`-uniform, `𝒢` is `(s + 1)`-uniform, `ℱ` and `𝒢` are cross-intersecting, every `A ∈ ℱ` satisfies
`s + 1 ≤ #(A ∩ M)`, and every `B ∈ 𝒢` satisfies `s + 1 ≤ #(B ∩ M)`, then
`#ℱ + #𝒢 ≤ (Fintype.card α).choose k -
∑ i ∈ range (s + 1), (#M).choose i * (Fintype.card α - #M).choose (k - i)`. -/
theorem card_add_card_le_choose_sub_sum_succ {α : Type*} [Fintype α] [DecidableEq α] {k s : ℕ}
    (hsk : s + 1 ≤ k) (hkn : k + s < Fintype.card α) {M : Finset α} (hm : 2 * s + 1 < #M)
    {ℱ 𝒢 : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (h𝒢 : (𝒢 : Set (Finset α)).Sized (s + 1)) (hℱM : ∀ A ∈ ℱ, s + 1 ≤ #(A ∩ M))
    (h𝒢M : ∀ B ∈ 𝒢, s + 1 ≤ #(B ∩ M))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k -
      ∑ i ∈ range (s + 1), (#M).choose i * (Fintype.card α - #M).choose (k - i) := by
  obtain ⟨ℱ', 𝒢', hcF, hcG, hℱ', h𝒢', hcross'⟩ :=
    exists_fin_pair_restrictedCrossFamily M hℱ h𝒢 hℱM h𝒢M hcross
  have hbound := card_add_card_le_restrictedCrossFamily_succ_fin hsk hkn hm hℱ' h𝒢' hcross'
  rwa [hcF, hcG, card_restrictedCrossFamily_finInitialSegment hsk] at hbound

end RestrictedUniverseSucc

/-! ### 2. General unequal-uniformity restricted-universe cross-intersecting theorem -/

section RestrictedUniverseUnequal

/-- General unequal-uniformity restricted-universe cross-intersecting sum bound on `Fin n` in terms
of `#(restrictedCrossFamily (finInitialSegment n m) k (s + 1))`: for `s + 1 ≤ ℓ`, `ℓ ≤ k`,
`k + ℓ ≤ n`, and `ℓ + s < m`, if `ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) k (s + 1)`,
`𝒢 ⊆ restrictedCrossFamily (finInitialSegment n m) ℓ (s + 1)`, and `ℱ, 𝒢` are cross-intersecting,
then `#ℱ + #𝒢 ≤ #(restrictedCrossFamily (finInitialSegment n m) k (s + 1))`. -/
theorem card_add_card_le_restrictedCrossFamily_unequal_fin {n m k ℓ s : ℕ} (hsℓ : s + 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ n) (hm : ℓ + s < m) {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hℱ : ℱ ⊆ restrictedCrossFamily (finInitialSegment n m) k (s + 1))
    (h𝒢 : 𝒢 ⊆ restrictedCrossFamily (finInitialSegment n m) ℓ (s + 1))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ #(restrictedCrossFamily (finInitialSegment n m) k (s + 1)) := by
  induction n generalizing k ℓ with
  | zero => omega
  | succ n' ih =>
    rcases eq_or_lt_of_le hsℓ with rfl | hsℓ_lt
    · exact card_add_card_le_restrictedCrossFamily_succ_fin hℓk (by omega) (by omega) hℱ h𝒢 hcross
    · rcases eq_or_lt_of_le hℓk with rfl | hℓk_lt
      · exact card_add_card_le_restrictedCrossFamily_of_isTIntersecting_fin
          (t := 0) hsℓ (by omega) (by omega)
          (by simpa only [Nat.add_zero, Nat.zero_add] using hℱ) h𝒢 (Set.isTIntersecting_zero _)
          hcross
      · have hsk : s < k := by omega
        have hℱ_sz : (ℱ : Set (Finset (Fin (n' + 1)))).Sized k :=
          fun A hA ↦ (mem_restrictedCrossFamily.mp (hℱ hA)).1
        have h𝒢_sz : (𝒢 : Set (Finset (Fin (n' + 1)))).Sized ℓ :=
          fun B hB ↦ (mem_restrictedCrossFamily.mp (h𝒢 hB)).1
        by_cases hmn : m ≤ n'
        · rcases eq_or_lt_of_le hsum with hbase | hgt
          · rw [card_restrictedCrossFamily_finInitialSegment_eq_choose hsk (by omega)]
            exact card_add_card_le_choose_of_sized_crossIntersecting_fin hℓk hsum hℱ_sz h𝒢_sz
              hcross
          · let P : Finset (Finset (Fin (n' + 1))) → Finset (Finset (Fin (n' + 1))) → Prop :=
              fun 𝒜 ℬ ↦
                𝒜 ⊆ restrictedCrossFamily (finInitialSegment (n' + 1) m) k (s + 1) ∧
                ℬ ⊆ restrictedCrossFamily (finInitialSegment (n' + 1) m) ℓ (s + 1) ∧
                Set.CrossIntersecting (𝒜 : Set (Finset (Fin (n' + 1))))
                  (ℬ : Set (Finset (Fin (n' + 1))))
            obtain ⟨ℱ', 𝒢', hlcF, -, hcardF, hcardG, hℱ', h𝒢', hcross'⟩ :=
              exists_pair_isLeftCompressed_of_invariant (P := P) ⟨hℱ, h𝒢, hcross⟩
                fun 𝒜 ℬ i j hij ⟨h1, h2, h3⟩ ↦
                  ⟨coordShift_subset_restrictedCrossFamily_finInitialSegment hij h1,
                    coordShift_subset_restrictedCrossFamily_finInitialSegment hij h2,
                    h3.coordShift hij.ne⟩
            rw [← hcardF, ← hcardG]
            have hℱ'_sz : (ℱ' : Set (Finset (Fin (n' + 1)))).Sized k :=
              fun A hA ↦ (mem_restrictedCrossFamily.mp (hℱ' hA)).1
            have h𝒢'_sz : (𝒢' : Set (Finset (Fin (n' + 1)))).Sized ℓ :=
              fun B hB ↦ (mem_restrictedCrossFamily.mp (h𝒢' hB)).1
            have ih0 := ih hsℓ hℓk (by omega : k + ℓ ≤ n') hm
              (finTraceNotMemLast_subset_restrictedCrossFamily hmn hℱ')
              (finTraceNotMemLast_subset_restrictedCrossFamily hmn h𝒢')
              (crossIntersecting_finTraceNotMemLast hcross')
            have ih1 := ih (by omega : s + 1 ≤ ℓ - 1) (by omega : ℓ - 1 ≤ k - 1)
              (by omega : (k - 1) + (ℓ - 1) ≤ n') (by omega : (ℓ - 1) + s < m)
              (finTraceMemLast_subset_restrictedCrossFamily hmn (by omega) hℱ')
              (finTraceMemLast_subset_restrictedCrossFamily hmn (by omega) h𝒢')
              (crossIntersecting_finTraceMemLast_of_isLeftCompressed hsum hlcF hℱ'_sz h𝒢'_sz
                hcross')
            rw [card_restrictedCrossFamily_finInitialSegment_succ hmn (by omega)]
            exact card_add_card_le_of_finTrace_le ih0 ih1
        · rw [card_restrictedCrossFamily_finInitialSegment_eq_choose hsk (by omega)]
          exact card_add_card_le_choose_of_sized_crossIntersecting_fin hℓk hsum hℱ_sz h𝒢_sz hcross

/-- **Unequal-uniformity restricted-universe cross-intersecting sum theorem** on `Fin n`: for
`s + 1 ≤ ℓ`, `ℓ ≤ k`, `k + ℓ ≤ n`, and `ℓ + s < m`, if `ℱ` is `k`-uniform, `𝒢` is `ℓ`-uniform, `ℱ`
and `𝒢` are cross-intersecting, every `A ∈ ℱ` satisfies `s + 1 ≤ #(A ∩ finInitialSegment n m)`, and
every `B ∈ 𝒢` satisfies `s + 1 ≤ #(B ∩ finInitialSegment n m)`, then
`#ℱ + #𝒢 ≤ n.choose k - ∑ i ∈ range (s + 1), m.choose i * (n - m).choose (k - i)`. -/
theorem card_add_card_le_choose_sub_sum_unequal_fin {n m k ℓ s : ℕ} (hsℓ : s + 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ n) (hm : ℓ + s < m) {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized ℓ)
    (hℱI : ∀ A ∈ ℱ, s + 1 ≤ #(A ∩ finInitialSegment n m))
    (h𝒢I : ∀ B ∈ 𝒢, s + 1 ≤ #(B ∩ finInitialSegment n m))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ n.choose k - ∑ i ∈ range (s + 1), m.choose i * (n - m).choose (k - i) := by
  rw [← card_restrictedCrossFamily_finInitialSegment (hsℓ.trans hℓk)]
  exact card_add_card_le_restrictedCrossFamily_unequal_fin hsℓ hℓk hsum hm
    (fun A hA ↦ mem_restrictedCrossFamily.mpr ⟨hℱ hA, hℱI A hA⟩)
    (fun B hB ↦ mem_restrictedCrossFamily.mpr ⟨h𝒢 hB, h𝒢I B hB⟩) hcross

/-- **Unequal-uniformity restricted-universe cross-intersecting sum theorem** on any finite ground
type `α`: for `s + 1 ≤ ℓ`, `ℓ ≤ k`, `k + ℓ ≤ Fintype.card α`, and `M : Finset α` with `ℓ + s < #M`,
if `ℱ` is `k`-uniform, `𝒢` is `ℓ`-uniform, `ℱ` and `𝒢` are cross-intersecting, every `A ∈ ℱ`
satisfies `s + 1 ≤ #(A ∩ M)`, and every `B ∈ 𝒢` satisfies `s + 1 ≤ #(B ∩ M)`, then
`#ℱ + #𝒢 ≤ (Fintype.card α).choose k -
∑ i ∈ range (s + 1), (#M).choose i * (Fintype.card α - #M).choose (k - i)`. -/
theorem card_add_card_le_choose_sub_sum_unequal {α : Type*} [Fintype α] [DecidableEq α]
    {k ℓ s : ℕ} (hsℓ : s + 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ Fintype.card α) {M : Finset α}
    (hm : ℓ + s < #M) {ℱ 𝒢 : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ) (hℱM : ∀ A ∈ ℱ, s + 1 ≤ #(A ∩ M))
    (h𝒢M : ∀ B ∈ 𝒢, s + 1 ≤ #(B ∩ M))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k -
      ∑ i ∈ range (s + 1), (#M).choose i * (Fintype.card α - #M).choose (k - i) := by
  obtain ⟨ℱ', 𝒢', hcF, hcG, hℱ', h𝒢', hcross'⟩ :=
    exists_fin_pair_restrictedCrossFamily M hℱ h𝒢 hℱM h𝒢M hcross
  have hbound := card_add_card_le_restrictedCrossFamily_unequal_fin hsℓ hℓk hsum hm hℱ' h𝒢' hcross'
  rwa [hcF, hcG, card_restrictedCrossFamily_finInitialSegment (hsℓ.trans hℓk)] at hbound

end RestrictedUniverseUnequal

/-! ### 3. Unequal-uniformity intersecting-clique theorem and shifted non-star corollary -/

section IntersectingCliqueAndNonStar

/-- If `#M = ℓ + s`, `M.powersetCard ℓ ⊆ 𝒢`, and `𝒢` is intersecting, then every member `G ∈ 𝒢`
intersects `M` in at least `s + 1` elements. -/
theorem le_card_inter_of_intersecting_powersetCard_subset {α : Type*} [DecidableEq α] {ℓ s : ℕ}
    {M : Finset α} (hM : #M = ℓ + s) {𝒢 : Finset (Finset α)} (hsub : M.powersetCard ℓ ⊆ 𝒢)
    (hint : (𝒢 : Set (Finset α)).Intersecting) :
    ∀ G ∈ 𝒢, s + 1 ≤ #(G ∩ M) :=
  le_card_inter_of_crossIntersecting_powersetCard_subset hM hsub
    (Set.crossIntersecting_self_iff.mpr hint)

/-- **Unequal-uniformity intersecting-clique cross-intersecting sum theorem** on `Fin n`: for
`s + 1 ≤ ℓ`, `ℓ ≤ k`, and `k + ℓ ≤ n`, if `ℱ` is `k`-uniform, `𝒢` is `ℓ`-uniform and intersecting,
`ℱ` and `𝒢` are cross-intersecting, and `(finInitialSegment n (ℓ + s)).powersetCard ℓ ⊆ 𝒢`, then
`#ℱ + #𝒢 ≤ (ℓ + s).choose ℓ + n.choose k -
∑ i ∈ range (s + 1), (ℓ + s).choose i * (n - ℓ - s).choose (k - i)`. -/
theorem card_add_card_le_of_intersecting_powersetCard_subset_fin {n k ℓ s : ℕ} (hsℓ : s + 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ n) {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized ℓ)
    (hint : (𝒢 : Set (Finset (Fin n))).Intersecting)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n))))
    (hsub : (finInitialSegment n (ℓ + s)).powersetCard ℓ ⊆ 𝒢) :
    #ℱ + #𝒢 ≤ (ℓ + s).choose ℓ + n.choose k -
      ∑ i ∈ range (s + 1), (ℓ + s).choose i * (n - ℓ - s).choose (k - i) := by
  induction n generalizing k ℓ with
  | zero => omega
  | succ n' ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hℓk_lt
    · have hswap := card_add_card_le_of_isTIntersecting_succ_powersetCard_subset_fin
        (t := 0) hsℓ (by omega : 2 * ℓ + 0 ≤ n' + 1)
        (by simpa only [Nat.add_zero] using h𝒢) hℱ
        (Set.isTIntersecting_one_iff.mpr hint) hcross.symm
        (by simpa only [Nat.add_zero] using hsub)
      simpa only [Nat.add_zero, Nat.sub_zero, add_comm #𝒢 #ℱ] using hswap
    · rcases eq_or_lt_of_le hsum with hbase | hgt
      · have hsum_eq :
            ∑ i ∈ range (s + 1), (ℓ + s).choose i * (n' + 1 - ℓ - s).choose (k - i) =
              (ℓ + s).choose ℓ := by
          rw [sum_range_succ]
          have hzero :
              ∑ i ∈ range s, (ℓ + s).choose i * (n' + 1 - ℓ - s).choose (k - i) = 0 :=
            sum_eq_zero fun i hi ↦ by
              have hi' := mem_range.mp hi
              rw [Nat.choose_eq_zero_of_lt (by omega : n' + 1 - ℓ - s < k - i), mul_zero]
          rw [hzero, zero_add, show n' + 1 - ℓ - s = k - s by omega, Nat.choose_self, mul_one,
            ← Nat.choose_symm (by omega : ℓ ≤ ℓ + s)]
          congr 1; omega
        rw [hsum_eq, Nat.add_sub_cancel_left]
        exact card_add_card_le_choose_of_sized_crossIntersecting_fin hℓk hsum hℱ h𝒢 hcross
      · have hsk : s < k := by omega
        have hmn' : ℓ + s ≤ n' := by omega
        have hcard_R : ∀ {d : ℕ}, ℓ + s ≤ d →
            #(restrictedCrossFamily (finInitialSegment d (ℓ + s)) k (s + 1)) +
              ∑ i ∈ range (s + 1), (ℓ + s).choose i * (d - ℓ - s).choose (k - i) =
                d.choose k := fun {d} hd ↦ by
          simpa [Fintype.card_fin, card_finInitialSegment_of_le hd,
            show d - (ℓ + s) = d - ℓ - s by omega] using
            card_restrictedCrossFamily_add_sum_eq (finInitialSegment d (ℓ + s)) hsk
        have hI_succ : #(finInitialSegment (n' + 1) (ℓ + s)) = ℓ + s :=
          card_finInitialSegment_of_le (by omega)
        rcases eq_or_lt_of_le hsℓ with hsℓ_eq | hsℓ_lt
        · have h𝒢I := le_card_inter_of_intersecting_powersetCard_subset hI_succ hsub hint
          have hℱI := le_card_inter_of_crossIntersecting_powersetCard_subset hI_succ hsub
            hcross.symm
          have h𝒢_sub : 𝒢 ⊆ (finInitialSegment (n' + 1) (ℓ + s)).powersetCard ℓ := by
            rw [← restrictedCrossFamily_self_eq_powersetCard]
            exact fun B hB ↦ mem_restrictedCrossFamily.mpr ⟨h𝒢 hB, hsℓ_eq ▸ h𝒢I B hB⟩
          have h𝒢_eq : #𝒢 = (ℓ + s).choose ℓ := by
            rw [Subset.antisymm h𝒢_sub hsub, card_powersetCard, hI_succ]
          have hℱ_le : #ℱ ≤
              #(restrictedCrossFamily (finInitialSegment (n' + 1) (ℓ + s)) k (s + 1)) :=
            card_le_card fun A hA ↦ mem_restrictedCrossFamily.mpr ⟨hℱ hA, hℱI A hA⟩
          have htot := hcard_R (by omega : ℓ + s ≤ n' + 1)
          omega
        · let Q : Finset (Finset (Fin (n' + 1))) → Finset (Finset (Fin (n' + 1))) → Prop :=
            fun 𝒜 ℬ ↦
              (𝒜 : Set (Finset (Fin (n' + 1)))).Sized k ∧
              (ℬ : Set (Finset (Fin (n' + 1)))).Sized ℓ ∧
              (ℬ : Set (Finset (Fin (n' + 1)))).Intersecting ∧
              Set.CrossIntersecting (𝒜 : Set (Finset (Fin (n' + 1))))
                (ℬ : Set (Finset (Fin (n' + 1)))) ∧
              (finInitialSegment (n' + 1) (ℓ + s)).powersetCard ℓ ⊆ ℬ
          obtain ⟨ℱ', 𝒢', hlcF, -, hcardF, hcardG, hℱ', h𝒢', hint', hcross', hsub'⟩ :=
            exists_pair_isLeftCompressed_of_invariant (P := Q) ⟨hℱ, h𝒢, hint, hcross, hsub⟩
              fun 𝒜 ℬ i j hij ⟨h1, h2, h3, h4, h5⟩ ↦
                ⟨h1.coordShift, h2.coordShift, h3.coordShift hij.ne, h4.coordShift hij.ne,
                  powersetCard_finInitialSegment_subset_coordShift hij h5⟩
          rw [← hcardF, ← hcardG]
          have hℱ'R : ℱ' ⊆
              restrictedCrossFamily (finInitialSegment (n' + 1) (ℓ + s)) k (s + 1) :=
            fun A hA ↦ mem_restrictedCrossFamily.mpr ⟨hℱ' hA,
              le_card_inter_of_crossIntersecting_powersetCard_subset hI_succ hsub'
                hcross'.symm A hA⟩
          have h𝒢'R : 𝒢' ⊆
              restrictedCrossFamily (finInitialSegment (n' + 1) (ℓ + s)) ℓ (s + 1) :=
            fun B hB ↦ mem_restrictedCrossFamily.mpr ⟨h𝒢' hB,
              le_card_inter_of_intersecting_powersetCard_subset hI_succ hsub' hint' B hB⟩
          have ih0 := ih hsℓ hℓk (by omega : k + ℓ ≤ n')
            (sized_finTraceNotMemLast hℱ') (sized_finTraceNotMemLast h𝒢')
            (Set.isTIntersecting_one_iff.mp
              (isTIntersecting_finTraceNotMemLast (Set.isTIntersecting_one_iff.mpr hint')))
            (crossIntersecting_finTraceNotMemLast hcross')
            (powersetCard_finInitialSegment_subset_finTraceNotMemLast hmn' hsub')
          have ih1 := card_add_card_le_restrictedCrossFamily_unequal_fin
            (by omega : s + 1 ≤ ℓ - 1) (by omega : ℓ - 1 ≤ k - 1)
            (by omega : (k - 1) + (ℓ - 1) ≤ n') (by omega : (ℓ - 1) + s < ℓ + s)
            (finTraceMemLast_subset_restrictedCrossFamily hmn' (by omega) hℱ'R)
            (finTraceMemLast_subset_restrictedCrossFamily hmn' (by omega) h𝒢'R)
            (crossIntersecting_finTraceMemLast_of_isLeftCompressed hsum hlcF hℱ' h𝒢' hcross')
          have htot := card_add_card_le_of_finTrace_le ih0 ih1
          have hsplitR := card_restrictedCrossFamily_finInitialSegment_succ (r := s + 1) hmn'
            (by omega : 1 ≤ k)
          have hR0 := hcard_R hmn'; have hR_tot := hcard_R (by omega : ℓ + s ≤ n' + 1)
          omega

/-- **Unequal-uniformity intersecting-clique cross-intersecting sum theorem** on any finite ground
type `α`: for `s + 1 ≤ ℓ`, `ℓ ≤ k`, `k + ℓ ≤ Fintype.card α`, and `M : Finset α` with `#M = ℓ + s`,
if `ℱ` is `k`-uniform, `𝒢` is `ℓ`-uniform and intersecting, `ℱ` and `𝒢` are cross-intersecting, and
`M.powersetCard ℓ ⊆ 𝒢`, then
`#ℱ + #𝒢 ≤ (ℓ + s).choose ℓ + (Fintype.card α).choose k -
∑ i ∈ range (s + 1), (ℓ + s).choose i * (Fintype.card α - (ℓ + s)).choose (k - i)`. -/
theorem card_add_card_le_of_intersecting_powersetCard_subset {α : Type*}
    [Fintype α] [DecidableEq α] {k ℓ s : ℕ} (hsℓ : s + 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hsum : k + ℓ ≤ Fintype.card α) {M : Finset α} (hM : #M = ℓ + s)
    {ℱ 𝒢 : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ) (hint : (𝒢 : Set (Finset α)).Intersecting)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α)))
    (hsub : M.powersetCard ℓ ⊆ 𝒢) :
    #ℱ + #𝒢 ≤ (ℓ + s).choose ℓ + (Fintype.card α).choose k -
      ∑ i ∈ range (s + 1), (ℓ + s).choose i *
        (Fintype.card α - (ℓ + s)).choose (k - i) := by
  obtain ⟨e, he⟩ := exists_equiv_fin_map_eq_finInitialSegment M
  have hsub' : (finInitialSegment (Fintype.card α) (ℓ + s)).powersetCard ℓ ⊆
      𝒢.map e.finsetCongr.toEmbedding := by
    rwa [← hM, ← he, powersetCard_subset_map_finsetCongr_iff]
  have hbound := card_add_card_le_of_intersecting_powersetCard_subset_fin hsℓ hℓk hsum
    ((sized_map_finsetCongr_iff e).mpr hℱ) ((sized_map_finsetCongr_iff e).mpr h𝒢)
    ((intersecting_map_finsetCongr_iff e).mpr hint)
    ((crossIntersecting_map_finsetCongr_iff e).mpr hcross) hsub'
  rwa [card_map, card_map, show Fintype.card α - ℓ - s = Fintype.card α - (ℓ + s) by omega]
    at hbound

/-- `[DecidableEq α]`-free formulation of `card_add_card_le_of_intersecting_powersetCard_subset`
in terms of `Set.ncard` and coerced `Set α` families. -/
theorem card_add_card_le_of_intersecting_powersetCard_subset_coe {α : Type*} [Fintype α]
    {k ℓ s : ℕ} (hsℓ : s + 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ Fintype.card α) {S : Set α}
    (hS : S.ncard = ℓ + s) {ℱ 𝒢 : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hint : (((↑) : Finset α → Set α) '' (𝒢 : Set (Finset α))).Intersecting)
    (hcross : Set.CrossIntersecting (((↑) : Finset α → Set α) '' (ℱ : Set (Finset α)))
      (((↑) : Finset α → Set α) '' (𝒢 : Set (Finset α))))
    (hsub : ∀ B : Finset α, (B : Set α) ⊆ S → #B = ℓ → B ∈ 𝒢) :
    #ℱ + #𝒢 ≤ (ℓ + s).choose ℓ + (Fintype.card α).choose k -
      ∑ i ∈ range (s + 1), (ℓ + s).choose i *
        (Fintype.card α - (ℓ + s)).choose (k - i) := by
  classical
  let M : Finset α := S.toFinset
  have hM : #M = ℓ + s := by rw [← Set.ncard_coe_finset, Set.coe_toFinset, hS]
  have hsubM : M.powersetCard ℓ ⊆ 𝒢 := fun B hB ↦
    let ⟨hBM, hBℓ⟩ := mem_powersetCard.mp hB
    hsub B (by simpa [M] using Finset.coe_subset.mpr hBM) hBℓ
  refine card_add_card_le_of_intersecting_powersetCard_subset hsℓ hℓk hsum hM hℱ h𝒢
    (fun B₁ hB₁ B₂ hB₂ hdisj ↦ hint ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩ (Finset.disjoint_coe.mpr hdisj))
    (crossIntersecting_image_coe.mp hcross) hsubM

/-- **Nonempty intersecting `𝒢` unequal-uniformity cross-intersecting sum bound**: on any finite
type `α`, for `1 ≤ ℓ`, `ℓ ≤ k`, and `k + ℓ ≤ Fintype.card α`, if `ℱ` is `k`-uniform, `𝒢` is
nonempty, `ℓ`-uniform, and intersecting, and `ℱ` and `𝒢` are cross-intersecting (without requiring
`ℱ` to be nonempty), then `#ℱ + #𝒢 ≤ (Fintype.card α).choose k - (Fintype.card α - ℓ).choose k + 1`.
-/
theorem card_add_card_le_choose_sub_add_one_of_intersecting_nonempty {α : Type*}
    [Fintype α] [DecidableEq α] {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hsum : k + ℓ ≤ Fintype.card α) {ℱ 𝒢 : Finset (Finset α)} (hne : 𝒢.Nonempty)
    (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hint : (𝒢 : Set (Finset α)).Intersecting)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k - (Fintype.card α - ℓ).choose k + 1 := by
  obtain ⟨G₀, hG₀⟩ := hne
  have hsub : G₀.powersetCard ℓ ⊆ 𝒢 := fun B hB ↦
    let ⟨hBG₀, hBℓ⟩ := mem_powersetCard.mp hB
    eq_of_subset_of_card_le hBG₀ (by rw [h𝒢 hG₀, hBℓ]) ▸ hG₀
  have hbound := card_add_card_le_of_intersecting_powersetCard_subset (s := 0) hℓ hℓk hsum
    (by simpa using h𝒢 hG₀) hℱ h𝒢 hint hcross hsub
  rw [sum_range_one] at hbound
  simp only [Nat.add_zero, Nat.choose_self, Nat.choose_zero_right, Nat.sub_zero, one_mul] at hbound
  have hle : (Fintype.card α - ℓ).choose k ≤ (Fintype.card α).choose k :=
    Nat.choose_le_choose k (Nat.sub_le _ _)
  omega

/-- Specialization of `card_add_card_le_choose_sub_add_one_of_intersecting_nonempty` to `Fin n`. -/
theorem card_add_card_le_choose_sub_add_one_of_intersecting_nonempty_fin {n k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ n) {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hne : 𝒢.Nonempty) (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized ℓ) (hint : (𝒢 : Set (Finset (Fin n))).Intersecting)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ n.choose k - (n - ℓ).choose k + 1 := by
  simpa [Fintype.card_fin] using card_add_card_le_choose_sub_add_one_of_intersecting_nonempty hℓ hℓk
    (by simpa using hsum) hne hℱ h𝒢 hint hcross

private lemma isStarFamily_map_finsetCongr_iff {α β : Type*} (e : α ≃ β)
    {𝒢 : Finset (Finset α)} :
    Set.IsStarFamily ((𝒢.map e.finsetCongr.toEmbedding : Finset (Finset β)) : Set (Finset β)) ↔
      Set.IsStarFamily (𝒢 : Set (Finset α)) := by
  rw [Set.isStarFamily_iff, Set.isStarFamily_iff]
  refine ⟨fun ⟨y₀, hy₀⟩ ↦ ⟨e.symm y₀, fun A hA ↦ ?_⟩, fun ⟨x₀, hx₀⟩ ↦ ⟨e x₀, fun B hB ↦ ?_⟩⟩
  · simpa [Equiv.finsetCongr_apply] using hy₀ (mem_map_of_mem e.finsetCongr.toEmbedding hA)
  · obtain ⟨A, hA, rfl⟩ := mem_map.mp hB
    simpa [Equiv.finsetCongr_apply] using mem_map_of_mem e.toEmbedding (hx₀ hA)

private lemma isLeftCompressed_map_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {𝒢 : Finset (Finset α)} (hlc : IsLeftCompressed 𝒢) :
    IsLeftCompressed (𝒢.map e.toEquiv.finsetCongr.toEmbedding) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i' j' hij' B hB hj' hi'
  obtain ⟨A, hA, rfl⟩ := mem_map.mp hB
  have hjA : e.symm j' ∈ A := by simpa [Equiv.finsetCongr_apply] using hj'
  have hiA : e.symm i' ∉ A := fun hi ↦
    hi' (by simpa [Equiv.finsetCongr_apply] using mem_map_of_mem e.toEquiv.toEmbedding hi)
  have hsh := hlc.insert_erase_mem (e.symm.lt_iff_lt.mpr hij') hA hjA hiA
  have heq : (insert (e.symm i') (A.erase (e.symm j'))).map e.toEquiv.toEmbedding =
      insert i' ((e.toEquiv.finsetCongr A).erase j') := by
    rw [map_insert, map_erase]; simp [Equiv.finsetCongr_apply]
  exact heq ▸ mem_map_of_mem e.toEquiv.finsetCongr.toEmbedding hsh

private lemma isLeftCompressed_map_orderIso_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {𝒢 : Finset (Finset α)} :
    IsLeftCompressed (𝒢.map e.toEquiv.finsetCongr.toEmbedding) ↔ IsLeftCompressed 𝒢 := by
  refine ⟨fun hlc ↦ ?_, isLeftCompressed_map_orderIso e⟩
  have hback := isLeftCompressed_map_orderIso e.symm hlc
  have hid : (𝒢.map e.toEquiv.finsetCongr.toEmbedding).map
      e.symm.toEquiv.finsetCongr.toEmbedding = 𝒢 := by
    ext A; simp only [mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; convert ha; ext x; simp,
      fun hA ↦ ⟨_, ⟨A, hA, rfl⟩, by ext x; simp⟩⟩
  rwa [hid] at hback

/-- **Shifted non-star intersecting cross-intersecting sum corollary** on `Fin n`: for `1 ≤ ℓ`,
`ℓ ≤ k`, and `k + ℓ ≤ n`, if `ℱ` is `k`-uniform, `𝒢` is `ℓ`-uniform, left-compressed, intersecting,
and not a star family, and `ℱ` and `𝒢` are cross-intersecting, then
`#ℱ + #𝒢 ≤ ℓ + 1 + n.choose k - ∑ i ∈ range 2, (ℓ + 1).choose i * (n - ℓ - 1).choose (k - i)`. -/
theorem card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily_fin {n k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ n) {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized ℓ)
    (hlc : IsLeftCompressed 𝒢) (hint : (𝒢 : Set (Finset (Fin n))).Intersecting)
    (hnot : ¬ Set.IsStarFamily (𝒢 : Set (Finset (Fin n))))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ ℓ + 1 + n.choose k -
      ∑ i ∈ range 2, (ℓ + 1).choose i * (n - ℓ - 1).choose (k - i) := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact (hnot (isStarFamily_of_sized_one_intersecting h𝒢 hint)).elim
  · have hsub := (powersetCard_finInitialSegment_succ_subset_of_isLeftCompressed_not_isStarFamily
      hℓ (by omega : ℓ + 1 ≤ n) hlc h𝒢 hnot).2
    have hbound := card_add_card_le_of_intersecting_powersetCard_subset_fin (s := 1) hℓ2 hℓk hsum
      hℱ h𝒢 hint hcross hsub
    rwa [Nat.choose_succ_self_right] at hbound

/-- **Shifted non-star intersecting cross-intersecting sum corollary** on any finite linearly
ordered type `α`: for `1 ≤ ℓ`, `ℓ ≤ k`, and `k + ℓ ≤ Fintype.card α`, if `ℱ` is `k`-uniform, `𝒢` is
`ℓ`-uniform, left-compressed, intersecting, and not a star family, and `ℱ` and `𝒢` are
cross-intersecting, then `#ℱ + #𝒢 ≤ ℓ + 1 + (Fintype.card α).choose k -
∑ i ∈ range 2, (ℓ + 1).choose i * (Fintype.card α - ℓ - 1).choose (k - i)`. -/
theorem card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily {α : Type*}
    [LinearOrder α] [Fintype α] {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hsum : k + ℓ ≤ Fintype.card α) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hlc : IsLeftCompressed 𝒢) (hint : (𝒢 : Set (Finset α)).Intersecting)
    (hnot : ¬ Set.IsStarFamily (𝒢 : Set (Finset α)))
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ ℓ + 1 + (Fintype.card α).choose k -
      ∑ i ∈ range 2, (ℓ + 1).choose i * (Fintype.card α - ℓ - 1).choose (k - i) := by
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq (α := α) rfl).symm
  have hbound := card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily_fin hℓ hℓk hsum
    ((sized_map_finsetCongr_iff e.toEquiv).mpr hℱ)
    ((sized_map_finsetCongr_iff e.toEquiv).mpr h𝒢)
    ((isLeftCompressed_map_orderIso_iff e).mpr hlc)
    ((intersecting_map_finsetCongr_iff e.toEquiv).mpr hint)
    (mt (isStarFamily_map_finsetCongr_iff e.toEquiv).mp hnot)
    ((crossIntersecting_map_finsetCongr_iff e.toEquiv).mpr hcross)
  rwa [card_map, card_map] at hbound

end IntersectingCliqueAndNonStar

/-! ### 4. Extremal attainment and `[Nontrivial]` sharpness witnesses -/

section AttainmentAndSharpness

/-- **Extremal attainment** of the intersecting-clique cross-intersecting sum bound over any finite
ground type `α`: given `s + 1 ≤ ℓ`, `ℓ ≤ k`, and `M : Finset α` with `#M = ℓ + s`, the pair
`ℱ₀ = restrictedCrossFamily M k (s + 1)` and `𝒢₀ = M.powersetCard ℓ` is `k`-uniform and `ℓ`-uniform,
intersecting on `𝒢₀`, cross-intersecting, contains `M.powersetCard ℓ`, and attains
`#ℱ₀ + #𝒢₀ = (ℓ + s).choose ℓ + (Fintype.card α).choose k -
∑ i ∈ range (s + 1), (ℓ + s).choose i * (Fintype.card α - (ℓ + s)).choose (k - i)`. -/
theorem extremal_restrictedCrossFamily_powersetCard {α : Type*} [Fintype α] [DecidableEq α]
    {k ℓ s : ℕ} (hsℓ : s + 1 ≤ ℓ) (hℓk : ℓ ≤ k) {M : Finset α} (hM : #M = ℓ + s) :
    let ℱ₀ := restrictedCrossFamily M k (s + 1)
    let 𝒢₀ := M.powersetCard ℓ
    (ℱ₀ : Set (Finset α)).Sized k ∧ (𝒢₀ : Set (Finset α)).Sized ℓ ∧
      (𝒢₀ : Set (Finset α)).Intersecting ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset α)) (𝒢₀ : Set (Finset α)) ∧
      M.powersetCard ℓ ⊆ 𝒢₀ ∧
      #ℱ₀ + #𝒢₀ = (ℓ + s).choose ℓ + (Fintype.card α).choose k -
        ∑ i ∈ range (s + 1), (ℓ + s).choose i *
          (Fintype.card α - (ℓ + s)).choose (k - i) := by
  dsimp only
  have hsk : s < k := hsℓ.trans hℓk
  refine ⟨sized_restrictedCrossFamily M k (s + 1), Set.sized_powersetCard M ℓ,
    fun B₁ hB₁ B₂ hB₂ hdisj ↦ ?_, fun F hF G hG hdisj ↦ ?_, Subset.rfl, ?_⟩
  · obtain ⟨hB₁M, hB₁ℓ⟩ := mem_powersetCard.mp hB₁
    obtain ⟨hB₂M, hB₂ℓ⟩ := mem_powersetCard.mp hB₂
    have hu : #(B₁ ∪ B₂) ≤ ℓ + s := (card_le_card (union_subset hB₁M hB₂M)).trans_eq hM
    rw [card_union_of_disjoint hdisj, hB₁ℓ, hB₂ℓ] at hu; omega
  · have hFM := (mem_restrictedCrossFamily.mp hF).2
    obtain ⟨hGM, hGℓ⟩ := mem_powersetCard.mp hG
    have hu : #((F ∩ M) ∪ G) ≤ ℓ + s :=
      (card_le_card (union_subset inter_subset_right hGM)).trans_eq hM
    rw [card_union_of_disjoint (hdisj.mono_left inter_subset_left), hGℓ] at hu; omega
  · rw [card_restrictedCrossFamily_succ M hsk, card_powersetCard, hM]
    have hle := sum_choose_mul_choose_compl_le M hsk; rw [hM] at hle; omega

/-- **Extremal attainment** of the intersecting-clique cross-intersecting sum bound on `Fin n`: for
`s + 1 ≤ ℓ`, `ℓ ≤ k`, and `k + ℓ ≤ n`, taking
`ℱ₀ = restrictedCrossFamily (finInitialSegment n (ℓ + s)) k (s + 1)` and
`𝒢₀ = (finInitialSegment n (ℓ + s)).powersetCard ℓ` attains the exact upper bound of
`card_add_card_le_of_intersecting_powersetCard_subset_fin`. -/
theorem extremal_restrictedCrossFamily_powersetCard_fin {n k ℓ s : ℕ} (hsℓ : s + 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ n) :
    let M := finInitialSegment n (ℓ + s)
    let ℱ₀ := restrictedCrossFamily M k (s + 1)
    let 𝒢₀ := M.powersetCard ℓ
    (ℱ₀ : Set (Finset (Fin n))).Sized k ∧ (𝒢₀ : Set (Finset (Fin n))).Sized ℓ ∧
      (𝒢₀ : Set (Finset (Fin n))).Intersecting ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset (Fin n))) (𝒢₀ : Set (Finset (Fin n))) ∧
      M.powersetCard ℓ ⊆ 𝒢₀ ∧
      #ℱ₀ + #𝒢₀ = (ℓ + s).choose ℓ + n.choose k -
        ∑ i ∈ range (s + 1), (ℓ + s).choose i * (n - ℓ - s).choose (k - i) := by
  have hM : #(finInitialSegment n (ℓ + s)) = ℓ + s := card_finInitialSegment_of_le (by omega)
  simpa [Fintype.card_fin, show n - (ℓ + s) = n - ℓ - s by omega] using
    extremal_restrictedCrossFamily_powersetCard hsℓ hℓk hM

/-- Existential extremal attainment of `card_add_card_le_of_intersecting_powersetCard_subset` over
any finite ground type `α` satisfying `s + 1 ≤ ℓ`, `ℓ ≤ k`, and `k + ℓ ≤ Fintype.card α`. -/
theorem exists_intersecting_powersetCard_subset_eq {α : Type*} [Fintype α] [DecidableEq α]
    {k ℓ s : ℕ} (hsℓ : s + 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ Fintype.card α) :
    ∃ (M : Finset α) (ℱ₀ 𝒢₀ : Finset (Finset α)),
      #M = ℓ + s ∧ (ℱ₀ : Set (Finset α)).Sized k ∧ (𝒢₀ : Set (Finset α)).Sized ℓ ∧
      (𝒢₀ : Set (Finset α)).Intersecting ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset α)) (𝒢₀ : Set (Finset α)) ∧
      M.powersetCard ℓ ⊆ 𝒢₀ ∧
      #ℱ₀ + #𝒢₀ = (ℓ + s).choose ℓ + (Fintype.card α).choose k -
        ∑ i ∈ range (s + 1), (ℓ + s).choose i *
          (Fintype.card α - (ℓ + s)).choose (k - i) := by
  obtain ⟨M, -, hM⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (by rw [card_univ]; omega : ℓ + s ≤ #(univ : Finset α))
  exact ⟨M, restrictedCrossFamily M k (s + 1), M.powersetCard ℓ, hM,
    extremal_restrictedCrossFamily_powersetCard hsℓ hℓk hM⟩

/-- **Extremal attainment** of
`card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily_fin` on `Fin n` for all
`2 ≤ ℓ`, `ℓ ≤ k`, and `k + ℓ ≤ n`: taking
`ℱ₀ = restrictedCrossFamily (finInitialSegment n (ℓ + 1)) k 2` and
`𝒢₀ = (finInitialSegment n (ℓ + 1)).powersetCard ℓ` satisfies `Sized k`, `Sized ℓ`,
`IsLeftCompressed 𝒢₀`, `Intersecting`, `¬ Set.IsStarFamily`, and `CrossIntersecting`, with
`#ℱ₀ + #𝒢₀ = ℓ + 1 + n.choose k - ∑ i ∈ range 2, (ℓ + 1).choose i * (n - ℓ - 1).choose (k - i)`. -/
theorem extremal_isLeftCompressed_intersecting_not_isStarFamily_fin {n k ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ n) :
    let M := finInitialSegment n (ℓ + 1)
    let ℱ₀ := restrictedCrossFamily M k 2
    let 𝒢₀ := M.powersetCard ℓ
    (ℱ₀ : Set (Finset (Fin n))).Sized k ∧ (𝒢₀ : Set (Finset (Fin n))).Sized ℓ ∧
      IsLeftCompressed 𝒢₀ ∧ (𝒢₀ : Set (Finset (Fin n))).Intersecting ∧
      ¬ Set.IsStarFamily (𝒢₀ : Set (Finset (Fin n))) ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset (Fin n))) (𝒢₀ : Set (Finset (Fin n))) ∧
      #ℱ₀ + #𝒢₀ = ℓ + 1 + n.choose k -
        ∑ i ∈ range 2, (ℓ + 1).choose i * (n - ℓ - 1).choose (k - i) := by
  dsimp only
  let M := finInitialSegment n (ℓ + 1)
  have hM : #M = ℓ + 1 := card_finInitialSegment_of_le (by omega)
  obtain ⟨hℱ_sz, h𝒢_sz, hint, hcross, -, hcard⟩ :=
    extremal_restrictedCrossFamily_powersetCard_fin (s := 1) hℓ hℓk hsum
  have hnot : ¬ Set.IsStarFamily ((M.powersetCard ℓ : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))) := by
    rw [Set.isStarFamily_iff]
    rintro ⟨x₀, hx₀⟩
    by_cases hx₀M : x₀ ∈ M
    · have her_mem : M.erase x₀ ∈ M.powersetCard ℓ :=
        mem_powersetCard.mpr ⟨erase_subset x₀ M, by rw [card_erase_of_mem hx₀M, hM]; omega⟩
      exact notMem_erase x₀ M (hx₀ her_mem)
    · obtain ⟨B, hBM, hBℓ⟩ := exists_subset_card_eq (by omega : ℓ ≤ #M)
      exact hx₀M (hBM (hx₀ (mem_powersetCard.mpr ⟨hBM, hBℓ⟩)))
  rw [Nat.choose_succ_self_right] at hcard
  exact ⟨hℱ_sz, h𝒢_sz, isLeftCompressed_powersetCard_finInitialSegment n (ℓ + 1) ℓ, hint, hnot,
    hcross, hcard⟩

/-- Concrete `[Nontrivial]` active witness on `Fin 5` (`ℓ = 2`, `k = 3`, `n = 5`):
`ℱ₀ = restrictedCrossFamily (finInitialSegment 5 3) 3 2` (`#ℱ₀ = 7`) and
`𝒢₀ = (finInitialSegment 5 3).powersetCard 2` (`#𝒢₀ = 3`) satisfy all hypotheses of
`card_add_card_le_of_isLeftCompressed_intersecting_not_isStarFamily_fin` and achieve
`#ℱ₀ + #𝒢₀ = 10`. -/
theorem exists_isLeftCompressed_intersecting_not_isStarFamily_eq_fin_five :
    let ℱ₀ := restrictedCrossFamily (finInitialSegment 5 3) 3 2
    let 𝒢₀ := (finInitialSegment 5 3).powersetCard 2
    Nontrivial (Fin 5) ∧
      (ℱ₀ : Set (Finset (Fin 5))).Sized 3 ∧ (𝒢₀ : Set (Finset (Fin 5))).Sized 2 ∧
      IsLeftCompressed 𝒢₀ ∧ (𝒢₀ : Set (Finset (Fin 5))).Intersecting ∧
      ¬ Set.IsStarFamily (𝒢₀ : Set (Finset (Fin 5))) ∧
      Set.CrossIntersecting (ℱ₀ : Set (Finset (Fin 5))) (𝒢₀ : Set (Finset (Fin 5))) ∧
      #ℱ₀ = 7 ∧ #𝒢₀ = 3 ∧
      #ℱ₀ + #𝒢₀ = 2 + 1 + (5 : ℕ).choose 3 -
        ∑ i ∈ range 2, (2 + 1).choose i * (5 - 2 - 1).choose (3 - i) := by
  dsimp only
  obtain ⟨hℱ, h𝒢, hlc, hint, hnot, hcross, hcard⟩ :=
    extremal_isLeftCompressed_intersecting_not_isStarFamily_fin (n := 5) (k := 3) (ℓ := 2)
      (by decide) (by decide) (by decide)
  exact ⟨inferInstance, hℱ, h𝒢, hlc, hint, hnot, hcross,
    by rw [card_restrictedCrossFamily_finInitialSegment (by decide)]; decide, by decide, hcard⟩

/-- `[Nontrivial]` hypothesis-sharpness counterexample on `Fin 6` (`k = 3`, `ℓ = 2`): the full
stars `ℱ = {F ∈ univ.powersetCard 3 | (0 : Fin 6) ∈ F}` (`#ℱ = 10`) and
`𝒢 = {G ∈ univ.powersetCard 2 | (0 : Fin 6) ∈ G}` (`#𝒢 = 5`) are `3`-uniform and `2`-uniform,
left-compressed, intersecting on `𝒢`, and cross-intersecting, yet omitting `¬ Set.IsStarFamily`
allows `#ℱ + #𝒢 = 15 > 13 = 2 + 1 + (6).choose 3 -
∑ i ∈ range 2, (3).choose i * (3).choose (3 - i)`. -/
theorem exists_counterexample_without_not_isStarFamily_fin_six :
    let ℱ : Finset (Finset (Fin 6)) :=
      ((univ : Finset (Fin 6)).powersetCard 3).filter fun F ↦ (0 : Fin 6) ∈ F
    let 𝒢 : Finset (Finset (Fin 6)) :=
      ((univ : Finset (Fin 6)).powersetCard 2).filter fun G ↦ (0 : Fin 6) ∈ G
    Nontrivial (Fin 6) ∧
      (ℱ : Set (Finset (Fin 6))).Sized 3 ∧ (𝒢 : Set (Finset (Fin 6))).Sized 2 ∧
      IsLeftCompressed ℱ ∧ IsLeftCompressed 𝒢 ∧
      (𝒢 : Set (Finset (Fin 6))).Intersecting ∧
      Set.IsStarFamily (𝒢 : Set (Finset (Fin 6))) ∧
      Set.CrossIntersecting (ℱ : Set (Finset (Fin 6))) (𝒢 : Set (Finset (Fin 6))) ∧
      #ℱ = 10 ∧ #𝒢 = 5 ∧
      2 + 1 + (6 : ℕ).choose 3 -
          ∑ i ∈ range 2, (2 + 1).choose i * (6 - 2 - 1).choose (3 - i) <
        #ℱ + #𝒢 := by
  dsimp only
  let ℱ : Finset (Finset (Fin 6)) :=
    ((univ : Finset (Fin 6)).powersetCard 3).filter fun F ↦ (0 : Fin 6) ∈ F
  let 𝒢 : Finset (Finset (Fin 6)) :=
    ((univ : Finset (Fin 6)).powersetCard 2).filter fun G ↦ (0 : Fin 6) ∈ G
  have hstar𝒢 : Set.IsStarFamily (𝒢 : Set (Finset (Fin 6))) :=
    Set.isStarFamily_iff.mpr ⟨0, fun _G hG ↦ (mem_filter.mp hG).2⟩
  have hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin 6))) (𝒢 : Set (Finset (Fin 6))) :=
    fun _F hF _G hG ↦ not_disjoint_iff.mpr ⟨0, (mem_filter.mp hF).2, (mem_filter.mp hG).2⟩
  exact ⟨inferInstance,
    fun _F hF ↦ (mem_powersetCard.mp (mem_filter.mp hF).1).2,
    fun _G hG ↦ (mem_powersetCard.mp (mem_filter.mp hG).1).2,
    isLeftCompressed_filter_zero_mem_powersetCard 3,
    isLeftCompressed_filter_zero_mem_powersetCard 2,
    hstar𝒢.intersecting_finset, hstar𝒢, hcross,
    by decide, by decide, by decide⟩

end AttainmentAndSharpness

end Papers.arxiv_2411_09490

end
