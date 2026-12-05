module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun
   Zhang, "Non-uniform Cross-intersecting Families", arXiv:2411.18426,
   https://arxiv.org/abs/2411.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18426.BoundaryKeyLemma

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 1 Boundary Swapping (`new-cross-inter1`, `new-cross-inter2`) and Elimination

This module formalizes Lemmas `new-cross-inter1`, `new-cross-inter2`, and the Case 1
contradiction (`1 < u < l`) of Section 3 in Zhen Jia, Qing Xiang, Jimeng Xiao, and Huajun Zhang,
*"Non-uniform Cross-intersecting Families"* (`arXiv:2411.18426`):

1. `new_cross_inter1`: `tildeSeq l γ u R ℒ` preserves `IsNonemptyCrossIntersecting R` and
   satisfies the exact cardinality transfer formulas of Lemma `\ref{new-cross-inter1}`.
2. `new_cross_inter2`: `hatSeq l γ u R ℒ` preserves `IsNonemptyCrossIntersecting R` under
   `{0} ∈ 𝒢_γ` and satisfies the exact cardinality transfer formulas of
   Lemma `\ref{new-cross-inter2}`.
3. `guardedChoose_mul_le_succ`, `guardedChoose_mul_lt_succ`: integer-guarded log-concavity
   product bounds matching `(\ref{equ-5})`.
4. `case1_impossible_of_lt`, `case1_impossible_of_min_other_sum`: contradiction for Case 1
   (`1 < u < l`) when `n > k₁ + k₂` and for all `n ≥ k₁ + k₂` at any maximizer minimizing
   `∑ α ∈ univ.erase γ, #(ℒ α)` subject to `c ≤ #(ℒ γ)`.

## Source correspondence

From `main.tex` (Section 3, Proof of Theorem `\ref{maintheorem}`):
- `new_cross_inter1`: Lemma `\ref{new-cross-inter1}`.
- `new_cross_inter2`: Lemma `\ref{new-cross-inter2}`.
- `case1_impossible_of_lt`, `case1_impossible_of_min_other_sum`: Case 1 (`1 < u < l`).

## Formalization Notes

At `n = k_1 + k_2`, the source paper attempts to eliminate Case 1 by claiming `m = 2` directly
from `(\ref{equ-1})`, `(\ref{equ-2})`, and `Lemma keylemma`. Here
`case1_impossible_of_min_other_sum` eliminates Case 1 unconditionally for all `n ≥ k_1 + k_2` and
`m ≥ 2` by passing to a maximizer minimizing `∑_{α ≠ γ} #(ℒ α)`.
-/

public section

open Finset

namespace Papers.arxiv_2411_18426

/-! ### 1. Lemmas `new-cross-inter1` and `new-cross-inter2` -/

section NewCrossInter

private lemma card_dSliceFamily_boundary {n v : ℕ} (l : ℕ)
    (R : Finset ℕ) {ℱ : Finset (Finset (Fin n))} :
    #(dSliceFamily n R (sliceFamily (boundaryGeneratingFamily n R ℱ l) v)) =
      #(sliceFamily (boundaryGeneratingFamily n R ℱ l) v) *
        ∑ b ∈ R, guardedChoose (n - l) ((b : ℤ) - (v : ℕ)) := by
  let B := sliceFamily (boundaryGeneratingFamily n R ℱ l) v
  have hB_sub : B ⊆ generatingFamily n R ℱ :=
    (sliceFamily_subset _ _).trans (boundaryGeneratingFamily_subset n R ℱ l)
  rw [card_dSliceFamily_of_subset_generatingFamily hB_sub]
  have hcongr : ∑ E ∈ B, #(dSlice n R E) =
      ∑ _ ∈ B, ∑ b ∈ R, guardedChoose (n - l) ((b : ℤ) - v) := by
    refine sum_congr rfl fun E hE ↦ ?_
    rw [mem_sliceFamily, mem_boundaryGeneratingFamily_iff] at hE
    rw [card_dSlice_eq_guardedChoose, hE.1.2, hE.2]
  rw [hcongr, sum_const, smul_eq_mul]

/-- **Lemma `new-cross-inter1`**: when `1 < u < l` and `(sliceFamily (boundaryGeneratingFamily n
(R γ) (ℒ γ) l) u).Nonempty` at a monotone left-compressed maximizer `ℒ`, `tildeSeq l γ u R ℒ` is
non-empty cross-intersecting for `R` with exact componentwise cardinalities and transfer identity.
-/
theorem new_cross_inter1 {m n l u : ℕ} (hm : 2 ≤ m) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty) (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hl_eq : l = univ.sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j))
    (hu1 : 1 < u) (hul : u < l) {γ : Fin m} :
    IsNonemptyCrossIntersecting R (tildeSeq l γ u R ℒ) ∧
      #(tildeSeq l γ u R ℒ γ) = #(ℒ γ) +
        #(sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u) *
          ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u + 1) ∧
      (∀ α : Fin m, α ≠ γ →
        #(sliceFamily (boundaryGeneratingFamily n (R α) (ℒ α) l) (l + 1 - u)) *
          (∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ))) ≤ #(ℒ α) ∧
        #(tildeSeq l γ u R ℒ α) = #(ℒ α) -
          #(sliceFamily (boundaryGeneratingFamily n (R α) (ℒ α) l) (l + 1 - u)) *
            ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ))) ∧
      (∑ j : Fin m, #(tildeSeq l γ u R ℒ j) +
        ∑ α ∈ (univ : Finset (Fin m)).erase γ,
          #(sliceFamily (boundaryGeneratingFamily n (R α) (ℒ α) l) (l + 1 - u)) *
            (∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ))) =
        ∑ j : Fin m, #(ℒ j) +
          #(sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u) *
            ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u + 1)) := by
  have hl1 : 1 ≤ l := by omega
  have hln : l ≤ n := hl_eq ▸ Finset.sup_le fun k _ ↦ familyExtent_le n (R k) (ℒ k)
  let B := fun j : Fin m ↦ fun v : ℕ ↦ sliceFamily (boundaryGeneratingFamily n (R j) (ℒ j) l) v
  have hsub : ∀ j : Fin m, tildeSeq l γ u R ℒ j ⊆ uniformFamily n (R j) := by
    intro j
    by_cases hj : j = γ
    · subst hj; rw [tildeSeq_at_self]
      exact union_subset (hmax.valid.subset j) (boundaryLift_subset_uniformFamily n l (R j) _)
    · rw [tildeSeq_at_ne l hj]
      exact sdiff_subset.trans (hmax.valid.subset j)
  have hne : ∀ j : Fin m, (tildeSeq l γ u R ℒ j).Nonempty := by
    intro j
    by_cases hj : j = γ
    · subst hj; rw [tildeSeq_at_self]; exact (hmax.valid.nonempty j).mono subset_union_left
    · rw [tildeSeq_at_ne l hj]
      obtain ⟨A₀, hA₀⟩ := hmax.valid.nonempty j
      have hI_mem : finInitialSegment n #A₀ ∈ ℒ j :=
        finInitialSegment_mem_of_isLeftCompressed (hlc j) hA₀
      refine ⟨finInitialSegment n #A₀, mem_sdiff.mpr ⟨hI_mem, fun hmem ↦ ?_⟩⟩
      rw [mem_dSliceFamily] at hmem
      rcases hmem with ⟨F, hF, hIF⟩
      have hF_bd := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hF).1
      have hFcard : #F = l + 1 - u := (mem_sliceFamily.mp hF).2
      have hpred_F := pred_mem_of_setMax_eq (generatingFamily_nonempty_of_mem hF_bd.1) hF_bd.2
      rw [mem_dSlice, hF_bd.2] at hIF
      have hpred_I : ⟨l - 1, by omega⟩ ∈ finInitialSegment n #A₀ :=
        (mem_inter.mp (by rw [hIF.2]; exact hpred_F)).1
      rw [mem_finInitialSegment] at hpred_I; dsimp at hpred_I
      have hle : l ≤ #A₀ := by omega
      have hinter_eq : finInitialSegment n #A₀ ∩ finInitialSegment n l = finInitialSegment n l :=
        inter_eq_right.mpr (finInitialSegment_mono hle)
      rw [hinter_eq] at hIF
      have hcard_l : #F = l := by rw [← hIF.2, card_finInitialSegment_of_le hln]
      omega
  have hcross_γα : ∀ α : Fin m, α ≠ γ → ∀ A ∈ boundaryLift n l (R γ) (B γ u),
      ∀ Bset ∈ ℒ α \ dSliceFamily n (R α) (B α (l + 1 - u)), ¬ Disjoint A Bset := by
    intro α hαγ A hA Bset hBset hdisj
    rcases mem_boundaryLift.mp hA with ⟨E, hE, hAE⟩
    rw [mem_boundaryLiftSingle] at hAE
    have hE_copy := hE
    rw [mem_sliceFamily, mem_boundaryGeneratingFamily_iff] at hE
    rcases hE with ⟨⟨hE_gen, hE_max⟩, hEu⟩
    rw [mem_sdiff] at hBset
    have hd_α := (basic_lemma (hR α) (hmono α) (hlc α)).2.1
    have hB_ds := hd_α ▸ hBset.1
    rcases mem_dSliceFamily.mp hB_ds with ⟨F, hF, hBF⟩
    rw [mem_dSlice] at hBF
    have hF_sub_B : F ⊆ Bset := hBF.2 ▸ inter_subset_left
    have hF_le_l : setMax F ≤ l := hl_eq ▸ (setMax_le_familyExtent hF).trans
      (le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ α))
    have hF_sub_I : F ⊆ finInitialSegment n l :=
      (subset_finInitialSegment_setMax F).trans (finInitialSegment_mono hF_le_l)
    have hEF_nd := two_lemma_i (hRne γ) (hRne α)
      ((max'_add_max'_le_twoLargestMax hm hRne hαγ.symm).trans hn_k)
      (hmax.valid.crossIntersecting_of_ne hαγ.symm) hE_gen hF
    have hE_sub : E ⊆ finInitialSegment n l := hE_max ▸ subset_finInitialSegment_setMax E
    have hpred_E : ⟨l - 1, by omega⟩ ∈ E :=
      pred_mem_of_setMax_eq (generatingFamily_nonempty_of_mem hE_gen) hE_max
    have hEF_inter : E ∩ F = {⟨l - 1, by omega⟩} := by
      rw [not_disjoint_iff] at hEF_nd
      obtain ⟨x, hxE, hxF⟩ := hEF_nd
      have hx_eq : x = ⟨l - 1, by omega⟩ := by
        by_contra hne_x
        have hx_in : x ∈ E ∩ finInitialSegment n (l - 1) := by
          refine mem_inter.mpr ⟨hxE, mem_finInitialSegment.mpr ?_⟩
          have hxlt := mem_finInitialSegment.mp (hE_sub hxE)
          have hne' : x.val ≠ l - 1 := fun h ↦ hne_x (Fin.ext h)
          omega
        rw [← hAE.2] at hx_in
        exact disjoint_left.mp hdisj (mem_inter.mp hx_in).1 (hF_sub_B hxF)
      ext y
      simp only [mem_inter, mem_singleton]
      refine ⟨fun ⟨hyE, hyF⟩ ↦ ?_, fun hy ↦ ?_⟩
      · by_contra hne_y
        have hy_in : y ∈ E ∩ finInitialSegment n (l - 1) := by
          refine mem_inter.mpr ⟨hyE, mem_finInitialSegment.mpr ?_⟩
          have hylt := mem_finInitialSegment.mp (hE_sub hyE)
          have hne' : y.val ≠ l - 1 := fun h ↦ hne_y (Fin.ext h)
          omega
        rw [← hAE.2] at hy_in
        exact disjoint_left.mp hdisj (mem_inter.mp hy_in).1 (hF_sub_B hyF)
      · rw [hy]; exact ⟨hpred_E, hx_eq ▸ hxF⟩
    obtain ⟨_, hcard_sum⟩ := keylemma_union_card hl1 hln hRne hm hn_k
      hmax.valid.crossIntersectingSeq hlc hαγ.symm hE_gen hF hE_max.le hF_le_l hEF_inter
    have hF_max : setMax F = l := by
      refine le_antisymm hF_le_l ?_
      have hl_mem_F : (⟨l - 1, by omega⟩ : Fin n) ∈ F :=
        (mem_inter.mp (hEF_inter ▸ mem_singleton_self _)).2
      have hlt := lt_setMax_of_mem hl_mem_F
      change l - 1 < setMax F at hlt
      omega
    have hF_slice : F ∈ B α (l + 1 - u) :=
      mem_sliceFamily.mpr ⟨mem_boundaryGeneratingFamily_iff.mpr ⟨hF, hF_max⟩, by omega⟩
    exact hBset.2 (mem_dSliceFamily.mpr ⟨F, hF_slice, mem_dSlice.mpr hBF⟩)
  have hcross : IsCrossIntersectingSeq (tildeSeq l γ u R ℒ) := by
    rw [isCrossIntersectingSeq_iff_ne]
    intro i j hij A hA Bset hBset
    rw [mem_coe] at hA hBset
    by_cases hi : i = γ
    · subst hi
      have hj : j ≠ i := hij.symm
      rw [tildeSeq_at_self, mem_union] at hA
      rw [tildeSeq_at_ne l hj] at hBset
      rcases hA with hA | hA
      · exact hmax.valid.crossIntersecting_of_ne hij hA (mem_sdiff.mp hBset).1
      · exact hcross_γα j hj A hA Bset hBset
    · by_cases hj : j = γ
      · subst hj
        rw [tildeSeq_at_ne l hi] at hA
        rw [tildeSeq_at_self, mem_union] at hBset
        rcases hBset with hBset | hBset
        · exact hmax.valid.crossIntersecting_of_ne hij (mem_sdiff.mp hA).1 hBset
        · exact fun hdisj ↦ hcross_γα i hi Bset hBset A hA hdisj.symm
      · rw [tildeSeq_at_ne l hi] at hA; rw [tildeSeq_at_ne l hj] at hBset
        exact hmax.valid.crossIntersecting_of_ne hij (mem_sdiff.mp hA).1 (mem_sdiff.mp hBset).1
  have hdisj_γ : Disjoint (boundaryLift n l (R γ) (B γ u)) (ℒ γ) := by
    have hd_γ := (basic_lemma (hR γ) (hmono γ) (hlc γ)).2.1
    have hext_γ : familyExtent n (R γ) (ℒ γ) ≤ l :=
      hl_eq ▸ le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ γ)
    exact disjoint_boundaryLift_self hl1 hln (R γ) hd_γ hext_γ (sliceFamily_subset _ _)
  have hcard_γ : #(tildeSeq l γ u R ℒ γ) =
      #(ℒ γ) + #(B γ u) * ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u + 1) := by
    rw [tildeSeq_at_self, card_union_of_disjoint hdisj_γ.symm,
      card_boundaryLift hl1 hln (R γ) (Subset.refl _)]
  have hcard_ne : ∀ α : Fin m, α ≠ γ →
      #(B α (l + 1 - u)) * (∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ))) ≤
        #(ℒ α) ∧
      #(tildeSeq l γ u R ℒ α) = #(ℒ α) -
        #(B α (l + 1 - u)) *
          ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ)) := by
    intro α hαγ
    have hd_α := (basic_lemma (hR α) (hmono α) (hlc α)).2.1
    have hsub_α : dSliceFamily n (R α) (B α (l + 1 - u)) ⊆ ℒ α := by
      intro A hA
      rw [← hd_α, mem_dSliceFamily]
      rcases mem_dSliceFamily.mp hA with ⟨E, hE, hAE⟩
      exact ⟨E, boundaryGeneratingFamily_subset _ _ _ _ (sliceFamily_subset _ _ hE), hAE⟩
    have hcard_ds := card_dSliceFamily_boundary l (R α) (ℱ := ℒ α) (v := l + 1 - u)
    have hle := card_le_card hsub_α
    rw [hcard_ds] at hle
    refine ⟨hle, ?_⟩
    rw [tildeSeq_at_ne l hαγ, card_sdiff_of_subset hsub_α, hcard_ds]
  refine ⟨isNonemptyCrossIntersecting_iff.mpr ⟨hsub, hne, hcross⟩, ?_, ?_, ?_⟩
  · dsimp only [B] at hcard_γ; exact hcard_γ
  · dsimp only [B] at hcard_ne; exact hcard_ne
  · rw [← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(tildeSeq l γ u R ℒ j)) (mem_univ γ),
      ← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(ℒ j)) (mem_univ γ), hcard_γ]
    have hsum_α : ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(tildeSeq l γ u R ℒ α) +
        ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(B α (l + 1 - u)) *
          ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ)) =
        ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ α) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun α hα ↦ ?_
      have h := hcard_ne α (mem_erase.mp hα).1
      omega
    dsimp only [B] at hsum_α ⊢
    omega

/-- **Lemma `new-cross-inter2`**: when `1 < u < l` and `{0} ∈ 𝒢_γ` at a monotone left-compressed
maximizer `ℒ`, `hatSeq l γ u R ℒ` is non-empty cross-intersecting for `R` with exact
componentwise cardinalities and transfer identity. -/
theorem new_cross_inter2 {m n l u : ℕ} (hm : 2 ≤ m) (hn : 0 < n) {R : Fin m → Finset ℕ}
    (hRne : ∀ j : Fin m, (R j).Nonempty) (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hl_eq : l = univ.sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j))
    (hu1 : 1 < u) (hul : u < l) {γ : Fin m}
    (h0_in_F : ∀ α : Fin m, α ≠ γ → ∀ F ∈ ℒ α, ⟨0, hn⟩ ∈ F)
    (h0_gen : {⟨0, hn⟩} ∈ generatingFamily n (R γ) (ℒ γ))
    (h0_in_gen : ∀ α : Fin m, α ≠ γ → ∀ E ∈ generatingFamily n (R α) (ℒ α), ⟨0, hn⟩ ∈ E) :
    IsNonemptyCrossIntersecting R (hatSeq l γ u R ℒ) ∧
      (#(sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u) *
        (∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u)) ≤ #(ℒ γ) ∧
      #(hatSeq l γ u R ℒ γ) = #(ℒ γ) -
        #(sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u) *
          ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u)) ∧
      (∀ α : Fin m, α ≠ γ → #(hatSeq l γ u R ℒ α) = #(ℒ α) +
        #(sliceFamily (boundaryGeneratingFamily n (R α) (ℒ α) l) (l + 1 - u)) *
          ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1)) ∧
      (∑ j : Fin m, #(hatSeq l γ u R ℒ j) +
        #(sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u) *
          (∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u)) =
        ∑ j : Fin m, #(ℒ j) +
          ∑ α ∈ (univ : Finset (Fin m)).erase γ,
            #(sliceFamily (boundaryGeneratingFamily n (R α) (ℒ α) l) (l + 1 - u)) *
              ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1)) := by
  have hl1 : 1 ≤ l := by omega
  have hln : l ≤ n := hl_eq ▸ Finset.sup_le fun k _ ↦ familyExtent_le n (R k) (ℒ k)
  let B := fun j : Fin m ↦ fun v : ℕ ↦ sliceFamily (boundaryGeneratingFamily n (R j) (ℒ j) l) v
  have hsub : ∀ j : Fin m, hatSeq l γ u R ℒ j ⊆ uniformFamily n (R j) := by
    intro j
    by_cases hj : j = γ
    · subst hj; rw [hatSeq_at_self]; exact sdiff_subset.trans (hmax.valid.subset j)
    · rw [hatSeq_at_ne l hj]
      exact union_subset (hmax.valid.subset j) (boundaryLift_subset_uniformFamily n l (R j) _)
  have h0_in_hat_ne : ∀ α : Fin m, α ≠ γ → ∀ A ∈ hatSeq l γ u R ℒ α, ⟨0, hn⟩ ∈ A := by
    intro α hαγ A hA
    rw [hatSeq_at_ne l hαγ, mem_union] at hA
    rcases hA with hA | hA
    · exact h0_in_F α hαγ A hA
    · rcases mem_boundaryLift.mp hA with ⟨F, hF, hAF⟩
      rw [mem_boundaryLiftSingle] at hAF
      have hF_bd := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hF).1
      have h0F := h0_in_gen α hαγ F hF_bd.1
      have h0_in_I_pred : ⟨0, hn⟩ ∈ finInitialSegment n (l - 1) :=
        mem_finInitialSegment.mpr (show (⟨0, hn⟩ : Fin n).val < l - 1 by dsimp; omega)
      have h0_in_inter : ⟨0, hn⟩ ∈ A ∩ finInitialSegment n l := by
        rw [hAF.2]; exact mem_inter.mpr ⟨h0F, h0_in_I_pred⟩
      exact (mem_inter.mp h0_in_inter).1
  have hne : ∀ j : Fin m, (hatSeq l γ u R ℒ j).Nonempty := by
    intro j
    by_cases hj : j = γ
    · subst hj; rw [hatSeq_at_self]
      obtain ⟨a, ha⟩ := hRne j
      have ha_bd := mem_Icc.mp (hR j ha)
      have hI_mem : finInitialSegment n a ∈ ℒ j := by
        have h0_spec := isGeneratingSet_iff.mp (mem_generatingFamily.mp h0_gen)
        exact h0_spec.2.2.1 (mem_upSetSingleton.mpr
          ⟨by rwa [card_finInitialSegment_of_le ha_bd.2], singleton_subset_iff.mpr
            (mem_finInitialSegment.mpr (show (⟨0, hn⟩ : Fin n).val < a by dsimp; omega))⟩)
      refine ⟨finInitialSegment n a, mem_sdiff.mpr ⟨hI_mem, fun hmem ↦ ?_⟩⟩
      rw [mem_dSliceFamily] at hmem
      rcases hmem with ⟨E, hE, hIE⟩
      have hE_bd := mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hE).1
      have hE_ne_zero : E ≠ {⟨0, hn⟩} := fun heq ↦ by
        have h1 := heq ▸ hE_bd.2; rw [setMax_singleton] at h1; dsimp at h1; omega
      have h0_not_E : ⟨0, hn⟩ ∉ E := fun h0E ↦ by
        have hss : ({⟨0, hn⟩} : Finset (Fin n)) ⊂ E :=
          Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr h0E, hE_ne_zero.symm⟩
        have h0_spec := isGeneratingSet_iff.mp (mem_generatingFamily.mp h0_gen)
        exact (isGeneratingSet_iff_ssubset.mp (mem_generatingFamily.mp hE_bd.1)).2.2.2
          {⟨0, hn⟩} hss (by rw [card_singleton]) h0_spec.2.2.1
      rw [mem_dSlice, hE_bd.2] at hIE
      have h0_in_I : ⟨0, hn⟩ ∈ finInitialSegment n a ∩ finInitialSegment n l :=
        mem_inter.mpr ⟨mem_finInitialSegment.mpr (show (⟨0, hn⟩ : Fin n).val < a by dsimp; omega),
          mem_finInitialSegment.mpr (show (⟨0, hn⟩ : Fin n).val < l by dsimp; omega)⟩
      rw [hIE.2] at h0_in_I
      exact h0_not_E h0_in_I
    · rw [hatSeq_at_ne l hj]; exact (hmax.valid.nonempty j).mono subset_union_left
  have hcross_αγ : ∀ α : Fin m, α ≠ γ → ∀ A ∈ ℒ γ \ dSliceFamily n (R γ) (B γ u),
      ∀ Bset ∈ boundaryLift n l (R α) (B α (l + 1 - u)), ¬ Disjoint A Bset := by
    intro α hαγ A hA Bset hBset hdisj
    rcases mem_boundaryLift.mp hBset with ⟨F, hF, hBF⟩
    rw [mem_boundaryLiftSingle] at hBF
    rw [mem_sliceFamily, mem_boundaryGeneratingFamily_iff] at hF
    rcases hF with ⟨⟨hF_gen, hF_max⟩, hFcard⟩
    rw [mem_sdiff] at hA
    have hd_γ := (basic_lemma (hR γ) (hmono γ) (hlc γ)).2.1
    have hA_ds := hd_γ ▸ hA.1
    rcases mem_dSliceFamily.mp hA_ds with ⟨E, hE, hAE⟩
    rw [mem_dSlice] at hAE
    have hE_sub_A : E ⊆ A := hAE.2 ▸ inter_subset_left
    have hE_le_l : setMax E ≤ l := hl_eq ▸ (setMax_le_familyExtent hE).trans
      (le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ γ))
    have hF_sub : F ⊆ finInitialSegment n l := hF_max ▸ subset_finInitialSegment_setMax F
    have hpred_F : ⟨l - 1, by omega⟩ ∈ F :=
      pred_mem_of_setMax_eq (generatingFamily_nonempty_of_mem hF_gen) hF_max
    have hEF_nd := two_lemma_i (hRne γ) (hRne α)
      ((max'_add_max'_le_twoLargestMax hm hRne hαγ.symm).trans hn_k)
      (hmax.valid.crossIntersecting_of_ne hαγ.symm) hE hF_gen
    have hEF_inter : E ∩ F = {⟨l - 1, by omega⟩} := by
      rw [not_disjoint_iff] at hEF_nd
      obtain ⟨x, hxE, hxF⟩ := hEF_nd
      have hx_eq : x = ⟨l - 1, by omega⟩ := by
        by_contra hne_x
        have hx_in : x ∈ F ∩ finInitialSegment n (l - 1) := by
          refine mem_inter.mpr ⟨hxF, mem_finInitialSegment.mpr ?_⟩
          have hxlt := mem_finInitialSegment.mp (hF_sub hxF)
          have hne' : x.val ≠ l - 1 := fun h ↦ hne_x (Fin.ext h)
          omega
        rw [← hBF.2] at hx_in
        exact disjoint_left.mp hdisj (hE_sub_A hxE) (mem_inter.mp hx_in).1
      ext y
      simp only [mem_inter, mem_singleton]
      refine ⟨fun ⟨hyE, hyF⟩ ↦ ?_, fun hy ↦ ?_⟩
      · by_contra hne_y
        have hy_in : y ∈ F ∩ finInitialSegment n (l - 1) := by
          refine mem_inter.mpr ⟨hyF, mem_finInitialSegment.mpr ?_⟩
          have hylt := mem_finInitialSegment.mp (hF_sub hyF)
          have hne' : y.val ≠ l - 1 := fun h ↦ hne_y (Fin.ext h)
          omega
        rw [← hBF.2] at hy_in
        exact disjoint_left.mp hdisj (hE_sub_A hyE) (mem_inter.mp hy_in).1
      · rw [hy]; exact ⟨hx_eq ▸ hxE, hpred_F⟩
    obtain ⟨_, hcard_sum⟩ := keylemma_union_card hl1 hln hRne hm hn_k
      hmax.valid.crossIntersectingSeq hlc hαγ.symm hE hF_gen hE_le_l hF_max.le hEF_inter
    have hE_max : setMax E = l := by
      refine le_antisymm hE_le_l ?_
      have hl_mem_E : (⟨l - 1, by omega⟩ : Fin n) ∈ E :=
        (mem_inter.mp (hEF_inter ▸ mem_singleton_self _)).1
      have hlt := lt_setMax_of_mem hl_mem_E
      change l - 1 < setMax E at hlt
      omega
    have hE_slice : E ∈ B γ u :=
      mem_sliceFamily.mpr ⟨mem_boundaryGeneratingFamily_iff.mpr ⟨hE, hE_max⟩, by omega⟩
    exact hA.2 (mem_dSliceFamily.mpr ⟨E, hE_slice, mem_dSlice.mpr hAE⟩)
  have hcross : IsCrossIntersectingSeq (hatSeq l γ u R ℒ) := by
    rw [isCrossIntersectingSeq_iff_ne]
    intro i j hij A hA Bset hBset
    rw [mem_coe] at hA hBset
    by_cases hi : i = γ
    · subst hi
      have hj : j ≠ i := hij.symm
      rw [hatSeq_at_self] at hA
      rw [hatSeq_at_ne l hj, mem_union] at hBset
      rcases hBset with hBset | hBset
      · exact hmax.valid.crossIntersecting_of_ne hij (mem_sdiff.mp hA).1 hBset
      · exact hcross_αγ j hj A hA Bset hBset
    · by_cases hj : j = γ
      · subst hj
        rw [hatSeq_at_ne l hi, mem_union] at hA
        rw [hatSeq_at_self] at hBset
        rcases hA with hA | hA
        · exact hmax.valid.crossIntersecting_of_ne hij hA (mem_sdiff.mp hBset).1
        · exact fun hdisj ↦ hcross_αγ i hi Bset hBset A hA hdisj.symm
      · exact not_disjoint_iff.mpr ⟨⟨0, hn⟩, h0_in_hat_ne i hi A hA, h0_in_hat_ne j hj Bset hBset⟩
  have hd_γ := (basic_lemma (hR γ) (hmono γ) (hlc γ)).2.1
  have hsub_γ : dSliceFamily n (R γ) (B γ u) ⊆ ℒ γ := by
    intro A hA
    rw [← hd_γ, mem_dSliceFamily]
    rcases mem_dSliceFamily.mp hA with ⟨E, hE, hAE⟩
    exact ⟨E, boundaryGeneratingFamily_subset _ _ _ _ (sliceFamily_subset _ _ hE), hAE⟩
  have hcard_ds_γ := card_dSliceFamily_boundary l (R γ) (ℱ := ℒ γ) (v := u)
  have hle_γ := card_le_card hsub_γ
  rw [hcard_ds_γ] at hle_γ
  have hcard_γ : #(hatSeq l γ u R ℒ γ) =
      #(ℒ γ) - #(B γ u) * ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u) := by
    rw [hatSeq_at_self, card_sdiff_of_subset hsub_γ, hcard_ds_γ]
  have hcard_ne : ∀ α : Fin m, α ≠ γ → #(hatSeq l γ u R ℒ α) = #(ℒ α) +
      #(B α (l + 1 - u)) *
        ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1) := by
    intro α hαγ
    have hd_α := (basic_lemma (hR α) (hmono α) (hlc α)).2.1
    have hext_α : familyExtent n (R α) (ℒ α) ≤ l :=
      hl_eq ▸ le_sup (f := fun k : Fin m ↦ familyExtent n (R k) (ℒ k)) (mem_univ α)
    have hdisj_α := disjoint_boundaryLift_self hl1 hln (R α) hd_α hext_α
      (sliceFamily_subset _ (l + 1 - u))
    rw [hatSeq_at_ne l hαγ, card_union_of_disjoint hdisj_α.symm,
      card_boundaryLift hl1 hln (R α) (Subset.refl _)]
  refine ⟨isNonemptyCrossIntersecting_iff.mpr ⟨hsub, hne, hcross⟩, ?_, hcard_ne, ?_⟩
  · dsimp only [B] at hle_γ hcard_γ
    exact ⟨hle_γ, hcard_γ⟩
  · rw [← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(hatSeq l γ u R ℒ j)) (mem_univ γ),
      ← add_sum_erase (univ : Finset (Fin m)) (fun j ↦ #(ℒ j)) (mem_univ γ), hcard_γ]
    have hsum_α : ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(hatSeq l γ u R ℒ α) =
        ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ α) +
          ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(B α (l + 1 - u)) *
            ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun α hα ↦ hcard_ne α (mem_erase.mp hα).1
    rw [hsum_α]
    dsimp only [B]
    omega

end NewCrossInter

/-! ### 2. Guarded log-concavity bounds and Case 1 elimination -/

section CaseOneElimination

/-- Log-concavity product inequality for guarded binomial coefficients:
if `p + q ≤ (N : ℤ) - 1`, then
`guardedChoose N p * guardedChoose N q ≤ guardedChoose N (p + 1) * guardedChoose N (q + 1)`. -/
theorem guardedChoose_mul_le_succ {N : ℕ} {p q : ℤ} (h : p + q ≤ (N : ℤ) - 1) :
    guardedChoose N p * guardedChoose N q ≤ guardedChoose N (p + 1) * guardedChoose N (q + 1) := by
  by_cases hp : p < 0
  · rw [guardedChoose_of_neg N hp]; simp
  · by_cases hq : q < 0
    · rw [guardedChoose_of_neg N hq]; simp
    · push Not at hp hq
      have h1 : ((p + 1) * (q + 1)) * ((guardedChoose N (p + 1) : ℤ) * guardedChoose N (q + 1)) =
          ((N - p) * (N - q)) * ((guardedChoose N p : ℤ) * guardedChoose N q) := by
        have hp_id := guardedChoose_succ_right N p
        have hq_id := guardedChoose_succ_right N q
        calc ((p + 1) * (q + 1)) * ((guardedChoose N (p + 1) : ℤ) * guardedChoose N (q + 1))
            = ((p + 1) * guardedChoose N (p + 1)) * ((q + 1) * guardedChoose N (q + 1)) := by ring
          _ = ((N - p) * guardedChoose N p) * ((N - q) * guardedChoose N q) := by
              rw [hp_id, hq_id]
          _ = ((N - p) * (N - q)) * ((guardedChoose N p : ℤ) * guardedChoose N q) := by ring
      have hdiff : ((N : ℤ) - p) * ((N : ℤ) - q) - (p + 1) * (q + 1) =
          ((N : ℤ) + 1) * ((N : ℤ) - 1 - p - q) := by ring
      have hcoef : (p + 1) * (q + 1) ≤ ((N : ℤ) - p) * ((N : ℤ) - q) := by nlinarith
      have hpos : 0 < (p + 1) * (q + 1) := by positivity
      have hmul : ((p + 1) * (q + 1)) * ((guardedChoose N p : ℤ) * guardedChoose N q) ≤
          ((p + 1) * (q + 1)) * ((guardedChoose N (p + 1) : ℤ) * guardedChoose N (q + 1)) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      exact_mod_cast le_of_mul_le_mul_left hmul hpos

/-- Strict log-concavity product inequality for guarded binomial coefficients:
if `0 ≤ p`, `0 ≤ q`, and `p + q < (N : ℤ) - 1`, then
`guardedChoose N p * guardedChoose N q < guardedChoose N (p + 1) * guardedChoose N (q + 1)`. -/
theorem guardedChoose_mul_lt_succ {N : ℕ} {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p + q < (N : ℤ) - 1) :
    guardedChoose N p * guardedChoose N q < guardedChoose N (p + 1) * guardedChoose N (q + 1) := by
  have hp_id := guardedChoose_succ_right N p
  have hq_id := guardedChoose_succ_right N q
  have h1 : ((p + 1) * (q + 1)) * ((guardedChoose N (p + 1) : ℤ) * guardedChoose N (q + 1)) =
      ((N - p) * (N - q)) * ((guardedChoose N p : ℤ) * guardedChoose N q) := by
    calc ((p + 1) * (q + 1)) * ((guardedChoose N (p + 1) : ℤ) * guardedChoose N (q + 1))
        = ((p + 1) * guardedChoose N (p + 1)) * ((q + 1) * guardedChoose N (q + 1)) := by ring
      _ = ((N - p) * guardedChoose N p) * ((N - q) * guardedChoose N q) := by rw [hp_id, hq_id]
      _ = ((N - p) * (N - q)) * ((guardedChoose N p : ℤ) * guardedChoose N q) := by ring
  have hdiff : ((N : ℤ) - p) * ((N : ℤ) - q) - (p + 1) * (q + 1) =
      ((N : ℤ) + 1) * ((N : ℤ) - 1 - p - q) := by ring
  have hcoef : (p + 1) * (q + 1) < ((N : ℤ) - p) * ((N : ℤ) - q) := by nlinarith
  have hgp : 0 < guardedChoose N p := by
    rw [guardedChoose_of_nonneg N hp]
    exact Nat.choose_pos (by omega)
  have hgq : 0 < guardedChoose N q := by
    rw [guardedChoose_of_nonneg N hq]
    exact Nat.choose_pos (by omega)
  have hprod_pos : (0 : ℤ) < (guardedChoose N p : ℤ) * guardedChoose N q := by positivity
  have hpos : 0 < (p + 1) * (q + 1) := by positivity
  have hmul : ((p + 1) * (q + 1)) * ((guardedChoose N p : ℤ) * guardedChoose N q) <
      ((p + 1) * (q + 1)) * ((guardedChoose N (p + 1) : ℤ) * guardedChoose N (q + 1)) := by
    rw [h1]
    exact mul_lt_mul_of_pos_right hcoef hprod_pos
  exact_mod_cast lt_of_mul_lt_mul_left hmul hpos.le

private lemma case1_transfer_relations {m n l u : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n) (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hl_eq : l = univ.sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j))
    (hu1 : 1 < u) (hul : u < l) {γ : Fin m}
    (hB_ne : (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u).Nonempty)
    (h0_in_F : ∀ α : Fin m, α ≠ γ → ∀ F ∈ ℒ α, ⟨0, hn⟩ ∈ F)
    (h0_gen : {⟨0, hn⟩} ∈ generatingFamily n (R γ) (ℒ γ))
    (h0_in_gen : ∀ α : Fin m, α ≠ γ → ∀ E ∈ generatingFamily n (R α) (ℒ α), ⟨0, hn⟩ ∈ E) :
    let Bγ := sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u
    let B := fun α : Fin m ↦ sliceFamily (boundaryGeneratingFamily n (R α) (ℒ α) l) (l + 1 - u)
    let gain := #Bγ * ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u + 1)
    let loss := ∑ α ∈ (univ : Finset (Fin m)).erase γ,
      #(B α) * ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ))
    let gain2 := #Bγ * ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u)
    let loss2 := ∑ α ∈ (univ : Finset (Fin m)).erase γ,
      #(B α) * ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1)
    1 ≤ gain ∧ 1 ≤ gain2 ∧ gain ≤ loss ∧ loss2 ≤ gain2 ∧
      loss * gain2 ≤ gain * loss2 ∧
      ((twoLargestMax m R).1 + (twoLargestMax m R).2 < n → loss * gain2 < gain * loss2) := by
  intro Bγ B gain loss gain2 loss2
  have hln : l ≤ n := hl_eq ▸ Finset.sup_le fun k _ ↦ familyExtent_le n (R k) (ℒ k)
  obtain ⟨h1_valid, _, _, h1_sum⟩ :=
    new_cross_inter1 hm hRne hR hn_k hmax hmono hlc hl_eq hu1 hul (γ := γ)
  obtain ⟨h2_valid, _, _, h2_sum⟩ := new_cross_inter2 hm hn hRne hR hn_k hmax hmono hlc hl_eq
    hu1 hul h0_in_F h0_gen h0_in_gen
  have hgain_le_loss : gain ≤ loss := by
    have hle := hmax.sum_le h1_valid
    dsimp only [gain, loss, Bγ, B]
    omega
  have hloss2_le_gain2 : loss2 ≤ gain2 := by
    have hle := hmax.sum_le h2_valid
    dsimp only [loss2, gain2, Bγ, B]
    omega
  obtain ⟨E, hE⟩ := hB_ne
  obtain ⟨α₀, hα₀γ, hφE⟩ := keylemma_exists_for hm hRne hR hn_k hmax hmono hlc hl_eq hu1 hul.le hE
  have hE_gen := (mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hE).1).1
  have hE_u := (mem_sliceFamily.mp hE).2
  have hu_le_max : u ≤ (R γ).max' (hRne γ) := by
    have := (isGeneratingSet_iff_max' (hRne γ)).mp (mem_generatingFamily.mp hE_gen)
    omega
  have hF_gen := (mem_boundaryGeneratingFamily_iff.mp (mem_sliceFamily.mp hφE).1).1
  have hF_card := (mem_sliceFamily.mp hφE).2
  have hv_le_max : l + 1 - u ≤ (R α₀).max' (hRne α₀) := by
    have := (isGeneratingSet_iff_max' (hRne α₀)).mp (mem_generatingFamily.mp hF_gen)
    omega
  have hmax_sum_le : (R γ).max' (hRne γ) + (R α₀).max' (hRne α₀) ≤ n :=
    (max'_add_max'_le_twoLargestMax hm hRne hα₀γ.symm).trans hn_k
  have ha_max := max'_mem (R γ) (hRne γ)
  have hb_max := max'_mem (R α₀) (hRne α₀)
  have hgain_pos : 1 ≤ gain := by
    have hB_pos : 1 ≤ #Bγ := card_pos.mpr ⟨E, hE⟩
    have hterm_pos : 1 ≤ guardedChoose (n - l) (((R γ).max' (hRne γ) : ℤ) - u + 1) := by
      rw [guardedChoose_of_nonneg _ (by omega)]
      exact Nat.choose_pos (by omega)
    have hsum_pos : 1 ≤ ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u + 1) :=
      hterm_pos.trans (single_le_sum (s := R γ)
        (f := fun a : ℕ ↦ guardedChoose (n - l) ((a : ℤ) - u + 1))
        (fun _ _ ↦ Nat.zero_le _) ha_max)
    exact Nat.mul_pos hB_pos hsum_pos
  have hgain2_pos : 1 ≤ gain2 := by
    have hB_pos : 1 ≤ #Bγ := card_pos.mpr ⟨E, hE⟩
    have hterm_pos : 1 ≤ guardedChoose (n - l) (((R γ).max' (hRne γ) : ℤ) - u) := by
      rw [guardedChoose_of_nonneg _ (by omega)]
      exact Nat.choose_pos (by omega)
    have hsum_pos : 1 ≤ ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u) :=
      hterm_pos.trans (single_le_sum (s := R γ)
        (f := fun a : ℕ ↦ guardedChoose (n - l) ((a : ℤ) - u))
        (fun _ _ ↦ Nat.zero_le _) ha_max)
    exact Nat.mul_pos hB_pos hsum_pos
  have hLHS_eq : loss * gain2 = ∑ α ∈ (univ : Finset (Fin m)).erase γ, ∑ b ∈ R α, ∑ a ∈ R γ,
      (#(B α) * #Bγ) * (guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ)) *
        guardedChoose (n - l) ((a : ℤ) - u)) := by
    dsimp only [loss, gain2]
    rw [sum_mul]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [mul_mul_mul_comm, sum_mul, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← mul_assoc, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    ring
  have hRHS_eq : gain * loss2 = ∑ α ∈ (univ : Finset (Fin m)).erase γ, ∑ b ∈ R α, ∑ a ∈ R γ,
      (#(B α) * #Bγ) * (guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1) *
        guardedChoose (n - l) ((a : ℤ) - u + 1)) := by
    rw [mul_comm gain loss2]
    dsimp only [loss2, gain]
    rw [sum_mul]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [mul_mul_mul_comm, sum_mul, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← mul_assoc, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    ring
  have hterm_le : ∀ α ∈ (univ : Finset (Fin m)).erase γ, ∀ b ∈ R α, ∀ a ∈ R γ,
      (#(B α) * #Bγ) * (guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ)) *
        guardedChoose (n - l) ((a : ℤ) - u)) ≤
      (#(B α) * #Bγ) * (guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ) + 1) *
        guardedChoose (n - l) ((a : ℤ) - u + 1)) := by
    intro α hα b hb a ha
    refine Nat.mul_le_mul_left _ (guardedChoose_mul_le_succ ?_)
    have hα_ne : α ≠ γ := (mem_erase.mp hα).1
    have hab : a + b ≤ n :=
      (Nat.add_le_add (le_max' (R γ) a ha) (le_max' (R α) b hb)).trans
        ((max'_add_max'_le_twoLargestMax hm hRne hα_ne.symm).trans hn_k)
    omega
  have hprod_le : loss * gain2 ≤ gain * loss2 := by
    rw [hLHS_eq, hRHS_eq]
    exact sum_le_sum fun α hα ↦ sum_le_sum fun b hb ↦ sum_le_sum fun a ha ↦ hterm_le α hα b hb a ha
  refine ⟨hgain_pos, hgain2_pos, hgain_le_loss, hloss2_le_gain2, hprod_le, fun hstrict ↦ ?_⟩
  rw [hLHS_eq, hRHS_eq]
  refine sum_lt_sum (fun α hα ↦ sum_le_sum fun b hb ↦ sum_le_sum fun a ha ↦ hterm_le α hα b hb a ha)
    ⟨α₀, mem_erase.mpr ⟨hα₀γ, mem_univ α₀⟩, ?_⟩
  refine sum_lt_sum (fun b hb ↦ sum_le_sum fun a ha ↦
      hterm_le α₀ (mem_erase.mpr ⟨hα₀γ, mem_univ α₀⟩) b hb a ha)
    ⟨(R α₀).max' (hRne α₀), hb_max, ?_⟩
  refine sum_lt_sum (fun a ha ↦
      hterm_le α₀ (mem_erase.mpr ⟨hα₀γ, mem_univ α₀⟩) _ hb_max a ha)
    ⟨(R γ).max' (hRne γ), ha_max, ?_⟩
  have hc_pos : 0 < #(B α₀) * #Bγ :=
    Nat.mul_pos (card_pos.mpr ⟨_, hφE⟩) (card_pos.mpr ⟨E, hE⟩)
  refine Nat.mul_lt_mul_of_pos_left (guardedChoose_mul_lt_succ ?_ ?_ ?_) hc_pos
  · omega
  · omega
  · have hsum_lt : (R γ).max' (hRne γ) + (R α₀).max' (hRne α₀) < n :=
      (max'_add_max'_le_twoLargestMax hm hRne hα₀γ.symm).trans_lt hstrict
    omega

/-- **Case 1 contradiction for `n > k₁ + k₂`**: when `(twoLargestMax m R).1 +
(twoLargestMax m R).2 < n`, no slicewise L-initial maximizer with `{0} ∈ 𝒢_γ` can have a
boundary generating set in `\overline{𝒢_γ}` of cardinality `1 < u < l`. -/
theorem case1_impossible_of_lt {m n l u : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_strict : (twoLargestMax m R).1 + (twoLargestMax m R).2 < n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hl_eq : l = univ.sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j))
    (hu1 : 1 < u) (hul : u < l) {γ : Fin m}
    (hB_ne : (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u).Nonempty)
    (h0_in_F : ∀ α : Fin m, α ≠ γ → ∀ F ∈ ℒ α, ⟨0, hn⟩ ∈ F)
    (h0_gen : {⟨0, hn⟩} ∈ generatingFamily n (R γ) (ℒ γ))
    (h0_in_gen : ∀ α : Fin m, α ≠ γ → ∀ E ∈ generatingFamily n (R α) (ℒ α), ⟨0, hn⟩ ∈ E) :
    False := by
  obtain ⟨_, _, h1, h2, _, hlt⟩ := case1_transfer_relations hm hn hRne hR hn_strict.le hmax hmono
    hlc hl_eq hu1 hul hB_ne h0_in_F h0_gen h0_in_gen
  have hmul : _ := Nat.mul_le_mul h1 h2
  have hstrict := hlt hn_strict
  omega

/-- **Case 1 contradiction for all `n ≥ k₁ + k₂` via `∑_{α ≠ γ}`-minimality**: if `ℒ` minimizes
`∑ α ∈ univ.erase γ, #(ℱ' α)` among all maximizers `ℱ'` with `c ≤ #(ℱ' γ)`, then no boundary
generating set in `\overline{𝒢_γ}` can have cardinality `1 < u < l`. -/
theorem case1_impossible_of_min_other_sum {m n l u c : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {R : Fin m → Finset ℕ} (hRne : ∀ j : Fin m, (R j).Nonempty)
    (hR : ∀ j : Fin m, R j ⊆ Icc 1 n)
    (hn_k : (twoLargestMax m R).1 + (twoLargestMax m R).2 ≤ n)
    {ℒ : Fin m → Finset (Finset (Fin n))} (hmax : IsMaxCrossIntersectingSum R ℒ)
    {γ : Fin m} (hc : c ≤ #(ℒ γ))
    (hmin : ∀ ℱ' : Fin m → Finset (Finset (Fin n)),
      IsMaxCrossIntersectingSum R ℱ' → c ≤ #(ℱ' γ) →
      ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ α) ≤
        ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℱ' α))
    (hmono : ∀ j : Fin m, IsMonotoneFamily n (R j) (ℒ j))
    (hlc : ∀ j : Fin m, IsLeftCompressed (ℒ j))
    (hl_eq : l = univ.sup fun j : Fin m ↦ familyExtent n (R j) (ℒ j))
    (hu1 : 1 < u) (hul : u < l)
    (hB_ne : (sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u).Nonempty)
    (h0_in_F : ∀ α : Fin m, α ≠ γ → ∀ F ∈ ℒ α, ⟨0, hn⟩ ∈ F)
    (h0_gen : {⟨0, hn⟩} ∈ generatingFamily n (R γ) (ℒ γ))
    (h0_in_gen : ∀ α : Fin m, α ≠ γ → ∀ E ∈ generatingFamily n (R α) (ℒ α), ⟨0, hn⟩ ∈ E) :
    False := by
  obtain ⟨hgain_pos, hgain2_pos, h1, h2, hprod_le, _⟩ := case1_transfer_relations hm hn hRne hR hn_k
    hmax hmono hlc hl_eq hu1 hul hB_ne h0_in_F h0_gen h0_in_gen
  have heq_gl :
      #(sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u) *
          ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u + 1) =
        ∑ α ∈ (univ : Finset (Fin m)).erase γ,
          #(sliceFamily (boundaryGeneratingFamily n (R α) (ℒ α) l) (l + 1 - u)) *
            ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ)) := by
    dsimp only at h1 h2 hprod_le
    refine le_antisymm h1 ?_
    by_contra! hlt
    have hmul₁ := Nat.mul_lt_mul_of_pos_right hlt hgain2_pos
    have hmul₂ := Nat.mul_le_mul_left
      (#(sliceFamily (boundaryGeneratingFamily n (R γ) (ℒ γ) l) u) *
        ∑ a ∈ R γ, guardedChoose (n - l) ((a : ℤ) - u + 1)) h2
    omega
  obtain ⟨h1_valid, h1_γ, h1_ne, h1_sum⟩ :=
    new_cross_inter1 hm hRne hR hn_k hmax hmono hlc hl_eq hu1 hul (γ := γ)
  have htilde_max : IsMaxCrossIntersectingSum R (tildeSeq l γ u R ℒ) := by
    refine isMaxCrossIntersectingSum_iff.mpr ⟨h1_valid, fun ℱ' hℱ' ↦ ?_⟩
    have hsum_eq : ∑ j : Fin m, #(tildeSeq l γ u R ℒ j) = ∑ j : Fin m, #(ℒ j) := by omega
    rw [hsum_eq]
    exact hmax.sum_le hℱ'
  have hc_tilde : c ≤ #(tildeSeq l γ u R ℒ γ) := by omega
  have hmin_tilde := hmin (tildeSeq l γ u R ℒ) htilde_max hc_tilde
  have hother_sum :
      ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(tildeSeq l γ u R ℒ α) +
          ∑ α ∈ (univ : Finset (Fin m)).erase γ,
            #(sliceFamily (boundaryGeneratingFamily n (R α) (ℒ α) l) (l + 1 - u)) *
              ∑ b ∈ R α, guardedChoose (n - l) ((b : ℤ) - ((l + 1 - u : ℕ) : ℤ)) =
        ∑ α ∈ (univ : Finset (Fin m)).erase γ, #(ℒ α) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun α hα ↦ ?_
    have h := h1_ne α (mem_erase.mp hα).1
    omega
  omega

end CaseOneElimination

end Papers.arxiv_2411_18426
end
