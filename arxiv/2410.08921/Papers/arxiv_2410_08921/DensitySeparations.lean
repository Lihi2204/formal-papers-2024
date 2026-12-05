module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Bjarne Schülke, Shuaichao Wang,
   Haotian Yang, Yixiao Zhang, "Separating hypergraph Turán densities", arXiv:2410.08921,
   https://arxiv.org/abs/2410.08921, DOI: https://doi.org/10.1112/blms.70195. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08921.SeparationCriterion
public import Papers.arxiv_2410_08921.UpperBoundK4
public import Papers.arxiv_2410_08921.ExtremalK53Density

/-!
# Strict Turán Density Separations for Cliques, Cliques Minus an Edge, and Daisies

This module derives the hypergraph Turán density separation theorems of Liu, Schülke, Wang, Yang,
and Zhang (*Separating hypergraph Turán densities*, `arXiv:2410.08921`) under standard Lean axioms,
combining the general separation criterion from
`Papers.arxiv_2410_08921.SeparationCriterion` with the `K_4^{(3)}` sum-of-squares upper bound
from `Papers.arxiv_2410_08921.UpperBoundK4` and the `K_5^{(3)-}` iterated blow-up lower bound
from `Papers.arxiv_2410_08921.ExtremalK53Density`:

1. **Cliques and cliques minus one edge**: strict Turán density separation
   `π(K_ℓ^{(k)}) < π(K_{ℓ+1}^{(k)})` (`singleTuranDensity_complete_lt_succ`),
   `π(K_ℓ^{(k)-}) < π(K_{ℓ+1}^{(k)-})` (`singleTuranDensity_completeMinusEdge_lt_succ`), and their
   conjunction (`gap_complete_and_completeMinusEdge`) for all `ℓ > k ≥ 3`.
2. **Cliques versus larger cliques minus one edge**: strict separation
   `π(K_ℓ^{(k)}) < π(K_{ℓ+1}^{(k)-})` for `3 ≤ k` and `k < ℓ ≤ 2 * k - 3`
   (`singleTuranDensity_complete_lt_completeMinusEdge_succ_of_le`), the `3`-uniform separation
   `π(K_4^{(3)}) < π(K_5^{(3)-})`
   (`singleTuranDensity_complete_three_four_lt_completeMinusEdge_three_five`), and the general
   uniformity separation `π(K_{k+1}^{(k)}) < π(K_{k+2}^{(k)-})` for all `k ≥ 3`
   (`singleTuranDensity_complete_succ_lt_completeMinusEdge_add_two`).
3. **Daisy hypergraphs**: exact balanced divisor product `∏_{i=0}^{k-1} ⌊(k + 1 + i) / k⌋ = 2`
   (`prod_add_div_succ_eq_two`) and strict separation `π(H_t^{(k)}) < π(H_{t+2}^{(k)})` for
   `2 ≤ k` and `1 ≤ t ≤ k - 1` (`singleTuranDensity_daisyHypergraph_lt_add_two`).
4. **Condition independence and intended-domain non-vacuity**: concrete hypergraph pairs showing
   that the numerical Turán condition and the partition-deletion condition of the general
   separation criterion are mutually independent (`daisy3_satisfies_cond1_not_cond2` and
   `clique3_satisfies_cond2_not_cond1`).

## Main declarations

- `Papers.arxiv_2410_08921.exists_embeds_deleteVertices_complete_succ`,
  `singleTuranDensity_complete_lt_succ`
- `Papers.arxiv_2410_08921.exists_embeds_deleteVertices_completeMinusEdge_succ`,
  `singleTuranDensity_completeMinusEdge_lt_succ`, `gap_complete_and_completeMinusEdge`
- `Papers.arxiv_2410_08921.exists_embeds_deleteVertices_completeMinusEdge_of_le`,
  `singleTuranDensity_complete_lt_completeMinusEdge_succ_of_le`
- `Papers.arxiv_2410_08921.singleTuranDensity_complete_three_four_lt_completeMinusEdge_three_five`
- `Papers.arxiv_2410_08921.singleTuranDensity_complete_succ_lt_completeMinusEdge_add_two`
- `Papers.arxiv_2410_08921.prod_add_div_succ_eq_two`,
  `singleTuranDensity_daisyHypergraph_lt_add_two`
- `Papers.arxiv_2410_08921.daisy3_satisfies_cond1_not_cond2`,
  `clique3_satisfies_cond2_not_cond1`,
  `nonvacuity_singleTuranDensity_lt_of_separation_cond1`,
  `nonvacuity_singleTuranDensity_lt_of_separation_cond2`,
  `nonvacuity_singleTuranDensity_complete_lt_completeMinusEdge_succ_of_le`

## Source correspondence

- `main.tex` (`arXiv:2410.08921`):
  - Theorem 1.1 (, lines 544–546, 719–728):
    `singleTuranDensity_complete_lt_succ`, `singleTuranDensity_completeMinusEdge_lt_succ`,
    `gap_complete_and_completeMinusEdge`.
  - Theorem 1.3 (, lines 560–562, 730–746, and Section 3):
    `singleTuranDensity_complete_three_four_lt_completeMinusEdge_three_five`,
    `singleTuranDensity_complete_succ_lt_completeMinusEdge_add_two`.
  - Corollary 1.6 (, lines 599–601, 750–753):
    `prod_add_div_succ_eq_two`, `singleTuranDensity_daisyHypergraph_lt_add_two`.
  - Section 4 concluding remarks (, lines 837–842):
    `singleTuranDensity_complete_lt_completeMinusEdge_succ_of_le`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2410_08921

/-! ### Partition and vertex-deletion helpers -/

section PartitionHelpers

private lemma complete_edges_nonempty {k ℓ : ℕ} (hkℓ : k ≤ ℓ) :
    (complete k (Fin ℓ)).edges.Nonempty :=
  ⟨canonicalEdge k ℓ, mem_edges_complete.mpr (card_canonicalEdge hkℓ)⟩

private lemma complete_embeds_succ {k ℓ : ℕ} :
    (complete k (Fin ℓ)).Embeds (complete k (Fin (ℓ + 1))) :=
  embeds_iff.mpr ⟨Fin.castSucc, isEmbed_iff.mpr
    ⟨Fin.castSucc_injective ℓ, isHom_complete_right_of_injective (Fin.castSucc_injective ℓ)⟩⟩

private lemma completeMinusEdge_edges_nonempty {k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k < ℓ) :
    (completeMinusEdge k ℓ).edges.Nonempty := by
  let e₁ : Finset (Fin ℓ) := univ.filter fun i : Fin ℓ ↦ 1 ≤ i.val ∧ i.val < k + 1
  have he₁_card : #e₁ = k := by
    have hbij : #e₁ = #(univ : Finset (Fin k)) := by
      refine card_bij (fun i hi ↦ ⟨i.val - 1, by have := (mem_filter.mp hi).2; omega⟩)
        (fun _ _ ↦ mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ hEq ↦ ?_)
        (fun j _ ↦ ⟨⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt j.isLt) hkℓ⟩,
          mem_filter.mpr ⟨mem_univ _, Nat.le_add_left 1 j.val, Nat.add_lt_add_right j.isLt 1⟩,
          Fin.ext (by simp)⟩)
      have h1 := (mem_filter.mp hi₁).2.1
      have h2 := (mem_filter.mp hi₂).2.1
      have hv := Fin.mk.inj hEq
      exact Fin.ext (by omega)
    rw [hbij, card_univ, Fintype.card_fin]
  have he₁_ne : e₁ ≠ canonicalEdge k ℓ := fun hEq ↦ by
    let z : Fin ℓ := ⟨0, by omega⟩
    have hz_can : z ∈ canonicalEdge k ℓ := mem_canonicalEdge_iff.mpr hk
    have hz_not : z ∉ e₁ := by simp [e₁, z]
    exact hz_not (hEq.symm ▸ hz_can)
  exact ⟨e₁, mem_edges_completeMinusEdge_iff.mpr ⟨he₁_card, he₁_ne⟩⟩

private lemma embeds_deleteVertices_empty {k : ℕ} {U V : Type*} [Fintype V] [DecidableEq V]
    {F' : UniformHypergraph k U} {F : UniformHypergraph k V} (h : F'.Embeds F) :
    F'.Embeds (deleteVertices F ∅) := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  exact embeds_deleteVertices_iff.mpr ⟨f, hf, fun u ↦ notMem_empty (f u)⟩

private lemma sdiff_eq_biUnion_erase {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {P : Fin k → Finset V} (hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint P)
    (hunion : univ.biUnion P = univ) (i₀ : Fin k) :
    univ \ P i₀ = (univ.erase i₀).biUnion P := by
  ext x
  simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, mem_erase, and_true]
  refine ⟨fun hx0 ↦ ?_, fun ⟨j, hne, hxj⟩ hx0 ↦
    disjoint_left.mp (hdisj (Set.mem_univ j) (Set.mem_univ i₀) hne) hxj hx0⟩
  have hxU : x ∈ univ.biUnion P := hunion.symm ▸ mem_univ x
  rcases mem_biUnion.mp hxU with ⟨j, _, hxj⟩
  exact ⟨j, fun hEq ↦ hx0 (hEq ▸ hxj), hxj⟩

private lemma card_sdiff_eq_sum_erase {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {P : Fin k → Finset V} (hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint P)
    (hunion : univ.biUnion P = univ) (i₀ : Fin k) :
    #(univ \ P i₀) = ∑ j ∈ univ.erase i₀, #(P j) := by
  rw [sdiff_eq_biUnion_erase hdisj hunion i₀]
  exact card_biUnion fun j₁ _ j₂ _ hne ↦ hdisj (Set.mem_univ j₁) (Set.mem_univ j₂) hne

private lemma card_eq_one_of_sum_eq_pred {k : ℕ} {V : Type*}
    {P : Fin k → Finset V} {i₀ : Fin k}
    (hpos : ∀ j ∈ univ.erase i₀, 1 ≤ #(P j))
    (hsum : ∑ j ∈ univ.erase i₀, #(P j) = k - 1) :
    ∀ j ∈ univ.erase i₀, #(P j) = 1 := by
  intro j₀ hj₀
  have hk2 : 2 ≤ k := by
    have hc := card_pos.mpr ⟨j₀, hj₀⟩
    rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin] at hc
    omega
  by_contra hne
  have hge2 : 2 ≤ #(P j₀) := by have := hpos j₀ hj₀; omega
  have hsplit := add_sum_erase (univ.erase i₀) (fun j ↦ #(P j)) hj₀
  have hrest : k - 2 ≤ ∑ j ∈ (univ.erase i₀).erase j₀, #(P j) := by
    calc k - 2 = #((univ.erase i₀).erase j₀) := by
          rw [card_erase_of_mem hj₀, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
          omega
      _ = ∑ _j ∈ (univ.erase i₀).erase j₀, 1 := by simp
      _ ≤ ∑ j ∈ (univ.erase i₀).erase j₀, #(P j) :=
          sum_le_sum fun j hj ↦ hpos j (mem_of_mem_erase hj)
  omega

private lemma exists_part_card_eq_one_of_sum_le {k : ℕ} {V : Type*}
    (hk : 3 ≤ k) {P : Fin k → Finset V} {i₀ : Fin k}
    (hpos : ∀ j ∈ univ.erase i₀, 1 ≤ #(P j))
    (hsum : ∑ j ∈ univ.erase i₀, #(P j) ≤ k) :
    ∃ j : Fin k, j ≠ i₀ ∧ #(P j) = 1 := by
  by_contra hnot
  push Not at hnot
  have hge2 : ∀ j ∈ univ.erase i₀, 2 ≤ #(P j) := fun j hj ↦ by
    have h1 := hpos j hj
    have hne := hnot j (mem_erase.mp hj).1
    omega
  have hlow : 2 * (k - 1) ≤ ∑ j ∈ univ.erase i₀, #(P j) := by
    calc 2 * (k - 1) = ∑ _j ∈ univ.erase i₀, 2 := by
          rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin,
            smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ univ.erase i₀, #(P j) := sum_le_sum hge2
  omega

private lemma powersetCard_sdiff_subset_singleton_canonicalEdge {k ℓ : ℕ}
    {P : Fin k → Finset (Fin (ℓ + 1))} {i₀ : Fin k}
    (hhit : ∀ e ∈ (completeMinusEdge k (ℓ + 1)).edges, (e ∩ P i₀).Nonempty) :
    (univ \ P i₀).powersetCard k ⊆ {canonicalEdge k (ℓ + 1)} := by
  intro e he
  rcases mem_powersetCard.mp he with ⟨he_sub, he_card⟩
  rw [mem_singleton]
  by_contra hne
  rcases hhit e (mem_edges_completeMinusEdge_iff.mpr ⟨he_card, hne⟩) with ⟨x, hx⟩
  exact (mem_sdiff.mp (he_sub (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2

private lemma card_le_of_powersetCard_subset_singleton {k : ℕ} {V : Type*}
    (hk : 1 ≤ k) {W e₀ : Finset V} (hsub : W.powersetCard k ⊆ {e₀}) :
    #W ≤ k := by
  classical
  by_contra hgt
  have hk1 : k + 1 ≤ #W := by omega
  rcases exists_subset_card_eq hk1 with ⟨T, hTW, hTcard⟩
  rcases one_lt_card.mp (by omega : 1 < #T) with ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩
  have hm₁ : T.erase v₁ ∈ W.powersetCard k := mem_powersetCard.mpr
    ⟨(erase_subset v₁ T).trans hTW, by rw [card_erase_of_mem hv₁, hTcard]; omega⟩
  have hm₂ : T.erase v₂ ∈ W.powersetCard k := mem_powersetCard.mpr
    ⟨(erase_subset v₂ T).trans hTW, by rw [card_erase_of_mem hv₂, hTcard]; omega⟩
  have hEq : T.erase v₁ = T.erase v₂ :=
    (mem_singleton.mp (hsub hm₁)).trans (mem_singleton.mp (hsub hm₂)).symm
  have hv₁_mem : v₁ ∈ T.erase v₂ := mem_erase.mpr ⟨hv₁₂, hv₁⟩
  exact notMem_erase v₁ T (hEq.symm ▸ hv₁_mem)

end PartitionHelpers

/-! ### Turán density separations for cliques and cliques minus one edge -/

section CliqueAndCliqueMinusEdgeGaps

/-- Partition-deletion property for consecutive complete hypergraphs: for `3 ≤ k`, every
`k`-partition `P` of `Fin (ℓ + 1)` whose first part intersects every edge of
`complete k (Fin (ℓ + 1))` admits `j ≠ 0` such that `complete k (Fin ℓ)` embeds into
`deleteVertices (complete k (Fin (ℓ + 1))) (P j)`. -/
theorem exists_embeds_deleteVertices_complete_succ {k ℓ : ℕ} (hk : 3 ≤ k)
    (P : Fin k → Finset (Fin (ℓ + 1)))
    (hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint P)
    (hunion : univ.biUnion P = univ)
    (hhit : ∀ e ∈ (complete k (Fin (ℓ + 1))).edges,
      (e ∩ P ⟨0, Nat.zero_lt_of_lt hk⟩).Nonempty) :
    ∃ j : Fin k, j ≠ ⟨0, Nat.zero_lt_of_lt hk⟩ ∧
      (complete k (Fin ℓ)).Embeds (deleteVertices (complete k (Fin (ℓ + 1))) (P j)) := by
  let i₀ : Fin k := ⟨0, Nat.zero_lt_of_lt hk⟩
  by_cases hemp : ∃ j : Fin k, j ≠ i₀ ∧ P j = ∅
  · rcases hemp with ⟨j, hj, hPj⟩
    exact ⟨j, hj, hPj ▸ embeds_deleteVertices_empty complete_embeds_succ⟩
  · push Not at hemp
    have hpos : ∀ j ∈ univ.erase i₀, 1 ≤ #(P j) := fun j hj ↦
      card_pos.mpr (hemp j (mem_erase.mp hj).1)
    have hW_lt : #(univ \ P i₀) < k := by
      by_contra hge
      have hW_ge : k ≤ #(univ \ P i₀) := Nat.le_of_not_lt hge
      rcases exists_subset_card_eq hW_ge with ⟨e, he_sub, he_card⟩
      rcases hhit e (mem_edges_complete.mpr he_card) with ⟨x, hx⟩
      exact (mem_sdiff.mp (he_sub (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
    have hsum_le : ∑ j ∈ univ.erase i₀, #(P j) ≤ k := by
      rw [← card_sdiff_eq_sum_erase hdisj hunion i₀]; omega
    rcases exists_part_card_eq_one_of_sum_le hk hpos hsum_le with ⟨j, hj, hPj1⟩
    refine ⟨j, hj, complete_embeds_deleteVertices_of_subset ?_ ?_⟩
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hPj1]; omega
    · intro e he
      exact mem_edges_complete.mpr (mem_powersetCard.mp he).2

/-- First clause of : for all `3 ≤ k` and `k < ℓ`, the
`k`-uniform complete hypergraphs satisfy `π(K_ℓ^{(k)}) < π(K_{ℓ+1}^{(k)})`. -/
theorem singleTuranDensity_complete_lt_succ {k ℓ : ℕ} (hk : 3 ≤ k) (hkℓ : k < ℓ) :
    singleTuranDensity (complete k (Fin ℓ)) <
      singleTuranDensity (complete k (Fin (ℓ + 1))) :=
  singleTuranDensity_lt_of_separation hk (by omega) (complete k (Fin (ℓ + 1)))
    (Fintype.card_fin _) (complete k (Fin ℓ)) complete_embeds_succ
    (Or.inr ⟨complete_edges_nonempty hkℓ.le, exists_embeds_deleteVertices_complete_succ hk⟩)

/-- Partition-deletion property for consecutive complete hypergraphs minus one edge: for `3 ≤ k`,
every `k`-partition `P` of `Fin (ℓ + 1)` whose first part intersects every edge of
`completeMinusEdge k (ℓ + 1)` admits `j ≠ 0` such that `completeMinusEdge k ℓ` embeds into
`deleteVertices (completeMinusEdge k (ℓ + 1)) (P j)`. -/
theorem exists_embeds_deleteVertices_completeMinusEdge_succ {k ℓ : ℕ}
    (hk : 3 ≤ k)
    (P : Fin k → Finset (Fin (ℓ + 1)))
    (hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint P)
    (hunion : univ.biUnion P = univ)
    (hhit : ∀ e ∈ (completeMinusEdge k (ℓ + 1)).edges,
      (e ∩ P ⟨0, Nat.zero_lt_of_lt hk⟩).Nonempty) :
    ∃ j : Fin k, j ≠ ⟨0, Nat.zero_lt_of_lt hk⟩ ∧
      (completeMinusEdge k ℓ).Embeds
        (deleteVertices (completeMinusEdge k (ℓ + 1)) (P j)) := by
  let i₀ : Fin k := ⟨0, Nat.zero_lt_of_lt hk⟩
  by_cases hemp : ∃ j : Fin k, j ≠ i₀ ∧ P j = ∅
  · rcases hemp with ⟨j, hj, hPj⟩
    exact ⟨j, hj, hPj ▸ embeds_deleteVertices_empty completeMinusEdge_embeds_succ⟩
  · push Not at hemp
    have hpos : ∀ j ∈ univ.erase i₀, 1 ≤ #(P j) := fun j hj ↦
      card_pos.mpr (hemp j (mem_erase.mp hj).1)
    have hW_le : #(univ \ P i₀) ≤ k :=
      card_le_of_powersetCard_subset_singleton (by omega)
        (powersetCard_sdiff_subset_singleton_canonicalEdge hhit)
    have hsum_le : ∑ j ∈ univ.erase i₀, #(P j) ≤ k := by
      rwa [← card_sdiff_eq_sum_erase hdisj hunion i₀]
    rcases exists_part_card_eq_one_of_sum_le hk hpos hsum_le with ⟨j, hj, hPj1⟩
    refine ⟨j, hj, completeMinusEdge_embeds_deleteVertices_of_miss_one ?_ ?_⟩
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hPj1]; omega
    · have hsub : (univ \ P j).powersetCard k \ (completeMinusEdge k (ℓ + 1)).edges ⊆
          {canonicalEdge k (ℓ + 1)} := by
        intro e he
        rcases mem_sdiff.mp he with ⟨heP, he_not⟩
        have he_card := (mem_powersetCard.mp heP).2
        rw [mem_singleton]
        by_contra hne
        exact he_not (mem_edges_completeMinusEdge_iff.mpr ⟨he_card, hne⟩)
      exact (card_le_card hsub).trans (by simp)

/-- Second clause of : for all `3 ≤ k` and `k < ℓ`, the
`k`-uniform complete hypergraphs minus one edge satisfy `π(K_ℓ^{(k)-}) < π(K_{ℓ+1}^{(k)-})`. -/
theorem singleTuranDensity_completeMinusEdge_lt_succ {k ℓ : ℕ} (hk : 3 ≤ k) (hkℓ : k < ℓ) :
    singleTuranDensity (completeMinusEdge k ℓ) <
      singleTuranDensity (completeMinusEdge k (ℓ + 1)) :=
  singleTuranDensity_lt_of_separation hk (by omega) (completeMinusEdge k (ℓ + 1))
    (Fintype.card_fin _) (completeMinusEdge k ℓ) completeMinusEdge_embeds_succ
    (Or.inr ⟨completeMinusEdge_edges_nonempty (by omega) hkℓ,
      exists_embeds_deleteVertices_completeMinusEdge_succ hk⟩)

/-- Combined strict Turán density separation for `k`-uniform
cliques and cliques minus one edge for all `3 ≤ k` and `k < ℓ`. -/
theorem gap_complete_and_completeMinusEdge {k ℓ : ℕ} (hk : 3 ≤ k) (hkℓ : k < ℓ) :
    singleTuranDensity (complete k (Fin ℓ)) <
      singleTuranDensity (complete k (Fin (ℓ + 1))) ∧
    singleTuranDensity (completeMinusEdge k ℓ) <
      singleTuranDensity (completeMinusEdge k (ℓ + 1)) :=
  ⟨singleTuranDensity_complete_lt_succ hk hkℓ,
   singleTuranDensity_completeMinusEdge_lt_succ hk hkℓ⟩

end CliqueAndCliqueMinusEdgeGaps

/-! ### Separating `K_ℓ^{(k)}` from `K_{ℓ+1}^{(k)-}` -/

section CliqueVsCliqueMinusEdge

private lemma complete_embeds_deleteVertices_completeMinusEdge_of_mem {k ℓ : ℕ}
    {S : Finset (Fin (ℓ + 1))} (hS : #S = 1) {x : Fin (ℓ + 1)}
    (hx0 : x ∈ canonicalEdge k (ℓ + 1)) (hxS : x ∈ S) :
    (complete k (Fin ℓ)).Embeds (deleteVertices (completeMinusEdge k (ℓ + 1)) S) := by
  refine complete_embeds_deleteVertices_of_subset ?_ ?_
  · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS]; omega
  · intro e he
    rcases mem_powersetCard.mp he with ⟨he_sub, he_card⟩
    refine mem_edges_completeMinusEdge_iff.mpr ⟨he_card, fun hEq ↦ ?_⟩
    exact (mem_sdiff.mp (he_sub (hEq ▸ hx0))).2 hxS

/-- Partition-deletion property separating `complete k (Fin ℓ)` from
`completeMinusEdge k (ℓ + 1)` whenever `3 ≤ k`, `k < ℓ`, and `ℓ ≤ 2 * k - 3`. -/
theorem exists_embeds_deleteVertices_completeMinusEdge_of_le {k ℓ : ℕ}
    (hk : 3 ≤ k) (hkℓ : k < ℓ) (hℓ : ℓ ≤ 2 * k - 3)
    (P : Fin k → Finset (Fin (ℓ + 1)))
    (hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint P)
    (hunion : univ.biUnion P = univ)
    (hhit : ∀ e ∈ (completeMinusEdge k (ℓ + 1)).edges,
      (e ∩ P ⟨0, Nat.zero_lt_of_lt hk⟩).Nonempty) :
    ∃ j : Fin k, j ≠ ⟨0, Nat.zero_lt_of_lt hk⟩ ∧
      (complete k (Fin ℓ)).Embeds
        (deleteVertices (completeMinusEdge k (ℓ + 1)) (P j)) := by
  let i₀ : Fin k := ⟨0, Nat.zero_lt_of_lt hk⟩
  let e₀ : Finset (Fin (ℓ + 1)) := canonicalEdge k (ℓ + 1)
  have he₀_card : #e₀ = k := card_canonicalEdge (by omega)
  by_cases hemp : ∃ j : Fin k, j ≠ i₀ ∧ P j = ∅
  · rcases hemp with ⟨j, hj, hPj⟩
    exact ⟨j, hj, hPj ▸ embeds_deleteVertices_empty
      (complete_embeds_completeMinusEdge_succ_of_pos (by omega))⟩
  · push Not at hemp
    have hpos : ∀ j ∈ univ.erase i₀, 1 ≤ #(P j) := fun j hj ↦
      card_pos.mpr (hemp j (mem_erase.mp hj).1)
    let W : Finset (Fin (ℓ + 1)) := univ \ P i₀
    have hW_pow : W.powersetCard k ⊆ {e₀} :=
      powersetCard_sdiff_subset_singleton_canonicalEdge hhit
    have hW_le : #W ≤ k := card_le_of_powersetCard_subset_singleton (by omega) hW_pow
    have hW_sum : #W = ∑ j ∈ univ.erase i₀, #(P j) :=
      card_sdiff_eq_sum_erase hdisj hunion i₀
    have hW_ge : k - 1 ≤ #W := by
      rw [hW_sum]
      calc k - 1 = ∑ _j ∈ univ.erase i₀, 1 := by
            rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
        _ ≤ ∑ j ∈ univ.erase i₀, #(P j) := sum_le_sum hpos
    rcases (by omega : #W = k - 1 ∨ #W = k) with hW_pred | hW_eq
    · have hall1 : ∀ j ∈ univ.erase i₀, #(P j) = 1 :=
        card_eq_one_of_sum_eq_pred hpos (hW_sum.symm.trans hW_pred)
      have hPi₀_lt : #(P i₀) < #e₀ := by
        have htot := card_sdiff_add_card_eq_card (subset_univ (P i₀))
        rw [card_univ, Fintype.card_fin] at htot
        change #W + #(P i₀) = ℓ + 1 at htot
        rw [he₀_card]
        omega
      have hnot_sub : ¬ (e₀ ⊆ P i₀) := fun hsub ↦
        (not_lt_of_ge (card_le_card hsub)) hPi₀_lt
      rcases not_subset.mp hnot_sub with ⟨x, hxe₀, hx_not⟩
      have hxW : x ∈ (univ.erase i₀).biUnion P := by
        rw [← sdiff_eq_biUnion_erase hdisj hunion i₀]
        exact mem_sdiff.mpr ⟨mem_univ x, hx_not⟩
      rcases mem_biUnion.mp hxW with ⟨j, hj_er, hxj⟩
      exact ⟨j, (mem_erase.mp hj_er).1,
        complete_embeds_deleteVertices_completeMinusEdge_of_mem (hall1 j hj_er) hxe₀ hxj⟩
    · have hW_eq_e₀ : W = e₀ :=
        mem_singleton.mp (hW_pow (mem_powersetCard.mpr ⟨Subset.rfl, hW_eq⟩))
      rcases exists_part_card_eq_one_of_sum_le hk hpos (hW_sum.symm.trans_le hW_le) with
        ⟨j, hj, hPj1⟩
      rcases card_pos.mp (by omega : 0 < #(P j)) with ⟨x, hxj⟩
      have hxW : x ∈ W := by
        change x ∈ univ \ P i₀
        rw [sdiff_eq_biUnion_erase hdisj hunion i₀]
        exact mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, hxj⟩
      have hxe₀ : x ∈ canonicalEdge k (ℓ + 1) := by
        change x ∈ e₀; rwa [← hW_eq_e₀]
      exact ⟨j, hj, complete_embeds_deleteVertices_completeMinusEdge_of_mem hPj1 hxe₀ hxj⟩

/-- For all `3 ≤ k`, `k < ℓ`, and `ℓ ≤ 2 * k - 3`, the Turán density of `K_ℓ^{(k)}` is strictly
less than the Turán density of `K_{ℓ+1}^{(k)-}`. -/
theorem singleTuranDensity_complete_lt_completeMinusEdge_succ_of_le {k ℓ : ℕ}
    (hk : 3 ≤ k) (hkℓ : k < ℓ) (hℓ : ℓ ≤ 2 * k - 3) :
    singleTuranDensity (complete k (Fin ℓ)) <
      singleTuranDensity (completeMinusEdge k (ℓ + 1)) :=
  singleTuranDensity_lt_of_separation hk (by omega) (completeMinusEdge k (ℓ + 1))
    (Fintype.card_fin _) (complete k (Fin ℓ))
    (complete_embeds_completeMinusEdge_succ_of_pos (by omega))
    (Or.inr ⟨complete_edges_nonempty hkℓ.le,
      exists_embeds_deleteVertices_completeMinusEdge_of_le hk hkℓ hℓ⟩)

/-- Strict Turán density separation `π(K_4^{(3)}) < π(K_5^{(3)-})` for `3`-uniform hypergraphs,
proved unconditionally under standard Lean axioms by combining the `5`-vertex sum-of-squares upper
bound `π(K_4^{(3)}) ≤ 3 / 5` with `(31097 + 277 * √277) / 59248 ≤ π(K_5^{(3)-})`. -/
theorem singleTuranDensity_complete_three_four_lt_completeMinusEdge_three_five :
    singleTuranDensity (complete 3 (Fin 4)) <
      singleTuranDensity (completeMinusEdge 3 5) :=
  singleTuranDensity_complete_three_four_lt.trans_le
    lower_bound_singleTuranDensity_completeMinusEdge_three_five

/-- Separation of `K_{k+1}^{(k)}` and `K_{k+2}^{(k)-}`: for every
uniformity `k ≥ 3`, `π(K_{k+1}^{(k)}) < π(K_{k+2}^{(k)-})`. -/
theorem singleTuranDensity_complete_succ_lt_completeMinusEdge_add_two {k : ℕ} (hk : 3 ≤ k) :
    singleTuranDensity (complete k (Fin (k + 1))) <
      singleTuranDensity (completeMinusEdge k (k + 2)) := by
  by_cases hk3 : k = 3
  · subst hk3
    exact singleTuranDensity_complete_three_four_lt_completeMinusEdge_three_five
  · exact singleTuranDensity_complete_lt_completeMinusEdge_succ_of_le hk (by omega) (by omega)

end CliqueVsCliqueMinusEdge

/-! ### Turán density separations for daisy hypergraphs -/

section DaisySeparations

/-- For every `1 ≤ k`, the balanced divisor product `∏_{i=0}^{k-1} ⌊(k + 1 + i) / k⌋` equals `2`. -/
theorem prod_add_div_succ_eq_two {k : ℕ} (hk : 1 ≤ k) :
    (∏ i ∈ range k, (k + 1 + i) / k) = 2 := by
  rw [congrArg range (Nat.sub_add_cancel hk).symm, prod_range_succ]
  have hinit : ∀ i ∈ range (k - 1), (k + 1 + i) / k = 1 := fun i hi ↦ by
    have hi_lt := mem_range.mp hi
    have hrew : k + 1 + i = (1 + i) + 1 * k := by omega
    rw [hrew, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]
  have hlast : (k + 1 + (k - 1)) / k = 2 := by
    rw [show k + 1 + (k - 1) = 2 * k by omega, Nat.mul_div_cancel _ hk]
  rw [prod_congr rfl hinit, prod_const_one, one_mul, hlast]

/-- Daisy separation: for every `2 ≤ k` and `1 ≤ t ≤ k - 1`,
the `k`-uniform daisy hypergraphs on `k + 1` vertices satisfy `π(H_t^{(k)}) < π(H_{t+2}^{(k)})`. -/
theorem singleTuranDensity_daisyHypergraph_lt_add_two {k t : ℕ}
    (hk : 2 ≤ k) (ht1 : 1 ≤ t) (ht : t ≤ k - 1) :
    singleTuranDensity (daisyHypergraph k t) <
      singleTuranDensity (daisyHypergraph k (t + 2)) := by
  refine singleTuranDensity_lt_of_separation_of_two_le hk (Nat.lt_succ_self k)
    (daisyHypergraph k (t + 2)) (Fintype.card_fin _) (daisyHypergraph k t)
    (daisyHypergraph_embeds_of_le (by omega)) (Or.inl ?_)
  rw [singleTuranNumber_daisyHypergraph ht1 (by omega), prod_add_div_succ_eq_two (by omega),
    card_edges_daisyHypergraph (by omega)]
  omega

end DaisySeparations

/-! ### Intended-domain non-vacuity and mutual independence of separation conditions -/

section ConditionIndependenceWitnesses

/-- Concrete `7`-edge `K_4^{(3)}`-free `3`-uniform Turán hypergraph on `Fin 5` witnessing
`7 ≤ ex(5, K_4^{(3)})`. -/
private def turanK43Five : UniformHypergraph 3 (Fin 5) where
  edges := {
    ({0, 2, 4} : Finset (Fin 5)), {0, 3, 4}, {1, 2, 4}, {1, 3, 4},
    {0, 1, 2}, {0, 1, 3}, {2, 3, 4}
  }
  edge_card := by decide

private lemma turanK43Five_card_edges : #turanK43Five.edges = 7 := by decide

private lemma turanK43Five_every_four_misses_triple :
    ∀ S ∈ (univ : Finset (Fin 5)).powersetCard 4,
      ¬ (S.powersetCard 3 ⊆ turanK43Five.edges) := by
  decide

private lemma not_embeds_complete_four_turanK43Five :
    ¬ (complete 3 (Fin 4)).Embeds turanK43Five := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let S : Finset (Fin 5) := univ.image f
  have hS_mem : S ∈ (univ : Finset (Fin 5)).powersetCard 4 := mem_powersetCard.mpr
    ⟨subset_univ S, by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]⟩
  refine turanK43Five_every_four_misses_triple S hS_mem fun T hT ↦ ?_
  rcases mem_powersetCard.mp hT with ⟨hTS, hT3⟩
  let e : Finset (Fin 4) := univ.filter fun i ↦ f i ∈ T
  have he_img : e.image f = T := by
    ext v
    simp only [e, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hvT ↦ ?_⟩
    rcases mem_image.mp (hTS hvT) with ⟨i, _, hi⟩
    exact ⟨i, hi ▸ hvT, hi⟩
  have he_card : #e = 3 := by
    rw [← card_image_of_injective e hfinj, he_img, hT3]
  rw [← he_img]
  exact (isHom_iff.mp hfhom) e (mem_edges_complete.mpr he_card)

/-- The `3`-uniform daisy pair `(H_2^{(3)}, H_4^{(3)})` on `m = 4` vertices satisfies all standing
hypotheses and the numerical Turán condition of `singleTuranDensity_lt_of_separation`, while
failing the partition-deletion condition. -/
theorem daisy3_satisfies_cond1_not_cond2 :
    (daisyHypergraph 3 2).edges.Nonempty ∧
    (daisyHypergraph 3 2).Embeds (daisyHypergraph 3 4) ∧
    singleTuranNumber (daisyHypergraph 3 2) 4 + (∏ i ∈ range 3, (4 + i) / 3) <
      #(daisyHypergraph 3 4).edges ∧
    ¬ (∀ P : Fin 3 → Finset (Fin 4),
        (Set.univ : Set (Fin 3)).PairwiseDisjoint P →
        univ.biUnion P = univ →
        (∀ e ∈ (daisyHypergraph 3 4).edges, (e ∩ P 0).Nonempty) →
        ∃ j : Fin 3, j ≠ 0 ∧
          (daisyHypergraph 3 2).Embeds (deleteVertices (daisyHypergraph 3 4) (P j))) := by
  refine ⟨card_pos.mp (by rw [card_edges_daisyHypergraph (by omega)]; omega),
    daisyHypergraph_embeds_of_le (by omega), ?_, ?_⟩
  · rw [singleTuranNumber_daisyHypergraph (k := 3) (t := 2) (by omega) (by omega),
      prod_add_div_succ_eq_two (k := 3) (by omega),
      card_edges_daisyHypergraph (k := 3) (t := 4) (by omega)]
    omega
  · intro hcond2
    let P : Fin 3 → Finset (Fin 4) := ![{0, 1}, {2}, {3}]
    have hdisj : (Set.univ : Set (Fin 3)).PairwiseDisjoint P := by
      intro i _ j _ hne
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · change Disjoint ({0, 1} : Finset (Fin 4)) {2}; decide
      · change Disjoint ({0, 1} : Finset (Fin 4)) {3}; decide
      · change Disjoint ({2} : Finset (Fin 4)) {0, 1}; decide
      · exact absurd rfl hne
      · change Disjoint ({2} : Finset (Fin 4)) {3}; decide
      · change Disjoint ({3} : Finset (Fin 4)) {0, 1}; decide
      · change Disjoint ({3} : Finset (Fin 4)) {2}; decide
      · exact absurd rfl hne
    have hunion : univ.biUnion P = univ := by decide
    have hhit : ∀ e ∈ (daisyHypergraph 3 4).edges, (e ∩ P 0).Nonempty := fun e he ↦ by
      have he3 := (daisyHypergraph 3 4).edge_card e he
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub : e ⊆ ({2, 3} : Finset (Fin 4)) := fun x hx ↦ by
        have hx0 : x ∉ P 0 := fun hxP ↦ notMem_empty x (hemp ▸ mem_inter.mpr ⟨hx, hxP⟩)
        fin_cases x
        · exact absurd (by decide : (0 : Fin 4) ∈ P 0) hx0
        · exact absurd (by decide : (1 : Fin 4) ∈ P 0) hx0
        · decide
        · decide
      have hle := card_le_card hsub
      have h23 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
      omega
    rcases hcond2 P hdisj hunion hhit with ⟨j, hj0, hemb⟩
    rcases embeds_deleteVertices_iff.mp hemb with ⟨f, hf, havoid⟩
    have hfinj : Function.Injective f := (isEmbed_iff.mp hf).1
    have himg_sub : univ.image f ⊆ univ \ P j := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨u, _, rfl⟩
      exact mem_sdiff.mpr ⟨mem_univ _, havoid u⟩
    have hle := card_le_card himg_sub
    rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin] at hle
    have hPj_card : #(univ \ P j) = 3 := by
      fin_cases j
      · exact absurd rfl hj0
      · decide
      · decide
    omega

/-- The `3`-uniform clique pair `(K_4^{(3)}, K_5^{(3)})` on `m = 5` vertices satisfies all
standing hypotheses and the partition-deletion condition of `singleTuranDensity_lt_of_separation`,
while failing the numerical Turán condition. -/
theorem clique3_satisfies_cond2_not_cond1 :
    (complete 3 (Fin 4)).edges.Nonempty ∧
    (complete 3 (Fin 4)).Embeds (complete 3 (Fin 5)) ∧
    (∀ P : Fin 3 → Finset (Fin 5),
      (Set.univ : Set (Fin 3)).PairwiseDisjoint P →
      univ.biUnion P = univ →
      (∀ e ∈ (complete 3 (Fin 5)).edges, (e ∩ P 0).Nonempty) →
      ∃ j : Fin 3, j ≠ 0 ∧
        (complete 3 (Fin 4)).Embeds (deleteVertices (complete 3 (Fin 5)) (P j))) ∧
    ¬ (singleTuranNumber (complete 3 (Fin 4)) 5 + (∏ i ∈ range 3, (5 + i) / 3) <
        #(complete 3 (Fin 5)).edges) := by
  refine ⟨complete_edges_nonempty (by omega), complete_embeds_succ,
    fun P hdisj hunion hhit ↦
      exists_embeds_deleteVertices_complete_succ (k := 3) (ℓ := 4) (by omega) P hdisj hunion hhit,
    ?_⟩
  have hex_ge : 7 ≤ singleTuranNumber (complete 3 (Fin 4)) 5 := by
    have hle := card_edges_le_singleTuranNumber not_embeds_complete_four_turanK43Five
    rwa [turanK43Five_card_edges] at hle
  have hprod : (∏ i ∈ range 3, (5 + i) / 3) = 4 := by decide
  have hcard : #(complete 3 (Fin 5)).edges = 10 := by
    rw [card_edges_complete, Fintype.card_fin]; decide
  omega

/-- Concrete joint-hypothesis non-vacuity witness for Condition (1) of
`singleTuranDensity_lt_of_separation`: `F' = daisyHypergraph 3 2` and `F = daisyHypergraph 3 4` on
`m = 4 > k = 3` satisfy all hypotheses and `π(H_2^{(3)}) < π(H_4^{(3)})`. -/
theorem nonvacuity_singleTuranDensity_lt_of_separation_cond1 :
    (daisyHypergraph 3 2).Embeds (daisyHypergraph 3 4) ∧
    singleTuranNumber (daisyHypergraph 3 2) 4 + (∏ i ∈ range 3, (4 + i) / 3) <
      #(daisyHypergraph 3 4).edges ∧
    singleTuranDensity (daisyHypergraph 3 2) < singleTuranDensity (daisyHypergraph 3 4) := by
  rcases daisy3_satisfies_cond1_not_cond2 with ⟨_, hsub, hcond1, _⟩
  exact ⟨hsub, hcond1,
    singleTuranDensity_daisyHypergraph_lt_add_two (k := 3) (t := 2)
      (by omega) (by omega) (by omega)⟩

/-- Concrete joint-hypothesis non-vacuity witness for Condition (2) of
`singleTuranDensity_lt_of_separation`: `F' = complete 3 (Fin 4)` and `F = complete 3 (Fin 5)` on
`m = 5 > k = 3` satisfy all hypotheses and `π(K_4^{(3)}) < π(K_5^{(3)})`. -/
theorem nonvacuity_singleTuranDensity_lt_of_separation_cond2 :
    (complete 3 (Fin 4)).edges.Nonempty ∧
    (complete 3 (Fin 4)).Embeds (complete 3 (Fin 5)) ∧
    (∀ P : Fin 3 → Finset (Fin 5),
      (Set.univ : Set (Fin 3)).PairwiseDisjoint P →
      univ.biUnion P = univ →
      (∀ e ∈ (complete 3 (Fin 5)).edges, (e ∩ P 0).Nonempty) →
      ∃ j : Fin 3, j ≠ 0 ∧
        (complete 3 (Fin 4)).Embeds (deleteVertices (complete 3 (Fin 5)) (P j))) ∧
    singleTuranDensity (complete 3 (Fin 4)) < singleTuranDensity (complete 3 (Fin 5)) := by
  rcases clique3_satisfies_cond2_not_cond1 with ⟨hne, hsub, hcond2, _⟩
  exact ⟨hne, hsub, hcond2,
    singleTuranDensity_complete_lt_succ (k := 3) (ℓ := 4) (by omega) (by omega)⟩

/-- Concrete joint-hypothesis non-vacuity witness for
`singleTuranDensity_complete_lt_completeMinusEdge_succ_of_le` at `k = 4, ℓ = 5`:
`3 ≤ 4 ∧ 4 < 5 ∧ 5 ≤ 2 * 4 - 3` and `π(K_5^{(4)}) < π(K_6^{(4)-})`. -/
theorem nonvacuity_singleTuranDensity_complete_lt_completeMinusEdge_succ_of_le :
    (3 ≤ 4 ∧ 4 < 5 ∧ 5 ≤ 2 * 4 - 3) ∧
    singleTuranDensity (complete 4 (Fin 5)) < singleTuranDensity (completeMinusEdge 4 6) :=
  ⟨⟨by omega, by omega, by omega⟩,
   singleTuranDensity_complete_lt_completeMinusEdge_succ_of_le (by omega) (by omega) (by omega)⟩

end ConditionIndependenceWitnesses

end Papers.arxiv_2410_08921
