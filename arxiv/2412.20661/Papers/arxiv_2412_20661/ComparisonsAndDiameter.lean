module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sawyer Jack Robertson, "A Comparative Study of Curvature on Trees", arXiv:2412.20661
(source file version_2_rev2.tex, 2025-10-31), https://arxiv.org/abs/2412.20661. Original paper
copyright (c) 2025 Sawyer Jack Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2412_20661.Defs

import Papers.arxiv_2412_20661.DistanceAndSteinerberger
import Papers.arxiv_2412_20661.TransportationCurvature

/-!
# Curvature Comparisons, Reverse Bonnet–Myers, and Degree-Diameter Bound on Trees

This module establishes the comparative relationships between combinatorial Ollivier–Ricci,
Lin–Lu–Yau, and Steinerberger curvatures on finite trees, proves an operator-norm Reverse
Bonnet–Myers inequality for connected graphs whose distance matrix linear system admits a solution,
and deduces the degree-diameter bound on finite trees together with concrete non-vacuity and
extremal sharpness witnesses.

## Main declarations

- **Adjacent curvature comparison identity**:
  `Papers.arxiv_2412_20661.IsTree.ollivierRicci_eq_linLuYau_and_steinerberger`,
  `Papers.arxiv_2412_20661.IsTree.ollivierRicci_eq_linLuYau_and_steinerberger_of_half_le`.
- **Non-leaf and leaf curvature comparison inequalities**:
  `Papers.arxiv_2412_20661.IsTree.four_le_card_of_adj_of_not_isLeafEdge`,
  `Papers.arxiv_2412_20661.IsTree.curvature_comparison_of_not_isLeafEdge`,
  `Papers.arxiv_2412_20661.IsTree.curvature_comparison_of_isLeaf_sharp`,
  `Papers.arxiv_2412_20661.IsTree.curvature_comparison_of_isLeaf`,
  `Papers.arxiv_2412_20661.IsTree.curvature_comparison_of_isLeaf_of_half_le`.
- **Reverse Bonnet–Myers inequality**:
  `Papers.arxiv_2412_20661.Connected.diam_pos_of_distanceMatrix_mulVec`,
  `Papers.arxiv_2412_20661.Connected.abs_distanceMatrix_mulVec_le_diam_mul_sum_abs`,
  `Papers.arxiv_2412_20661.Connected.card_le_diam_mul_sum_abs_of_distanceMatrix_mulVec`,
  `Papers.arxiv_2412_20661.Connected.card_div_diam_le_sum_abs_of_distanceMatrix_mulVec`,
  `Papers.arxiv_2412_20661.IsTree.card_div_diam_le_sum_abs_steinerbergerCurvature`.
- **Degree-diameter bound on trees**:
  `Papers.arxiv_2412_20661.IsTree.sum_two_sub_degree_eq`,
  `Papers.arxiv_2412_20661.IsTree.two_le_sum_abs_two_sub_degree`,
  `Papers.arxiv_2412_20661.IsTree.degree_diameter_bound`.
- **Non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2412_20661.diam_doubleStar_two_two`,
  `Papers.arxiv_2412_20661.doubleStar_two_two_central_comparison`,
  `Papers.arxiv_2412_20661.doubleStar_two_two_leaf_comparison`,
  `Papers.arxiv_2412_20661.doubleStar_two_two_degree_diameter`,
  `Papers.arxiv_2412_20661.pathGraph_three_leaf_comparison_sharp`,
  `Papers.arxiv_2412_20661.degree_diameter_bound_pathGraph`,
  `Papers.arxiv_2412_20661.degree_diameter_bound_starGraph`.

## Source correspondence

Corresponds to Sections 1 and 5 (`\label{sec:comparisons-proof}`) of
`version_2_rev2.tex` (arXiv:2412.20661):
- `\label{thm:comparison-1}` and `\label{eq:comparison-1}`:
  `IsTree.ollivierRicci_eq_linLuYau_and_steinerberger` and
  `IsTree.ollivierRicci_eq_linLuYau_and_steinerberger_of_half_le`.
- `\label{thm:comparison}` (i): `IsTree.curvature_comparison_of_not_isLeafEdge`.
- `\label{thm:comparison}` (ii): `IsTree.curvature_comparison_of_isLeaf`,
  `IsTree.curvature_comparison_of_isLeaf_of_half_le`, and the sharpened upper bound
  `IsTree.curvature_comparison_of_isLeaf_sharp`.
- `\label{thm:reverse-bm}` and `\label{eq:reverse-bm-eq}`:
  `Connected.abs_distanceMatrix_mulVec_le_diam_mul_sum_abs`,
  `Connected.card_le_diam_mul_sum_abs_of_distanceMatrix_mulVec`, and
  `Connected.card_div_diam_le_sum_abs_of_distanceMatrix_mulVec`.
- `\label{thm:degree-diameter}` and extremal path/star remark:
  `IsTree.degree_diameter_bound`, `degree_diameter_bound_pathGraph`, and
  `degree_diameter_bound_starGraph`.

-/

@[expose] public section

open scoped Matrix
open SimpleGraph

namespace Papers.arxiv_2412_20661

/-! ### 1. Curvature Comparison Identity on Adjacent Tree Edges -/

section ComparisonIdentity

variable {V : Type*}

private lemma two_le_card_of_adj {G : SimpleGraph V} [Fintype V] {i j : V} (hij : G.Adj i j) :
    2 ≤ Fintype.card V :=
  Fintype.one_lt_card_iff.mpr ⟨i, j, G.ne_of_adj hij⟩

private lemma degree_pos_of_adj {G : SimpleGraph V} {i j : V} [Fintype (G.neighborSet i)]
    (hij : G.Adj i j) : 0 < G.degree i := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨j, (G.mem_neighborFinset i j).mpr hij⟩

private lemma degree_inv_add_degree_inv_le_of_half_le {G : SimpleGraph V} [G.LocallyFinite]
    {i j : V} (hij : G.Adj i j) {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    (G.degree i : ℝ)⁻¹ + (G.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹ := by
  have hdi : (1 : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast degree_pos_of_adj hij
  have hdj : (1 : ℝ) ≤ (G.degree j : ℝ) := by exact_mod_cast degree_pos_of_adj hij.symm
  have hinv_i : (G.degree i : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdi
  have hinv_j : (G.degree j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdj
  have h2 : (2 : ℝ) ≤ (1 - α)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (sub_pos.mpr hα1)]
    linarith
  linarith

/-- **Comparison identity on adjacent tree edges**: for an edge `T.Adj i j` of a combinatorial
finite tree `T` with at least `2` vertices and `α ∈ [0, 1)` satisfying
`(T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹`, the Ollivier–Ricci, Lin–Lu–Yau, and
Steinerberger curvatures satisfy
`κ^{or,α}_{ij} = (1 - α) * κ^{lly}_{ij} = (1 - α) * ((n - 1) / n) * (κ^s_i / d(i) + κ^s_j / d(j))`.
-/
theorem IsTree.ollivierRicci_eq_linLuYau_and_steinerberger [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {i j : V} (hij : T.Adj i j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hthresh : (T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹) :
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j =
      (1 - α) * linLuYauWeighted T (fun _ _ ↦ 1) i j ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j =
      (1 - α) * (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) *
        (steinerbergerCurvature T i / (T.degree i : ℝ) +
          steinerbergerCurvature T j / (T.degree j : ℝ)) := by
  have horc := IsTree.ollivierRicci_combinatorial_of_adj_of_le hT hα0 hα1 hij hthresh
  have hlly := IsTree.linLuYau_combinatorial_eq hT (T.ne_of_adj hij)
  rw [T.dist_eq_one_iff_adj.mpr hij, Nat.cast_one, div_one] at hlly
  have hsi := IsTree.steinerbergerCurvature_eq hT hcard i
  have hsj := IsTree.steinerbergerCurvature_eq hT hcard j
  have hdi_ne : (T.degree i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (degree_pos_of_adj hij)).ne'
  have hdj_ne : (T.degree j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (degree_pos_of_adj hij.symm)).ne'
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  refine ⟨?_, ?_⟩
  · rw [horc, hlly]
    ring
  · rw [horc, hsi, hsj]
    field_simp [hdi_ne, hdj_ne, hn_pos.ne', hn1_ne]
    ring

/-- **Comparison identity on adjacent tree edges (`α ≥ 1 / 2` case)**: for an edge `T.Adj i j` of
a combinatorial finite tree `T` with at least `2` vertices and `1 / 2 ≤ α < 1`, the threshold
condition holds automatically and the Ollivier–Ricci, Lin–Lu–Yau, and Steinerberger curvatures
satisfy the exact comparison identities. -/
theorem IsTree.ollivierRicci_eq_linLuYau_and_steinerberger_of_half_le [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V)
    {i j : V} (hij : T.Adj i j) {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j =
      (1 - α) * linLuYauWeighted T (fun _ _ ↦ 1) i j ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j =
      (1 - α) * (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) *
        (steinerbergerCurvature T i / (T.degree i : ℝ) +
          steinerbergerCurvature T j / (T.degree j : ℝ)) :=
  IsTree.ollivierRicci_eq_linLuYau_and_steinerberger hT hcard hij (by linarith) hα1
    (degree_inv_add_degree_inv_le_of_half_le hij hα_half hα1)

end ComparisonIdentity

/-! ### 2. Non-Leaf and Leaf Curvature Comparison Inequalities -/

section ComparisonInequalities

variable {V : Type*}

/-- Any finite tree containing a non-leaf edge has at least `4` vertices. -/
theorem IsTree.four_le_card_of_adj_of_not_isLeafEdge [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {i j : V} (hij : T.Adj i j)
    (hnleaf : ¬ IsLeafEdge T i j) : 4 ≤ Fintype.card V := by
  classical
  obtain ⟨hdi, hdj⟩ := Connected.two_le_degree_of_adj_of_not_isLeafEdge hT.connected hij hnleaf
  have hi_erase : 1 ≤ ((T.neighborFinset i).erase j).card := by
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset i j).mpr hij),
      T.card_neighborFinset_eq_degree]
    omega
  have hj_erase : 1 ≤ ((T.neighborFinset j).erase i).card := by
    rw [Finset.card_erase_of_mem ((T.mem_neighborFinset j i).mpr hij.symm),
      T.card_neighborFinset_eq_degree]
    omega
  obtain ⟨i', hi'⟩ := Finset.card_pos.mp hi_erase
  obtain ⟨j', hj'⟩ := Finset.card_pos.mp hj_erase
  obtain ⟨hi'j, hi'_adj⟩ := Finset.mem_erase.mp hi'
  obtain ⟨hj'i, hj'_adj⟩ := Finset.mem_erase.mp hj'
  rw [T.mem_neighborFinset] at hi'_adj hj'_adj
  have hij_ne : i ≠ j := T.ne_of_adj hij
  have hi'i_ne : i' ≠ i := (T.ne_of_adj hi'_adj).symm
  have hj'j_ne : j' ≠ j := (T.ne_of_adj hj'_adj).symm
  have hi'j'_ne : i' ≠ j' := by
    rintro rfl
    exact hT.isAcyclic.cliqueFree_three {i, j, i'}
      (is3Clique_triple_iff.mpr ⟨hij, hi'_adj, hj'_adj⟩)
  have hsub : ({i, i', j, j'} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hcard4 : ({i, i', j, j'} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hj'j_ne.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hi'j, hi'j'_ne⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hi'i_ne.symm, hij_ne, hj'i.symm⟩
  simpa [hcard4] using Finset.card_le_card hsub

private lemma steinerberger_sub_half_lt_linLuYau [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) {x y : V}
    (hx : 2 ≤ T.degree x) (hy : 2 ≤ T.degree y) :
    4 / (T.degree x : ℝ) * (steinerbergerCurvature T x - 1 / 2) <
      2 * ((T.degree x : ℝ)⁻¹ + (T.degree y : ℝ)⁻¹ - 1) := by
  have hdx : (2 : ℝ) ≤ (T.degree x : ℝ) := by exact_mod_cast hx
  have hdy : (2 : ℝ) ≤ (T.degree y : ℝ) := by exact_mod_cast hy
  have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hdx_pos : (0 : ℝ) < (T.degree x : ℝ) := by linarith
  have hdy_pos : (0 : ℝ) < (T.degree y : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  rw [IsTree.steinerbergerCurvature_eq hT hcard x]
  have hratio : 1 ≤ (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
    rw [one_le_div hn1_pos]
    linarith
  have hnonpos : 2 - (T.degree x : ℝ) ≤ 0 := by linarith
  have hmul_le : 2 * (2 - (T.degree x : ℝ)) ≥
      4 * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) * (2 - (T.degree x : ℝ))) := by
    have h4 : (2 : ℝ) ≤ 4 * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) := by linarith
    have := mul_le_mul_of_nonpos_right h4 hnonpos
    linarith
  have hstep1 : 4 / (T.degree x : ℝ) *
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) * (2 - (T.degree x : ℝ)) - 1 / 2) ≤
      2 * ((T.degree x : ℝ)⁻¹ - 1) := by
    have hdiff : 2 * ((T.degree x : ℝ)⁻¹ - 1) -
        4 / (T.degree x : ℝ) *
          ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) * (2 - (T.degree x : ℝ)) - 1 / 2) =
        (2 * (2 - (T.degree x : ℝ)) -
          4 * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) * (2 - (T.degree x : ℝ)))) /
          (T.degree x : ℝ) := by
      field_simp [hdx_pos.ne']
      ring
    have hnum : 0 ≤ 2 * (2 - (T.degree x : ℝ)) -
        4 * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) * (2 - (T.degree x : ℝ))) := by
      linarith
    have hdiv := div_nonneg hnum hdx_pos.le
    linarith
  have hstep2 : 2 * ((T.degree x : ℝ)⁻¹ - 1) <
      2 * ((T.degree x : ℝ)⁻¹ + (T.degree y : ℝ)⁻¹ - 1) := by
    have hinv_pos : 0 < (T.degree y : ℝ)⁻¹ := inv_pos.mpr hdy_pos
    linarith
  exact hstep1.trans_lt hstep2

/-- **Comparison inequalities on non-leaf tree edges**: if `T.Adj i j` is a non-leaf edge in a
combinatorial finite tree `T` and `α ∈ [0, 1)`, then
`0 ≥ κ^{or,α}_{ij} ≥ κ^{lly}_{ij} > max_{x ∈ {i, j}} (4 / d(x)) * (κ^s_x - 1 / 2)`. -/
theorem IsTree.curvature_comparison_of_not_isLeafEdge [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {i j : V} (hij : T.Adj i j) (hnleaf : ¬ IsLeafEdge T i j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j ≤ 0 ∧
    linLuYauWeighted T (fun _ _ ↦ 1) i j ≤ ollivierRicciWeighted T (fun _ _ ↦ 1) α i j ∧
    max (4 / (T.degree i : ℝ) * (steinerbergerCurvature T i - 1 / 2))
        (4 / (T.degree j : ℝ) * (steinerbergerCurvature T j - 1 / 2)) <
      linLuYauWeighted T (fun _ _ ↦ 1) i j := by
  obtain ⟨hdi, hdj⟩ := Connected.two_le_degree_of_adj_of_not_isLeafEdge hT.connected hij hnleaf
  have hcard : 2 ≤ Fintype.card V := two_le_card_of_adj hij
  have hdi_real : (2 : ℝ) ≤ (T.degree i : ℝ) := by exact_mod_cast hdi
  have hdj_real : (2 : ℝ) ≤ (T.degree j : ℝ) := by exact_mod_cast hdj
  have hinv_i : (T.degree i : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hinv_j : (T.degree j : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1_le_inv : 1 ≤ (1 - α)⁻¹ := by
    rw [one_le_inv₀ h1α_pos]
    linarith
  have hthresh : (T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹ := by linarith
  have horc := IsTree.ollivierRicci_combinatorial_of_adj_of_le hT hα0 hα1 hij hthresh
  have hlly := IsTree.linLuYau_combinatorial_eq hT (T.ne_of_adj hij)
  rw [T.dist_eq_one_iff_adj.mpr hij, Nat.cast_one, div_one] at hlly
  have hnonpos : (T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1 ≤ 0 := by linarith
  have hbound_i := steinerberger_sub_half_lt_linLuYau hT hcard hdi hdj
  have hbound_j := steinerberger_sub_half_lt_linLuYau hT hcard hdj hdi
  rw [add_comm ((T.degree j : ℝ)⁻¹) ((T.degree i : ℝ)⁻¹)] at hbound_j
  refine ⟨?_, ?_, ?_⟩
  · rw [horc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) h1α_pos.le) hnonpos
  · rw [horc, hlly]
    have hmul : 2 * (1 - α) * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1) ≥
        2 * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1) := by
      have h1α_le : 1 - α ≤ 1 := by linarith
      have := mul_le_mul_of_nonpos_right h1α_le hnonpos
      linarith
    exact hmul
  · rw [hlly]
    exact max_lt hbound_i hbound_j

/-- **Sharpened leaf-edge comparison inequalities**: if `T.Adj i j` in a combinatorial finite tree
`T` with `3 ≤ Fintype.card V`, `i` is a leaf, and `α ∈ [0, 1)` satisfies
`1 + (T.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹`, then
`0 ≤ κ^{or,α}_{ij} ≤ κ^{lly}_{ij} ≤ ((n - 1) / n) * κ^s_i`. -/
theorem IsTree.curvature_comparison_of_isLeaf_sharp [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {i j : V} (hij : T.Adj i j)
    (hi : T.IsLeaf i) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hle : 1 + (T.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹) :
    0 ≤ ollivierRicciWeighted T (fun _ _ ↦ 1) α i j ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j ≤ linLuYauWeighted T (fun _ _ ↦ 1) i j ∧
    linLuYauWeighted T (fun _ _ ↦ 1) i j ≤
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) * steinerbergerCurvature T i := by
  have hdi_one : T.degree i = 1 := isLeaf_iff_degree_eq_one.mp hi
  have hdj_two : 2 ≤ T.degree j :=
    Connected.two_le_degree_of_adj_of_isLeaf hT.connected hcard hij hi
  have hdj_real : (2 : ℝ) ≤ (T.degree j : ℝ) := by exact_mod_cast hdj_two
  have hdj_pos : (0 : ℝ) < (T.degree j : ℝ) := by linarith
  have hthresh : (T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹ := by
    simpa [hdi_one] using hle
  have horc := IsTree.ollivierRicci_combinatorial_of_adj_of_le hT hα0 hα1 hij hthresh
  have hlly := IsTree.linLuYau_combinatorial_eq hT (T.ne_of_adj hij)
  rw [T.dist_eq_one_iff_adj.mpr hij, Nat.cast_one, div_one] at hlly
  have hcard2 : 2 ≤ Fintype.card V := by omega
  have hsi := IsTree.steinerbergerCurvature_eq hT hcard2 i
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have horc_simp : ollivierRicciWeighted T (fun _ _ ↦ 1) α i j =
      2 * (1 - α) * (T.degree j : ℝ)⁻¹ := by
    rw [horc, hdi_one, Nat.cast_one, inv_one]
    ring
  have hlly_simp : linLuYauWeighted T (fun _ _ ↦ 1) i j = 2 * (T.degree j : ℝ)⁻¹ := by
    rw [hlly, hdi_one, Nat.cast_one, inv_one]
    ring
  have hst_simp : ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
      steinerbergerCurvature T i = 1 := by
    rw [hsi, hdi_one, Nat.cast_one]
    field_simp [hn_pos.ne', hn1_ne]
    ring
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hinv_pos : 0 < (T.degree j : ℝ)⁻¹ := inv_pos.mpr hdj_pos
  have hinv_le : (T.degree j : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hdj_pos (by norm_num)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [horc_simp]
    positivity
  · rw [horc_simp, hlly_simp]
    have hmul : 2 * (1 - α) ≤ 2 := by linarith
    exact mul_le_mul_of_nonneg_right hmul hinv_pos.le
  · rw [hlly_simp, hst_simp]
    linarith

/-- **Comparison inequalities on leaf tree edges**: if `T.Adj i j` in a combinatorial finite tree
`T` with `3 ≤ Fintype.card V`, `i` is a leaf, and `α ∈ [0, 1)` satisfies
`1 + (T.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹`, then
`0 ≤ κ^{or,α}_{ij} ≤ κ^{lly}_{ij} ≤ (8 / 3) * κ^s_i`. -/
theorem IsTree.curvature_comparison_of_isLeaf [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {i j : V} (hij : T.Adj i j)
    (hi : T.IsLeaf i) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hle : 1 + (T.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹) :
    0 ≤ ollivierRicciWeighted T (fun _ _ ↦ 1) α i j ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j ≤ linLuYauWeighted T (fun _ _ ↦ 1) i j ∧
    linLuYauWeighted T (fun _ _ ↦ 1) i j ≤ (8 / 3 : ℝ) * steinerbergerCurvature T i := by
  obtain ⟨h0, h1, h2⟩ := IsTree.curvature_comparison_of_isLeaf_sharp hT hcard hij hi hα0 hα1 hle
  have hsi := IsTree.steinerbergerCurvature_eq hT (by omega : 2 ≤ Fintype.card V) i
  have hdi_one : T.degree i = 1 := isLeaf_iff_degree_eq_one.mp hi
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have hsi_nonneg : 0 ≤ steinerbergerCurvature T i := by
    rw [hsi, hdi_one, Nat.cast_one]
    positivity
  have hratio_le : ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ≤ 8 / 3 := by
    have h1_le : ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith
    linarith
  refine ⟨h0, h1, h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hratio_le hsi_nonneg

/-- **Comparison inequalities on leaf tree edges (`α ≥ 1 / 2` case)**: if `T.Adj i j` in a
combinatorial finite tree `T` with `3 ≤ Fintype.card V`, `i` is a leaf, and `1 / 2 ≤ α < 1`, then
`0 ≤ κ^{or,α}_{ij} ≤ κ^{lly}_{ij} ≤ (8 / 3) * κ^s_i`. -/
theorem IsTree.curvature_comparison_of_isLeaf_of_half_le [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) {i j : V} (hij : T.Adj i j)
    (hi : T.IsLeaf i) {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    0 ≤ ollivierRicciWeighted T (fun _ _ ↦ 1) α i j ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j ≤ linLuYauWeighted T (fun _ _ ↦ 1) i j ∧
    linLuYauWeighted T (fun _ _ ↦ 1) i j ≤ (8 / 3 : ℝ) * steinerbergerCurvature T i := by
  have hdi_one : T.degree i = 1 := isLeaf_iff_degree_eq_one.mp hi
  have hthresh := degree_inv_add_degree_inv_le_of_half_le hij hα_half hα1
  rw [hdi_one, Nat.cast_one, inv_one] at hthresh
  exact IsTree.curvature_comparison_of_isLeaf hT hcard hij hi (by linarith) hα1 hthresh

end ComparisonInequalities

/-! ### 3. Reverse Bonnet–Myers Inequality -/

section ReverseBonnetMyers

variable {V : Type*}

/-- Any finite connected graph admitting a solution `κ` to `G.distanceMatrix ℝ *ᵥ κ = n 1` has
strictly positive diameter `0 < G.diam` (so division by `(G.diam : ℝ)` is non-degenerate). -/
theorem Connected.diam_pos_of_distanceMatrix_mulVec [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {κ : V → ℝ}
    (hκ : G.distanceMatrix ℝ *ᵥ κ = fun _ ↦ (Fintype.card V : ℝ)) :
    0 < G.diam := by
  have : Nonempty V := hG.nonempty
  obtain ⟨i₀⟩ := hG.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  by_contra hnot
  have hdiam0 : G.diam = 0 := by omega
  have hzero_dist : ∀ j : V, G.dist i₀ j = 0 := fun j ↦ by
    have hle := G.dist_le_diam hediam (u := i₀) (v := j)
    omega
  have hval := congrFun hκ i₀
  simp only [Matrix.mulVec, dotProduct, distanceMatrix_apply, hzero_dist, Nat.cast_zero, zero_mul,
    Finset.sum_const_zero] at hval
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  linarith

/-- **Operator-norm (`ℓ₁ → ℓ∞`) bound for the distance matrix**: on any finite connected graph `G`,
every coordinate of `G.distanceMatrix ℝ *ᵥ κ` satisfies
`|(G.distanceMatrix ℝ *ᵥ κ) i| ≤ (G.diam : ℝ) * ∑ j : V, |κ j|`. -/
theorem Connected.abs_distanceMatrix_mulVec_le_diam_mul_sum_abs [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (κ : V → ℝ) (i : V) :
    |(G.distanceMatrix ℝ *ᵥ κ) i| ≤ (G.diam : ℝ) * ∑ j : V, |κ j| := by
  have : Nonempty V := hG.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  rw [Matrix.mulVec, dotProduct]
  calc |∑ j : V, G.distanceMatrix ℝ i j * κ j|
      ≤ ∑ j : V, |G.distanceMatrix ℝ i j * κ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : V, (G.dist i j : ℝ) * |κ j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [distanceMatrix_apply, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ j : V, (G.diam : ℝ) * |κ j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast G.dist_le_diam hediam (u := i) (v := j)) (abs_nonneg _)
    _ = (G.diam : ℝ) * ∑ j : V, |κ j| := (Finset.mul_sum _ _ _).symm

/-- **Multiplication form of Reverse Bonnet–Myers**: if `G` is a finite connected graph and
`G.distanceMatrix ℝ *ᵥ κ = fun _ ↦ Fintype.card V`, then
`(Fintype.card V : ℝ) ≤ (G.diam : ℝ) * ∑ i : V, |κ i|`. -/
theorem Connected.card_le_diam_mul_sum_abs_of_distanceMatrix_mulVec [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {κ : V → ℝ}
    (hκ : G.distanceMatrix ℝ *ᵥ κ = fun _ ↦ (Fintype.card V : ℝ)) :
    (Fintype.card V : ℝ) ≤ (G.diam : ℝ) * ∑ i : V, |κ i| := by
  obtain ⟨i₀⟩ := hG.nonempty
  have hle := Connected.abs_distanceMatrix_mulVec_le_diam_mul_sum_abs hG κ i₀
  rw [congrFun hκ i₀, abs_of_nonneg (Nat.cast_nonneg _)] at hle
  exact hle

/-- **Reverse Bonnet–Myers inequality**: if `G` is a finite connected graph whose shortest-path
distance matrix admits a solution `κ` to `G.distanceMatrix ℝ *ᵥ κ = fun _ ↦ Fintype.card V`, then
`(Fintype.card V : ℝ) / (G.diam : ℝ) ≤ ∑ i : V, |κ i|`. -/
theorem Connected.card_div_diam_le_sum_abs_of_distanceMatrix_mulVec [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {κ : V → ℝ}
    (hκ : G.distanceMatrix ℝ *ᵥ κ = fun _ ↦ (Fintype.card V : ℝ)) :
    (Fintype.card V : ℝ) / (G.diam : ℝ) ≤ ∑ i : V, |κ i| := by
  have hdiam_pos : (0 : ℝ) < (G.diam : ℝ) :=
    Nat.cast_pos.mpr (Connected.diam_pos_of_distanceMatrix_mulVec hG hκ)
  rw [div_le_iff₀ hdiam_pos]
  calc (Fintype.card V : ℝ)
      ≤ (G.diam : ℝ) * ∑ i : V, |κ i| :=
        Connected.card_le_diam_mul_sum_abs_of_distanceMatrix_mulVec hG hκ
    _ = (∑ i : V, |κ i|) * (G.diam : ℝ) := mul_comm _ _

/-- **Reverse Bonnet–Myers inequality for Steinerberger curvature on trees**: on any finite tree
`T` with at least `2` vertices,
`(Fintype.card V : ℝ) / (T.diam : ℝ) ≤ ∑ i : V, |steinerbergerCurvature T i|`. -/
theorem IsTree.card_div_diam_le_sum_abs_steinerbergerCurvature [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) / (T.diam : ℝ) ≤ ∑ i : V, |steinerbergerCurvature T i| :=
  Connected.card_div_diam_le_sum_abs_of_distanceMatrix_mulVec hT.connected
    (IsTree.distanceMatrix_mulVec_steinerberger_eq hT hcard)

end ReverseBonnetMyers

/-! ### 4. Degree-Diameter Bound on Trees -/

section DegreeDiameter

variable {V : Type*}

/-- On every finite tree `T`, the signed degree deficit `∑ i : V, (2 - (T.degree i : ℝ))` equals
`2`. -/
theorem IsTree.sum_two_sub_degree_eq [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) : ∑ i : V, (2 - (T.degree i : ℝ)) = 2 := by
  have hvol1 := graphVolume_one_eq_sum_degree T
  have hvol2 := IsTree.graphVolume_one_eq hT
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hvol1, hvol2]
  ring

/-- On every finite tree `T`, `2 ≤ ∑ i : V, |2 - (T.degree i : ℝ)|` (in particular, the
denominator in the degree-diameter inequality is always strictly positive). -/
theorem IsTree.two_le_sum_abs_two_sub_degree [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) : 2 ≤ ∑ i : V, |2 - (T.degree i : ℝ)| := by
  calc (2 : ℝ) = |∑ i : V, (2 - (T.degree i : ℝ))| := by
        rw [IsTree.sum_two_sub_degree_eq hT, abs_of_pos (by norm_num)]
    _ ≤ ∑ i : V, |2 - (T.degree i : ℝ)| := Finset.abs_sum_le_sum_abs _ _

/-- **Degree-diameter bound on finite trees**: for every combinatorial finite tree `T`,
`((Fintype.card V : ℝ) - 1) / (∑ i : V, |2 - (T.degree i : ℝ)|) ≤ (T.diam : ℝ)`. -/
theorem IsTree.degree_diameter_bound [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) :
    ((Fintype.card V : ℝ) - 1) / (∑ i : V, |2 - (T.degree i : ℝ)|) ≤ (T.diam : ℝ) := by
  have hsum_pos : 0 < ∑ i : V, |2 - (T.degree i : ℝ)| :=
    lt_of_lt_of_le (by norm_num) (IsTree.two_le_sum_abs_two_sub_degree hT)
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  rcases Nat.eq_or_lt_of_le hcard_pos with h1 | h2
  · rw [← h1, Nat.cast_one, sub_self, zero_div]
    exact Nat.cast_nonneg _
  · have hcard : 2 ≤ Fintype.card V := h2
    have hκ := IsTree.distanceMatrix_mulVec_steinerberger_eq hT hcard
    have hbm := Connected.card_le_diam_mul_sum_abs_of_distanceMatrix_mulVec hT.connected hκ
    have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have hsum_abs : ∑ i : V, |steinerbergerCurvature T i| =
        ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) *
          ∑ i : V, |2 - (T.degree i : ℝ)| := by
      have hterm : ∀ i : V, |steinerbergerCurvature T i| =
          ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * |2 - (T.degree i : ℝ)| :=
        fun i ↦ by
          rw [IsTree.steinerbergerCurvature_eq hT hcard i, abs_mul,
            abs_of_nonneg (div_nonneg hn_pos.le hn1_pos.le)]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
    rw [hsum_abs] at hbm
    have hmul : (Fintype.card V : ℝ) - 1 ≤
        (T.diam : ℝ) * ∑ i : V, |2 - (T.degree i : ℝ)| := by
      have hscaled := mul_le_mul_of_nonneg_left hbm (div_nonneg hn1_pos.le hn_pos.le)
      have hlhs : ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) * (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) - 1 := div_mul_cancel₀ _ hn_pos.ne'
      have hrhs : ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
          ((T.diam : ℝ) * ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) *
            ∑ i : V, |2 - (T.degree i : ℝ)|)) =
          (T.diam : ℝ) * ∑ i : V, |2 - (T.degree i : ℝ)| := by
        field_simp [hn_pos.ne', hn1_pos.ne']
      linarith
    rw [div_le_iff₀ hsum_pos]
    linarith

end DegreeDiameter

/-! ### 5. Intended-Domain Non-Vacuity and Extremal Sharpness Witnesses -/

section Witnesses

/-- Exact diameter of the 6-vertex double star `doubleStar 2 2`. -/
theorem diam_doubleStar_two_two : (doubleStar 2 2).diam = 3 := by
  have hediam : (doubleStar 2 2).ediam = 3 := by
    refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
    · have hleft : ∀ i : Fin 2,
          (doubleStar 2 2).edist (.inl (some i)) (.inl none) ≤ 1 := fun i ↦
        (edist_eq_one_iff_adj.mpr (by simp)).le
      have hright : ∀ j : Fin 2,
          (doubleStar 2 2).edist (.inr (some j)) (.inr none) ≤ 1 := fun j ↦
        (edist_eq_one_iff_adj.mpr (by simp)).le
      have hmid : (doubleStar 2 2).edist (.inl none) (.inr none) ≤ 1 :=
        (edist_eq_one_iff_adj.mpr (by simp)).le
      have hmid' : (doubleStar 2 2).edist (.inr none) (.inl none) ≤ 1 :=
        edist_comm.trans_le hmid
      rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j')
      · simp
      · exact (edist_comm.trans_le (hleft i')).trans (by norm_num)
      · exact hmid.trans (by norm_num)
      · exact (SimpleGraph.edist_triangle.trans
          (add_le_add hmid (edist_comm.trans_le (hright j')))).trans (by norm_num)
      · exact (hleft i).trans (by norm_num)
      · exact (SimpleGraph.edist_triangle.trans
          (add_le_add (hleft i) (edist_comm.trans_le (hleft i')))).trans (by norm_num)
      · exact (SimpleGraph.edist_triangle.trans (add_le_add (hleft i) hmid)).trans (by norm_num)
      · calc (doubleStar 2 2).edist (.inl (some i)) (.inr (some j'))
            ≤ (doubleStar 2 2).edist (.inl (some i)) (.inl none) +
                (doubleStar 2 2).edist (.inl none) (.inr (some j')) :=
              SimpleGraph.edist_triangle
          _ ≤ (doubleStar 2 2).edist (.inl (some i)) (.inl none) +
                ((doubleStar 2 2).edist (.inl none) (.inr none) +
                  (doubleStar 2 2).edist (.inr none) (.inr (some j'))) :=
              add_le_add_right SimpleGraph.edist_triangle _
          _ ≤ 1 + (1 + 1) :=
              add_le_add (hleft i) (add_le_add hmid (edist_comm.trans_le (hright j')))
          _ = 3 := by norm_num
      · exact hmid'.trans (by norm_num)
      · exact (SimpleGraph.edist_triangle.trans
          (add_le_add hmid' (edist_comm.trans_le (hleft i')))).trans (by norm_num)
      · simp
      · exact (edist_comm.trans_le (hright j')).trans (by norm_num)
      · exact (SimpleGraph.edist_triangle.trans
          (add_le_add (hright j) hmid')).trans (by norm_num)
      · calc (doubleStar 2 2).edist (.inr (some j)) (.inl (some i'))
            ≤ (doubleStar 2 2).edist (.inr (some j)) (.inr none) +
                (doubleStar 2 2).edist (.inr none) (.inl (some i')) :=
              SimpleGraph.edist_triangle
          _ ≤ (doubleStar 2 2).edist (.inr (some j)) (.inr none) +
                ((doubleStar 2 2).edist (.inr none) (.inl none) +
                  (doubleStar 2 2).edist (.inl none) (.inl (some i'))) :=
              add_le_add_right SimpleGraph.edist_triangle _
          _ ≤ 1 + (1 + 1) :=
              add_le_add (hright j) (add_le_add hmid' (edist_comm.trans_le (hleft i')))
          _ = 3 := by norm_num
      · exact (hright j).trans (by norm_num)
      · exact (SimpleGraph.edist_triangle.trans
          (add_le_add (hright j) (edist_comm.trans_le (hright j')))).trans (by norm_num)
    · have hgt2 : 2 < (doubleStar 2 2).edist (.inl (some 0)) (.inr (some 0)) := by
        rw [two_lt_edist_iff]
        refine ⟨by simp, by simp, ?_⟩
        ext x
        simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
        rcases x with (_ | _) | (_ | _) <;> simp
      have h3 : (3 : ℕ∞) ≤ (doubleStar 2 2).edist (.inl (some 0)) (.inr (some 0)) := by
        have : (2 : ℕ∞) + 1 = 3 := rfl
        exact this ▸ Order.add_one_le_of_lt hgt2
      exact h3.trans edist_le_ediam
  rw [diam, hediam]
  rfl

/-- Intended-domain witness on the central non-leaf edge of `doubleStar 2 2`: evaluates the
comparison identity and non-leaf curvature comparison chain at `α = 1 / 4` and `α = 1 / 2`. -/
theorem doubleStar_two_two_central_comparison :
    let T := doubleStar 2 2
    let i : Option (Fin 2) ⊕ Option (Fin 2) := .inl none
    let j : Option (Fin 2) ⊕ Option (Fin 2) := .inr none
    ¬ IsLeafEdge T i j ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) (1 / 4) i j = -(1 / 2 : ℝ) ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) (1 / 2) i j = -(1 / 3 : ℝ) ∧
    linLuYauWeighted T (fun _ _ ↦ 1) i j = -(2 / 3 : ℝ) ∧
    steinerbergerCurvature T i = -(6 / 5 : ℝ) ∧
    steinerbergerCurvature T j = -(6 / 5 : ℝ) ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) (1 / 4) i j ≤ 0 ∧
    linLuYauWeighted T (fun _ _ ↦ 1) i j ≤
      ollivierRicciWeighted T (fun _ _ ↦ 1) (1 / 4) i j ∧
    max (4 / (T.degree i : ℝ) * (steinerbergerCurvature T i - 1 / 2))
        (4 / (T.degree j : ℝ) * (steinerbergerCurvature T j - 1 / 2)) <
      linLuYauWeighted T (fun _ _ ↦ 1) i j := by
  have hT := isTree_doubleStar 2 2
  have hcard : Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) = 6 := by decide
  have hij : (doubleStar 2 2).Adj (.inl none) (.inr none) := by simp
  have hdi : (doubleStar 2 2).degree (.inl none) = 3 := degree_doubleStar_inl_none 2 2
  have hdj : (doubleStar 2 2).degree (.inr none) = 3 := degree_doubleStar_inr_none 2 2
  have hnleaf : ¬ IsLeafEdge (doubleStar 2 2) (.inl none) (.inr none) := by
    rw [isLeafEdge_iff, isLeaf_iff_degree_eq_one, isLeaf_iff_degree_eq_one, hdi, hdj]
    rintro ⟨-, h | h⟩ <;> omega
  have h1 := IsTree.ollivierRicci_eq_linLuYau_and_steinerberger hT (α := 1 / 4) (by omega) hij
    (by norm_num) (by norm_num) (by rw [hdi, hdj]; norm_num)
  have h2 := IsTree.ollivierRicci_eq_linLuYau_and_steinerberger_of_half_le hT (α := 1 / 2)
    (by omega) hij (by norm_num) (by norm_num)
  have hcomp := IsTree.curvature_comparison_of_not_isLeafEdge hT hij hnleaf (α := 1 / 4)
    (by norm_num) (by norm_num)
  have hlly : linLuYauWeighted (doubleStar 2 2) (fun _ _ ↦ 1) (.inl none) (.inr none) =
      -(2 / 3 : ℝ) := by
    rw [IsTree.linLuYau_combinatorial_eq hT (by simp),
      (doubleStar 2 2).dist_eq_one_iff_adj.mpr hij, hdi, hdj]
    norm_num
  have hsi : steinerbergerCurvature (doubleStar 2 2) (.inl none) = -(6 / 5 : ℝ) := by
    rw [IsTree.steinerbergerCurvature_eq hT (by omega) (.inl none), hcard, hdi]
    norm_num
  have hsj : steinerbergerCurvature (doubleStar 2 2) (.inr none) = -(6 / 5 : ℝ) := by
    rw [IsTree.steinerbergerCurvature_eq hT (by omega) (.inr none), hcard, hdj]
    norm_num
  refine ⟨hnleaf, ?_, ?_, hlly, hsi, hsj, hcomp.1, hcomp.2.1, hcomp.2.2⟩
  · rw [h1.1, hlly]; norm_num
  · rw [h2.1, hlly]; norm_num

/-- Intended-domain witness on a leaf edge of `doubleStar 2 2`: evaluates the leaf-edge comparison
chain at `α = 1 / 2` and `α = 1 / 4`, and demonstrates the sub-threshold `2 * α` regime at
`α = 0` and `α = 1 / 8`. -/
theorem doubleStar_two_two_leaf_comparison :
    let T := doubleStar 2 2
    let ℓ : Option (Fin 2) ⊕ Option (Fin 2) := .inl (some 0)
    let c : Option (Fin 2) ⊕ Option (Fin 2) := .inl none
    T.IsLeaf ℓ ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) 0 ℓ c = 0 ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) (1 / 8) ℓ c = (1 / 4 : ℝ) ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) (1 / 4) ℓ c = (1 / 2 : ℝ) ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) (1 / 2) ℓ c = (1 / 3 : ℝ) ∧
    linLuYauWeighted T (fun _ _ ↦ 1) ℓ c = (2 / 3 : ℝ) ∧
    steinerbergerCurvature T ℓ = (6 / 5 : ℝ) ∧
    (0 : ℝ) ≤ ollivierRicciWeighted T (fun _ _ ↦ 1) (1 / 2) ℓ c ∧
    ollivierRicciWeighted T (fun _ _ ↦ 1) (1 / 2) ℓ c ≤
      linLuYauWeighted T (fun _ _ ↦ 1) ℓ c ∧
    linLuYauWeighted T (fun _ _ ↦ 1) ℓ c ≤ (8 / 3 : ℝ) * steinerbergerCurvature T ℓ := by
  have hT := isTree_doubleStar 2 2
  have hcard : Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) = 6 := by decide
  have hℓ : (doubleStar 2 2).IsLeaf (.inl (some 0)) := isLeaf_doubleStar_inl_some 2 2 0
  have hadj : (doubleStar 2 2).Adj (.inl (some 0)) (.inl none) := by simp
  have hdℓ : (doubleStar 2 2).degree (.inl (some 0)) = 1 := degree_doubleStar_inl_some 2 2 0
  have hdc : (doubleStar 2 2).degree (.inl none) = 3 := degree_doubleStar_inl_none 2 2
  have hhalf := IsTree.curvature_comparison_of_isLeaf_of_half_le hT (α := 1 / 2) (by omega) hadj hℓ
    (by norm_num) (by norm_num)
  have h0 : ollivierRicciWeighted (doubleStar 2 2) (fun _ _ ↦ 1) 0
      (.inl (some 0)) (.inl none) = 0 := by
    rw [IsTree.ollivierRicci_combinatorial_of_adj_of_gt hT (by norm_num) (by norm_num) hadj
      (by rw [hdℓ, hdc]; norm_num)]
    norm_num
  have h18 : ollivierRicciWeighted (doubleStar 2 2) (fun _ _ ↦ 1) (1 / 8)
      (.inl (some 0)) (.inl none) = (1 / 4 : ℝ) := by
    rw [IsTree.ollivierRicci_combinatorial_of_adj_of_gt hT (by norm_num) (by norm_num) hadj
      (by rw [hdℓ, hdc]; norm_num)]
    norm_num
  have h14 := IsTree.ollivierRicci_eq_linLuYau_and_steinerberger hT (α := 1 / 4) (by omega) hadj
    (by norm_num) (by norm_num) (by rw [hdℓ, hdc]; norm_num)
  have h12 := IsTree.ollivierRicci_eq_linLuYau_and_steinerberger_of_half_le hT (α := 1 / 2)
    (by omega) hadj (by norm_num) (by norm_num)
  have hlly : linLuYauWeighted (doubleStar 2 2) (fun _ _ ↦ 1) (.inl (some 0)) (.inl none) =
      (2 / 3 : ℝ) := by
    rw [IsTree.linLuYau_combinatorial_eq hT (by simp),
      (doubleStar 2 2).dist_eq_one_iff_adj.mpr hadj, hdℓ, hdc]
    norm_num
  have hsℓ : steinerbergerCurvature (doubleStar 2 2) (.inl (some 0)) = (6 / 5 : ℝ) := by
    rw [IsTree.steinerbergerCurvature_eq hT (by omega) (.inl (some 0)), hcard, hdℓ]
    norm_num
  refine ⟨hℓ, h0, h18, ?_, ?_, hlly, hsℓ, hhalf.1, hhalf.2.1, hhalf.2.2⟩
  · rw [h14.1, hlly]; norm_num
  · rw [h12.1, hlly]; norm_num

/-- Evaluation of Reverse Bonnet–Myers and the degree-diameter bound on `doubleStar 2 2`:
`∑ i, |2 - deg(i)| = 6`, `∑ i, |κ^s_i| = 36 / 5`, `diam = 3`, `6 / 3 ≤ 36 / 5`, and
`(6 - 1) / 6 ≤ 3`. -/
theorem doubleStar_two_two_degree_diameter :
    (∑ i : Option (Fin 2) ⊕ Option (Fin 2), |2 - ((doubleStar 2 2).degree i : ℝ)|) = 6 ∧
    (∑ i : Option (Fin 2) ⊕ Option (Fin 2), |steinerbergerCurvature (doubleStar 2 2) i|) =
      (36 / 5 : ℝ) ∧
    (doubleStar 2 2).diam = 3 ∧
    (Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) : ℝ) / ((doubleStar 2 2).diam : ℝ) ≤
      ∑ i : Option (Fin 2) ⊕ Option (Fin 2), |steinerbergerCurvature (doubleStar 2 2) i| ∧
    ((Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) : ℝ) - 1) /
      (∑ i : Option (Fin 2) ⊕ Option (Fin 2), |2 - ((doubleStar 2 2).degree i : ℝ)|) ≤
      ((doubleStar 2 2).diam : ℝ) := by
  have hT := isTree_doubleStar 2 2
  have hcard : Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) = 6 := by decide
  have hsum : (∑ i : Option (Fin 2) ⊕ Option (Fin 2),
      |2 - ((doubleStar 2 2).degree i : ℝ)|) = 6 := by
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option,
      Fin.sum_univ_two, Fin.sum_univ_two, degree_doubleStar_inl_none, degree_doubleStar_inr_none,
      degree_doubleStar_inl_some, degree_doubleStar_inl_some, degree_doubleStar_inr_some,
      degree_doubleStar_inr_some]
    norm_num
  have hsum_k : (∑ i : Option (Fin 2) ⊕ Option (Fin 2),
      |steinerbergerCurvature (doubleStar 2 2) i|) = (36 / 5 : ℝ) := by
    have hterm : ∀ i : Option (Fin 2) ⊕ Option (Fin 2),
        |steinerbergerCurvature (doubleStar 2 2) i| =
          (6 / 5 : ℝ) * |2 - ((doubleStar 2 2).degree i : ℝ)| := fun i ↦ by
      rw [IsTree.steinerbergerCurvature_eq hT (by omega) i, hcard, abs_mul,
        abs_of_pos (by norm_num)]
      norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, hsum]
    norm_num
  exact ⟨hsum, hsum_k, diam_doubleStar_two_two,
    IsTree.card_div_diam_le_sum_abs_steinerbergerCurvature hT (by omega),
    IsTree.degree_diameter_bound hT⟩

/-- Sharpness witness for the leaf-edge comparison on `pathGraph 3` (`|V| = 3`):
`κ^{lly}_{0 1} = 1 = ((3 - 1) / 3) * κ^s_0 < (8 / 3) * κ^s_0 = 4`. -/
theorem pathGraph_three_leaf_comparison_sharp :
    (pathGraph 3).IsLeaf 0 ∧
    linLuYauWeighted (pathGraph 3) (fun _ _ ↦ 1) 0 1 = 1 ∧
    ((Fintype.card (Fin 3) : ℝ) - 1) / (Fintype.card (Fin 3) : ℝ) *
      steinerbergerCurvature (pathGraph 3) 0 = 1 ∧
    (8 / 3 : ℝ) * steinerbergerCurvature (pathGraph 3) 0 = 4 := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
  have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
  have hleaf0 : (pathGraph 3).IsLeaf 0 := isLeaf_iff_degree_eq_one.mpr hdeg0
  have hlly : linLuYauWeighted (pathGraph 3) (fun _ _ ↦ 1) 0 1 = 1 := by
    rw [IsTree.linLuYau_combinatorial_eq hT (by decide),
      (pathGraph 3).dist_eq_one_iff_adj.mpr h01, hdeg0, hdeg1]
    norm_num
  have hs0 : steinerbergerCurvature (pathGraph 3) 0 = (3 / 2 : ℝ) := by
    rw [IsTree.steinerbergerCurvature_eq hT (by decide) 0, Fintype.card_fin, hdeg0]
    norm_num
  refine ⟨hleaf0, hlly, ?_, ?_⟩
  · rw [Fintype.card_fin, hs0]; norm_num
  · rw [hs0]; norm_num

private lemma walk_natAbs_sub_le_length {n : ℕ} {a b : Fin n} (p : (pathGraph n).Walk a b) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v _ huv _ ih =>
    rw [pathGraph_adj] at huv
    have hstep : Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ 1 := by omega
    rw [Walk.length_cons]
    omega

private lemma exists_walk_pathGraph_of_le {n : ℕ} {a b : Fin n} (hab : a.val ≤ b.val) :
    ∃ p : (pathGraph n).Walk a b, p.length = b.val - a.val := by
  suffices h : ∀ k : ℕ, ∀ {a b : Fin n}, a.val ≤ b.val → b.val - a.val = k →
      ∃ p : (pathGraph n).Walk a b, p.length = k from h (b.val - a.val) hab rfl
  intro k
  induction k with
  | zero =>
    intro a b hab hk
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro a b hab hk
    let a' : Fin n := ⟨a.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj a a' := by
      rw [pathGraph_adj]
      exact Or.inl rfl
    obtain ⟨q, hq⟩ := ih (a := a') (b := b) (by dsimp [a']; omega) (by dsimp [a']; omega)
    exact ⟨Walk.cons hadj q, by rw [Walk.length_cons, hq]⟩

private lemma dist_pathGraph_eq {n : ℕ} (a b : Fin n) :
    (pathGraph n).dist a b = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (Nat.ne_of_gt (Fin.pos a))
  have hle : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ (pathGraph n).dist a b := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
    rw [← hp]
    exact walk_natAbs_sub_le_length p
  have hge : (pathGraph n).dist a b ≤ Int.natAbs ((a : ℤ) - (b : ℤ)) := by
    rcases le_total a.val b.val with hab | hba
    · obtain ⟨p, hp⟩ := exists_walk_pathGraph_of_le hab
      have heq : Int.natAbs ((a : ℤ) - (b : ℤ)) = b.val - a.val := by omega
      rw [heq, ← hp]
      exact dist_le p
    · obtain ⟨p, hp⟩ := exists_walk_pathGraph_of_le hba
      have heq : Int.natAbs ((a : ℤ) - (b : ℤ)) = a.val - b.val := by omega
      rw [dist_comm, heq, ← hp]
      exact dist_le p
  exact le_antisymm hge hle

private lemma diam_pathGraph_eq {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).diam = n - 1 := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have : Nonempty (Fin n) := hconn.nonempty
  have hed : (pathGraph n).ediam ≠ ⊤ := (pathGraph n).connected_iff_ediam_ne_top.mp hconn
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ := (pathGraph n).exists_dist_eq_diam
    rw [← huv, dist_pathGraph_eq]
    omega
  · have hle := (pathGraph n).dist_le_diam hed (u := ⟨0, hn⟩) (v := ⟨n - 1, by omega⟩)
    rw [dist_pathGraph_eq] at hle
    have hval : Int.natAbs (((⟨0, hn⟩ : Fin n) : ℤ) - ((⟨n - 1, by omega⟩ : Fin n) : ℤ)) =
        n - 1 := by
      dsimp
      omega
    omega

private lemma degree_pathGraph_of_eq_one {n : ℕ} (hn : n = 1) (i : Fin n) :
    (pathGraph n).degree i = 0 := by
  subst hn
  have hempty : (pathGraph 1).neighborSet i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦
    (pathGraph 1).ne_of_adj hj (Subsingleton.elim i j)
  rw [← ncard_neighborSet, hempty, Set.ncard_empty]

private lemma degree_pathGraph_of_endpoint {n : ℕ} (hn : 2 ≤ n) {i : Fin n}
    (hi : i.val = 0 ∨ i.val + 1 = n) : (pathGraph n).degree i = 1 := by
  rcases hi with h0 | hlast
  · have hset : (pathGraph n).neighborSet i = {⟨1, by omega⟩} := by
      ext j
      simp only [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [← ncard_neighborSet, hset, Set.ncard_singleton]
  · have hset : (pathGraph n).neighborSet i = {⟨n - 2, by omega⟩} := by
      ext j
      simp only [mem_neighborSet, pathGraph_adj, Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [← ncard_neighborSet, hset, Set.ncard_singleton]

private lemma degree_pathGraph_of_interior {n : ℕ} {i : Fin n}
    (hi0 : 0 < i.val) (hin : i.val + 1 < n) : (pathGraph n).degree i = 2 := by
  have hset : (pathGraph n).neighborSet i = {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
    ext j
    simp only [mem_neighborSet, pathGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Fin.ext_iff]
    omega
  rw [← ncard_neighborSet, hset, Set.ncard_pair (by intro h; simp [Fin.ext_iff] at h)]

/-- **Extremal path-graph witness for the degree-diameter bound**: for every `n ≥ 1`,
`∑ i : Fin n, |2 - ((pathGraph n).degree i : ℝ)| = 2`, `(pathGraph n).diam = n - 1`, and the
degree-diameter inequality evaluates to `((n : ℝ) - 1) / 2 ≤ ((pathGraph n).diam : ℝ)`. -/
theorem degree_diameter_bound_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (∑ i : Fin n, |2 - ((pathGraph n).degree i : ℝ)|) = 2 ∧
    (pathGraph n).diam = n - 1 ∧
    ((n : ℝ) - 1) / 2 ≤ ((pathGraph n).diam : ℝ) := by
  have hsum : (∑ i : Fin n, |2 - ((pathGraph n).degree i : ℝ)|) = 2 := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · rw [Fin.sum_univ_one, degree_pathGraph_of_eq_one rfl 0]
      norm_num
    · have hn2' : 2 ≤ n := hn2
      have hterm : ∀ i : Fin n,
          |2 - ((pathGraph n).degree i : ℝ)| =
            if i.val = 0 ∨ i.val + 1 = n then 1 else 0 := fun i ↦ by
        by_cases hi : i.val = 0 ∨ i.val + 1 = n
        · rw [ite_eq_left hi, degree_pathGraph_of_endpoint hn2' hi]
          norm_num
        · push Not at hi
          rw [ite_eq_right (not_or.mpr hi),
            degree_pathGraph_of_interior (Nat.pos_of_ne_zero hi.1) (by omega)]
          norm_num
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val = 0 ∨ i.val + 1 = n) =
          {⟨0, hn⟩, ⟨n - 1, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [← Finset.sum_filter, hfilt,
        Finset.sum_pair (by intro h; simp [Fin.ext_iff] at h; omega)]
      norm_num
  have hdiam := diam_pathGraph_eq hn
  have hbound := IsTree.degree_diameter_bound (isTree_pathGraph.mpr (by omega : n ≠ 0))
  rw [Fintype.card_fin, hsum] at hbound
  exact ⟨hsum, hdiam, hbound⟩

/-- **Extremal star-graph witness for the degree-diameter bound**: for every `r ≥ 2` (so
`n = r + 1 ≥ 3` vertices), `∑ i, |2 - deg(i)| = 2 * (r - 1)`, `diam = 2`, and the
degree-diameter inequality reads `(r : ℝ) / (2 * ((r : ℝ) - 1)) ≤ 2`. -/
theorem degree_diameter_bound_starGraph {r : ℕ} (hr : 2 ≤ r) :
    (∑ i : Fin (r + 1), |2 - ((starGraph (0 : Fin (r + 1))).degree i : ℝ)|) =
      2 * ((r : ℝ) - 1) ∧
    (starGraph (0 : Fin (r + 1))).diam = 2 ∧
    (r : ℝ) / (2 * ((r : ℝ) - 1)) ≤ ((starGraph (0 : Fin (r + 1))).diam : ℝ) := by
  have hsum : (∑ i : Fin (r + 1), |2 - ((starGraph (0 : Fin (r + 1))).degree i : ℝ)|) =
      2 * ((r : ℝ) - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (r + 1)))]
    have h0 : |2 - ((starGraph (0 : Fin (r + 1))).degree 0 : ℝ)| = (r : ℝ) - 2 := by
      rw [degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel]
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      rw [abs_of_nonpos (by linarith)]
      ring
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (r + 1)),
        |2 - ((starGraph (0 : Fin (r + 1))).degree i : ℝ)| = (r : ℝ) := by
      have hterm : ∀ i ∈ Finset.univ.erase (0 : Fin (r + 1)),
          |2 - ((starGraph (0 : Fin (r + 1))).degree i : ℝ)| = (1 : ℝ) := fun i hi ↦ by
        rw [degree_starGraph_of_ne_center (Finset.mem_erase.mp hi).1]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one]
    rw [h0, hrest]
    ring
  have hdiam : (starGraph (0 : Fin (r + 1))).diam = 2 := by
    have hediam : (starGraph (0 : Fin (r + 1))).ediam = 2 := by
      refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
      · have hle : ∀ x : Fin (r + 1), (starGraph (0 : Fin (r + 1))).edist x 0 ≤ 1 := fun x ↦ by
          by_cases hx : x = 0
          · subst hx; simp
          · exact (edist_eq_one_iff_adj.mpr (starGraph_center_adj' (Ne.symm hx))).le
        calc (starGraph (0 : Fin (r + 1))).edist u v
            ≤ (starGraph (0 : Fin (r + 1))).edist u 0 +
                (starGraph (0 : Fin (r + 1))).edist 0 v := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add (hle u) (edist_comm.trans_le (hle v))
          _ = 2 := by norm_num
      · have h12 : (starGraph (0 : Fin (r + 1))).edist ⟨1, by omega⟩ ⟨2, by omega⟩ = 2 := by
          rw [edist_eq_two_iff]
          refine ⟨by simp [Fin.ext_iff], by simp [starGraph_adj, Fin.ext_iff], ⟨0, ?_⟩⟩
          simp [mem_commonNeighbors, starGraph_adj, Fin.ext_iff]
        exact h12 ▸ edist_le_ediam
    rw [diam, hediam]
    rfl
  have hbound := IsTree.degree_diameter_bound (isTree_starGraph (0 : Fin (r + 1)))
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hsum] at hbound
  exact ⟨hsum, hdiam, hbound⟩

end Witnesses

end Papers.arxiv_2412_20661
