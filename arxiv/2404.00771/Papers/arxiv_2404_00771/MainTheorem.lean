/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savari Prabhu, T. Jenifer Janany, Sandi
   Klavžar, "Metric dimensions of generalized Sierpiński graphs over squares", arXiv:2404.00771v1,
   https://arxiv.org/abs/2404.00771v1, DOI: https://doi.org/10.1016/j.amc.2025.129528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00771.SquareResolvingSets
public import Papers.arxiv_2404_00771.SquareTwins
public import Papers.arxiv_2404_00771.TwinDimensions

/-!
# Metric Dimensions of Generalized Sierpiński Graphs over Squares and Comparison Counterexample

This module completes the formalization of Sections 4 and 5 of S. Prabhu, T. Jenifer Janany, and
Sandi Klavžar, *Metric Dimensions of Generalized Sierpiński Graphs over Squares*
(`arXiv:2404.00771v1`, `gsemd15arXiv.tex`):

1. **Exact intersection of `squareResolvingSet r` with twin sets (`2 ≤ r`)**:
   Every element of `squareResolvingSet r` is a twin vertex of `(cycleGraph 4).sierpinskiGraph r`,
   and every twin set intersects `squareResolvingSet r` in a singleton
   (`SimpleGraph.subset_twinVertices_squareResolvingSet`,
   `SimpleGraph.ncard_inter_squareResolvingSet_eq_one_of_mem_twinSets`).
2. **Main dimension formulas, bases, and boundary cases (`\label{main}`)**:
   For every `2 ≤ r`, the metric, edge metric, fault-tolerant metric, and fault-tolerant edge
   metric dimensions of `(cycleGraph 4).sierpinskiGraph r` satisfy
   $\dim(S_{C_4}^r) = \dim_E(S_{C_4}^r) = \frac{4}{3}(2 + 4^{r - 2})$ and
   $\dim'(S_{C_4}^r) = \dim'_E(S_{C_4}^r) = \frac{8}{3}(2 + 4^{r - 2})$, both in exact `ℕ`
   form (`SimpleGraph.sierpinskiGraph_cycleGraph_four_dimensions`) and in division-exact `ℚ` form
   (`SimpleGraph.sierpinskiGraph_cycleGraph_four_dimensions_rat`), together with explicit metric,
   edge-metric, fault-tolerant metric, and fault-tolerant edge-metric basis theorems, the doubling
   relations $\dim' = 2 \dim$ and $\dim'_E = 2 \dim_E$, the boundary case $r = 1$ ($S_{C_4}^1 \cong
   C_4$, with dimensions $(2, 2, 4, 4)$), and concrete evaluations at $r = 2, 3, 4$.
3. **Section 5 comparison graph (`\label{fteg}`)**:
   Explicit `11`-vertex graph `SimpleGraph.ftComparisonGraph` satisfying
   `ftComparisonGraph.Connected`, `ftComparisonGraph.metricDim = 2` (with metric basis `{0, 9}`),
   and `ftComparisonGraph.faultTolerantMetricDim = 5` (with fault-tolerant metric basis
   `{0, 5, 6, 9, 10}`), witnessing $2 \dim(G) < \dim'(G)$.

## Main declarations

* `SimpleGraph.subset_twinVertices_squareResolvingSet`,
  `SimpleGraph.ncard_inter_squareResolvingSet_eq_one_of_mem_twinSets`.
* `SimpleGraph.metricDim_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.edgeMetricDim_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.faultTolerantMetricDim_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.faultTolerantEdgeMetricDim_sierpinskiGraph_cycleGraph_four`,
  `SimpleGraph.sierpinskiGraph_cycleGraph_four_dimensions`,
  `SimpleGraph.sierpinskiGraph_cycleGraph_four_dimensions_rat`.
* `SimpleGraph.isMetricBasis_squareResolvingSet`,
  `SimpleGraph.isEdgeMetricBasis_squareResolvingSet`,
  `SimpleGraph.isFaultTolerantMetricBasis_twinVertices_sierpinskiSquare`,
  `SimpleGraph.isFaultTolerantEdgeMetricBasis_twinVertices_sierpinskiSquare`,
  `SimpleGraph.faultTolerantMetricDim_sierpinskiSquare_eq_two_mul_metricDim`.
* `SimpleGraph.sierpinskiGraph_cycleGraph_four_one_dimensions`,
  `SimpleGraph.sierpinskiGraph_cycleGraph_four_two_dimensions`,
  `SimpleGraph.sierpinskiGraph_cycleGraph_four_three_dimensions`,
  `SimpleGraph.sierpinskiGraph_cycleGraph_four_four_dimensions`.
* `SimpleGraph.ftComparisonGraph`, `SimpleGraph.ftComparisonGraph_def`,
  `SimpleGraph.connected_ftComparisonGraph`, `SimpleGraph.isMetricBasis_ftComparisonGraph`,
  `SimpleGraph.metricDim_ftComparisonGraph`,
  `SimpleGraph.isFaultTolerantMetricBasis_ftComparisonGraph`,
  `SimpleGraph.faultTolerantMetricDim_ftComparisonGraph`,
  `SimpleGraph.two_mul_metricDim_lt_faultTolerantMetricDim_ftComparisonGraph`.

## Source correspondence

* `gsemd15arXiv.tex` (`arXiv:2404.00771v1`):
  * Section 4, `\label{main}` (lines 250–291):
    * Twin-set / $R_r$ singleton intersection (line 287):
      `SimpleGraph.subset_twinVertices_squareResolvingSet`,
      `SimpleGraph.ncard_inter_squareResolvingSet_eq_one_of_mem_twinSets`.
    * Exact dimension formulas and bases:
      `SimpleGraph.metricDim_sierpinskiGraph_cycleGraph_four`,
      `SimpleGraph.edgeMetricDim_sierpinskiGraph_cycleGraph_four`,
      `SimpleGraph.faultTolerantMetricDim_sierpinskiGraph_cycleGraph_four`,
      `SimpleGraph.faultTolerantEdgeMetricDim_sierpinskiGraph_cycleGraph_four`,
      `SimpleGraph.sierpinskiGraph_cycleGraph_four_dimensions`,
      `SimpleGraph.sierpinskiGraph_cycleGraph_four_dimensions_rat`,
      `SimpleGraph.isMetricBasis_squareResolvingSet`,
      `SimpleGraph.isEdgeMetricBasis_squareResolvingSet`,
      `SimpleGraph.isFaultTolerantMetricBasis_twinVertices_sierpinskiSquare`,
      `SimpleGraph.isFaultTolerantEdgeMetricBasis_twinVertices_sierpinskiSquare`,
      `SimpleGraph.sierpinskiGraph_cycleGraph_four_one_dimensions`,
      `SimpleGraph.sierpinskiGraph_cycleGraph_four_two_dimensions`,
      `SimpleGraph.sierpinskiGraph_cycleGraph_four_three_dimensions`,
      `SimpleGraph.sierpinskiGraph_cycleGraph_four_four_dimensions`.
  * Section 5, `\label{fteg}` (lines 297–306):
    `SimpleGraph.faultTolerantMetricDim_sierpinskiSquare_eq_two_mul_metricDim`,
    `SimpleGraph.ftComparisonGraph`, `SimpleGraph.ftComparisonGraph_def`,
    `SimpleGraph.connected_ftComparisonGraph`, `SimpleGraph.isMetricBasis_ftComparisonGraph`,
    `SimpleGraph.metricDim_ftComparisonGraph`,
    `Papers.arxiv_2404_00771.isFaultTolerantMetricBasis_ftComparisonGraph`,
    `Papers.arxiv_2404_00771.faultTolerantMetricDim_ftComparisonGraph`,
    `Papers.arxiv_2404_00771.two_mul_metricDim_lt_faultTolerantMetricDim_ftComparisonGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2404_00771

open SimpleGraph

/-! ### 1. Twin-Set Intersection with `squareResolvingSet` (`2 ≤ r`) -/

section ResolvingTwinIntersection

private lemma sum_ncard_inter_twinSets_sierpinskiSquare (r : ℕ)
    (S : Set (Fin r → Fin 4)) :
    let G := (cycleGraph 4).sierpinskiGraph r
    ∑ C ∈ (Set.toFinite G.twinSets).toFinset, (S ∩ C).ncard = (S ∩ G.twinVertices).ncard := by
  classical
  let G := (cycleGraph 4).sierpinskiGraph r
  set T := (Set.toFinite G.twinSets).toFinset
  have hpart : (T : Set (Set (Fin r → Fin 4))) = G.twinSets := Set.Finite.coe_toFinset _
  have hdisj : (T : Set (Set (Fin r → Fin 4))).PairwiseDisjoint
      fun C ↦ (Set.toFinite (S ∩ C)).toFinset := by
    intro C₁ hC₁ C₂ hC₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    exact Set.disjoint_left.mp (G.pairwiseDisjoint_twinSets (hpart ▸ hC₁) (hpart ▸ hC₂) hne)
      hx₁.2 hx₂.2
  have hbi : ((T.biUnion fun C ↦ (Set.toFinite (S ∩ C)).toFinset : Finset (Fin r → Fin 4)) :
      Set (Fin r → Fin 4)) = S ∩ G.twinVertices := by
    ext x
    simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, Set.Finite.mem_toFinset,
      Set.mem_inter_iff]
    rw [← G.sUnion_twinSets, Set.mem_sUnion, ← hpart]
    exact ⟨fun ⟨C, hC, hxS, hxC⟩ ↦ ⟨hxS, C, hC, hxC⟩,
      fun ⟨hxS, C, hC, hxC⟩ ↦ ⟨C, hC, hxS, hxC⟩⟩
  change ∑ C ∈ T, (S ∩ C).ncard = (S ∩ G.twinVertices).ncard
  rw [← hbi, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [← Set.ncard_coe_finset (Set.toFinite (S ∩ C)).toFinset, Set.Finite.coe_toFinset]

private lemma subset_twinVertices_and_ncard_inter_eq_one_squareResolvingSet {r : ℕ} (hr : 2 ≤ r) :
    (squareResolvingSet r : Set (Fin r → Fin 4)) ⊆
        ((cycleGraph 4).sierpinskiGraph r).twinVertices ∧
      ∀ C ∈ ((cycleGraph 4).sierpinskiGraph r).twinSets,
        ((squareResolvingSet r : Set (Fin r → Fin 4)) ∩ C).ncard = 1 := by
  classical
  let G := (cycleGraph 4).sierpinskiGraph r
  let S : Set (Fin r → Fin 4) := squareResolvingSet r
  set T := (Set.toFinite G.twinSets).toFinset
  have hpart : (T : Set (Set (Fin r → Fin 4))) = G.twinSets := Set.Finite.coe_toFinset _
  have hgen : G.IsMetricGenerator S := isMetricGenerator_squareResolvingSet (by omega)
  have hC_ge : ∀ C ∈ T, 1 ≤ (S ∩ C).ncard := by
    intro C hC
    have hC' : C ∈ G.twinSets := hpart ▸ Finset.mem_coe.mpr hC
    obtain ⟨u, huC, v, hvC, huv⟩ :=
      ((isTwinSet_iff_maximal G C).mp ((mem_twinSets G C).mp hC')).1
    have htw : G.IsTwin u v :=
      ((isTwinSet_iff_maximal G C).mp ((mem_twinSets G C).mp hC')).2.1 huC hvC huv
    obtain ⟨z, hzS, hzab⟩ := hgen.inter_pair_nonempty_of_isTwin htw
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨z, hzS, by rcases hzab with rfl | rfl <;> assumption⟩
  have hsum_SC : ∑ C ∈ T, (S ∩ C).ncard = (S ∩ G.twinVertices).ncard :=
    sum_ncard_inter_twinSets_sierpinskiSquare r S
  have hT_card : T.card = (squareResolvingSet r).card := by
    rw [← Set.ncard_coe_finset T, hpart, ncard_twinSets_sierpinskiGraph_cycleGraph_four hr,
      card_squareResolvingSet hr]
  have hle_Scard : (S ∩ G.twinVertices).ncard ≤ (squareResolvingSet r).card := by
    simpa [S, Set.ncard_coe_finset] using
      Set.ncard_le_ncard Set.inter_subset_left (squareResolvingSet r).finite_toSet
  have hT_le_sum : T.card ≤ ∑ C ∈ T, (S ∩ C).ncard := by
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum hC_ge
  have hsum_eq : ∑ C ∈ T, (S ∩ C).ncard = T.card := by omega
  have hsub : S ⊆ G.twinVertices := by
    have hinter_eq : S ∩ G.twinVertices = S :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left
        (by rw [← hsum_SC, hsum_eq, hT_card, Set.ncard_coe_finset])
        (squareResolvingSet r).finite_toSet
    exact hinter_eq ▸ Set.inter_subset_right
  refine ⟨hsub, fun C hC ↦ ?_⟩
  have hCT : C ∈ T := Finset.mem_coe.mp (hpart.symm ▸ hC)
  by_contra hne
  have hlt := Finset.sum_lt_sum hC_ge ⟨C, hCT, lt_of_le_of_ne (hC_ge C hCT) (Ne.symm hne)⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
  omega

/-- For `2 ≤ r`, every vertex in `squareResolvingSet r` is a twin vertex of
`(cycleGraph 4).sierpinskiGraph r`. -/
theorem subset_twinVertices_squareResolvingSet {r : ℕ} (hr : 2 ≤ r) :
    (squareResolvingSet r : Set (Fin r → Fin 4)) ⊆
      ((cycleGraph 4).sierpinskiGraph r).twinVertices :=
  (subset_twinVertices_and_ncard_inter_eq_one_squareResolvingSet hr).1

/-- For `2 ≤ r`, every twin set of `(cycleGraph 4).sierpinskiGraph r` contains a unique element of
`squareResolvingSet r`. -/
theorem ncard_inter_squareResolvingSet_eq_one_of_mem_twinSets {r : ℕ} (hr : 2 ≤ r)
    {C : Set (Fin r → Fin 4)} (hC : C ∈ ((cycleGraph 4).sierpinskiGraph r).twinSets) :
    ((squareResolvingSet r : Set (Fin r → Fin 4)) ∩ C).ncard = 1 :=
  (subset_twinVertices_and_ncard_inter_eq_one_squareResolvingSet hr).2 C hC

end ResolvingTwinIntersection

/-! ### 2. Exact Metric Dimensions and Bases of $S_{C_4}^r$ -/

section MainDimensions

private lemma three_le_natCard_sierpinskiSquare {r : ℕ} (hr : 1 ≤ r) :
    3 ≤ Nat.card (Fin r → Fin 4) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact le_trans (by decide : 3 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hr)

/-- Exact metric dimension of `(cycleGraph 4).sierpinskiGraph r` for `2 ≤ r`:
`dim(S_{C_4}^r) = 4 * (2 + 4 ^ (r - 2)) / 3`. -/
theorem metricDim_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).metricDim = 4 * (2 + 4 ^ (r - 2)) / 3 := by
  apply le_antisymm (metricDim_sierpinskiGraph_cycleGraph_four_le hr)
  have htw := (metricDim_and_faultTolerantMetricDim_twin_bounds
    (connected_sierpinskiGraph_cycleGraph_four r)).1
  rw [ncard_twinVertices_sierpinskiGraph_cycleGraph_four hr,
    ncard_twinSets_sierpinskiGraph_cycleGraph_four hr] at htw
  have hdvd : 3 ∣ 2 + 4 ^ (r - 2) := three_dvd_two_add_four_pow (r - 2)
  obtain ⟨m, hm⟩ := hdvd
  have h1 : 8 * (2 + 4 ^ (r - 2)) / 3 = 8 * m := by rw [hm]; omega
  have h2 : 4 * (2 + 4 ^ (r - 2)) / 3 = 4 * m := by rw [hm]; omega
  omega

/-- Exact edge metric dimension of `(cycleGraph 4).sierpinskiGraph r` for `2 ≤ r`:
`dim_E(S_{C_4}^r) = 4 * (2 + 4 ^ (r - 2)) / 3`. -/
theorem edgeMetricDim_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).edgeMetricDim = 4 * (2 + 4 ^ (r - 2)) / 3 := by
  apply le_antisymm (edgeMetricDim_sierpinskiGraph_cycleGraph_four_le hr)
  have htw :=
    (Connected.edgeMetric_twin_bounds_of_three_le_natCard
      (connected_sierpinskiGraph_cycleGraph_four r)
      (three_le_natCard_sierpinskiSquare (by omega))).1
  rw [ncard_twinVertices_sierpinskiGraph_cycleGraph_four hr,
    ncard_twinSets_sierpinskiGraph_cycleGraph_four hr] at htw
  obtain ⟨m, hm⟩ := three_dvd_two_add_four_pow (r - 2)
  have h1 : 8 * (2 + 4 ^ (r - 2)) / 3 = 8 * m := by rw [hm]; omega
  have h2 : 4 * (2 + 4 ^ (r - 2)) / 3 = 4 * m := by rw [hm]; omega
  omega

/-- Exact fault-tolerant metric dimension of `(cycleGraph 4).sierpinskiGraph r` for `2 ≤ r`:
`dim'(S_{C_4}^r) = 8 * (2 + 4 ^ (r - 2)) / 3`. -/
theorem faultTolerantMetricDim_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).faultTolerantMetricDim = 8 * (2 + 4 ^ (r - 2)) / 3 := by
  have hdim : ((cycleGraph 4).sierpinskiGraph r).metricDim =
      ((cycleGraph 4).sierpinskiGraph r).twinSets.ncard := by
    rw [metricDim_sierpinskiGraph_cycleGraph_four hr,
      ncard_twinSets_sierpinskiGraph_cycleGraph_four hr]
  have hft := (metricDim_and_faultTolerantMetricDim_twin_bounds
    (connected_sierpinskiGraph_cycleGraph_four r)).2.2
    (fun _ hC ↦ forall_mem_twinSets_ncard_eq_two_sierpinskiSquare hr hC) hdim
  rw [hft, ncard_twinSets_sierpinskiGraph_cycleGraph_four hr]
  obtain ⟨m, hm⟩ := three_dvd_two_add_four_pow (r - 2)
  rw [hm]
  omega

/-- Exact fault-tolerant edge metric dimension of `(cycleGraph 4).sierpinskiGraph r` for `2 ≤ r`:
`dim'_E(S_{C_4}^r) = 8 * (2 + 4 ^ (r - 2)) / 3`. -/
theorem faultTolerantEdgeMetricDim_sierpinskiGraph_cycleGraph_four {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).faultTolerantEdgeMetricDim =
      8 * (2 + 4 ^ (r - 2)) / 3 := by
  apply le_antisymm
  · exact (bipartite_edgeMetricDim_le_of_metric
      (connected_sierpinskiGraph_cycleGraph_four r)
      (isBipartite_sierpinskiGraph_cycleGraph_four r)).2.trans_eq
      (faultTolerantMetricDim_sierpinskiGraph_cycleGraph_four hr)
  · exact (ncard_twinVertices_sierpinskiGraph_cycleGraph_four hr).symm.trans_le
      (Connected.edgeMetric_twin_bounds_of_three_le_natCard
        (connected_sierpinskiGraph_cycleGraph_four r)
        (three_le_natCard_sierpinskiSquare (by omega))).2

/-- Combined natural-number formulas for all four metric dimensions of
`(cycleGraph 4).sierpinskiGraph r` when `2 ≤ r`:
(i) `dim(S_{C_4}^r) = dim_E(S_{C_4}^r) = 4 * (2 + 4 ^ (r - 2)) / 3`, and
(ii) `dim'(S_{C_4}^r) = dim'_E(S_{C_4}^r) = 8 * (2 + 4 ^ (r - 2)) / 3`. -/
theorem sierpinskiGraph_cycleGraph_four_dimensions {r : ℕ} (hr : 2 ≤ r) :
    (((cycleGraph 4).sierpinskiGraph r).metricDim =
        ((cycleGraph 4).sierpinskiGraph r).edgeMetricDim ∧
      ((cycleGraph 4).sierpinskiGraph r).edgeMetricDim = 4 * (2 + 4 ^ (r - 2)) / 3) ∧
    (((cycleGraph 4).sierpinskiGraph r).faultTolerantMetricDim =
        ((cycleGraph 4).sierpinskiGraph r).faultTolerantEdgeMetricDim ∧
      ((cycleGraph 4).sierpinskiGraph r).faultTolerantEdgeMetricDim =
        8 * (2 + 4 ^ (r - 2)) / 3) := by
  rw [metricDim_sierpinskiGraph_cycleGraph_four hr,
    edgeMetricDim_sierpinskiGraph_cycleGraph_four hr,
    faultTolerantMetricDim_sierpinskiGraph_cycleGraph_four hr,
    faultTolerantEdgeMetricDim_sierpinskiGraph_cycleGraph_four hr]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- Exact rational-fraction form of all four metric dimensions of
`(cycleGraph 4).sierpinskiGraph r` for `2 ≤ r`, without natural-number floor division:
(i) `(dim(S_{C_4}^r) : ℚ) = (dim_E(S_{C_4}^r) : ℚ) = (4 / 3 : ℚ) * (2 + 4 ^ (r - 2))`, and
(ii) `(dim'(S_{C_4}^r) : ℚ) = (dim'_E(S_{C_4}^r) : ℚ) = (8 / 3 : ℚ) * (2 + 4 ^ (r - 2))`. -/
theorem sierpinskiGraph_cycleGraph_four_dimensions_rat {r : ℕ} (hr : 2 ≤ r) :
    ((((cycleGraph 4).sierpinskiGraph r).metricDim : ℚ) =
        (((cycleGraph 4).sierpinskiGraph r).edgeMetricDim : ℚ) ∧
      (((cycleGraph 4).sierpinskiGraph r).edgeMetricDim : ℚ) =
        (4 / 3 : ℚ) * (2 + 4 ^ (r - 2))) ∧
    ((((cycleGraph 4).sierpinskiGraph r).faultTolerantMetricDim : ℚ) =
        (((cycleGraph 4).sierpinskiGraph r).faultTolerantEdgeMetricDim : ℚ) ∧
      (((cycleGraph 4).sierpinskiGraph r).faultTolerantEdgeMetricDim : ℚ) =
        (8 / 3 : ℚ) * (2 + 4 ^ (r - 2))) := by
  obtain ⟨m, hm⟩ := three_dvd_two_add_four_pow (r - 2)
  have h4 : (4 * (2 + 4 ^ (r - 2)) / 3 : ℕ) = 4 * m := by rw [hm]; omega
  have h8 : (8 * (2 + 4 ^ (r - 2)) / 3 : ℕ) = 8 * m := by rw [hm]; omega
  have hq : (2 : ℚ) + 4 ^ (r - 2) = 3 * (m : ℚ) := by exact_mod_cast hm
  rw [metricDim_sierpinskiGraph_cycleGraph_four hr,
    edgeMetricDim_sierpinskiGraph_cycleGraph_four hr,
    faultTolerantMetricDim_sierpinskiGraph_cycleGraph_four hr,
    faultTolerantEdgeMetricDim_sierpinskiGraph_cycleGraph_four hr, h4, h8, hq]
  push_cast
  exact ⟨⟨rfl, by ring⟩, ⟨rfl, by ring⟩⟩

/-- For `2 ≤ r`, `squareResolvingSet r` is a metric basis of `(cycleGraph 4).sierpinskiGraph r`. -/
theorem isMetricBasis_squareResolvingSet {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).IsMetricBasis
      (squareResolvingSet r : Set (Fin r → Fin 4)) := by
  rw [isMetricBasis_coe_finset_iff]
  exact ⟨isMetricGenerator_squareResolvingSet (by omega),
    (card_squareResolvingSet hr).trans (metricDim_sierpinskiGraph_cycleGraph_four hr).symm⟩

/-- For `2 ≤ r`, `squareResolvingSet r` is an edge metric basis of
`(cycleGraph 4).sierpinskiGraph r`. -/
theorem isEdgeMetricBasis_squareResolvingSet {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).IsEdgeMetricBasis
      (squareResolvingSet r : Set (Fin r → Fin 4)) := by
  rw [isEdgeMetricBasis_coe_finset_iff]
  exact ⟨isEdgeMetricGenerator_squareResolvingSet (by omega),
    (card_squareResolvingSet hr).trans (edgeMetricDim_sierpinskiGraph_cycleGraph_four hr).symm⟩

/-- For `2 ≤ r`, the set of twin vertices `((cycleGraph 4).sierpinskiGraph r).twinVertices` is a
fault-tolerant metric basis of `(cycleGraph 4).sierpinskiGraph r`. -/
theorem isFaultTolerantMetricBasis_twinVertices_sierpinskiSquare {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).IsFaultTolerantMetricBasis
      ((cycleGraph 4).sierpinskiGraph r).twinVertices := by
  rw [isFaultTolerantMetricBasis_iff]
  refine ⟨Set.toFinite _,
    isFaultTolerantMetricGenerator_twinVertices_of_forall_ncard_eq_two
      (fun _ hC ↦ forall_mem_twinSets_ncard_eq_two_sierpinskiSquare hr hC)
      ((metricDim_sierpinskiGraph_cycleGraph_four hr).trans
        (ncard_twinSets_sierpinskiGraph_cycleGraph_four hr).symm),
    (ncard_twinVertices_sierpinskiGraph_cycleGraph_four hr).trans
      (faultTolerantMetricDim_sierpinskiGraph_cycleGraph_four hr).symm⟩

/-- For `2 ≤ r`, the set of twin vertices `((cycleGraph 4).sierpinskiGraph r).twinVertices` is a
fault-tolerant edge metric basis of `(cycleGraph 4).sierpinskiGraph r`. -/
theorem isFaultTolerantEdgeMetricBasis_twinVertices_sierpinskiSquare {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).IsFaultTolerantEdgeMetricBasis
      ((cycleGraph 4).sierpinskiGraph r).twinVertices := by
  have hftm := (isFaultTolerantMetricBasis_twinVertices_sierpinskiSquare hr).2.1
  rw [isFaultTolerantEdgeMetricBasis_iff]
  exact ⟨Set.toFinite _,
    (bipartite_edgeMetric_of_metric (connected_sierpinskiGraph_cycleGraph_four r)
      (isBipartite_sierpinskiGraph_cycleGraph_four r)).2 hftm,
    (ncard_twinVertices_sierpinskiGraph_cycleGraph_four hr).trans
      (faultTolerantEdgeMetricDim_sierpinskiGraph_cycleGraph_four hr).symm⟩

/-- For `2 ≤ r`, `(cycleGraph 4).sierpinskiGraph r` satisfies the exact fault-tolerant doubling
identities `dim'(S_{C_4}^r) = 2 * dim(S_{C_4}^r)` and
`dim'_E(S_{C_4}^r) = 2 * dim_E(S_{C_4}^r)`. -/
theorem faultTolerantMetricDim_sierpinskiSquare_eq_two_mul_metricDim {r : ℕ} (hr : 2 ≤ r) :
    ((cycleGraph 4).sierpinskiGraph r).faultTolerantMetricDim =
        2 * ((cycleGraph 4).sierpinskiGraph r).metricDim ∧
      ((cycleGraph 4).sierpinskiGraph r).faultTolerantEdgeMetricDim =
        2 * ((cycleGraph 4).sierpinskiGraph r).edgeMetricDim := by
  have hdim : ((cycleGraph 4).sierpinskiGraph r).metricDim =
      ((cycleGraph 4).sierpinskiGraph r).twinSets.ncard :=
    (metricDim_sierpinskiGraph_cycleGraph_four hr).trans
      (ncard_twinSets_sierpinskiGraph_cycleGraph_four hr).symm
  have h1 := faultTolerantMetricDim_eq_two_mul_metricDim_of_forall_ncard_eq_two
    (fun _ hC ↦ forall_mem_twinSets_ncard_eq_two_sierpinskiSquare hr hC) hdim
  refine ⟨h1, ?_⟩
  obtain ⟨⟨hm, _⟩, ⟨hft, _⟩⟩ := sierpinskiGraph_cycleGraph_four_dimensions hr
  omega

end MainDimensions

/-! ### 3. Boundary Case $r = 1$ and Concrete Evaluations at $r = 2, 3, 4$ -/

section BoundaryAndEvaluations

private lemma isTwin_sierpinskiOne_zero_two :
    ((cycleGraph 4).sierpinskiGraph 1).IsTwin (Function.const (Fin 1) 0)
      (Function.const (Fin 1) 2) :=
  isTwin_sierpinskiGraph_cycleGraph_four_one_zero_two.1

private lemma isTwin_sierpinskiOne_one_three :
    ((cycleGraph 4).sierpinskiGraph 1).IsTwin (Function.const (Fin 1) 1)
      (Function.const (Fin 1) 3) := by
  rw [isTwin_sierpinskiGraph_cycleGraph_four_iff_isFalseTwin le_rfl, isFalseTwin_iff]
  refine ⟨fun h ↦ absurd (congrFun h 0) (by decide), Set.ext fun z ↦ ?_⟩
  simp only [mem_neighborSet]
  rw [← sierpinskiSquareOneIso.map_adj_iff, ← sierpinskiSquareOneIso.map_adj_iff,
    sierpinskiSquareOneIso_apply, sierpinskiSquareOneIso_apply, sierpinskiSquareOneIso_apply]
  generalize z 0 = a
  fin_cases a <;> decide

/-- At `r = 1`, `(cycleGraph 4).sierpinskiGraph 1 ≃g cycleGraph 4` has dimensions
`metricDim = 2`, `edgeMetricDim = 2`, `faultTolerantMetricDim = 4`, and
`faultTolerantEdgeMetricDim = 4` (showing `2 ≤ r` is sharp in the `(4 / 3)(2 + 4 ^ (r - 2))`
formula). -/
theorem sierpinskiGraph_cycleGraph_four_one_dimensions :
    ((cycleGraph 4).sierpinskiGraph 1).metricDim = 2 ∧
      ((cycleGraph 4).sierpinskiGraph 1).edgeMetricDim = 2 ∧
      ((cycleGraph 4).sierpinskiGraph 1).faultTolerantMetricDim = 4 ∧
      ((cycleGraph 4).sierpinskiGraph 1).faultTolerantEdgeMetricDim = 4 := by
  let G := (cycleGraph 4).sierpinskiGraph 1
  have hconn : G.Connected := connected_sierpinskiGraph_cycleGraph_four 1
  have hbip : G.IsBipartite := isBipartite_sierpinskiGraph_cycleGraph_four 1
  have hcard1 : (squareResolvingSet 1).card = 2 := by
    rw [squareResolvingSet_one]
    exact Finset.card_pair fun h ↦ absurd (congrFun h 0) (by decide)
  have hmd_le : G.metricDim ≤ 2 :=
    (metricDim_le_of_isMetricGenerator (isMetricGenerator_squareResolvingSet le_rfl)).trans_eq
      hcard1
  have hemd_le : G.edgeMetricDim ≤ 2 :=
    (edgeMetricDim_le_of_isEdgeMetricGenerator
      (isEdgeMetricGenerator_squareResolvingSet le_rfl)).trans_eq hcard1
  have htw_sub : (Set.univ : Set (Fin 1 → Fin 4)) ⊆ G.twinVertices := by
    intro x _
    rw [mem_twinVertices]
    have hx : x = Function.const (Fin 1) (x 0) := funext fun i ↦ by fin_cases i; rfl
    rw [hx]
    generalize x 0 = a
    fin_cases a
    · exact ⟨_, isTwin_sierpinskiOne_zero_two⟩
    · exact ⟨_, isTwin_sierpinskiOne_one_three⟩
    · exact ⟨_, isTwin_sierpinskiOne_zero_two.symm⟩
    · exact ⟨_, isTwin_sierpinskiOne_one_three.symm⟩
  have htw_ncard : G.twinVertices.ncard = 4 := by
    have h4 : (Set.univ : Set (Fin 1 → Fin 4)).ncard = 4 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
      norm_num
    refine le_antisymm
      ((Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq h4) ?_
    exact h4.symm.trans_le (Set.ncard_le_ncard htw_sub (Set.toFinite _))
  have hts_le : G.twinSets.ncard ≤ 2 := by
    have h2 : 2 * G.twinSets.ncard ≤ G.twinVertices.ncard := by
      classical
      set T := (Set.toFinite G.twinSets).toFinset
      have hpart : (T : Set (Set (Fin 1 → Fin 4))) = G.twinSets := Set.Finite.coe_toFinset _
      have hsum := sum_ncard_inter_twinSets_sierpinskiSquare 1 Set.univ
      simp only [Set.univ_inter] at hsum
      have hge2 : ∀ C ∈ T, 2 ≤ C.ncard := fun C hC ↦
        two_le_ncard_of_mem_twinSets (hpart ▸ Finset.mem_coe.mpr hC)
      have hle_sum : 2 * T.card ≤ ∑ C ∈ T, C.ncard := by
        simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hge2
      rw [← Set.ncard_coe_finset T, hpart] at hle_sum
      exact hle_sum.trans_eq hsum
    omega
  have hmd_ge : 2 ≤ G.metricDim := by
    have h := (metricDim_and_faultTolerantMetricDim_twin_bounds hconn).1
    omega
  have hemd_ge : 2 ≤ G.edgeMetricDim := by
    have h := (Connected.edgeMetric_twin_bounds_of_three_le_natCard hconn
      (three_le_natCard_sierpinskiSquare le_rfl)).1
    omega
  have hftm_le : G.faultTolerantMetricDim ≤ 4 :=
    (faultTolerantMetricDim_le_card G).trans_eq (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num)
  have hftm_ge : 4 ≤ G.faultTolerantMetricDim :=
    htw_ncard.symm.trans_le (metricDim_and_faultTolerantMetricDim_twin_bounds hconn).2.1
  have hfte_le : G.faultTolerantEdgeMetricDim ≤ 4 :=
    (bipartite_edgeMetricDim_le_of_metric hconn hbip).2.trans hftm_le
  have hfte_ge : 4 ≤ G.faultTolerantEdgeMetricDim :=
    htw_ncard.symm.trans_le (Connected.edgeMetric_twin_bounds_of_three_le_natCard hconn
      (three_le_natCard_sierpinskiSquare le_rfl)).2
  exact ⟨le_antisymm hmd_le hmd_ge, le_antisymm hemd_le hemd_ge,
    le_antisymm hftm_le hftm_ge, le_antisymm hfte_le hfte_ge⟩

/-- Concrete evaluation at `r = 2`: `dim = dim_E = 4` and `dim' = dim'_E = 8`. -/
theorem sierpinskiGraph_cycleGraph_four_two_dimensions :
    ((cycleGraph 4).sierpinskiGraph 2).metricDim = 4 ∧
      ((cycleGraph 4).sierpinskiGraph 2).edgeMetricDim = 4 ∧
      ((cycleGraph 4).sierpinskiGraph 2).faultTolerantMetricDim = 8 ∧
      ((cycleGraph 4).sierpinskiGraph 2).faultTolerantEdgeMetricDim = 8 := by
  rw [metricDim_sierpinskiGraph_cycleGraph_four (by decide),
    edgeMetricDim_sierpinskiGraph_cycleGraph_four (by decide),
    faultTolerantMetricDim_sierpinskiGraph_cycleGraph_four (by decide),
    faultTolerantEdgeMetricDim_sierpinskiGraph_cycleGraph_four (by decide)]
  norm_num

/-- Concrete evaluation at `r = 3`: `dim = dim_E = 8` and `dim' = dim'_E = 16`. -/
theorem sierpinskiGraph_cycleGraph_four_three_dimensions :
    ((cycleGraph 4).sierpinskiGraph 3).metricDim = 8 ∧
      ((cycleGraph 4).sierpinskiGraph 3).edgeMetricDim = 8 ∧
      ((cycleGraph 4).sierpinskiGraph 3).faultTolerantMetricDim = 16 ∧
      ((cycleGraph 4).sierpinskiGraph 3).faultTolerantEdgeMetricDim = 16 := by
  rw [metricDim_sierpinskiGraph_cycleGraph_four (by decide),
    edgeMetricDim_sierpinskiGraph_cycleGraph_four (by decide),
    faultTolerantMetricDim_sierpinskiGraph_cycleGraph_four (by decide),
    faultTolerantEdgeMetricDim_sierpinskiGraph_cycleGraph_four (by decide)]
  norm_num

/-- Concrete evaluation at `r = 4`: `dim = dim_E = 24` and `dim' = dim'_E = 48`. -/
theorem sierpinskiGraph_cycleGraph_four_four_dimensions :
    ((cycleGraph 4).sierpinskiGraph 4).metricDim = 24 ∧
      ((cycleGraph 4).sierpinskiGraph 4).edgeMetricDim = 24 ∧
      ((cycleGraph 4).sierpinskiGraph 4).faultTolerantMetricDim = 48 ∧
      ((cycleGraph 4).sierpinskiGraph 4).faultTolerantEdgeMetricDim = 48 := by
  rw [metricDim_sierpinskiGraph_cycleGraph_four (by decide),
    edgeMetricDim_sierpinskiGraph_cycleGraph_four (by decide),
    faultTolerantMetricDim_sierpinskiGraph_cycleGraph_four (by decide),
    faultTolerantEdgeMetricDim_sierpinskiGraph_cycleGraph_four (by decide)]
  norm_num

end BoundaryAndEvaluations

/-! ### 4. Section 5 Comparison Graph (`dim(G) = 2`, `dim'(G) = 5 > 2 * dim(G)`) -/

section ComparisonGraph

/-- The `11`-vertex comparison graph from Section 5 (`\label{fteg}`), consisting of the `6`-cycle
`0 - 1 - 2 - 3 - 4 - 5 - 0` together with pendant edges `{2, 6}`, `{3, 7}`, `{4, 8}`, `{8, 9}`, and
`{8, 10}`, which satisfies `metricDim = 2` and `faultTolerantMetricDim = 5 > 2 * metricDim`. -/
def ftComparisonGraph : SimpleGraph (Fin 11) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0),
     s(2, 6), s(3, 7), s(4, 8), s(8, 9), s(8, 10)}

/-- Definitional expansion of `SimpleGraph.ftComparisonGraph`. -/
theorem ftComparisonGraph_def :
    ftComparisonGraph =
      SimpleGraph.fromEdgeSet
        ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0),
          s(2, 6), s(3, 7), s(4, 8), s(8, 9), s(8, 10)} : Set (Sym2 (Fin 11))) := rfl

/-- Adjacency characterization of `SimpleGraph.ftComparisonGraph`. -/
@[simp, grind =]
theorem ftComparisonGraph_adj (u v : Fin 11) :
    ftComparisonGraph.Adj u v ↔
      (s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
        s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 0) ∨ s(u, v) = s(2, 6) ∨ s(u, v) = s(3, 7) ∨
        s(u, v) = s(4, 8) ∨ s(u, v) = s(8, 9) ∨ s(u, v) = s(8, 10)) ∧ u ≠ v := by
  simp [ftComparisonGraph]

/-- Decidable adjacency instance for `SimpleGraph.ftComparisonGraph`. -/
instance instDecidableRelFtComparisonGraphAdj : DecidableRel ftComparisonGraph.Adj := fun u v ↦
  decidable_of_iff
    ((s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 0) ∨ s(u, v) = s(2, 6) ∨ s(u, v) = s(3, 7) ∨
      s(u, v) = s(4, 8) ∨ s(u, v) = s(8, 9) ∨ s(u, v) = s(8, 10)) ∧ u ≠ v)
    (ftComparisonGraph_adj u v).symm

private def ftDistVec : Fin 11 → Fin 11 → ℕ
  | 0 => ![0, 1, 2, 3, 2, 1, 3, 4, 3, 4, 4]
  | 1 => ![1, 0, 1, 2, 3, 2, 2, 3, 4, 5, 5]
  | 2 => ![2, 1, 0, 1, 2, 3, 1, 2, 3, 4, 4]
  | 3 => ![3, 2, 1, 0, 1, 2, 2, 1, 2, 3, 3]
  | 4 => ![2, 3, 2, 1, 0, 1, 3, 2, 1, 2, 2]
  | 5 => ![1, 2, 3, 2, 1, 0, 4, 3, 2, 3, 3]
  | 6 => ![3, 2, 1, 2, 3, 4, 0, 3, 4, 5, 5]
  | 7 => ![4, 3, 2, 1, 2, 3, 3, 0, 3, 4, 4]
  | 8 => ![3, 4, 3, 2, 1, 2, 4, 3, 0, 1, 1]
  | 9 => ![4, 5, 4, 3, 2, 3, 5, 4, 1, 0, 2]
  | 10 => ![4, 5, 4, 3, 2, 3, 5, 4, 1, 2, 0]

private lemma ftDistVec_self : ∀ u : Fin 11, ftDistVec u u = 0 := by decide

private lemma ftDistVec_adj_step :
    ∀ u v w : Fin 11, ftComparisonGraph.Adj u v → ftDistVec u w ≤ 1 + ftDistVec v w := by decide

private lemma ftDistVec_pred_exists :
    ∀ u w : Fin 11, u ≠ w →
      ∃ v : Fin 11, ftComparisonGraph.Adj u v ∧ ftDistVec v w + 1 = ftDistVec u w := by decide

private lemma edist_ftComparisonGraph_le_ftDistVec :
    ∀ k : ℕ, ∀ u w : Fin 11, ftDistVec u w = k → ftComparisonGraph.edist u w ≤ k
  | 0, u, w, hk => by
    have heq : u = w := by
      revert hk
      fin_cases u <;> fin_cases w <;> decide
    subst heq
    simp
  | k + 1, u, w, hk => by
    have hne : u ≠ w := fun heq ↦ by
      rw [heq, ftDistVec_self] at hk
      omega
    obtain ⟨v, huv, hvw⟩ := ftDistVec_pred_exists u w hne
    have ih := edist_ftComparisonGraph_le_ftDistVec k v w (by omega)
    calc
      ftComparisonGraph.edist u w ≤ ftComparisonGraph.edist u v + ftComparisonGraph.edist v w :=
        SimpleGraph.edist_triangle
      _ ≤ 1 + (k : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr huv).le ih
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; ac_rfl

private lemma edist_ftComparisonGraph_eq (u w : Fin 11) :
    ftComparisonGraph.edist u w = ftDistVec u w := by
  refine le_antisymm (edist_ftComparisonGraph_le_ftDistVec (ftDistVec u w) u w rfl) ?_
  refine le_iInf fun p ↦ ?_
  suffices ∀ {a b : Fin 11} (q : ftComparisonGraph.Walk a b), ftDistVec a b ≤ q.length from
    Nat.cast_le.mpr (this p)
  intro a b q
  induction q with
  | nil => simp [ftDistVec_self]
  | @cons x y z hxy _ ih =>
    have hstep := ftDistVec_adj_step x y z hxy
    rw [Walk.length_cons]
    omega

/-- `SimpleGraph.ftComparisonGraph` is connected. -/
theorem connected_ftComparisonGraph : ftComparisonGraph.Connected := by
  refine ⟨fun u w ↦ reachable_of_edist_ne_top ?_⟩
  rw [edist_ftComparisonGraph_eq]
  exact ENat.natCast_ne_top _

private lemma dist_ftComparisonGraph_eq (u w : Fin 11) :
    ftComparisonGraph.dist u w = ftDistVec u w := by
  rw [SimpleGraph.dist, edist_ftComparisonGraph_eq, ENat.toNat_natCast]

private lemma isMetricGenerator_of_decide_ftComparisonGraph (S : Finset (Fin 11))
    (hdec : ∀ x y : Fin 11, x ≠ y → ∃ v ∈ S, ftDistVec v x ≠ ftDistVec v y) :
    ftComparisonGraph.IsMetricGenerator (S : Set (Fin 11)) := by
  rw [connected_ftComparisonGraph.isMetricGenerator_iff_dist]
  intro x y hxy
  obtain ⟨v, hv, hne⟩ := hdec x y hxy
  exact ⟨v, hv, by simpa [dist_ftComparisonGraph_eq] using hne⟩

private lemma isMetricGenerator_ftComparisonGraph_zero_nine :
    ftComparisonGraph.IsMetricGenerator (({0, 9} : Finset (Fin 11)) : Set (Fin 11)) :=
  isMetricGenerator_of_decide_ftComparisonGraph {0, 9} (by decide)

private lemma not_singleton_resolves_ftComparisonGraph :
    ∀ w : Fin 11, ∃ x y : Fin 11, x ≠ y ∧ ftDistVec w x = ftDistVec w y := by decide

/-- Exact metric dimension of `SimpleGraph.ftComparisonGraph`: `metricDim = 2`. -/
theorem metricDim_ftComparisonGraph : ftComparisonGraph.metricDim = 2 := by
  apply le_antisymm
  · exact (metricDim_le_of_isMetricGenerator
      isMetricGenerator_ftComparisonGraph_zero_nine).trans_eq (by decide)
  · obtain ⟨S, hcard, hS⟩ := ftComparisonGraph.exists_finset_card_eq_metricDim
    rw [← hcard]
    by_contra hlt
    have h1 : 1 ≤ S.card := hcard ▸ one_le_metricDim_of_nontrivial ftComparisonGraph
    have hcard1 : S.card = 1 := by omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard1
    obtain ⟨x, y, hxy, heq⟩ := not_singleton_resolves_ftComparisonGraph w
    rw [connected_ftComparisonGraph.isMetricGenerator_iff_dist] at hS
    obtain ⟨v, hv, hne⟩ := hS hxy
    have hvw : v = w := Finset.mem_singleton.mp hv
    subst hvw
    exact hne (by simpa [dist_ftComparisonGraph_eq] using heq)

/-- `{0, 9}` is a metric basis of `SimpleGraph.ftComparisonGraph`. -/
theorem isMetricBasis_ftComparisonGraph :
    ftComparisonGraph.IsMetricBasis ({0, 9} : Set (Fin 11)) := by
  have hcoe : (({0, 9} : Finset (Fin 11)) : Set (Fin 11)) = ({0, 9} : Set (Fin 11)) := by simp
  rw [← hcoe, isMetricBasis_coe_finset_iff]
  exact ⟨isMetricGenerator_ftComparisonGraph_zero_nine,
    (by decide : ({0, 9} : Finset (Fin 11)).card = 2).trans metricDim_ftComparisonGraph.symm⟩

private lemma isFaultTolerantMetricGenerator_ftComparisonGraph_five :
    ftComparisonGraph.IsFaultTolerantMetricGenerator
      (({0, 5, 6, 9, 10} : Finset (Fin 11)) : Set (Fin 11)) := by
  rw [connected_ftComparisonGraph.isFaultTolerantMetricGenerator_iff_exists_two_dist]
  intro x y hxy
  have hdec : ∀ a b : Fin 11, a ≠ b →
      ∃ u ∈ ({0, 5, 6, 9, 10} : Finset (Fin 11)),
        ∃ v ∈ ({0, 5, 6, 9, 10} : Finset (Fin 11)),
          u ≠ v ∧ ftDistVec u a ≠ ftDistVec u b ∧ ftDistVec v a ≠ ftDistVec v b := by decide
  obtain ⟨u, hu, v, hv, huv, hdu, hdv⟩ := hdec x y hxy
  exact ⟨u, hu, v, hv, huv,
    by simpa [dist_ftComparisonGraph_eq] using hdu,
    by simpa [dist_ftComparisonGraph_eq] using hdv⟩

private lemma ftResolvers_9_10 :
    ∀ w : Fin 11, ftDistVec w 9 ≠ ftDistVec w 10 → w = 9 ∨ w = 10 := by decide

private lemma ftResolvers_1_6 :
    ∀ w : Fin 11, ftDistVec w 1 ≠ ftDistVec w 6 →
      w ∈ ({0, 1, 5, 6} : Finset (Fin 11)) := by decide

private lemma ftResolvers_0_7 :
    ∀ w : Fin 11, ftDistVec w 0 ≠ ftDistVec w 7 →
      w ∈ ({0, 1, 3, 5, 7} : Finset (Fin 11)) := by decide

private lemma ftResolvers_2_7 :
    ∀ w : Fin 11, ftDistVec w 2 ≠ ftDistVec w 7 →
      w ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)) := by decide

private lemma ftResolvers_0_2 :
    ∀ w : Fin 11, ftDistVec w 0 ≠ ftDistVec w 2 →
      w ∈ ({0, 2, 3, 5, 6, 7} : Finset (Fin 11)) := by decide

/-- Exact fault-tolerant metric dimension of `SimpleGraph.ftComparisonGraph`:
`faultTolerantMetricDim = 5`. -/
theorem faultTolerantMetricDim_ftComparisonGraph :
    ftComparisonGraph.faultTolerantMetricDim = 5 := by
  apply le_antisymm
  · exact (faultTolerantMetricDim_le_of_isFaultTolerantMetricGenerator
      isFaultTolerantMetricGenerator_ftComparisonGraph_five).trans_eq (by decide)
  · obtain ⟨F, hcard, hF⟩ := ftComparisonGraph.exists_finset_card_eq_faultTolerantMetricDim
    rw [← hcard]
    have htwo :=
      (connected_ftComparisonGraph.isFaultTolerantMetricGenerator_iff_exists_two_dist
        (F : Set (Fin 11))).mp hF
    have hpair : ∀ x y : Fin 11, x ≠ y →
        ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ ftDistVec u x ≠ ftDistVec u y ∧
          ftDistVec v x ≠ ftDistVec v y := fun x y hxy ↦ by
      obtain ⟨u, hu, v, hv, huv, hdu, hdv⟩ := htwo hxy
      exact ⟨u, hu, v, hv, huv,
        by simpa [dist_ftComparisonGraph_eq] using hdu,
        by simpa [dist_ftComparisonGraph_eq] using hdv⟩
    have h9_10 : (9 : Fin 11) ∈ F ∧ (10 : Fin 11) ∈ F := by
      obtain ⟨u, huF, v, hvF, huv, hdu, hdv⟩ := hpair 9 10 (by decide)
      rcases ftResolvers_9_10 u hdu with rfl | rfl <;>
        rcases ftResolvers_9_10 v hdv with rfl | rfl
      · exact (huv rfl).elim
      · exact ⟨huF, hvF⟩
      · exact ⟨hvF, huF⟩
      · exact (huv rfl).elim
    by_contra hlt
    let A : Finset (Fin 11) := F \ {9, 10}
    have hsub910 : ({9, 10} : Finset (Fin 11)) ⊆ F := by
      rintro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact h9_10.1; exact h9_10.2]
    have hA_card_le : A.card ≤ 2 := by
      have hsd := Finset.card_sdiff_of_subset hsub910
      have hp : ({9, 10} : Finset (Fin 11)).card = 2 := by decide
      change (F \ {9, 10}).card ≤ 2
      omega
    have hmemA : ∀ w ∈ F, w ≠ 9 → w ≠ 10 → w ∈ A := fun w hwF h9 h10 ↦ by
      simp [A, hwF, h9, h10]
    obtain ⟨u₁, hu₁F, v₁, hv₁F, huv₁, hdu₁, hdv₁⟩ := hpair 1 6 (by decide)
    have hu₁4 := ftResolvers_1_6 u₁ hdu₁
    have hv₁4 := ftResolvers_1_6 v₁ hdv₁
    have hu₁A : u₁ ∈ A := hmemA u₁ hu₁F
      (by rintro rfl; revert hu₁4; decide) (by rintro rfl; revert hu₁4; decide)
    have hv₁A : v₁ ∈ A := hmemA v₁ hv₁F
      (by rintro rfl; revert hv₁4; decide) (by rintro rfl; revert hv₁4; decide)
    have hA_eq : A = {u₁, v₁} := (Finset.eq_of_subset_of_card_le
      (by rintro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption)
      (hA_card_le.trans_eq (Finset.card_pair huv₁).symm)).symm
    have hA_sub4 : A ⊆ {0, 1, 5, 6} := by
      rw [hA_eq]
      rintro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have h5_notMem : (5 : Fin 11) ∉ A := by
      intro h5A
      obtain ⟨a, haF, b, hbF, hab, hda, hdb⟩ := hpair 2 7 (by decide)
      have ha27 := ftResolvers_2_7 a hda
      have hb27 := ftResolvers_2_7 b hdb
      have haA : a ∈ A := hmemA a haF
        (by rintro rfl; revert ha27; decide) (by rintro rfl; revert ha27; decide)
      have hbA : b ∈ A := hmemA b hbF
        (by rintro rfl; revert hb27; decide) (by rintro rfl; revert hb27; decide)
      have ha5 : a ≠ 5 := by rintro rfl; revert ha27; decide
      have hb5 : b ≠ 5 := by rintro rfl; revert hb27; decide
      have h3 : ({5, a, b} : Finset (Fin 11)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ha5.symm, hb5.symm]), Finset.card_pair hab]
      have hle := Finset.card_le_card (show ({5, a, b} : Finset (Fin 11)) ⊆ A from by
        rintro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption)
      omega
    have h6_notMem : (6 : Fin 11) ∉ A := by
      intro h6A
      obtain ⟨a, haF, b, hbF, hab, hda, hdb⟩ := hpair 0 7 (by decide)
      have ha07 := ftResolvers_0_7 a hda
      have hb07 := ftResolvers_0_7 b hdb
      have haA : a ∈ A := hmemA a haF
        (by rintro rfl; revert ha07; decide) (by rintro rfl; revert ha07; decide)
      have hbA : b ∈ A := hmemA b hbF
        (by rintro rfl; revert hb07; decide) (by rintro rfl; revert hb07; decide)
      have ha6 : a ≠ 6 := by rintro rfl; revert ha07; decide
      have hb6 : b ≠ 6 := by rintro rfl; revert hb07; decide
      have h3 : ({6, a, b} : Finset (Fin 11)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ha6.symm, hb6.symm]), Finset.card_pair hab]
      have hle := Finset.card_le_card (show ({6, a, b} : Finset (Fin 11)) ⊆ A from by
        rintro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption)
      omega
    have hA_sub01 : A ⊆ {0, 1} := fun z hz ↦ by
      have hz4 := hA_sub4 hz
      have hz5 : z ≠ 5 := fun h ↦ h5_notMem (h ▸ hz)
      have hz6 : z ≠ 6 := fun h ↦ h6_notMem (h ▸ hz)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
      rcases hz4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hz5 rfl).elim
      · exact (hz6 rfl).elim
    obtain ⟨p, hpF, q, hqF, hpq, hdp, hdq⟩ := hpair 0 2 (by decide)
    have hp02 := ftResolvers_0_2 p hdp
    have hq02 := ftResolvers_0_2 q hdq
    have hpA : p ∈ A := hmemA p hpF
      (by rintro rfl; revert hp02; decide) (by rintro rfl; revert hp02; decide)
    have hqA : q ∈ A := hmemA q hqF
      (by rintro rfl; revert hq02; decide) (by rintro rfl; revert hq02; decide)
    have h1_not02 : (1 : Fin 11) ∉ ({0, 2, 3, 5, 6, 7} : Finset (Fin 11)) := by decide
    have hp0 : p = 0 := by
      rcases Finset.mem_insert.mp (hA_sub01 hpA) with rfl | hp1
      · rfl
      · exact (h1_not02 (Finset.mem_singleton.mp hp1 ▸ hp02)).elim
    have hq0 : q = 0 := by
      rcases Finset.mem_insert.mp (hA_sub01 hqA) with rfl | hq1
      · rfl
      · exact (h1_not02 (Finset.mem_singleton.mp hq1 ▸ hq02)).elim
    exact hpq (hp0.trans hq0.symm)

/-- `{0, 5, 6, 9, 10}` is a fault-tolerant metric basis of `SimpleGraph.ftComparisonGraph`. -/
theorem isFaultTolerantMetricBasis_ftComparisonGraph :
    ftComparisonGraph.IsFaultTolerantMetricBasis ({0, 5, 6, 9, 10} : Set (Fin 11)) := by
  have hcoe : (({0, 5, 6, 9, 10} : Finset (Fin 11)) : Set (Fin 11)) =
      ({0, 5, 6, 9, 10} : Set (Fin 11)) := by simp
  rw [← hcoe, isFaultTolerantMetricBasis_coe_finset_iff]
  exact ⟨isFaultTolerantMetricGenerator_ftComparisonGraph_five,
    (by decide : ({0, 5, 6, 9, 10} : Finset (Fin 11)).card = 5).trans
      faultTolerantMetricDim_ftComparisonGraph.symm⟩

/-- Strict inequality `2 * dim(G) < dim'(G)` witnessed by `SimpleGraph.ftComparisonGraph`
(`2 * 2 < 5`). -/
theorem two_mul_metricDim_lt_faultTolerantMetricDim_ftComparisonGraph :
    2 * ftComparisonGraph.metricDim < ftComparisonGraph.faultTolerantMetricDim := by
  rw [metricDim_ftComparisonGraph, faultTolerantMetricDim_ftComparisonGraph]
  decide

end ComparisonGraph

end Papers.arxiv_2404_00771
