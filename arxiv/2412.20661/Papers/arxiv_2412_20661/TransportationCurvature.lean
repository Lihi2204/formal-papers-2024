module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sawyer Jack Robertson, "A Comparative Study of Curvature on Trees", arXiv:2412.20661
(source file version_2_rev2.tex, 2025-10-31), https://arxiv.org/abs/2412.20661. Original paper
copyright (c) 2025 Sawyer Jack Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2412_20661.TreeBeckmann

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Explicit Transportation Distance and Curvature Formulas on Trees

This module evaluates the shortest-path 1-Wasserstein distance between `α`-lazy weighted random
walk measures on finite trees via the Beckmann subtree-mass flow formula, and deduces exact
closed-form expressions for weighted and combinatorial Ollivier–Ricci and Lin–Lu–Yau curvatures.

## Main declarations

- **Geodesic edge sign function**: `Papers.arxiv_2412_20661.geodesicSign`,
  `Papers.arxiv_2412_20661.geodesicSign_def`,
  `Papers.arxiv_2412_20661.geodesicSign_of_mem_edges`,
  `Papers.arxiv_2412_20661.geodesicSign_of_not_mem_edges`,
  `Papers.arxiv_2412_20661.mem_edges_uniquePath_iff_mem_support_of_adj`,
  `Papers.arxiv_2412_20661.mem_edges_uniquePath_iff_dist_eq_of_adj`,
  `Papers.arxiv_2412_20661.geodesicSign_eq_neg_one_iff_adj_geodesic`,
  `Papers.arxiv_2412_20661.geodesicSign_of_adj_eq`,
  `Papers.arxiv_2412_20661.mem_edges_uniquePath_comm`,
  `Papers.arxiv_2412_20661.geodesicSign_symm`,
  `Papers.arxiv_2412_20661.IsTree.sum_weighted_geodesicSign`,
  `Papers.arxiv_2412_20661.IsTree.sum_unweighted_geodesicSign`.
- **1-Wasserstein distance between lazy random walk measures on trees**:
  `Papers.arxiv_2412_20661.IsTree.graphTransportDist_lazyWalkMeasure_of_adj`,
  `Papers.arxiv_2412_20661.IsTree.graphTransportDist_lazyWalkMeasure_of_adj_of_le`,
  `Papers.arxiv_2412_20661.IsTree.graphTransportDist_lazyWalkMeasure_of_adj_of_half_le`,
  `Papers.arxiv_2412_20661.IsTree.graphTransportDist_lazyWalkMeasure_of_not_adj`.
- **Weighted and combinatorial Ollivier–Ricci curvature on trees**:
  `Papers.arxiv_2412_20661.IsTree.ollivierRicciWeighted_of_adj`,
  `Papers.arxiv_2412_20661.IsTree.ollivierRicciWeighted_of_adj_of_le`,
  `Papers.arxiv_2412_20661.IsTree.ollivierRicciWeighted_of_adj_of_half_le`,
  `Papers.arxiv_2412_20661.IsTree.ollivierRicciWeighted_of_not_adj`,
  `Papers.arxiv_2412_20661.IsTree.ollivierRicci_combinatorial_of_adj_of_gt`,
  `Papers.arxiv_2412_20661.IsTree.ollivierRicci_combinatorial_of_adj_of_le`,
  `Papers.arxiv_2412_20661.IsTree.ollivierRicci_combinatorial_of_adj_of_half_le`,
  `Papers.arxiv_2412_20661.IsTree.ollivierRicci_combinatorial_of_not_adj`.
- **Weighted and combinatorial Lin–Lu–Yau curvature on trees**:
  `Papers.arxiv_2412_20661.IsTree.tendsto_ollivierRicciWeighted_div_one_sub`,
  `Papers.arxiv_2412_20661.IsTree.linLuYauWeighted_eq`,
  `Papers.arxiv_2412_20661.IsTree.linLuYau_combinatorial_eq`.

## Source correspondence

Corresponds to `version_2_rev2.tex` (arXiv:2412.20661), Section 3
(`\label{sec:transportation}`):
- `\label{thm:wass-on-trees}`: `geodesicSign`, `IsTree.graphTransportDist_lazyWalkMeasure_of_adj`,
  `IsTree.graphTransportDist_lazyWalkMeasure_of_adj_of_le`,
  `IsTree.graphTransportDist_lazyWalkMeasure_of_adj_of_half_le`, and
  `IsTree.graphTransportDist_lazyWalkMeasure_of_not_adj`.
- `\label{thm:orc-curv}`: `IsTree.ollivierRicciWeighted_of_adj`,
  `IsTree.ollivierRicciWeighted_of_adj_of_le`, `IsTree.ollivierRicciWeighted_of_adj_of_half_le`,
  and `IsTree.ollivierRicciWeighted_of_not_adj`.
- `\label{thm:orc-curv-combinatorial}`: `IsTree.ollivierRicci_combinatorial_of_adj_of_gt`,
  `IsTree.ollivierRicci_combinatorial_of_adj_of_le`,
  `IsTree.ollivierRicci_combinatorial_of_adj_of_half_le`, and
  `IsTree.ollivierRicci_combinatorial_of_not_adj`.
- `\label{thm:lly-curv}`: `IsTree.tendsto_ollivierRicciWeighted_div_one_sub` and
  `IsTree.linLuYauWeighted_eq`.
- `\label{thm:lly-curv-combinatorial}`: `IsTree.linLuYau_combinatorial_eq`.

-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2412_20661

/-! ### 1. Geodesic Sign Function and Neighbor Sums -/

section GeodesicSign

variable {V : Type*}

/-- The **geodesic edge sign** `σ_{ix}` relative to the unique geodesic between `i` and `j` in a
tree `T`, equal to `-1` if `s(i, x)` lies on `(hT.uniquePath i j).edges` and `1` otherwise. -/
noncomputable def geodesicSign (T : SimpleGraph V) (hT : T.IsTree) (i j x : V) : ℝ := by
  classical
  exact if s(i, x) ∈ (hT.uniquePath i j).edges then (-1 : ℝ) else 1

/-- Definitional formula for `geodesicSign` with decidable edge membership. -/
theorem geodesicSign_def (T : SimpleGraph V) (hT : T.IsTree) (i j x : V)
    [Decidable (s(i, x) ∈ (hT.uniquePath i j).edges)] :
    geodesicSign T hT i j x = if s(i, x) ∈ (hT.uniquePath i j).edges then (-1 : ℝ) else 1 := by
  unfold geodesicSign
  by_cases h : s(i, x) ∈ (hT.uniquePath i j).edges <;> simp [h]

/-- If `s(i, x)` lies on the unique geodesic between `i` and `j`, then `geodesicSign` equals
`-1`. -/
@[simp, grind =]
theorem geodesicSign_of_mem_edges {T : SimpleGraph V} (hT : T.IsTree) {i j x : V}
    (hx : s(i, x) ∈ (hT.uniquePath i j).edges) :
    geodesicSign T hT i j x = -1 := by
  classical
  rw [geodesicSign_def T, ite_eq_left hx]

/-- If `s(i, x)` does not lie on the unique geodesic between `i` and `j`, then `geodesicSign`
equals `1`. -/
@[simp, grind =]
theorem geodesicSign_of_not_mem_edges {T : SimpleGraph V} (hT : T.IsTree) {i j x : V}
    (hx : s(i, x) ∉ (hT.uniquePath i j).edges) :
    geodesicSign T hT i j x = 1 := by
  classical
  rw [geodesicSign_def T, ite_eq_right hx]

/-- For an edge `T.Adj i x` in a tree, the edge `s(i, x)` lies on the geodesic from `i` to `j`
if and only if `x` lies on the geodesic support. -/
theorem mem_edges_uniquePath_iff_mem_support_of_adj {T : SimpleGraph V} (hT : T.IsTree)
    {i j x : V} (hix : T.Adj i x) :
    s(i, x) ∈ (hT.uniquePath i j).edges ↔ x ∈ (hT.uniquePath i j).support := by
  refine ⟨Walk.snd_mem_support_of_mem_edges (hT.uniquePath i j), fun hx ↦ ?_⟩
  have hsplit := hT.uniquePath_append_of_mem_support hx
  have hix_path : hT.uniquePath i x = Walk.cons hix Walk.nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simpa using hix.ne))).symm
  rw [← hsplit, hix_path, Walk.cons_append, Walk.nil_append, Walk.edges_cons]
  simp

/-- For an edge `T.Adj i x` in a tree, `s(i, x)` lies on the geodesic from `i` to `j` if and only
if `T.dist x j + 1 = T.dist i j`. -/
theorem mem_edges_uniquePath_iff_dist_eq_of_adj {T : SimpleGraph V} (hT : T.IsTree)
    {i j x : V} (hix : T.Adj i x) :
    s(i, x) ∈ (hT.uniquePath i j).edges ↔ T.dist x j + 1 = T.dist i j := by
  rw [mem_edges_uniquePath_iff_mem_support_of_adj hT hix]
  have hanc : x ∈ (hT.uniquePath i j).support ↔ T.dist i x + T.dist x j = T.dist i j :=
    hT.isAncestor_iff_dist_add_dist_eq
  rw [hanc, dist_eq_one_iff_adj.mpr hix, add_comm]

/-- For an edge `T.Adj i x` in a tree, `geodesicSign T hT i j x = -1` holds if and only if
`s(i, x)` lies on the geodesic from `i` to `j`, equivalently `x` lies on the geodesic support,
equivalently `T.dist x j + 1 = T.dist i j`. -/
theorem geodesicSign_eq_neg_one_iff_adj_geodesic {T : SimpleGraph V} (hT : T.IsTree)
    {i j x : V} (hix : T.Adj i x) :
    geodesicSign T hT i j x = -1 ↔
      (s(i, x) ∈ (hT.uniquePath i j).edges ∧
        x ∈ (hT.uniquePath i j).support ∧
        T.dist x j + 1 = T.dist i j) := by
  have h1 := mem_edges_uniquePath_iff_mem_support_of_adj hT (j := j) hix
  have h2 := mem_edges_uniquePath_iff_dist_eq_of_adj hT (j := j) hix
  classical
  rw [geodesicSign_def T]
  refine ⟨fun h ↦ ?_, fun h ↦ ite_eq_left h.1⟩
  split_ifs at h with hm
  · exact ⟨hm, h1.mp hm, h2.mp hm⟩
  · norm_num at h

/-- When `i` and `j` are adjacent in a tree, the unique geodesic has single edge `s(i, j)`, so
`geodesicSign T hT i j x` equals `-1` if `x = j` and `1` otherwise. -/
theorem geodesicSign_of_adj_eq {T : SimpleGraph V} (hT : T.IsTree) {i j : V} (hij : T.Adj i j)
    (x : V) [Decidable (x = j)] :
    geodesicSign T hT i j x = if x = j then (-1 : ℝ) else 1 := by
  have hp : hT.uniquePath i j = Walk.cons hij Walk.nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simpa using hij.ne))).symm
  have hmem : s(i, x) ∈ (hT.uniquePath i j).edges ↔ x = j := by
    rw [hp, Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd h2.1 hij.ne),
      fun h ↦ Or.inl ⟨rfl, h⟩⟩
  by_cases hxj : x = j
  · rw [ite_eq_left hxj, geodesicSign_of_mem_edges hT (hmem.mpr hxj)]
  · rw [ite_eq_right hxj, geodesicSign_of_not_mem_edges hT (hmem.not.mpr hxj)]

/-- An edge lies on `hT.uniquePath i j` if and only if it lies on `hT.uniquePath j i`. -/
theorem mem_edges_uniquePath_comm {T : SimpleGraph V} (hT : T.IsTree) (i j : V) (e : Sym2 V) :
    e ∈ (hT.uniquePath i j).edges ↔ e ∈ (hT.uniquePath j i).edges := by
  rw [← hT.uniquePath_reverse i j, Walk.edges_reverse, List.mem_reverse]

/-- Reversing the geodesic endpoints leaves edge membership unchanged, so `geodesicSign T hT i j x`
equals the edge-membership sign against `(hT.uniquePath j i).edges`. -/
theorem geodesicSign_symm {T : SimpleGraph V} (hT : T.IsTree) (i j x : V)
    [Decidable (s(i, x) ∈ (hT.uniquePath j i).edges)] :
    geodesicSign T hT i j x =
      if s(i, x) ∈ (hT.uniquePath j i).edges then (-1 : ℝ) else 1 := by
  classical
  rw [geodesicSign_def T]
  by_cases h : s(i, x) ∈ (hT.uniquePath j i).edges
  · simp [h, (mem_edges_uniquePath_comm hT i j _).mpr h]
  · have h' : s(i, x) ∉ (hT.uniquePath i j).edges :=
      fun hm ↦ h ((mem_edges_uniquePath_comm hT i j _).mp hm)
    simp [h, h']

private lemma IsTree.existsUnique_neighbor_mem_edges_uniquePath {T : SimpleGraph V}
    (hT : T.IsTree) {i j : V} (hij : i ≠ j) :
    ∃! x : V, T.Adj i x ∧ s(i, x) ∈ (hT.uniquePath i j).edges := by
  let p := hT.uniquePath i j
  have hnotnil : ¬p.Nil := Walk.not_nil_of_ne hij
  let x₀ : V := p.snd
  have hadj : T.Adj i x₀ := p.adj_snd hnotnil
  have hx₀_edge : s(i, x₀) ∈ p.edges :=
    (mem_edges_uniquePath_iff_mem_support_of_adj hT hadj).mpr (p.getVert_mem_support 1)
  refine ⟨x₀, ⟨hadj, hx₀_edge⟩, fun x ⟨hix, hxe⟩ ↦ ?_⟩
  have h1 : hT.IsChild i i x := ⟨hix, hT.isAncestor_root i x⟩
  have h2 : hT.IsChild i i x₀ := ⟨hadj, hT.isAncestor_root i x₀⟩
  have hj1 : j ∈ hT.sector i x := by
    rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr hix]
    have hd := (mem_edges_uniquePath_iff_dist_eq_of_adj hT hix).mp hxe
    omega
  have hj2 : j ∈ hT.sector i x₀ := by
    rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr hadj]
    have hd := (mem_edges_uniquePath_iff_dist_eq_of_adj hT hadj).mp hx₀_edge
    omega
  by_contra hne
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne h1 h2 hne) hj1 hj2

private lemma sum_neighborFinset_erase_weighted {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [T.LocallyFinite] {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) (α : ℝ) {i x₀ : V}
    (hx₀ : T.Adj i x₀) :
    ∑ x ∈ (T.neighborFinset i).erase x₀, w i x * (1 - α) / weightedDeg T w i =
      (1 - α) * (1 - w i x₀ / weightedDeg T w i) := by
  have hdi : 0 < weightedDeg T w i := IsPosEdgeWeight.weightedDeg_pos_of_adj hw hx₀
  have hmem : x₀ ∈ T.neighborFinset i := (mem_neighborFinset T i x₀).mpr hx₀
  have hfull : ∑ x ∈ T.neighborFinset i, w i x * (1 - α) / weightedDeg T w i = 1 - α := by
    calc ∑ x ∈ T.neighborFinset i, w i x * (1 - α) / weightedDeg T w i
        = (∑ x ∈ T.neighborFinset i, w i x) * (1 - α) / weightedDeg T w i := by
          rw [← Finset.sum_div, Finset.sum_mul]
      _ = weightedDeg T w i * (1 - α) / weightedDeg T w i := by
          rw [weightedDeg_eq_sum_neighborFinset T]
      _ = 1 - α := mul_div_cancel_left₀ (1 - α) hdi.ne'
  have hadd := Finset.add_sum_erase (T.neighborFinset i)
    (fun x ↦ w i x * (1 - α) / weightedDeg T w i) hmem
  linarith [show w i x₀ * (1 - α) / weightedDeg T w i = (1 - α) * (w i x₀ / weightedDeg T w i)
    by ring]

/-- In a finite tree with positive edge weights, for distinct vertices `i ≠ j` and the unique
neighbor `x₀` of `i` on the geodesic `hT.uniquePath i j`, the weighted geodesic-sign neighbor sum
at `i` equals `1 - 2 * w i x₀ / weightedDeg T w i`. -/
theorem IsTree.sum_weighted_geodesicSign [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {i j x₀ : V}
    (hx₀_adj : T.Adj i x₀) (hx₀_edge : s(i, x₀) ∈ (hT.uniquePath i j).edges) :
    ∑ x ∈ T.neighborFinset i, w i x * geodesicSign T hT i j x / weightedDeg T w i =
      1 - 2 * w i x₀ / weightedDeg T w i := by
  classical
  have hij : i ≠ j := by
    rintro rfl
    rw [hT.uniquePath_self, Walk.edges_nil] at hx₀_edge
    exact List.not_mem_nil hx₀_edge
  obtain ⟨y, -, hy_uniq⟩ := IsTree.existsUnique_neighbor_mem_edges_uniquePath hT hij
  have hx₀_eq : x₀ = y := hy_uniq x₀ ⟨hx₀_adj, hx₀_edge⟩
  have hmem : x₀ ∈ T.neighborFinset i := (mem_neighborFinset T i x₀).mpr hx₀_adj
  have hsplit := Finset.add_sum_erase (T.neighborFinset i)
    (fun x ↦ w i x * geodesicSign T hT i j x / weightedDeg T w i) hmem
  have hother : ∑ x ∈ (T.neighborFinset i).erase x₀,
      w i x * geodesicSign T hT i j x / weightedDeg T w i =
      ∑ x ∈ (T.neighborFinset i).erase x₀, w i x * (1 - 0) / weightedDeg T w i := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_ne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    have hx_adj : T.Adj i x := (mem_neighborFinset T i x).mp (Finset.mem_erase.mp hx).2
    have hx_not : s(i, x) ∉ (hT.uniquePath i j).edges := fun hxe ↦
      hx_ne ((hy_uniq x ⟨hx_adj, hxe⟩).trans hx₀_eq.symm)
    rw [geodesicSign_of_not_mem_edges hT hx_not, sub_zero]
  rw [← hsplit, hother, sum_neighborFinset_erase_weighted hw 0 hx₀_adj,
    geodesicSign_of_mem_edges hT hx₀_edge]
  ring

/-- In a finite tree with unit edge weights, for any distinct vertices `i ≠ j`, the unweighted
geodesic-sign neighbor sum at `i` equals `1 - 2 / (T.degree i : ℝ)`. -/
theorem IsTree.sum_unweighted_geodesicSign [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {i j : V} (hij : i ≠ j) :
    ∑ x ∈ T.neighborFinset i,
        (1 : ℝ) * geodesicSign T hT i j x / weightedDeg T (fun _ _ ↦ 1) i =
      1 - 2 / (T.degree i : ℝ) := by
  obtain ⟨x₀, ⟨hx₀_adj, hx₀_edge⟩, -⟩ := IsTree.existsUnique_neighbor_mem_edges_uniquePath hT hij
  have h := IsTree.sum_weighted_geodesicSign hT (isPosEdgeWeight_const T zero_lt_one)
    hx₀_adj hx₀_edge
  simpa [weightedDeg_one_eq_degree T i] using h

end GeodesicSign

/-! ### 2. 1-Wasserstein Distance Between Lazy Random Walk Measures on Trees -/

section WassersteinOnTrees

variable {V : Type*}

private lemma IsTree.subtreeMass_lazyWalkMeasure_of_notMem_and_ne {T : SimpleGraph V} [Fintype V]
    (hT : T.IsTree) (w : V → V → ℝ) (α : ℝ)
    {i u v : V} (huv : T.Adj u v) (hi : i ∉ T.bridgeReachSet u v) (hiv : i ≠ v) :
    subtreeMass T (lazyWalkMeasure T w α i) u v = 0 := by
  refine subtreeMass_eq_zero_of_forall fun k hk ↦ ?_
  have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
  have hnotadj : ¬T.Adj i k := by
    intro hik
    have hswap : i ∈ T.bridgeReachSet v u :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (hT.isBridge_of_adj huv) i).mpr hi
    have hki_eq := (hT.isBridge_of_adj huv).eq_of_mem_bridgeReachSet_of_adj_or_eq hk hswap
      (Or.inl hik.symm)
    exact hiv hki_eq.2
  exact lazyWalkMeasure_of_not_adj_of_ne w α hki hnotadj

private lemma IsTree.subtreeMass_lazyWalkMeasure_of_mem_and_ne {T : SimpleGraph V} [Fintype V]
    (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {i u v : V} (huv : T.Adj u v) (hi : i ∈ T.bridgeReachSet u v) (hiu : i ≠ u) :
    subtreeMass T (lazyWalkMeasure T w α i) u v = 1 := by
  have hi_not : i ∉ T.bridgeReachSet v u :=
    Set.disjoint_left.mp (hT.isBridge_of_adj huv).disjoint_bridgeReachSet hi
  have hzero := IsTree.subtreeMass_lazyWalkMeasure_of_notMem_and_ne hT w α huv.symm hi_not hiu
  have hsum := subtreeMass_add_swap hT (lazyWalkMeasure T w α i) huv
  have hnt : Nontrivial V := ⟨⟨u, v, huv.ne⟩⟩
  have hwt := isWeightVec_lazyWalkMeasure hw hα0 hα1
    (IsPosEdgeWeight.weightedDeg_pos_of_connected hw hT.connected i)
  rw [hzero, add_zero, hwt.sum_eq_one] at hsum
  exact hsum

private lemma IsTree.subtreeMass_lazyWalkMeasure_at_other {T : SimpleGraph V} [Fintype V]
    (hT : T.IsTree) {w : V → V → ℝ} {α : ℝ} {i x : V} (hix : T.Adj i x) :
    subtreeMass T (lazyWalkMeasure T w α i) x i = (1 - α) * w i x / weightedDeg T w i := by
  classical
  rw [subtreeMass_eq_sum_ite T, Finset.sum_eq_single x]
  · rw [ite_eq_left (T.self_mem_bridgeReachSet x i), lazyWalkMeasure_of_adj w α hix]
  · intro k _ hkx
    by_cases hk : k ∈ T.bridgeReachSet x i
    · rw [ite_eq_left hk]
      have hki : k ≠ i := fun h ↦
        (hT.isBridge_of_adj hix).notMem_bridgeReachSet_swap (h ▸ hk)
      have hnotadj : ¬T.Adj i k := by
        intro hik
        have heq := (hT.isBridge_of_adj hix).eq_of_mem_bridgeReachSet_of_adj_or_eq
          (T.self_mem_bridgeReachSet i x) hk (Or.inl hik)
        exact hkx heq.2
      exact lazyWalkMeasure_of_not_adj_of_ne w α hki hnotadj
    · rw [ite_eq_right hk]
  · exact fun hx ↦ absurd (Finset.mem_univ x) hx

private lemma IsTree.subtreeMass_lazyWalkMeasure_at_self {T : SimpleGraph V} [Fintype V]
    (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {i x : V} (hix : T.Adj i x) :
    subtreeMass T (lazyWalkMeasure T w α i) i x = 1 - (1 - α) * w i x / weightedDeg T w i := by
  have hsum := subtreeMass_add_swap hT (lazyWalkMeasure T w α i) hix
  have hwt := isWeightVec_lazyWalkMeasure hw hα0 hα1
    (IsPosEdgeWeight.weightedDeg_pos_of_adj hw hix)
  rw [IsTree.subtreeMass_lazyWalkMeasure_at_other hT hix, hwt.sum_eq_one] at hsum
  linarith

private lemma IsTree.mem_edges_uniquePath_iff_sep {T : SimpleGraph V} (hT : T.IsTree)
    {i j u v : V} (huv : T.Adj u v) :
    s(u, v) ∈ (hT.uniquePath i j).edges ↔
      (i ∈ T.bridgeReachSet u v ∧ j ∈ T.bridgeReachSet v u) ∨
      (i ∈ T.bridgeReachSet v u ∧ j ∈ T.bridgeReachSet u v) := by
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj huv
  have hbr' : T.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
  have hp := hT.uniquePath_isPath i j
  constructor
  · intro he
    by_cases hi : i ∈ T.bridgeReachSet u v
    · left
      refine ⟨hi, (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr j).mpr
        fun hj ↦ hbr.notMem_edges_of_isPath_of_mem_bridgeReachSet hp hi hj he⟩
    · right
      have hi' : i ∈ T.bridgeReachSet v u :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr i).mpr hi
      refine ⟨hi', ?_⟩
      by_contra hj
      have hj' : j ∈ T.bridgeReachSet v u :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr j).mpr hj
      have he' : s(v, u) ∈ (hT.uniquePath i j).edges := by rwa [Sym2.eq_swap]
      exact hbr'.notMem_edges_of_isPath_of_mem_bridgeReachSet hp hi' hj' he'
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · by_contra he
      exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet
        (Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges hi he
          (hT.uniquePath i j).end_mem_support) hj
    · by_contra he
      have he' : s(v, u) ∉ (hT.uniquePath i j).edges := by rwa [Sym2.eq_swap]
      exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hj
        (Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges hi he'
          (hT.uniquePath i j).end_mem_support)

private lemma IsTree.same_side_of_not_mem_edges_uniquePath {T : SimpleGraph V} (hT : T.IsTree)
    {i j u v : V} (huv : T.Adj u v) (he : s(u, v) ∉ (hT.uniquePath i j).edges) :
    (i ∈ T.bridgeReachSet u v ∧ j ∈ T.bridgeReachSet u v) ∨
      (i ∈ T.bridgeReachSet v u ∧ j ∈ T.bridgeReachSet v u) := by
  have hbr := hT.isBridge_of_adj huv
  have hsep := (IsTree.mem_edges_uniquePath_iff_sep hT huv).not.mp he
  push Not at hsep
  rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap u v i with hi | hi
  · exact Or.inl ⟨hi, not_not.mp
      ((hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr j).not.mp (hsep.1 hi))⟩
  · exact Or.inr ⟨hi, (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr j).mpr
      (hsep.2 hi)⟩

private lemma IsTree.edgeSubtreeFlowAbs_eq_zero_of_nonincident_off_path {T : SimpleGraph V}
    [Fintype V] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i j u v : V} (huv : T.Adj u v)
    (he : s(u, v) ∉ (hT.uniquePath i j).edges)
    (hiu : i ≠ u) (hiv : i ≠ v) (hju : j ≠ u) (hjv : j ≠ v) :
    edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) s(u, v) = 0 := by
  have hnt : Nontrivial V := ⟨⟨u, v, huv.ne⟩⟩
  have hμ := isWeightVec_lazyWalkMeasure hw hα0 hα1
    (IsPosEdgeWeight.weightedDeg_pos_of_connected hw hT.connected i)
  have hν := isWeightVec_lazyWalkMeasure hw hα0 hα1
    (IsPosEdgeWeight.weightedDeg_pos_of_connected hw hT.connected j)
  rw [edgeSubtreeFlowAbs_mk_of_adj hT (hμ.sum_eq_one.trans hν.sum_eq_one.symm) huv]
  rcases IsTree.same_side_of_not_mem_edges_uniquePath hT huv he with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [IsTree.subtreeMass_lazyWalkMeasure_of_mem_and_ne hT hw hα0 hα1 huv hi hiu,
      IsTree.subtreeMass_lazyWalkMeasure_of_mem_and_ne hT hw hα0 hα1 huv hj hju, sub_self, abs_zero]
  · have hi' := Set.disjoint_left.mp (hT.isBridge_of_adj huv).disjoint_bridgeReachSet.symm hi
    have hj' := Set.disjoint_left.mp (hT.isBridge_of_adj huv).disjoint_bridgeReachSet.symm hj
    rw [IsTree.subtreeMass_lazyWalkMeasure_of_notMem_and_ne hT w α huv hi' hiv,
      IsTree.subtreeMass_lazyWalkMeasure_of_notMem_and_ne hT w α huv hj' hjv, sub_self, abs_zero]

private lemma IsTree.edgeSubtreeFlowAbs_eq_of_incident_left_off_path {T : SimpleGraph V}
    [Fintype V] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i j x : V} (hij : i ≠ j) (hix : T.Adj i x)
    (he : s(i, x) ∉ (hT.uniquePath i j).edges) :
    edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) s(i, x) =
      w i x * (1 - α) / weightedDeg T w i := by
  have hnt : Nontrivial V := ⟨⟨i, x, hix.ne⟩⟩
  have hμ := isWeightVec_lazyWalkMeasure hw hα0 hα1
    (IsPosEdgeWeight.weightedDeg_pos_of_connected hw hT.connected i)
  have hν := isWeightVec_lazyWalkMeasure hw hα0 hα1
    (IsPosEdgeWeight.weightedDeg_pos_of_connected hw hT.connected j)
  rw [Sym2.eq_swap, edgeSubtreeFlowAbs_mk_of_adj hT
    (hμ.sum_eq_one.trans hν.sum_eq_one.symm) hix.symm]
  have hj_side : j ∈ T.bridgeReachSet i x := by
    rcases IsTree.same_side_of_not_mem_edges_uniquePath hT hix he with ⟨-, hj⟩ | ⟨hi', -⟩
    · exact hj
    · exact absurd hi' (hT.isBridge_of_adj hix).notMem_bridgeReachSet_swap
  have hj_not := Set.disjoint_left.mp (hT.isBridge_of_adj hix).disjoint_bridgeReachSet hj_side
  rw [IsTree.subtreeMass_lazyWalkMeasure_at_other hT hix,
    IsTree.subtreeMass_lazyWalkMeasure_of_notMem_and_ne hT w α hix.symm hj_not hij.symm, sub_zero,
    abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hα1) (hw.nonneg hix))
      (IsPosEdgeWeight.weightedDeg_pos_of_adj hw hix).le)]
  ring

private lemma IsTree.edgeSubtreeFlowAbs_eq_of_incident_right_off_path {T : SimpleGraph V}
    [Fintype V] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i j y : V} (hij : i ≠ j) (hjy : T.Adj j y)
    (he : s(j, y) ∉ (hT.uniquePath i j).edges) :
    edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) s(j, y) =
      w j y * (1 - α) / weightedDeg T w j := by
  rw [edgeSubtreeFlowAbs_comm T]
  exact IsTree.edgeSubtreeFlowAbs_eq_of_incident_left_off_path hT hw hα0 hα1 hij.symm hjy
    fun hm ↦ he ((mem_edges_uniquePath_comm hT i j _).mpr hm)

private lemma IsTree.sum_off_path_edgeSubtreeFlowAbs {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [Fintype T.edgeSet] [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i j x₀ y₀ : V} (hij : i ≠ j)
    (hx₀_adj : T.Adj i x₀) (hx₀_edge : s(i, x₀) ∈ (hT.uniquePath i j).edges)
    (hy₀_adj : T.Adj j y₀) (hy₀_edge : s(j, y₀) ∈ (hT.uniquePath i j).edges)
    [DecidablePred (· ∈ (hT.uniquePath i j).edges)] :
    (∑ e ∈ T.edgeFinset.filter (fun e ↦ e ∉ (hT.uniquePath i j).edges),
        edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) e) =
      (∑ x ∈ (T.neighborFinset i).erase x₀, w i x * (1 - α) / weightedDeg T w i) +
        ∑ y ∈ (T.neighborFinset j).erase y₀, w j y * (1 - α) / weightedDeg T w j := by
  let μ := lazyWalkMeasure T w α i
  let ν := lazyWalkMeasure T w α j
  let E_off := T.edgeFinset.filter (fun e ↦ e ∉ (hT.uniquePath i j).edges)
  let E_i : Finset (Sym2 V) := ((T.neighborFinset i).erase x₀).image (fun x ↦ s(i, x))
  let E_j : Finset (Sym2 V) := ((T.neighborFinset j).erase y₀).image (fun y ↦ s(j, y))
  obtain ⟨z₁, -, hz₁_uniq⟩ := IsTree.existsUnique_neighbor_mem_edges_uniquePath hT hij
  have hx₀_eq : x₀ = z₁ := hz₁_uniq x₀ ⟨hx₀_adj, hx₀_edge⟩
  obtain ⟨z₂, -, hz₂_uniq⟩ := IsTree.existsUnique_neighbor_mem_edges_uniquePath hT hij.symm
  have hy₀_edge' : s(j, y₀) ∈ (hT.uniquePath j i).edges :=
    (mem_edges_uniquePath_comm hT i j _).mp hy₀_edge
  have hy₀_eq : y₀ = z₂ := hz₂_uniq y₀ ⟨hy₀_adj, hy₀_edge'⟩
  have hEi_sub : E_i ⊆ E_off := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    have hx_ne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    have hx_adj : T.Adj i x := (mem_neighborFinset T i x).mp (Finset.mem_erase.mp hx).2
    exact Finset.mem_filter.mpr ⟨(T.mem_edgeFinset).mpr hx_adj, fun hmem ↦
      hx_ne ((hz₁_uniq x ⟨hx_adj, hmem⟩).trans hx₀_eq.symm)⟩
  have hEj_sub : E_j ⊆ E_off := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨y, hy, rfl⟩
    have hy_ne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
    have hy_adj : T.Adj j y := (mem_neighborFinset T j y).mp (Finset.mem_erase.mp hy).2
    exact Finset.mem_filter.mpr ⟨(T.mem_edgeFinset).mpr hy_adj, fun hmem ↦
      hy_ne ((hz₂_uniq y ⟨hy_adj, (mem_edges_uniquePath_comm hT i j _).mp hmem⟩).trans
        hy₀_eq.symm)⟩
  have hdisj : Disjoint E_i E_j := by
    rw [Finset.disjoint_left]
    intro e hei hej
    rcases Finset.mem_image.mp hei with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hej with ⟨y, -, heq⟩
    have hx_ne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    have hx_adj : T.Adj i x := (mem_neighborFinset T i x).mp (Finset.mem_erase.mp hx).2
    have hnot : s(i, x) ∉ (hT.uniquePath i j).edges := fun hmem ↦
      hx_ne ((hz₁_uniq x ⟨hx_adj, hmem⟩).trans hx₀_eq.symm)
    have heq' : s(j, y) = s(i, x) := heq
    rcases Sym2.eq_iff.mp heq' with ⟨hij', -⟩ | ⟨hji', -⟩
    · exact hij hij'.symm
    · have hadj_ij : T.Adj i j := hji'.symm ▸ hx_adj
      have hp : hT.uniquePath i j = Walk.cons hadj_ij Walk.nil :=
        (hT.uniquePath_eq_of_isPath
          (Walk.IsPath.cons Walk.IsPath.nil (by simpa using hadj_ij.ne))).symm
      have hij_edge : s(i, j) ∈ (hT.uniquePath i j).edges := by simp [hp]
      exact hnot (Eq.mp (congrArg (· ∈ (hT.uniquePath i j).edges)
        (congrArg (fun z ↦ s(i, z)) hji')) hij_edge)
  have hzero_rest : ∀ e ∈ E_off, e ∉ E_i ∪ E_j → edgeSubtreeFlowAbs T μ ν e = 0 := by
    intro e he hnot
    rw [Finset.mem_union, not_or] at hnot
    have he_adj : e ∈ T.edgeFinset := (Finset.mem_filter.mp he).1
    have he_off : e ∉ (hT.uniquePath i j).edges := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := (T.mem_edgeFinset).mp he_adj
      have hiu : i ≠ u := fun h ↦ by
        subst h
        exact hnot.1 (Finset.mem_image.mpr
          ⟨v, Finset.mem_erase.mpr ⟨fun hv ↦ he_off (hv ▸ hx₀_edge),
            (mem_neighborFinset T i v).mpr huv⟩, rfl⟩)
      have hiv : i ≠ v := fun h ↦ by
        subst h
        exact hnot.1 (Finset.mem_image.mpr
          ⟨u, Finset.mem_erase.mpr ⟨fun hu ↦ he_off (hu ▸ Sym2.eq_swap ▸ hx₀_edge),
            (mem_neighborFinset T i u).mpr huv.symm⟩, Sym2.eq_swap⟩)
      have hju : j ≠ u := fun h ↦ by
        subst h
        exact hnot.2 (Finset.mem_image.mpr
          ⟨v, Finset.mem_erase.mpr ⟨fun hv ↦ he_off (hv ▸ hy₀_edge),
            (mem_neighborFinset T j v).mpr huv⟩, rfl⟩)
      have hjv : j ≠ v := fun h ↦ by
        subst h
        exact hnot.2 (Finset.mem_image.mpr
          ⟨u, Finset.mem_erase.mpr ⟨fun hu ↦ he_off (hu ▸ Sym2.eq_swap ▸ hy₀_edge),
            (mem_neighborFinset T j u).mpr huv.symm⟩, Sym2.eq_swap⟩)
      exact IsTree.edgeSubtreeFlowAbs_eq_zero_of_nonincident_off_path hT hw hα0 hα1 huv he_off
        hiu hiv hju hjv
  rw [← Finset.sum_subset (Finset.union_subset hEi_sub hEj_sub) hzero_rest, Finset.sum_union hdisj]
  have hinj : ∀ z w₀ : V, Set.InjOn (fun x ↦ s(z, x)) ((T.neighborFinset z).erase w₀ : Set V) := by
    intro z w₀ a ha b _ hab
    have ha_adj : T.Adj z a := (mem_neighborFinset T z a).mp (Finset.mem_erase.mp ha).2
    have hab' : s(z, a) = s(z, b) := hab
    rcases Sym2.eq_iff.mp hab' with ⟨-, h⟩ | ⟨-, h2⟩
    · exact h
    · rw [h2] at ha_adj
      exact absurd ha_adj (T.loopless.irrefl z)
  rw [Finset.sum_image (hinj i x₀), Finset.sum_image (hinj j y₀)]
  congr 1
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_ne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    have hx_adj : T.Adj i x := (mem_neighborFinset T i x).mp (Finset.mem_erase.mp hx).2
    exact IsTree.edgeSubtreeFlowAbs_eq_of_incident_left_off_path hT hw hα0 hα1 hij hx_adj
      fun hmem ↦ hx_ne ((hz₁_uniq x ⟨hx_adj, hmem⟩).trans hx₀_eq.symm)
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy_ne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
    have hy_adj : T.Adj j y := (mem_neighborFinset T j y).mp (Finset.mem_erase.mp hy).2
    exact IsTree.edgeSubtreeFlowAbs_eq_of_incident_right_off_path hT hw hα0 hα1 hij hy_adj
      fun hmem ↦ hy_ne ((hz₂_uniq y ⟨hy_adj, (mem_edges_uniquePath_comm hT i j _).mp hmem⟩).trans
        hy₀_eq.symm)

/-- **1-Wasserstein distance between `α`-lazy random walk measures on a tree (adjacent general
case)**: for adjacent vertices `i ~ j` in a finite weighted tree `T` with positive edge weights `w`
and `α ∈ [0, 1]`, the shortest-path 1-Wasserstein distance between `lazyWalkMeasure T w α i` and
`lazyWalkMeasure T w α j` equals the off-geodesic neighbor transport sums at `i` and `j` plus
`|1 - (1 - α) * w i j * ((weightedDeg T w i)⁻¹ + (weightedDeg T w j)⁻¹)|`. -/
theorem IsTree.graphTransportDist_lazyWalkMeasure_of_adj [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i j : V} (hij : T.Adj i j) :
    T.graphTransportDist (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) =
      (∑ x ∈ (T.neighborFinset i).erase j, w i x * (1 - α) / weightedDeg T w i) +
        (∑ y ∈ (T.neighborFinset j).erase i, w j y * (1 - α) / weightedDeg T w j) +
        |1 - (1 - α) * w i j * ((weightedDeg T w i)⁻¹ + (weightedDeg T w j)⁻¹)| := by
  have hfin : Nonempty (Fintype T.edgeSet) := by classical exact ⟨inferInstance⟩
  obtain ⟨_⟩ := hfin
  have hμ := isWeightVec_lazyWalkMeasure hw hα0 hα1 (IsPosEdgeWeight.weightedDeg_pos_of_adj hw hij)
  have hν := isWeightVec_lazyWalkMeasure hw hα0 hα1
    (IsPosEdgeWeight.weightedDeg_pos_of_adj hw hij.symm)
  rw [IsTree.graphTransportDist_eq_sum_edgeFinset_abs_subtreeMass_sub hT hμ hν]
  have hp : hT.uniquePath i j = Walk.cons hij Walk.nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simpa using hij.ne))).symm
  have hij_edge : s(i, j) ∈ (hT.uniquePath i j).edges := by simp [hp]
  have hji_edge : s(j, i) ∈ (hT.uniquePath i j).edges := Sym2.eq_swap ▸ hij_edge
  rw [← Finset.sum_filter_add_sum_filter_not T.edgeFinset (· ∈ (hT.uniquePath i j).edges),
    IsTree.sum_off_path_edgeSubtreeFlowAbs hT hw hα0 hα1 hij.ne hij hij_edge hij.symm hji_edge]
  have hon : T.edgeFinset.filter (· ∈ (hT.uniquePath i j).edges) = {s(i, j)} := by
    ext e
    simp only [Finset.mem_filter, hp, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (T.mem_edgeFinset).mpr hij, h⟩⟩
  rw [hon, Finset.sum_singleton, edgeSubtreeFlowAbs_mk_of_adj hT
    (hμ.sum_eq_one.trans hν.sum_eq_one.symm) hij,
    IsTree.subtreeMass_lazyWalkMeasure_at_self hT hw hα0 hα1 hij,
    IsTree.subtreeMass_lazyWalkMeasure_at_other hT hij.symm, hw.symm j i]
  have hval : 1 - (1 - α) * w i j / weightedDeg T w i - (1 - α) * w i j / weightedDeg T w j =
      1 - (1 - α) * w i j * ((weightedDeg T w i)⁻¹ + (weightedDeg T w j)⁻¹) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hval]
  ring

/-- **1-Wasserstein distance between `α`-lazy random walk measures on a tree (adjacent threshold
case)**: when `i ~ j`, `α ∈ [0, 1)`, and
`w i j * ((weightedDeg T w i)⁻¹ + (weightedDeg T w j)⁻¹) ≤ (1 - α)⁻¹`, the distance equals
`1 + (1 - α)` times the sum of weighted geodesic-sign neighbor averages at `i` and `j`. -/
theorem IsTree.graphTransportDist_lazyWalkMeasure_of_adj_of_le [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {i j : V} (hij : T.Adj i j)
    (hle : w i j * ((weightedDeg T w i)⁻¹ + (weightedDeg T w j)⁻¹) ≤ (1 - α)⁻¹) :
    T.graphTransportDist (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) =
      1 + (1 - α) *
        ((∑ x ∈ T.neighborFinset i, w i x * geodesicSign T hT i j x / weightedDeg T w i) +
          (∑ y ∈ T.neighborFinset j, w j y * geodesicSign T hT j i y / weightedDeg T w j)) := by
  classical
  rw [IsTree.graphTransportDist_lazyWalkMeasure_of_adj hT hw hα0 hα1.le hij]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hmul : (1 - α) * (w i j * ((weightedDeg T w i)⁻¹ + (weightedDeg T w j)⁻¹)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hle h1α.le).trans_eq (mul_inv_cancel₀ h1α.ne')
  rw [abs_of_nonneg (by linarith)]
  have hp : hT.uniquePath i j = Walk.cons hij Walk.nil :=
    (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simpa using hij.ne))).symm
  have hp' : hT.uniquePath j i = Walk.cons hij.symm Walk.nil :=
    (hT.uniquePath_eq_of_isPath
      (Walk.IsPath.cons Walk.IsPath.nil (by simpa using hij.symm.ne))).symm
  rw [IsTree.sum_weighted_geodesicSign hT hw hij (by simp [hp]),
    IsTree.sum_weighted_geodesicSign hT hw hij.symm (by simp [hp']),
    sum_neighborFinset_erase_weighted hw α hij,
    sum_neighborFinset_erase_weighted hw α hij.symm, hw.symm j i]
  simp only [div_eq_mul_inv]
  ring

/-- **1-Wasserstein distance between `α`-lazy random walk measures on a tree (`α ≥ 1 / 2` adjacent
case)**: for adjacent vertices `i ~ j` in a finite weighted tree `T` with positive edge weights `w`
and `1 / 2 ≤ α ≤ 1`, the distance equals `1 + (1 - α)` times the sum of weighted geodesic-sign
neighbor averages at `i` and `j`. -/
theorem IsTree.graphTransportDist_lazyWalkMeasure_of_adj_of_half_le [Fintype V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    {i j : V} (hij : T.Adj i j) :
    T.graphTransportDist (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) =
      1 + (1 - α) *
        ((∑ x ∈ T.neighborFinset i, w i x * geodesicSign T hT i j x / weightedDeg T w i) +
          (∑ y ∈ T.neighborFinset j, w j y * geodesicSign T hT j i y / weightedDeg T w j)) := by
  classical
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · rw [IsTree.graphTransportDist_lazyWalkMeasure_of_adj hT hw (by norm_num) le_rfl hij]
    simp
  · refine IsTree.graphTransportDist_lazyWalkMeasure_of_adj_of_le hT hw (by linarith) hlt hij ?_
    have hle_i : w i j * (weightedDeg T w i)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (IsPosEdgeWeight.weightedDeg_pos_of_adj hw hij)]
      exact IsPosEdgeWeight.le_weightedDeg_of_adj hw hij
    have hle_j : w i j * (weightedDeg T w j)⁻¹ ≤ 1 := by
      rw [hw.symm i j, ← div_eq_mul_inv,
        div_le_one (IsPosEdgeWeight.weightedDeg_pos_of_adj hw hij.symm)]
      exact IsPosEdgeWeight.le_weightedDeg_of_adj hw hij.symm
    have h2 : 2 ≤ (1 - α)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (sub_pos.mpr hlt)]
      linarith
    linarith [mul_add (w i j) (weightedDeg T w i)⁻¹ (weightedDeg T w j)⁻¹]

/-- **1-Wasserstein distance between `α`-lazy random walk measures on a tree (non-adjacent case)**:
for distinct non-adjacent vertices `i ≠ j`, `¬ T.Adj i j` in a finite weighted tree `T` with
positive edge weights `w` and `α ∈ [0, 1]`, the distance equals `T.dist i j + (1 - α)` times the
sum of weighted geodesic-sign neighbor averages at `i` and `j`. -/
theorem IsTree.graphTransportDist_lazyWalkMeasure_of_not_adj [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i j : V} (hij : ¬T.Adj i j) (hne : i ≠ j) :
    T.graphTransportDist (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) =
      (T.dist i j : ℝ) + (1 - α) *
        ((∑ x ∈ T.neighborFinset i, w i x * geodesicSign T hT i j x / weightedDeg T w i) +
          (∑ y ∈ T.neighborFinset j, w j y * geodesicSign T hT j i y / weightedDeg T w j)) := by
  classical
  have hnt : Nontrivial V := ⟨⟨i, j, hne⟩⟩
  have hdi : 0 < weightedDeg T w i :=
    IsPosEdgeWeight.weightedDeg_pos_of_connected hw hT.connected i
  have hdj : 0 < weightedDeg T w j :=
    IsPosEdgeWeight.weightedDeg_pos_of_connected hw hT.connected j
  have hμ := isWeightVec_lazyWalkMeasure hw hα0 hα1 hdi
  have hν := isWeightVec_lazyWalkMeasure hw hα0 hα1 hdj
  have hsum : ∑ k : V, lazyWalkMeasure T w α i k = ∑ k : V, lazyWalkMeasure T w α j k :=
    hμ.sum_eq_one.trans hν.sum_eq_one.symm
  rw [IsTree.graphTransportDist_eq_sum_edgeFinset_abs_subtreeMass_sub hT hμ hν]
  obtain ⟨x₀, ⟨hx₀_adj, hx₀_edge⟩, hx₀_uniq⟩ :=
    IsTree.existsUnique_neighbor_mem_edges_uniquePath hT hne
  obtain ⟨y₀, ⟨hy₀_adj, hy₀_edge_rev⟩, hy₀_uniq⟩ :=
    IsTree.existsUnique_neighbor_mem_edges_uniquePath hT hne.symm
  have hy₀_edge : s(j, y₀) ∈ (hT.uniquePath i j).edges :=
    (mem_edges_uniquePath_comm hT i j _).mpr hy₀_edge_rev
  rw [← Finset.sum_filter_add_sum_filter_not T.edgeFinset (· ∈ (hT.uniquePath i j).edges),
    IsTree.sum_off_path_edgeSubtreeFlowAbs hT hw hα0 hα1 hne hx₀_adj hx₀_edge hy₀_adj hy₀_edge]
  let E_on := T.edgeFinset.filter (· ∈ (hT.uniquePath i j).edges)
  have hE_on_eq : E_on = (hT.uniquePath i j).edges.toFinset := by
    ext e
    simp only [E_on, Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(T.mem_edgeFinset).mpr
      ((hT.uniquePath i j).edges_subset_edgeSet h), h⟩⟩
  have hcard_on : E_on.card = T.dist i j := by
    rw [hE_on_eq, List.toFinset_card_of_nodup (hT.uniquePath_isPath i j).edges_nodup,
      Walk.length_edges, hT.uniquePath_length_eq_dist]
  have hdist_ge_two : 2 ≤ T.dist i j := by
    have hpos : 0 < T.dist i j := hT.connected.pos_dist_of_ne hne
    have hne_one : T.dist i j ≠ 1 := fun h1 ↦ hij (dist_eq_one_iff_adj.mp h1)
    omega
  have he_ne : s(i, x₀) ≠ s(j, y₀) := fun heq ↦
    (Sym2.eq_iff.mp heq).elim (fun h ↦ hne h.1) (fun h ↦ hij (h.2 ▸ hx₀_adj))
  have hx₀_on : s(i, x₀) ∈ E_on := hE_on_eq ▸ List.mem_toFinset.mpr hx₀_edge
  have hy₀_on : s(j, y₀) ∈ E_on := hE_on_eq ▸ List.mem_toFinset.mpr hy₀_edge
  have hval_x₀ : edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j)
      s(i, x₀) = 1 - (1 - α) * w i x₀ / weightedDeg T w i := by
    rw [edgeSubtreeFlowAbs_mk_of_adj hT hsum hx₀_adj,
      IsTree.subtreeMass_lazyWalkMeasure_at_self hT hw hα0 hα1 hx₀_adj]
    have hj_not : j ∉ T.bridgeReachSet i x₀ := by
      rcases (IsTree.mem_edges_uniquePath_iff_sep hT hx₀_adj).mp hx₀_edge with
        ⟨-, hj'⟩ | ⟨hi', -⟩
      · exact Set.disjoint_left.mp (hT.isBridge_of_adj hx₀_adj).disjoint_bridgeReachSet.symm hj'
      · exact absurd hi' (hT.isBridge_of_adj hx₀_adj).notMem_bridgeReachSet_swap
    rw [IsTree.subtreeMass_lazyWalkMeasure_of_notMem_and_ne hT w α hx₀_adj hj_not
      (fun h ↦ hij (h ▸ hx₀_adj)), sub_zero]
    have hle1 : (1 - α) * w i x₀ / weightedDeg T w i ≤ 1 := by
      rw [div_le_one hdi]
      calc (1 - α) * w i x₀ ≤ 1 * w i x₀ :=
            mul_le_mul_of_nonneg_right (by linarith) (hw.nonneg hx₀_adj)
        _ = w i x₀ := one_mul _
        _ ≤ weightedDeg T w i := IsPosEdgeWeight.le_weightedDeg_of_adj hw hx₀_adj
    exact abs_of_nonneg (by linarith)
  have hval_y₀ : edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j)
      s(j, y₀) = 1 - (1 - α) * w j y₀ / weightedDeg T w j := by
    rw [edgeSubtreeFlowAbs_comm T, edgeSubtreeFlowAbs_mk_of_adj hT hsum.symm hy₀_adj,
      IsTree.subtreeMass_lazyWalkMeasure_at_self hT hw hα0 hα1 hy₀_adj]
    have hi_not : i ∉ T.bridgeReachSet j y₀ := by
      rcases (IsTree.mem_edges_uniquePath_iff_sep hT hy₀_adj).mp hy₀_edge_rev with
        ⟨-, hi'⟩ | ⟨hj', -⟩
      · exact Set.disjoint_left.mp (hT.isBridge_of_adj hy₀_adj).disjoint_bridgeReachSet.symm hi'
      · exact absurd hj' (hT.isBridge_of_adj hy₀_adj).notMem_bridgeReachSet_swap
    rw [IsTree.subtreeMass_lazyWalkMeasure_of_notMem_and_ne hT w α hy₀_adj hi_not
      (fun h ↦ hij (h ▸ hy₀_adj).symm), sub_zero]
    have hle1 : (1 - α) * w j y₀ / weightedDeg T w j ≤ 1 := by
      rw [div_le_one hdj]
      calc (1 - α) * w j y₀ ≤ 1 * w j y₀ :=
            mul_le_mul_of_nonneg_right (by linarith) (hw.nonneg hy₀_adj)
        _ = w j y₀ := one_mul _
        _ ≤ weightedDeg T w j := IsPosEdgeWeight.le_weightedDeg_of_adj hw hy₀_adj
    exact abs_of_nonneg (by linarith)
  have hval_int : ∀ e ∈ (E_on.erase s(i, x₀)).erase s(j, y₀),
      edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) e = 1 := by
    intro e he
    have he_ne_y₀ : e ≠ s(j, y₀) := (Finset.mem_erase.mp he).1
    have he1 := (Finset.mem_erase.mp he).2
    have he_ne_x₀ : e ≠ s(i, x₀) := (Finset.mem_erase.mp he1).1
    have he_on : e ∈ E_on := (Finset.mem_erase.mp he1).2
    have he_path : e ∈ (hT.uniquePath i j).edges := List.mem_toFinset.mp (hE_on_eq ▸ he_on)
    have he_path_rev : e ∈ (hT.uniquePath j i).edges :=
      (mem_edges_uniquePath_comm hT i j _).mp he_path
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := (T.mem_edgeFinset).mp (Finset.mem_filter.mp he_on).1
      have hiu : i ≠ u := fun h ↦ by
        subst h
        exact he_ne_x₀ (congrArg (fun z ↦ s(i, z)) (hx₀_uniq v ⟨huv, he_path⟩))
      have hiv : i ≠ v := fun h ↦ by
        subst h
        exact he_ne_x₀ (Sym2.eq_swap.trans
          (congrArg (fun z ↦ s(i, z)) (hx₀_uniq u ⟨huv.symm, Sym2.eq_swap ▸ he_path⟩)))
      have hju : j ≠ u := fun h ↦ by
        subst h
        exact he_ne_y₀ (congrArg (fun z ↦ s(j, z)) (hy₀_uniq v ⟨huv, he_path_rev⟩))
      have hjv : j ≠ v := fun h ↦ by
        subst h
        exact he_ne_y₀ (Sym2.eq_swap.trans
          (congrArg (fun z ↦ s(j, z)) (hy₀_uniq u ⟨huv.symm, Sym2.eq_swap ▸ he_path_rev⟩)))
      rw [edgeSubtreeFlowAbs_mk_of_adj hT hsum huv]
      rcases (IsTree.mem_edges_uniquePath_iff_sep hT huv).mp he_path with
        ⟨hi_in, hj_in⟩ | ⟨hi_in, hj_in⟩
      · have hj_not :=
          Set.disjoint_left.mp (hT.isBridge_of_adj huv).disjoint_bridgeReachSet.symm hj_in
        rw [IsTree.subtreeMass_lazyWalkMeasure_of_mem_and_ne hT hw hα0 hα1 huv hi_in hiu,
          IsTree.subtreeMass_lazyWalkMeasure_of_notMem_and_ne hT w α huv hj_not hjv, sub_zero,
          abs_one]
      · have hi_not :=
          Set.disjoint_left.mp (hT.isBridge_of_adj huv).disjoint_bridgeReachSet.symm hi_in
        rw [IsTree.subtreeMass_lazyWalkMeasure_of_notMem_and_ne hT w α huv hi_not hiv,
          IsTree.subtreeMass_lazyWalkMeasure_of_mem_and_ne hT hw hα0 hα1 huv hj_in hju,
          zero_sub, abs_neg, abs_one]
  have hy₀_mem_erase : s(j, y₀) ∈ E_on.erase s(i, x₀) :=
    Finset.mem_erase.mpr ⟨he_ne.symm, hy₀_on⟩
  have hsum_on1 := (Finset.add_sum_erase E_on
    (fun e ↦ edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) e)
    hx₀_on).symm
  have hsum_on2 := (Finset.add_sum_erase (E_on.erase s(i, x₀))
    (fun e ↦ edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) e)
    hy₀_mem_erase).symm
  have hsum_int : ∑ e ∈ (E_on.erase s(i, x₀)).erase s(j, y₀),
      edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) e =
      (T.dist i j : ℝ) - 2 := by
    have hcard_erase2 : ((E_on.erase s(i, x₀)).erase s(j, y₀)).card = T.dist i j - 2 := by
      rw [Finset.card_erase_of_mem hy₀_mem_erase, Finset.card_erase_of_mem hx₀_on, hcard_on]
      omega
    rw [Finset.sum_congr rfl hval_int, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase2,
      Nat.cast_sub hdist_ge_two, Nat.cast_ofNat]
  change (∑ e ∈ E_on,
      edgeSubtreeFlowAbs T (lazyWalkMeasure T w α i) (lazyWalkMeasure T w α j) e) +
    ((∑ x ∈ (T.neighborFinset i).erase x₀, w i x * (1 - α) / weightedDeg T w i) +
      ∑ y ∈ (T.neighborFinset j).erase y₀, w j y * (1 - α) / weightedDeg T w j) = _
  rw [hsum_on1, hsum_on2, hval_x₀, hval_y₀, hsum_int,
    IsTree.sum_weighted_geodesicSign hT hw hx₀_adj hx₀_edge,
    IsTree.sum_weighted_geodesicSign hT hw hy₀_adj hy₀_edge_rev,
    sum_neighborFinset_erase_weighted hw α hx₀_adj,
    sum_neighborFinset_erase_weighted hw α hy₀_adj]
  ring

end WassersteinOnTrees

/-! ### 3. Weighted and Combinatorial Ollivier–Ricci Curvature on Trees -/

section OllivierRicciOnTrees

variable {V : Type*}

/-- **Weighted Ollivier–Ricci curvature on a tree (adjacent general case)**: for adjacent vertices
`i ~ j` in a finite weighted tree `T` with positive edge weights `w` and `α ∈ [0, 1]`,
`ollivierRicciWeighted T w α i j` equals `1` minus the off-geodesic neighbor transport sums at
`i` and `j` minus `|1 - (1 - α) * w i j * ((weightedDeg T w i)⁻¹ + (weightedDeg T w j)⁻¹)|`. -/
theorem IsTree.ollivierRicciWeighted_of_adj [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i j : V} (hij : T.Adj i j) :
    ollivierRicciWeighted T w α i j =
      1 - (∑ x ∈ (T.neighborFinset i).erase j, w i x * (1 - α) / weightedDeg T w i) -
        (∑ y ∈ (T.neighborFinset j).erase i, w j y * (1 - α) / weightedDeg T w j) -
        |1 - (1 - α) * w i j * ((weightedDeg T w i)⁻¹ + (weightedDeg T w j)⁻¹)| := by
  rw [Papers.arxiv_2412_20661.ollivierRicciWeighted_of_adj (G := T) w α hij,
    IsTree.graphTransportDist_lazyWalkMeasure_of_adj hT hw hα0 hα1 hij]
  ring

/-- **Weighted Ollivier–Ricci curvature on a tree (adjacent threshold case)**: when `i ~ j`,
`α ∈ [0, 1)`, and `w i j * ((weightedDeg T w i)⁻¹ + (weightedDeg T w j)⁻¹) ≤ (1 - α)⁻¹`,
`ollivierRicciWeighted T w α i j` equals `-(1 - α)` times the sum of weighted geodesic-sign
neighbor averages at `i` and `j`. -/
theorem IsTree.ollivierRicciWeighted_of_adj_of_le [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {i j : V} (hij : T.Adj i j)
    (hle : w i j * ((weightedDeg T w i)⁻¹ + (weightedDeg T w j)⁻¹) ≤ (1 - α)⁻¹) :
    ollivierRicciWeighted T w α i j =
      -(1 - α) *
        ((∑ x ∈ T.neighborFinset i, w i x * geodesicSign T hT i j x / weightedDeg T w i) +
          (∑ y ∈ T.neighborFinset j, w j y * geodesicSign T hT j i y / weightedDeg T w j)) := by
  rw [Papers.arxiv_2412_20661.ollivierRicciWeighted_of_adj (G := T) w α hij,
    IsTree.graphTransportDist_lazyWalkMeasure_of_adj_of_le hT hw hα0 hα1 hij hle]
  ring

/-- **Weighted Ollivier–Ricci curvature on a tree (`α ≥ 1 / 2` adjacent case)**: for adjacent
vertices `i ~ j` in a finite weighted tree `T` with positive edge weights `w` and
`1 / 2 ≤ α ≤ 1`, `ollivierRicciWeighted T w α i j` equals `-(1 - α)` times the sum of weighted
geodesic-sign neighbor averages at `i` and `j`. -/
theorem IsTree.ollivierRicciWeighted_of_adj_of_half_le [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ}
    (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1) {i j : V} (hij : T.Adj i j) :
    ollivierRicciWeighted T w α i j =
      -(1 - α) *
        ((∑ x ∈ T.neighborFinset i, w i x * geodesicSign T hT i j x / weightedDeg T w i) +
          (∑ y ∈ T.neighborFinset j, w j y * geodesicSign T hT j i y / weightedDeg T w j)) := by
  rw [Papers.arxiv_2412_20661.ollivierRicciWeighted_of_adj (G := T) w α hij,
    IsTree.graphTransportDist_lazyWalkMeasure_of_adj_of_half_le hT hw hα_half hα1 hij]
  ring

/-- **Weighted Ollivier–Ricci curvature on a tree (non-adjacent case)**: for distinct non-adjacent
vertices `i ≠ j`, `¬ T.Adj i j` in a finite weighted tree `T` with positive edge weights `w` and
`α ∈ [0, 1]`, `ollivierRicciWeighted T w α i j` equals `-((1 - α) / T.dist i j)` times the sum of
weighted geodesic-sign neighbor averages at `i` and `j`. -/
theorem IsTree.ollivierRicciWeighted_of_not_adj [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {i j : V} (hij : ¬T.Adj i j) (hne : i ≠ j) :
    ollivierRicciWeighted T w α i j =
      -((1 - α) / (T.dist i j : ℝ)) *
        ((∑ x ∈ T.neighborFinset i, w i x * geodesicSign T hT i j x / weightedDeg T w i) +
          (∑ y ∈ T.neighborFinset j, w j y * geodesicSign T hT j i y / weightedDeg T w j)) := by
  have hdist_pos : (0 : ℝ) < (T.dist i j : ℝ) :=
    Nat.cast_pos.mpr (hT.connected.pos_dist_of_ne hne)
  rw [ollivierRicciWeighted_def T,
    IsTree.graphTransportDist_lazyWalkMeasure_of_not_adj hT hw hα0 hα1 hij hne]
  field_simp [hdist_pos.ne']
  ring

/-- **Combinatorial Ollivier–Ricci curvature on a tree (adjacent sub-threshold case)**: on an
unweighted finite tree `T`, for `i ~ j`, `α ∈ [0, 1)`, and
`(1 - α)⁻¹ < (T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹` (which holds on leaf edges whenever `α`
lies below the degree threshold), the curvature equals `2 * α`. -/
theorem IsTree.ollivierRicci_combinatorial_of_adj_of_gt [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {i j : V}
    (hij : T.Adj i j) (hgt : (1 - α)⁻¹ < (T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹) :
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j = 2 * α := by
  classical
  have hw1 : T.IsPosEdgeWeight (fun _ _ ↦ (1 : ℝ)) := isPosEdgeWeight_const T zero_lt_one
  rw [IsTree.ollivierRicciWeighted_of_adj hT hw1 hα0 hα1.le hij,
    sum_neighborFinset_erase_weighted hw1 α hij,
    sum_neighborFinset_erase_weighted hw1 α hij.symm,
    weightedDeg_one_eq_degree T i, weightedDeg_one_eq_degree T j, mul_one, one_div, one_div]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hmul : 1 < (1 - α) * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹) :=
    (mul_inv_cancel₀ h1α.ne').symm.trans_lt (mul_lt_mul_of_pos_left hgt h1α)
  rw [abs_of_neg (by linarith)]
  ring

/-- **Combinatorial Ollivier–Ricci curvature on a tree (adjacent threshold case)**: on an
unweighted finite tree `T`, for `i ~ j`, `α ∈ [0, 1)`, and
`(T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹`, the curvature equals
`2 * (1 - α) * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1)`. -/
theorem IsTree.ollivierRicci_combinatorial_of_adj_of_le [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {i j : V}
    (hij : T.Adj i j) (hle : (T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ ≤ (1 - α)⁻¹) :
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j =
      2 * (1 - α) * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1) := by
  have hw1 : T.IsPosEdgeWeight (fun _ _ ↦ (1 : ℝ)) := isPosEdgeWeight_const T zero_lt_one
  have hle' : (1 : ℝ) * ((weightedDeg T (fun _ _ ↦ 1) i)⁻¹ +
      (weightedDeg T (fun _ _ ↦ 1) j)⁻¹) ≤ (1 - α)⁻¹ := by
    simpa [weightedDeg_one_eq_degree T] using hle
  rw [IsTree.ollivierRicciWeighted_of_adj_of_le hT hw1 hα0 hα1 hij hle',
    IsTree.sum_unweighted_geodesicSign hT hij.ne,
    IsTree.sum_unweighted_geodesicSign hT hij.symm.ne]
  simp only [div_eq_mul_inv]; ring

/-- **Combinatorial Ollivier–Ricci curvature on a tree (`α ≥ 1 / 2` adjacent case)**: on an
unweighted finite tree `T`, for `i ~ j` and `1 / 2 ≤ α ≤ 1`, the curvature equals
`2 * (1 - α) * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1)`. -/
theorem IsTree.ollivierRicci_combinatorial_of_adj_of_half_le [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    {i j : V} (hij : T.Adj i j) :
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j =
      2 * (1 - α) * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1) := by
  have hw1 : T.IsPosEdgeWeight (fun _ _ ↦ (1 : ℝ)) := isPosEdgeWeight_const T zero_lt_one
  rw [IsTree.ollivierRicciWeighted_of_adj_of_half_le hT hw1 hα_half hα1 hij,
    IsTree.sum_unweighted_geodesicSign hT hij.ne,
    IsTree.sum_unweighted_geodesicSign hT hij.symm.ne]
  simp only [div_eq_mul_inv]; ring

/-- **Combinatorial Ollivier–Ricci curvature on a tree (non-adjacent case)**: on an unweighted
finite tree `T`, for distinct non-adjacent vertices `i ≠ j`, `¬ T.Adj i j`, and `α ∈ [0, 1]`, the
curvature equals
`2 * (1 - α) / (T.dist i j : ℝ) * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1)`. -/
theorem IsTree.ollivierRicci_combinatorial_of_not_adj [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {i j : V} (hij : ¬T.Adj i j) (hne : i ≠ j) :
    ollivierRicciWeighted T (fun _ _ ↦ 1) α i j =
      2 * (1 - α) / (T.dist i j : ℝ) * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1) := by
  have hw1 : T.IsPosEdgeWeight (fun _ _ ↦ (1 : ℝ)) := isPosEdgeWeight_const T zero_lt_one
  rw [IsTree.ollivierRicciWeighted_of_not_adj hT hw1 hα0 hα1 hij hne,
    IsTree.sum_unweighted_geodesicSign hT hne,
    IsTree.sum_unweighted_geodesicSign hT hne.symm]
  simp only [div_eq_mul_inv]; ring

end OllivierRicciOnTrees

/-! ### 4. Weighted and Combinatorial Lin–Lu–Yau Curvature on Trees -/

section LinLuYauOnTrees

variable {V : Type*}

/-- On a finite weighted tree `T` with positive edge weights `w`, for any distinct vertices
`i ≠ j`, the rescaled Ollivier–Ricci quotient `ollivierRicciWeighted T w α i j / (1 - α)` is
eventually constant on `nhdsWithin 1 (Set.Iio 1)` and tends as `α → 1⁻` to
`-((T.dist i j : ℝ)⁻¹)` times the sum of weighted geodesic-sign neighbor averages at `i` and `j`. -/
theorem IsTree.tendsto_ollivierRicciWeighted_div_one_sub [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w)
    {i j : V} (hne : i ≠ j) :
    Filter.Tendsto (fun α ↦ ollivierRicciWeighted T w α i j / (1 - α))
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (-((T.dist i j : ℝ)⁻¹) *
        ((∑ x ∈ T.neighborFinset i, w i x * geodesicSign T hT i j x / weightedDeg T w i) +
          (∑ y ∈ T.neighborFinset j, w j y * geodesicSign T hT j i y / weightedDeg T w j)))) := by
  let L : ℝ := -((T.dist i j : ℝ)⁻¹) *
    ((∑ x ∈ T.neighborFinset i, w i x * geodesicSign T hT i j x / weightedDeg T w i) +
      (∑ y ∈ T.neighborFinset j, w j y * geodesicSign T hT j i y / weightedDeg T w j))
  have hev : (fun α ↦ ollivierRicciWeighted T w α i j / (1 - α)) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      fun _ ↦ L := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)) fun α hα ↦ ?_
    dsimp only
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.2.ne'
    by_cases hij : T.Adj i j
    · rw [IsTree.ollivierRicciWeighted_of_adj_of_half_le hT hw hα.1.le hα.2.le hij]
      have hd1 : (T.dist i j : ℝ) = 1 := by exact_mod_cast dist_eq_one_iff_adj.mpr hij
      simp only [L, hd1, inv_one]; field_simp [h1α]
    · rw [IsTree.ollivierRicciWeighted_of_not_adj hT hw (by linarith [hα.1]) hα.2.le hij hne]
      simp only [L]; field_simp [h1α]
  exact tendsto_const_nhds.congr' hev.symm

/-- **Weighted Lin–Lu–Yau curvature on a tree**: for any distinct vertices `i ≠ j` in a finite
weighted tree `T` with positive edge weights `w`, `linLuYauWeighted T w i j` equals
`-(1 / T.dist i j)` times the sum of weighted geodesic-sign neighbor averages at `i` and `j`. -/
theorem IsTree.linLuYauWeighted_eq [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {i j : V} (hne : i ≠ j) :
    linLuYauWeighted T w i j =
      -(1 / (T.dist i j : ℝ)) *
        ((∑ x ∈ T.neighborFinset i, w i x * geodesicSign T hT i j x / weightedDeg T w i) +
          (∑ y ∈ T.neighborFinset j, w j y * geodesicSign T hT j i y / weightedDeg T w j)) := by
  have : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  rw [linLuYauWeighted_def T,
    (IsTree.tendsto_ollivierRicciWeighted_div_one_sub hT hw hne).limUnder_eq, one_div]

/-- **Combinatorial Lin–Lu–Yau curvature on a tree**: for any distinct vertices `i ≠ j` in an
unweighted finite tree `T`, `linLuYauWeighted T (fun _ _ ↦ 1) i j` equals
`(2 / T.dist i j) * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1)`. -/
theorem IsTree.linLuYau_combinatorial_eq [Fintype V] {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {i j : V} (hne : i ≠ j) :
    linLuYauWeighted T (fun _ _ ↦ 1) i j =
      (2 / (T.dist i j : ℝ)) * ((T.degree i : ℝ)⁻¹ + (T.degree j : ℝ)⁻¹ - 1) := by
  have hw1 : T.IsPosEdgeWeight (fun _ _ ↦ (1 : ℝ)) := isPosEdgeWeight_const T zero_lt_one
  rw [IsTree.linLuYauWeighted_eq hT hw1 hne,
    IsTree.sum_unweighted_geodesicSign hT hne,
    IsTree.sum_unweighted_geodesicSign hT hne.symm]
  simp only [div_eq_mul_inv]; ring

end LinLuYauOnTrees

end Papers.arxiv_2412_20661
