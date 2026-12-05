module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuma Hidaka, Yusuke Matsui, "FlexFlood:
   Efficiently Updatable Learned Multi-dimensional Index", arXiv:2411.09205,
   https://arxiv.org/abs/2411.09205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.BTree.Erase.Basic
public import CslibFrontier.DataStructure.BTree.Insert
public import CslibFrontier.DataStructure.BTree.Lookup
public import CslibFrontier.DataStructure.BTree.Range
public import Papers.arxiv_2411_09205.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FlexFlood: Grid Index Correctness, B-Tree Storage Specs, and Threshold Properties

This module proves functional correctness for the multi-dimensional FlexFlood grid index
(`search`, `insert`, `erase`, `splitSlice`, `mergeSlices`, `equalizeSlices`), exact cell-count
updates under split/merge/equalize (`main.tex:105-133, 336`), per-cell B-tree correctness via
`Cslib.DataStructure.BTree` (`main.tex:115`), and the Appendix B.1 threshold midpoint and
post-repartition slice-count bounds (`main.tex:268-271`) from `arXiv:2411.09205`.

## Main results

- `Papers.arxiv_2411_09205.GridIndex.search_correct`: orthogonal range search enumerates
  exactly the stored vectors inside the query hyper-rectangle (`main.tex:108`).
- `Papers.arxiv_2411_09205.GridIndex.points_insert`, `GridIndex.insert_idempotent_of_mem`,
  `GridIndex.points_erase`, `GridIndex.erase_eq_self_of_not_mem`: exact insert/erase semantics
  (`main.tex:109-110`).
- `Papers.arxiv_2411_09205.GridIndex.points_splitSlice`, `GridIndex.totalCells_splitSlice`,
  `GridIndex.points_mergeSlices`, `GridIndex.totalCells_mergeSlices`,
  `GridIndex.points_equalizeSlices`, `GridIndex.totalCells_equalizeSlices`: re-partitioning
  preserves stored vectors and range answers while changing cell counts by `+X/x_d`, `-X/x_d`,
  and `0` (`main.tex:129-133, 336, 350`).
- `Papers.arxiv_2411_09205.cellBTree_range_correct`, `cellBTree_insert_wf_and_lookup`,
  `cellBTree_erase_wf_and_lookup`: per-cell B-tree specification via `Cslib.DataStructure.BTree`.
- `Papers.arxiv_2411_09205.switchThreshold_eq_midpoint`, `merge_post_count_bounds`,
  `equalize_post_count_bounds`: Appendix B.1 threshold identities and post-repartition ranges
  (`main.tex:268-271`).
-/

public section

namespace Papers.arxiv_2411_09205

/-! ### Orthogonal Range Search, Insert, and Erase Correctness (`main.tex:105-115`) -/

/-- Orthogonal range search on `GridIndex` returns exactly the stored vectors contained in `q`
(`main.tex:108, 113`). -/
theorem GridIndex.search_correct {D : ℕ} (G : GridIndex D) (q : Hyperrectangle D)
    (v : Fin D → ℝ) :
    v ∈ G.search q ↔ v ∈ G.points ∧ q.mem v := by
  rw [G.mem_search_iff, G.mem_points_iff]
  constructor
  · rintro ⟨⟨idx, _, hv⟩, hq⟩
    exact ⟨⟨idx, hv⟩, hq⟩
  · rintro ⟨⟨idx, hv⟩, hq⟩
    refine ⟨⟨idx, fun d ↦ ?_, hv⟩, hq⟩
    have hq_d := (q.mem_iff v).mp hq d
    exact (G.partitions d).binOverlaps_of_binContains (G.spatial_inv idx v hv d) hq_d.1 hq_d.2

/-- Inserting `v` adds `v` to `G.points` (`main.tex:109`). -/
theorem GridIndex.points_insert {D : ℕ} (G : GridIndex D) (v : Fin D → ℝ) :
    (G.insert v).points = Insert.insert v G.points := by
  classical
  ext w
  rw [GridIndex.mem_points_iff, Finset.mem_insert, GridIndex.mem_points_iff]
  constructor
  · rintro ⟨idx, hw⟩
    have hw' := (G.mem_cells_insert_iff v w idx).mp hw
    rcases hw' with ⟨_, rfl⟩ | hw'
    · exact Or.inl rfl
    · exact Or.inr ⟨idx, hw'⟩
  · rintro (hEq | ⟨idx, hw⟩)
    · subst hEq
      exact ⟨G.cellOf w, (G.mem_cells_insert_iff w w (G.cellOf w)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨idx, (G.mem_cells_insert_iff v w idx).mpr (Or.inr hw)⟩

/-- Inserting a vector already stored in `G` is a no-op (`main.tex:109`). -/
theorem GridIndex.insert_idempotent_of_mem {D : ℕ} (G : GridIndex D) {v : Fin D → ℝ}
    (hv : v ∈ G.points) : G.insert v = G := by
  classical
  have hcell : v ∈ G.cells (G.cellOf v) := (G.mem_points_iff_mem_cellOf v).mp hv
  apply GridIndex.ext
  · rfl
  · refine heq_of_eq ?_
    funext idx
    ext w
    have hmem : w ∈ (G.insert v).cells idx ↔ (idx = G.cellOf v ∧ w = v) ∨ w ∈ G.cells idx :=
      G.mem_cells_insert_iff v w idx
    rw [hmem]
    constructor
    · rintro (⟨rfl, rfl⟩ | hw)
      · exact hcell
      · exact hw
    · exact Or.inr

/-- Erasing `v` removes `v` from `G.points` (`main.tex:110`). -/
theorem GridIndex.points_erase {D : ℕ} (G : GridIndex D) (v : Fin D → ℝ) :
    (G.erase v).points = G.points.erase v := by
  classical
  ext w
  rw [GridIndex.mem_points_iff, Finset.mem_erase, GridIndex.mem_points_iff]
  constructor
  · rintro ⟨idx, hw⟩
    have hw' := (G.mem_cells_erase_iff v w idx).mp hw
    exact ⟨hw'.2, idx, hw'.1⟩
  · rintro ⟨hne, idx, hw⟩
    exact ⟨idx, (G.mem_cells_erase_iff v w idx).mpr ⟨hw, hne⟩⟩

/-- Erasing a vector not present in `G` is a no-op (`main.tex:110`). -/
theorem GridIndex.erase_eq_self_of_not_mem {D : ℕ} (G : GridIndex D) {v : Fin D → ℝ}
    (hv : v ∉ G.points) : G.erase v = G := by
  classical
  apply GridIndex.ext
  · rfl
  · refine heq_of_eq ?_
    funext idx
    ext w
    have hmem : w ∈ (G.erase v).cells idx ↔ w ∈ G.cells idx ∧ w ≠ v :=
      G.mem_cells_erase_iff v w idx
    rw [hmem]
    constructor
    · exact fun h ↦ h.1
    · intro hw
      refine ⟨hw, ?_⟩
      rintro rfl
      exact hv ((G.mem_points_iff w).mpr ⟨idx, hw⟩)

/-! ### Grid Re-Partitioning Semantics and Cell-Count Updates (`main.tex:129-133, 336, 350`) -/

/-- Reindexing a grid under any new family of axis partitions preserves the exact set of stored
vectors. -/
theorem GridIndex.points_reindex {D : ℕ} (G : GridIndex D)
    (partitions' : Fin D → AxisPartition) :
    (G.reindex partitions').points = G.points := by
  classical
  ext v
  rw [GridIndex.mem_points_iff]
  constructor
  · rintro ⟨idx, hv⟩
    exact ((G.mem_cells_reindex_iff partitions' idx v).mp hv).1
  · intro hv
    exact ⟨fun d ↦ (partitions' d).locateBin (v d),
      (G.mem_cells_reindex_iff partitions' _ v).mpr ⟨hv, fun _ ↦ rfl⟩⟩

/-- Reindexing a grid preserves orthogonal range search results for every query hyper-rectangle. -/
theorem GridIndex.search_reindex {D : ℕ} (G : GridIndex D)
    (partitions' : Fin D → AxisPartition) (q : Hyperrectangle D) :
    (G.reindex partitions').search q = G.search q := by
  ext v
  rw [GridIndex.search_correct, GridIndex.search_correct, G.points_reindex]

private theorem prod_update_eq {D : ℕ} (f : Fin D → ℕ) (d : Fin D) (val : ℕ) :
    (∏ j : Fin D, Function.update f d val j) = val * ∏ j ∈ Finset.univ.erase d, f j := by
  rw [← Finset.mul_prod_erase Finset.univ (Function.update f d val) (Finset.mem_univ d)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact Function.update_of_ne (Finset.ne_of_mem_erase hj) val f

private theorem prod_erase_eq_div {D : ℕ} (f : Fin D → ℕ) (d : Fin D) (hpos : 0 < f d) :
    (∏ j ∈ Finset.univ.erase d, f j) = (∏ j : Fin D, f j) / f d := by
  have hmul : (∏ j : Fin D, f j) = f d * ∏ j ∈ Finset.univ.erase d, f j :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ d)).symm
  rw [hmul, Nat.mul_div_cancel_left _ hpos]

/-- Splitting a slice preserves the exact set of stored vectors (`main.tex:130`). -/
theorem GridIndex.points_splitSlice {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).numBins) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1,
      (G.partitions d).boundaries[b.1 - 1]'(by
        have := b.2; have := (G.partitions d).numBins_eq; omega) < pivot)
    (hhi : ∀ h : b.1 < (G.partitions d).boundaries.length,
      pivot < (G.partitions d).boundaries[b.1]'h) :
    (G.splitSlice d b pivot hlo hhi).points = G.points := by
  rw [G.splitSlice_eq_reindex, G.points_reindex]

/-- Splitting a slice preserves orthogonal range search answers (`main.tex:130`). -/
theorem GridIndex.search_splitSlice {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).numBins) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1,
      (G.partitions d).boundaries[b.1 - 1]'(by
        have := b.2; have := (G.partitions d).numBins_eq; omega) < pivot)
    (hhi : ∀ h : b.1 < (G.partitions d).boundaries.length,
      pivot < (G.partitions d).boundaries[b.1]'h)
    (q : Hyperrectangle D) :
    (G.splitSlice d b pivot hlo hhi).search q = G.search q := by
  rw [G.splitSlice_eq_reindex, G.search_reindex]

/-- Splitting a slice along axis `d` inserts exactly `X / x_d` new cells
(`main.tex:336, 350`). -/
theorem GridIndex.totalCells_splitSlice {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).numBins) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1,
      (G.partitions d).boundaries[b.1 - 1]'(by
        have := b.2; have := (G.partitions d).numBins_eq; omega) < pivot)
    (hhi : ∀ h : b.1 < (G.partitions d).boundaries.length,
      pivot < (G.partitions d).boundaries[b.1]'h) :
    (G.splitSlice d b pivot hlo hhi).totalCells =
      G.totalCells + G.totalCells / (G.partitions d).numBins := by
  rw [G.splitSlice_eq_reindex, GridIndex.totalCells_eq, GridIndex.partitions_reindex,
    GridIndex.totalCells_eq]
  have hfn : (fun j : Fin D ↦
      (Function.update G.partitions d ((G.partitions d).splitAt b pivot hlo hhi) j).numBins) =
      Function.update (fun j ↦ (G.partitions j).numBins) d ((G.partitions d).numBins + 1) := by
    funext j
    by_cases hj : j = d
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [hfn, prod_update_eq, add_mul, one_mul,
    ← prod_erase_eq_div (fun j ↦ (G.partitions j).numBins) d (G.partitions d).numBins_pos,
    Finset.mul_prod_erase Finset.univ (fun j ↦ (G.partitions j).numBins) (Finset.mem_univ d)]

/-- Merging adjacent slices preserves the exact set of stored vectors (`main.tex:131`). -/
theorem GridIndex.points_mergeSlices {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).boundaries.length) :
    (G.mergeSlices d b).points = G.points := by
  rw [G.mergeSlices_eq_reindex, G.points_reindex]

/-- Merging adjacent slices preserves orthogonal range search answers (`main.tex:131`). -/
theorem GridIndex.search_mergeSlices {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).boundaries.length) (q : Hyperrectangle D) :
    (G.mergeSlices d b).search q = G.search q := by
  rw [G.mergeSlices_eq_reindex, G.search_reindex]

/-- Merging adjacent slices along axis `d` removes exactly `X / x_d` cells (`main.tex:350`). -/
theorem GridIndex.totalCells_mergeSlices {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).boundaries.length) :
    (G.mergeSlices d b).totalCells + G.totalCells / (G.partitions d).numBins = G.totalCells := by
  rw [G.mergeSlices_eq_reindex, GridIndex.totalCells_eq, GridIndex.partitions_reindex,
    GridIndex.totalCells_eq]
  have hfn : (fun j : Fin D ↦
      (Function.update G.partitions d ((G.partitions d).mergeAt b) j).numBins) =
      Function.update (fun j ↦ (G.partitions j).numBins) d
        ((G.partitions d).mergeAt b).numBins := by
    funext j
    by_cases hj : j = d
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [hfn, prod_update_eq,
    ← prod_erase_eq_div (fun j ↦ (G.partitions j).numBins) d (G.partitions d).numBins_pos]
  calc
    ((G.partitions d).mergeAt b).numBins *
        (∏ j ∈ Finset.univ.erase d, (G.partitions j).numBins) +
      ∏ j ∈ Finset.univ.erase d, (G.partitions j).numBins
      = (((G.partitions d).mergeAt b).numBins + 1) *
          ∏ j ∈ Finset.univ.erase d, (G.partitions j).numBins := by ring
    _ = (G.partitions d).numBins * ∏ j ∈ Finset.univ.erase d, (G.partitions j).numBins := by
          rw [(G.partitions d).numBins_mergeAt b]
    _ = ∏ j : Fin D, (G.partitions j).numBins :=
          Finset.mul_prod_erase Finset.univ (fun j ↦ (G.partitions j).numBins) (Finset.mem_univ d)

/-- Equalizing adjacent slices preserves the exact set of stored vectors (`main.tex:132`). -/
theorem GridIndex.points_equalizeSlices {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).boundaries.length) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1, (G.partitions d).boundaries[b.1 - 1]'(by omega) < pivot)
    (hhi : ∀ h : b.1 + 1 < (G.partitions d).boundaries.length,
      pivot < (G.partitions d).boundaries[b.1 + 1]'h) :
    (G.equalizeSlices d b pivot hlo hhi).points = G.points := by
  rw [G.equalizeSlices_eq_reindex, G.points_reindex]

/-- Equalizing adjacent slices preserves orthogonal range search answers (`main.tex:132`). -/
theorem GridIndex.search_equalizeSlices {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).boundaries.length) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1, (G.partitions d).boundaries[b.1 - 1]'(by omega) < pivot)
    (hhi : ∀ h : b.1 + 1 < (G.partitions d).boundaries.length,
      pivot < (G.partitions d).boundaries[b.1 + 1]'h)
    (q : Hyperrectangle D) :
    (G.equalizeSlices d b pivot hlo hhi).search q = G.search q := by
  rw [G.equalizeSlices_eq_reindex, G.search_reindex]

/-- Equalizing adjacent slices leaves the total cell count `X` unchanged (`main.tex:350`). -/
theorem GridIndex.totalCells_equalizeSlices {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).boundaries.length) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1, (G.partitions d).boundaries[b.1 - 1]'(by omega) < pivot)
    (hhi : ∀ h : b.1 + 1 < (G.partitions d).boundaries.length,
      pivot < (G.partitions d).boundaries[b.1 + 1]'h) :
    (G.equalizeSlices d b pivot hlo hhi).totalCells = G.totalCells := by
  rw [G.equalizeSlices_eq_reindex, GridIndex.totalCells_eq, GridIndex.partitions_reindex,
    GridIndex.totalCells_eq]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = d
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-! ### Per-Cell B-Tree Correctness via `Cslib.DataStructure.BTree` (`main.tex:115`) -/

/-- Inserting a key-value pair into a well-formed per-cell `CellBTree` preserves well-formedness
and updates lookup semantics (`main.tex:109, 115`). -/
theorem cellBTree_insert_wf_and_lookup {α β : Type} [LinearOrder α] {t : ℕ}
    {tr : CellBTree α β} (h : Cslib.DataStructure.BTree.IsWF t tr) (k k' : α) (v : β) :
    Cslib.DataStructure.BTree.IsWF t (Cslib.DataStructure.BTree.insert t k v tr) ∧
      Cslib.DataStructure.BTree.lookup k' (Cslib.DataStructure.BTree.insert t k v tr) =
        if k' = k then some v else Cslib.DataStructure.BTree.lookup k' tr :=
  ⟨h.insert k v, Cslib.DataStructure.BTree.lookup_insert h k k' v⟩

/-- Inserting a key already present in a well-formed per-cell `CellBTree` leaves its size
unchanged (`main.tex:109`). -/
theorem cellBTree_insert_size_of_present {α β : Type} [LinearOrder α] {t : ℕ}
    {tr : CellBTree α β} (h : Cslib.DataStructure.BTree.IsWF t tr) {k : α} (v : β)
    (hp : (Cslib.DataStructure.BTree.lookup k tr).isSome) :
    (Cslib.DataStructure.BTree.insert t k v tr).size = tr.size := by
  rw [Cslib.DataStructure.BTree.size_insert h k v, hp]
  rfl

/-- Erasing a key from a well-formed per-cell `CellBTree` preserves well-formedness and updates
lookup semantics (`main.tex:110, 115`). -/
theorem cellBTree_erase_wf_and_lookup {α β : Type} [LinearOrder α] {t : ℕ}
    {tr : CellBTree α β} (h : Cslib.DataStructure.BTree.IsWF t tr) (k k' : α) :
    Cslib.DataStructure.BTree.IsWF t (Cslib.DataStructure.BTree.erase t k tr) ∧
      Cslib.DataStructure.BTree.lookup k' (Cslib.DataStructure.BTree.erase t k tr) =
        if k' = k then none else Cslib.DataStructure.BTree.lookup k' tr :=
  ⟨h.erase k, Cslib.DataStructure.BTree.lookup_erase h k k'⟩

/-- Erasing a key absent from a well-formed per-cell `CellBTree` leaves its size unchanged
(`main.tex:110`). -/
theorem cellBTree_erase_size_of_absent {α β : Type} [LinearOrder α] {t : ℕ}
    {tr : CellBTree α β} (h : Cslib.DataStructure.BTree.IsWF t tr) {k : α}
    (ha : Cslib.DataStructure.BTree.lookup k tr = none) :
    (Cslib.DataStructure.BTree.erase t k tr).size = tr.size := by
  rw [Cslib.DataStructure.BTree.size_erase h k, ha]
  rfl

/-- Range query on a well-formed per-cell `CellBTree` enumerates exactly the stored entries whose
sort-dimension key lies in `[lo, hi]` (`main.tex:108, 113, 115`). -/
theorem cellBTree_range_correct {α β : Type} [LinearOrder α] {t : ℕ}
    {tr : CellBTree α β} (h : Cslib.DataStructure.BTree.IsWF t tr) (lo hi : α) (p : α × β) :
    p ∈ Cslib.DataStructure.BTree.range lo hi tr ↔ p ∈ tr ∧ lo ≤ p.1 ∧ p.1 ≤ hi :=
  Cslib.DataStructure.BTree.mem_range_iff h lo hi p

/-! ### Appendix B.1: Threshold Selection Criteria (`main.tex:268-271`) -/

/-- Exact midpoint identity for the merge-vs-equalize switching threshold from Appendix B.1:
`7N / (6 x_d) = (N / (3 x_d) + 2N / x_d) / 2` (`main.tex:271`). -/
theorem switchThreshold_eq_midpoint (N x_d : ℝ) :
    switchThreshold N x_d = (mergeEqualizeThreshold N x_d + splitThreshold N x_d) / 2 := by
  rw [switchThreshold_eq, mergeEqualizeThreshold_eq, splitThreshold_eq]
  by_cases hx : x_d = 0
  · simp [hx]
  · field_simp [hx]
    ring

/-- Halving a slice at the split threshold `2N / x_d` yields the baseline count `N / x_d`
(`main.tex:269`). -/
theorem split_post_count_eq_baseline (N x_d : ℝ) :
    splitThreshold N x_d / 2 = baselineCount N x_d := by
  rw [splitThreshold_eq, baselineCount_eq]
  ring

/-- Post-merge slice count range: merging a slice at `N / (3 x_d)` with a neighbor in
`[N / (3 x_d), 7N / (6 x_d)]` produces a slice of count in `[2N / (3 x_d), 3N / (2 x_d)]`,
strictly inside `(N / (3 x_d), 2N / x_d)` whenever `N > 0` and `x_d > 0` (`main.tex:269-271`). -/
theorem merge_post_count_bounds {N x_d c₁ c₂ : ℝ} (hN : 0 < N) (hx : 0 < x_d)
    (hc₁ : c₁ = mergeEqualizeThreshold N x_d)
    (hc₂_lo : mergeEqualizeThreshold N x_d ≤ c₂)
    (hc₂_hi : c₂ ≤ switchThreshold N x_d) :
    2 * N / (3 * x_d) ≤ c₁ + c₂ ∧
    c₁ + c₂ ≤ 3 * N / (2 * x_d) ∧
    mergeEqualizeThreshold N x_d < c₁ + c₂ ∧
    c₁ + c₂ < splitThreshold N x_d := by
  rw [mergeEqualizeThreshold_eq, switchThreshold_eq, splitThreshold_eq] at *
  have hpos : 0 < N / x_d := div_pos hN hx
  have h1 : N / (3 * x_d) = (1 / 3 : ℝ) * (N / x_d) := by ring
  have h2 : 2 * N / (3 * x_d) = (2 / 3 : ℝ) * (N / x_d) := by ring
  have h3 : 7 * N / (6 * x_d) = (7 / 6 : ℝ) * (N / x_d) := by ring
  have h4 : 3 * N / (2 * x_d) = (3 / 2 : ℝ) * (N / x_d) := by ring
  have h5 : 2 * N / x_d = 2 * (N / x_d) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Post-equalize slice count range: equalizing a slice at `N / (3 x_d)` with a neighbor in
`[7N / (6 x_d), 2N / x_d]` yields two slices of count in `[3N / (4 x_d), 7N / (6 x_d)]`,
strictly inside `(N / (3 x_d), 2N / x_d)` whenever `N > 0` and `x_d > 0` (`main.tex:269-271`). -/
theorem equalize_post_count_bounds {N x_d c₁ c₂ : ℝ} (hN : 0 < N) (hx : 0 < x_d)
    (hc₁ : c₁ = mergeEqualizeThreshold N x_d)
    (hc₂_lo : switchThreshold N x_d ≤ c₂)
    (hc₂_hi : c₂ ≤ splitThreshold N x_d) :
    3 * N / (4 * x_d) ≤ (c₁ + c₂) / 2 ∧
    (c₁ + c₂) / 2 ≤ 7 * N / (6 * x_d) ∧
    mergeEqualizeThreshold N x_d < (c₁ + c₂) / 2 ∧
    (c₁ + c₂) / 2 < splitThreshold N x_d := by
  rw [mergeEqualizeThreshold_eq, switchThreshold_eq, splitThreshold_eq] at *
  have hpos : 0 < N / x_d := div_pos hN hx
  have h1 : N / (3 * x_d) = (1 / 3 : ℝ) * (N / x_d) := by ring
  have h2 : 3 * N / (4 * x_d) = (3 / 4 : ℝ) * (N / x_d) := by ring
  have h3 : 7 * N / (6 * x_d) = (7 / 6 : ℝ) * (N / x_d) := by ring
  have h4 : 2 * N / x_d = 2 * (N / x_d) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Motivation for choosing `N / (3 x_d)` rather than `N / (2 x_d)` (`main.tex:269`):
merging a slice of size `N / (2 x_d)` with any neighbor larger than `N / (2 x_d)` always
strictly exceeds the baseline target `N / x_d`. -/
theorem half_threshold_merge_exceeds_baseline {N x_d c₂ : ℝ}
    (hc₂ : N / (2 * x_d) < c₂) :
    baselineCount N x_d < N / (2 * x_d) + c₂ := by
  rw [baselineCount_eq]
  have hhalf : N / (2 * x_d) + N / (2 * x_d) = N / x_d := by ring
  linarith

end Papers.arxiv_2411_09205

end
