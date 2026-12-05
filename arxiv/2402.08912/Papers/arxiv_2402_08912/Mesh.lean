module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One-Dimensional Mesh Partitions and the Layer-Adapted Shishkin Mesh

This module formalizes general one-dimensional interval partitions `Partition1D a b N` on `[a, b]`
together with cell geometry (`cell`, `closedCell`, `halfOpenCell`, `cellMid`, `cellLen`), extended
boundary step conventions (`extLen`, `minStep`, `maxStep`), interior subpartition splitting
(`coarseSubpartition`, `fineSubpartition`), and the piecewise-uniform Roos–Shishkin layer-adapted
mesh `shishkinMesh` on `[0, 1]` with transition parameter `shishkinTau` for `arXiv:2402.08912v1`.

## Main declarations

- `Papers.arxiv_2402_08912.Partition1D`: strictly increasing `N`-cell partition of `[a, b]`, with
  unit-interval specialization `Papers.arxiv_2402_08912.UnitPartition1D`.
- `Papers.arxiv_2402_08912.Partition1D.cell`, `closedCell`, `halfOpenCell`: open cells
  `(x_{j-1}, x_j)`, closed cells `[x_{j-1}, x_j]`, and pairwise disjoint half-open/right-closed
  cells covering `[a, b]`.
- `Papers.arxiv_2402_08912.Partition1D.cellMid`, `cellLen`, `extLen`, `minStep`, `maxStep`: cell
  midpoints, cell lengths `h_j`, extended boundary lengths (`h_0 = h_1`, `h_{N+1} = h_N`),
  interface minimum steps `Δh_j`, and maximum mesh diameter `h`.
- `Papers.arxiv_2402_08912.Partition1D.coarseSubpartition`, `fineSubpartition`: restriction of a
  partition to `[a, x_M]` and `[x_M, b]` at an interior node `x_M`.
- `Papers.arxiv_2402_08912.shishkinTau`, `shishkinNode`, `shishkinMesh`: Shishkin transition
  width `τ_t = (σ ε / α) ln N`, mesh nodes `x_j`, and resulting `Partition1D 0 1 N`, together with
  exact coarse/fine step formulas, `minStep` evaluations, and boundary-layer exponential decay
  identities.

## Source correspondence

- Section 2.2 (`lines 242–248`): general 1D partition `𝒯_N = {I_j = (x_{j-1}, x_j)}`, cell lengths
  `h_j`, boundary extensions `h_0 = h_1`, `h_{N+1} = h_N`, and `Δh_j = min{h_j, h_{j+1}}`.
- Section 2.2 (`\label{eq:Shishkin mesh-Roos}`, `lines 249–262`): transition parameter
  `τ_t = (σ ε / α) ln N`, piecewise-uniform Shishkin mesh nodes on `[0, 1 - τ_t]` and
  `[1 - τ_t, 1]`, coarse/fine step bounds, and transition exponential decay.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_08912

/-! ### 1. General One-Dimensional Mesh Partitions -/

/-- A one-dimensional mesh partition of `[a, b]` into `N ≥ 1` cells
`a = x_0 < x_1 < ⋯ < x_N = b`. -/
@[ext]
structure Partition1D (a b : ℝ) (N : ℕ) where
  /-- Positivity of the cell count (`1 ≤ N`). -/
  hN : 1 ≤ N
  /-- Ordered mesh node coordinates `x_0, x_1, …, x_N`. -/
  node : Fin (N + 1) → ℝ
  /-- Left endpoint alignment `x_0 = a`. -/
  node_zero : node 0 = a
  /-- Right endpoint alignment `x_N = b`. -/
  node_last : node (Fin.last N) = b
  /-- Strict monotonicity `x_0 < x_1 < ⋯ < x_N`. -/
  strictMono_node : StrictMono node

/-- Specialization of `Partition1D` to the unit interval `[0, 1]`. -/
abbrev UnitPartition1D (N : ℕ) : Type := Partition1D 0 1 N

namespace Partition1D

section Basic

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Number of cells of `P` is strictly positive. -/
theorem pos_N (P : Partition1D a b N) : 0 < N := P.hN

/-- Number of cells of `P` is nonzero. -/
theorem ne_zero_N (P : Partition1D a b N) : N ≠ 0 := Nat.ne_of_gt P.hN

@[simp, grind =]
theorem node_zero_eq : P.node 0 = a := P.node_zero

@[simp, grind =]
theorem node_last_eq : P.node (Fin.last N) = b := P.node_last

/-- Non-strict monotonicity of mesh nodes. -/
theorem monotone_node : Monotone P.node := P.strictMono_node.monotone

/-- Every partition `Partition1D a b N` satisfies `a < b`. -/
theorem lt_endpoints (P : Partition1D a b N) : a < b := by
  have hlt : (0 : Fin (N + 1)) < Fin.last N := by
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]
    exact P.hN
  simpa [P.node_zero, P.node_last] using P.strictMono_node hlt

/-- Every partition `Partition1D a b N` satisfies `a ≤ b`. -/
theorem le_endpoints (P : Partition1D a b N) : a ≤ b := P.lt_endpoints.le

/-- Length `b - a` of the partitioned interval is strictly positive. -/
theorem sub_endpoints_pos (P : Partition1D a b N) : 0 < b - a := sub_pos.mpr P.lt_endpoints

/-- Every mesh node is bounded below by `a`. -/
theorem left_le_node (i : Fin (N + 1)) : a ≤ P.node i :=
  P.node_zero.symm.trans_le (P.monotone_node (Fin.zero_le i))

/-- Every mesh node is bounded above by `b`. -/
theorem node_le_right (i : Fin (N + 1)) : P.node i ≤ b :=
  (P.monotone_node (Fin.le_last i)).trans_eq P.node_last

/-- Every mesh node lies in `[a, b]`. -/
theorem node_mem_Icc (i : Fin (N + 1)) : P.node i ∈ Set.Icc a b :=
  ⟨P.left_le_node i, P.node_le_right i⟩

/-- Left node of cell `j` is strictly less than its right node. -/
theorem node_castSucc_lt_succ (j : Fin N) : P.node j.castSucc < P.node j.succ :=
  P.strictMono_node Fin.castSucc_lt_succ

/-- Left node of cell `j` is at most its right node. -/
theorem node_castSucc_le_succ (j : Fin N) : P.node j.castSucc ≤ P.node j.succ :=
  (P.node_castSucc_lt_succ j).le

/-- Ordering between the right endpoint of cell `j` and left endpoint of cell `k`. -/
theorem node_succ_le_castSucc_iff {j k : Fin N} :
    P.node j.succ ≤ P.node k.castSucc ↔ j < k := by
  rw [P.strictMono_node.le_iff_le, Fin.le_def, Fin.val_succ, Fin.val_castSucc, Nat.succ_le_iff,
    Fin.lt_def]

/-! #### Cells, Closed Cells, and Disjoint Half-Open Cells -/

/-- Open mesh cell `I_j = (x_{j-1}, x_j)` for `j : Fin N`. -/
def cell (j : Fin N) : Set ℝ :=
  Set.Ioo (P.node j.castSucc) (P.node j.succ)

/-- Unfolded definition of `Partition1D.cell`. -/
theorem cell_def (j : Fin N) : P.cell j = Set.Ioo (P.node j.castSucc) (P.node j.succ) := rfl

@[simp, grind =]
theorem mem_cell {j : Fin N} {x : ℝ} :
    x ∈ P.cell j ↔ P.node j.castSucc < x ∧ x < P.node j.succ := Iff.rfl

/-- Every open cell `P.cell j` is an open subset of `ℝ`. -/
theorem isOpen_cell (j : Fin N) : IsOpen (P.cell j) := isOpen_Ioo

/-- Every open cell `P.cell j` is nonempty. -/
theorem cell_nonempty (j : Fin N) : (P.cell j).Nonempty :=
  Set.nonempty_Ioo.mpr (P.node_castSucc_lt_succ j)

/-- Closed mesh cell `[x_{j-1}, x_j]` for `j : Fin N`. -/
def closedCell (j : Fin N) : Set ℝ :=
  Set.Icc (P.node j.castSucc) (P.node j.succ)

/-- Unfolded definition of `Partition1D.closedCell`. -/
theorem closedCell_def (j : Fin N) :
    P.closedCell j = Set.Icc (P.node j.castSucc) (P.node j.succ) := rfl

@[simp, grind =]
theorem mem_closedCell {j : Fin N} {x : ℝ} :
    x ∈ P.closedCell j ↔ P.node j.castSucc ≤ x ∧ x ≤ P.node j.succ := Iff.rfl

/-- Every closed cell is compact. -/
theorem isCompact_closedCell (j : Fin N) : IsCompact (P.closedCell j) := isCompact_Icc

/-- Every closed cell is closed. -/
theorem isClosed_closedCell (j : Fin N) : IsClosed (P.closedCell j) := isClosed_Icc

/-- Left endpoint `x_{j-1}` belongs to `P.closedCell j`. -/
theorem left_mem_closedCell (j : Fin N) : P.node j.castSucc ∈ P.closedCell j :=
  ⟨le_rfl, P.node_castSucc_le_succ j⟩

/-- Right endpoint `x_j` belongs to `P.closedCell j`. -/
theorem right_mem_closedCell (j : Fin N) : P.node j.succ ∈ P.closedCell j :=
  ⟨P.node_castSucc_le_succ j, le_rfl⟩

/-- Half-open cell `[x_{j-1}, x_j)` for `j + 1 < N` and closed final cell `[x_{N-1}, x_N]` for
`j + 1 = N`, forming a pairwise disjoint partition of `[a, b]`. -/
def halfOpenCell (j : Fin N) : Set ℝ :=
  if j.val + 1 < N then Set.Ico (P.node j.castSucc) (P.node j.succ)
  else Set.Icc (P.node j.castSucc) (P.node j.succ)

/-- Unfolded definition of `Partition1D.halfOpenCell`. -/
theorem halfOpenCell_def (j : Fin N) :
    P.halfOpenCell j =
      if j.val + 1 < N then Set.Ico (P.node j.castSucc) (P.node j.succ)
      else Set.Icc (P.node j.castSucc) (P.node j.succ) := rfl

/-- On non-terminal cells (`j + 1 < N`), `halfOpenCell` is `[x_{j-1}, x_j)`. -/
theorem halfOpenCell_of_lt {j : Fin N} (hj : j.val + 1 < N) :
    P.halfOpenCell j = Set.Ico (P.node j.castSucc) (P.node j.succ) := by
  simp [halfOpenCell_def, hj]

/-- On the terminal cell (`j + 1 = N`), `halfOpenCell` is `[x_{N-1}, x_N]`. -/
theorem halfOpenCell_of_eq {j : Fin N} (hj : j.val + 1 = N) :
    P.halfOpenCell j = Set.Icc (P.node j.castSucc) (P.node j.succ) := by
  have hnot : ¬ j.val + 1 < N := by omega
  simp [halfOpenCell_def, hnot]

/-- Open cell `P.cell j` is contained in `P.halfOpenCell j`. -/
theorem cell_subset_halfOpenCell (j : Fin N) : P.cell j ⊆ P.halfOpenCell j := by
  rw [cell_def, halfOpenCell_def]
  split_ifs
  · exact Set.Ioo_subset_Ico_self
  · exact Set.Ioo_subset_Icc_self

/-- `P.halfOpenCell j` is contained in `P.closedCell j`. -/
theorem halfOpenCell_subset_closedCell (j : Fin N) : P.halfOpenCell j ⊆ P.closedCell j := by
  rw [halfOpenCell_def, closedCell_def]
  split_ifs
  · exact Set.Ico_subset_Icc_self
  · exact Set.Subset.rfl

/-- Open cell `P.cell j` is contained in `P.closedCell j`. -/
theorem cell_subset_closedCell (j : Fin N) : P.cell j ⊆ P.closedCell j :=
  (P.cell_subset_halfOpenCell j).trans (P.halfOpenCell_subset_closedCell j)

/-- Left endpoint `x_{j-1}` belongs to `P.halfOpenCell j`. -/
theorem left_mem_halfOpenCell (j : Fin N) : P.node j.castSucc ∈ P.halfOpenCell j := by
  rw [halfOpenCell_def]
  split_ifs
  · exact ⟨le_rfl, P.node_castSucc_lt_succ j⟩
  · exact ⟨le_rfl, P.node_castSucc_le_succ j⟩

/-- Open cell `P.cell j` is contained in `(a, b)`. -/
theorem cell_subset_Ioo (j : Fin N) : P.cell j ⊆ Set.Ioo a b := fun _ hx ↦
  ⟨(P.left_le_node j.castSucc).trans_lt hx.1, hx.2.trans_le (P.node_le_right j.succ)⟩

/-- Closed cell `P.closedCell j` is contained in `[a, b]`. -/
theorem closedCell_subset_Icc (j : Fin N) : P.closedCell j ⊆ Set.Icc a b := fun _ hx ↦
  ⟨(P.left_le_node j.castSucc).trans hx.1, hx.2.trans (P.node_le_right j.succ)⟩

/-- `P.halfOpenCell j` is contained in `[a, b]`. -/
theorem halfOpenCell_subset_Icc (j : Fin N) : P.halfOpenCell j ⊆ Set.Icc a b :=
  (P.halfOpenCell_subset_closedCell j).trans (P.closedCell_subset_Icc j)

/-- Distinct `halfOpenCell`s are disjoint. -/
theorem disjoint_halfOpenCell {j k : Fin N} (hjk : j ≠ k) :
    Disjoint (P.halfOpenCell j) (P.halfOpenCell k) := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
  rw [Set.disjoint_left]
  intro x hxj hxk
  have hj_lt : j.val + 1 < N := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) k.isLt
  rw [P.halfOpenCell_of_lt hj_lt] at hxj
  have hxk' := P.halfOpenCell_subset_closedCell k hxk
  have hle : P.node j.succ ≤ P.node k.castSucc := P.node_succ_le_castSucc_iff.mpr hlt
  linarith [hxj.2, hxk'.1]

/-- Pairwise disjointness of `halfOpenCell` across all cell indices. -/
theorem pairwiseDisjoint_halfOpenCell :
    Set.PairwiseDisjoint (Set.univ : Set (Fin N)) P.halfOpenCell :=
  fun _ _ _ _ hjk ↦ P.disjoint_halfOpenCell hjk

/-- Distinct open cells `P.cell j` and `P.cell k` are disjoint. -/
theorem disjoint_cell {j k : Fin N} (hjk : j ≠ k) : Disjoint (P.cell j) (P.cell k) :=
  (P.disjoint_halfOpenCell hjk).mono (P.cell_subset_halfOpenCell j) (P.cell_subset_halfOpenCell k)

/-- Pairwise disjointness of open cells `P.cell` across all cell indices. -/
theorem pairwiseDisjoint_cell : Set.PairwiseDisjoint (Set.univ : Set (Fin N)) P.cell :=
  fun _ _ _ _ hjk ↦ P.disjoint_cell hjk

private lemma exists_mem_Ico_of_lt_right {x : ℝ} (hax : a ≤ x) (hxb : x < b) :
    ∃ j : Fin N, P.node j.castSucc ≤ x ∧ x < P.node j.succ := by
  classical
  let s : Finset (Fin (N + 1)) := Finset.univ.filter (fun i ↦ P.node i ≤ x)
  have hs : s.Nonempty := ⟨0, by simp [s, hax]⟩
  let m : Fin (N + 1) := s.max' hs
  have hm_le : P.node m ≤ x := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hm_ne : m ≠ Fin.last N := by
    intro hlast
    rw [hlast, P.node_last] at hm_le
    linarith
  have hm_lt : m.val < N := Nat.lt_of_le_of_ne (Fin.le_last m) (Fin.val_ne_of_ne hm_ne)
  refine ⟨⟨m.val, hm_lt⟩, hm_le, ?_⟩
  by_contra! hge
  have hmem : (⟨m.val, hm_lt⟩ : Fin N).succ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
  have hmax : (⟨m.val, hm_lt⟩ : Fin N).succ ≤ m := Finset.le_max' s _ hmem
  simp [Fin.le_def] at hmax

/-- The half-open cells `P.halfOpenCell j` cover `[a, b]`. -/
@[simp, grind =]
theorem iUnion_halfOpenCell : (⋃ j : Fin N, P.halfOpenCell j) = Set.Icc a b := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hxj⟩
    exact P.halfOpenCell_subset_Icc j hxj
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hxb with rfl | hlt
    · let jLast : Fin N := ⟨N - 1, Nat.sub_lt P.hN Nat.zero_lt_one⟩
      refine ⟨jLast, ?_⟩
      rw [P.halfOpenCell_of_eq (Nat.sub_add_cancel P.hN)]
      have hsucc : jLast.succ = Fin.last N := by
        ext
        exact Nat.sub_add_cancel P.hN
      exact ⟨(P.node_castSucc_le_succ jLast).trans_eq (by rw [hsucc, P.node_last]),
        by rw [hsucc, P.node_last]⟩
    · obtain ⟨j, hj1, hj2⟩ := P.exists_mem_Ico_of_lt_right hax hlt
      refine ⟨j, ?_⟩
      rw [halfOpenCell_def]
      split_ifs
      · exact ⟨hj1, hj2⟩
      · exact ⟨hj1, hj2.le⟩

/-- The closed cells `P.closedCell j` cover `[a, b]`. -/
@[simp, grind =]
theorem iUnion_closedCell : (⋃ j : Fin N, P.closedCell j) = Set.Icc a b := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ P.closedCell_subset_Icc j) ?_
  rw [← P.iUnion_halfOpenCell]
  exact Set.iUnion_mono fun j ↦ P.halfOpenCell_subset_closedCell j

/-- Every `x ∈ [a, b]` belongs to a unique `P.halfOpenCell j`. -/
theorem existsUnique_mem_halfOpenCell {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃! j : Fin N, x ∈ P.halfOpenCell j := by
  rw [← P.iUnion_halfOpenCell, Set.mem_iUnion] at hx
  obtain ⟨j, hj⟩ := hx
  refine ⟨j, hj, fun k hk ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (P.disjoint_halfOpenCell hne) hk hj

/-- Every point of `(a, b)` outside the union of open cells is a mesh node. -/
theorem Ioo_diff_iUnion_cell_subset_range_node :
    Set.Ioo a b \ (⋃ j : Fin N, P.cell j) ⊆ Set.range P.node := by
  rintro x ⟨⟨hax, hxb⟩, hx_not⟩
  obtain ⟨j, hj1, hj2⟩ := P.exists_mem_Ico_of_lt_right hax.le hxb
  rcases eq_or_lt_of_le hj1 with heq | hgt
  · exact ⟨j.castSucc, heq⟩
  · exfalso
    exact hx_not (Set.mem_iUnion.mpr ⟨j, hgt, hj2⟩)

/-! #### Cell Midpoints, Cell Lengths, Extended Lengths, `minStep`, and `maxStep` -/

/-- Midpoint `x_{j - 1/2} = (x_{j-1} + x_j) / 2` of cell `j`. -/
noncomputable def cellMid (j : Fin N) : ℝ :=
  (P.node j.castSucc + P.node j.succ) / 2

/-- Unfolded definition of `Partition1D.cellMid`. -/
theorem cellMid_def (j : Fin N) : P.cellMid j = (P.node j.castSucc + P.node j.succ) / 2 := rfl

/-- Cell midpoint `x_{j - 1/2}` lies strictly inside `P.cell j`. -/
theorem cellMid_mem_cell (j : Fin N) : P.cellMid j ∈ P.cell j := by
  have hlt := P.node_castSucc_lt_succ j
  rw [mem_cell, cellMid_def]
  constructor <;> linarith

/-- Cell midpoint `x_{j - 1/2}` belongs to `P.closedCell j`. -/
theorem cellMid_mem_closedCell (j : Fin N) : P.cellMid j ∈ P.closedCell j :=
  P.cell_subset_closedCell j (P.cellMid_mem_cell j)

/-- Length `h_j = x_j - x_{j-1}` of cell `j`. -/
def cellLen (j : Fin N) : ℝ :=
  P.node j.succ - P.node j.castSucc

/-- Unfolded definition of `Partition1D.cellLen`. -/
theorem cellLen_def (j : Fin N) : P.cellLen j = P.node j.succ - P.node j.castSucc := rfl

/-- Every cell length `h_j` is strictly positive. -/
theorem cellLen_pos (j : Fin N) : 0 < P.cellLen j :=
  sub_pos.mpr (P.node_castSucc_lt_succ j)

/-- Every cell length `h_j` is nonnegative. -/
theorem cellLen_nonneg (j : Fin N) : 0 ≤ P.cellLen j :=
  (P.cellLen_pos j).le

/-- Every cell length `h_j` is nonzero. -/
theorem cellLen_ne_zero (j : Fin N) : P.cellLen j ≠ 0 :=
  (P.cellLen_pos j).ne'

/-- Distance from any `x ∈ [x_{j-1}, x_j]` to `P.cellMid j` is at most `P.cellLen j / 2`. -/
theorem abs_sub_cellMid_le_half_cellLen (j : Fin N) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |x - P.cellMid j| ≤ P.cellLen j / 2 := by
  rw [mem_closedCell] at hx
  rw [cellMid_def, cellLen_def, abs_le]
  constructor <;> linarith

/-- Left endpoint shift relative to `cellMid`: `x_{j-1} - x_{j - 1/2} = -h_j / 2`. -/
theorem node_castSucc_sub_cellMid (j : Fin N) :
    P.node j.castSucc - P.cellMid j = -P.cellLen j / 2 := by
  rw [cellMid_def, cellLen_def]
  ring

/-- Right endpoint shift relative to `cellMid`: `x_j - x_{j - 1/2} = h_j / 2`. -/
theorem node_succ_sub_cellMid (j : Fin N) :
    P.node j.succ - P.cellMid j = P.cellLen j / 2 := by
  rw [cellMid_def, cellLen_def]
  ring

private lemma sum_fin_succ_sub_castSucc :
    ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
      (∑ j : Fin m, (f j.succ - f j.castSucc)) = f (Fin.last m) - f 0
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_succ_sub_castSucc (fun i : Fin (m + 1) ↦ f i.castSucc)
    simp only [Fin.castSucc_zero] at ih
    change (∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc)) +
      (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) = f (Fin.last (m + 1)) - f 0
    rw [ih]
    ring

/-- Telescoping sum of cell lengths: `∑_{j=1}^N h_j = b - a`. -/
@[simp, grind =]
theorem sum_cellLen : (∑ j : Fin N, P.cellLen j) = b - a := by
  simp only [cellLen_def]
  rw [sum_fin_succ_sub_castSucc P.node, P.node_last, P.node_zero]

/-- Extended cell-length sequence `h_0, h_1, …, h_N, h_{N+1}` with `h_0 = h_1` and
`h_{N+1} = h_N`. -/
def extLen (i : Fin (N + 2)) : ℝ :=
  if h0 : i.val = 0 then P.cellLen ⟨0, P.hN⟩
  else if hN : i.val ≤ N then P.cellLen ⟨i.val - 1, by omega⟩
  else P.cellLen ⟨N - 1, Nat.sub_lt P.hN Nat.zero_lt_one⟩

/-- Unfolded definition of `Partition1D.extLen`. -/
theorem extLen_def (i : Fin (N + 2)) :
    P.extLen i =
      if h0 : i.val = 0 then P.cellLen ⟨0, P.hN⟩
      else if hN : i.val ≤ N then P.cellLen ⟨i.val - 1, by omega⟩
      else P.cellLen ⟨N - 1, Nat.sub_lt P.hN Nat.zero_lt_one⟩ := rfl

@[simp, grind =]
theorem extLen_zero : P.extLen 0 = P.cellLen ⟨0, P.hN⟩ := by
  simp [extLen_def]

@[simp, grind =]
theorem extLen_last :
    P.extLen (Fin.last (N + 1)) = P.cellLen ⟨N - 1, Nat.sub_lt P.hN Nat.zero_lt_one⟩ := by
  simp [extLen_def]

/-- On interior indices `1 ≤ i ≤ N`, `extLen` equals the `(i - 1)`-th cell length `h_i`. -/
theorem extLen_of_pos_of_le {i : Fin (N + 2)} (hi0 : 1 ≤ i.val) (hiN : i.val ≤ N) :
    P.extLen i = P.cellLen ⟨i.val - 1, by omega⟩ := by
  have hne : i.val ≠ 0 := by omega
  simp [extLen_def, hne, hiN]

@[simp, grind =]
theorem extLen_castSucc_succ (j : Fin N) : P.extLen j.castSucc.succ = P.cellLen j := by
  rw [P.extLen_of_pos_of_le (by simp) (by simp)]
  congr 1

/-- Equivalent `succ.castSucc` form of `extLen_castSucc_succ`. -/
@[grind =]
theorem extLen_succ_castSucc (j : Fin N) : P.extLen j.succ.castSucc = P.cellLen j :=
  P.extLen_castSucc_succ j

/-- Every extended cell length `P.extLen i` is strictly positive. -/
theorem extLen_pos (i : Fin (N + 2)) : 0 < P.extLen i := by
  rw [extLen_def]
  split_ifs <;> exact P.cellLen_pos _

/-- Minimum adjacent cell length `Δh_j = min{h_j, h_{j+1}}` at mesh node `j : Fin (N + 1)`. -/
def minStep (j : Fin (N + 1)) : ℝ :=
  min (P.extLen j.castSucc) (P.extLen j.succ)

/-- Unfolded definition of `Partition1D.minStep`. -/
theorem minStep_def (j : Fin (N + 1)) :
    P.minStep j = min (P.extLen j.castSucc) (P.extLen j.succ) := rfl

/-- Every interface minimum step `Δh_j` is strictly positive. -/
theorem minStep_pos (j : Fin (N + 1)) : 0 < P.minStep j :=
  lt_min (P.extLen_pos j.castSucc) (P.extLen_pos j.succ)

/-- Every interface minimum step `Δh_j` is nonnegative. -/
theorem minStep_nonneg (j : Fin (N + 1)) : 0 ≤ P.minStep j :=
  (P.minStep_pos j).le

/-- Every interface minimum step `Δh_j` is nonzero. -/
theorem minStep_ne_zero (j : Fin (N + 1)) : P.minStep j ≠ 0 :=
  (P.minStep_pos j).ne'

/-- Left adjacent bound `Δh_j ≤ h_j`. -/
theorem minStep_le_left (j : Fin (N + 1)) : P.minStep j ≤ P.extLen j.castSucc :=
  min_le_left _ _

/-- Right adjacent bound `Δh_j ≤ h_{j+1}`. -/
theorem minStep_le_right (j : Fin (N + 1)) : P.minStep j ≤ P.extLen j.succ :=
  min_le_right _ _

/-- At the left boundary node `j = 0`, `Δh_0 = h_1`. -/
@[simp, grind =]
theorem minStep_zero : P.minStep 0 = P.cellLen ⟨0, P.hN⟩ := by
  rw [minStep_def, Fin.castSucc_zero, extLen_zero]
  have h1 : P.extLen (0 : Fin (N + 1)).succ = P.cellLen ⟨0, P.hN⟩ :=
    P.extLen_castSucc_succ ⟨0, P.hN⟩
  rw [h1, min_self]

/-- At the right boundary node `j = N`, `Δh_N = h_N`. -/
@[simp, grind =]
theorem minStep_last :
    P.minStep (Fin.last N) = P.cellLen ⟨N - 1, Nat.sub_lt P.hN Nat.zero_lt_one⟩ := by
  rw [minStep_def]
  have hleft : P.extLen (Fin.last N).castSucc =
      P.cellLen ⟨N - 1, Nat.sub_lt P.hN Nat.zero_lt_one⟩ := by
    rw [P.extLen_of_pos_of_le (by simp [P.hN]) (by simp)]
    congr 1
  have hright : (Fin.last N).succ = Fin.last (N + 1) := rfl
  rw [hleft, hright, extLen_last, min_self]

/-- At an interior node `1 ≤ j < N`, `Δh_j = min(h_j, h_{j+1})`. -/
theorem minStep_interior {j : Fin (N + 1)} (hj0 : 1 ≤ j.val) (hjN : j.val < N) :
    P.minStep j = min (P.cellLen ⟨j.val - 1, by omega⟩) (P.cellLen ⟨j.val, hjN⟩) := by
  rw [minStep_def, P.extLen_of_pos_of_le (by simp [hj0]) (by simp; omega),
    P.extLen_of_pos_of_le (by simp) (by simp; omega)]
  simp

/-- At the left endpoint of cell `j`, `Δh_{j-1} ≤ h_j`. -/
theorem minStep_castSucc_le_cellLen (j : Fin N) : P.minStep j.castSucc ≤ P.cellLen j := by
  simpa using P.minStep_le_right j.castSucc

/-- At the right endpoint of cell `j`, `Δh_j ≤ h_j`. -/
theorem minStep_succ_le_cellLen (j : Fin N) : P.minStep j.succ ≤ P.cellLen j := by
  simpa using P.minStep_le_left j.succ

/-- Maximum mesh step diameter `h = max_{1 ≤ j ≤ N} h_j`. -/
def maxStep : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hN⟩, Finset.mem_univ _⟩ P.cellLen

/-- Unfolded definition of `Partition1D.maxStep`. -/
theorem maxStep_def : P.maxStep = Finset.univ.sup' ⟨⟨0, P.hN⟩, Finset.mem_univ _⟩ P.cellLen := rfl

/-- Every cell length `h_j` is bounded above by `P.maxStep`. -/
theorem cellLen_le_maxStep (j : Fin N) : P.cellLen j ≤ P.maxStep :=
  Finset.le_sup' P.cellLen (Finset.mem_univ j)

/-- Universal upper-bound characterization of `P.maxStep`. -/
theorem maxStep_le_iff {C : ℝ} : P.maxStep ≤ C ↔ ∀ j : Fin N, P.cellLen j ≤ C :=
  ⟨fun h j ↦ (P.cellLen_le_maxStep j).trans h, fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩

/-- Maximum mesh step diameter `P.maxStep` is strictly positive. -/
theorem maxStep_pos : 0 < P.maxStep :=
  (P.cellLen_pos ⟨0, P.hN⟩).trans_le (P.cellLen_le_maxStep ⟨0, P.hN⟩)

/-- Maximum mesh step diameter `P.maxStep` is nonnegative. -/
theorem maxStep_nonneg : 0 ≤ P.maxStep := P.maxStep_pos.le

/-- Every interface minimum step `Δh_j` is bounded above by `P.maxStep`. -/
theorem minStep_le_maxStep (j : Fin (N + 1)) : P.minStep j ≤ P.maxStep := by
  refine (P.minStep_le_left j).trans ?_
  rw [extLen_def]
  split_ifs <;> exact P.cellLen_le_maxStep _

/-! #### Subpartition Restrictions at an Interior Node -/

/-- Coarse subpartition of `P` restricting to `[a, x_M]` over the first `M` cells
(`1 ≤ M < N`). -/
def coarseSubpartition (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) :
    Partition1D a (P.node ⟨M, Nat.lt_succ_of_lt hMN⟩) M where
  hN := hM₁
  node i := P.node ⟨i.val, by omega⟩
  node_zero := P.node_zero
  node_last := rfl
  strictMono_node _ _ hij := P.strictMono_node hij

@[simp, grind =]
theorem coarseSubpartition_node (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) (i : Fin (M + 1)) :
    (P.coarseSubpartition M hM₁ hMN).node i = P.node ⟨i.val, by omega⟩ := rfl

@[simp, grind =]
theorem coarseSubpartition_cell (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) (j : Fin M) :
    (P.coarseSubpartition M hM₁ hMN).cell j = P.cell ⟨j.val, Nat.lt_trans j.isLt hMN⟩ := rfl

@[simp, grind =]
theorem coarseSubpartition_closedCell (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) (j : Fin M) :
    (P.coarseSubpartition M hM₁ hMN).closedCell j =
      P.closedCell ⟨j.val, Nat.lt_trans j.isLt hMN⟩ := rfl

@[simp, grind =]
theorem coarseSubpartition_cellLen (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) (j : Fin M) :
    (P.coarseSubpartition M hM₁ hMN).cellLen j = P.cellLen ⟨j.val, Nat.lt_trans j.isLt hMN⟩ := rfl

@[simp, grind =]
theorem coarseSubpartition_cellMid (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) (j : Fin M) :
    (P.coarseSubpartition M hM₁ hMN).cellMid j = P.cellMid ⟨j.val, Nat.lt_trans j.isLt hMN⟩ := rfl

/-- Maximum step of `coarseSubpartition` does not exceed `P.maxStep`. -/
theorem coarseSubpartition_maxStep_le (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) :
    (P.coarseSubpartition M hM₁ hMN).maxStep ≤ P.maxStep := by
  rw [maxStep_le_iff]
  intro j
  rw [coarseSubpartition_cellLen]
  exact P.cellLen_le_maxStep _

/-- Fine subpartition of `P` restricting to `[x_M, b]` over the remaining `N - M` cells
(`M < N`). -/
def fineSubpartition (M : ℕ) (hMN : M < N) :
    Partition1D (P.node ⟨M, Nat.lt_succ_of_lt hMN⟩) b (N - M) where
  hN := by omega
  node i := P.node ⟨M + i.val, by omega⟩
  node_zero := by simp
  node_last := by
    have hlast : (⟨M + (N - M), by omega⟩ : Fin (N + 1)) = Fin.last N := by
      ext
      simp [Nat.add_sub_of_le hMN.le]
    simp [hlast]
  strictMono_node i j hij := P.strictMono_node (by simp only [Fin.mk_lt_mk]; omega)

@[simp, grind =]
theorem fineSubpartition_node (M : ℕ) (hMN : M < N) (i : Fin (N - M + 1)) :
    (P.fineSubpartition M hMN).node i = P.node ⟨M + i.val, by omega⟩ := rfl

@[simp, grind =]
theorem fineSubpartition_cell (M : ℕ) (hMN : M < N) (j : Fin (N - M)) :
    (P.fineSubpartition M hMN).cell j = P.cell ⟨M + j.val, by omega⟩ := by
  simp [cell_def, Nat.add_assoc]

@[simp, grind =]
theorem fineSubpartition_closedCell (M : ℕ) (hMN : M < N) (j : Fin (N - M)) :
    (P.fineSubpartition M hMN).closedCell j = P.closedCell ⟨M + j.val, by omega⟩ := by
  simp [closedCell_def, Nat.add_assoc]

@[simp, grind =]
theorem fineSubpartition_cellLen (M : ℕ) (hMN : M < N) (j : Fin (N - M)) :
    (P.fineSubpartition M hMN).cellLen j = P.cellLen ⟨M + j.val, by omega⟩ := by
  simp [cellLen_def, Nat.add_assoc]

@[simp, grind =]
theorem fineSubpartition_cellMid (M : ℕ) (hMN : M < N) (j : Fin (N - M)) :
    (P.fineSubpartition M hMN).cellMid j = P.cellMid ⟨M + j.val, by omega⟩ := by
  simp [cellMid_def, Nat.add_assoc]

/-- Maximum step of `fineSubpartition` does not exceed `P.maxStep`. -/
theorem fineSubpartition_maxStep_le (M : ℕ) (hMN : M < N) :
    (P.fineSubpartition M hMN).maxStep ≤ P.maxStep := by
  rw [maxStep_le_iff]
  intro j
  rw [fineSubpartition_cellLen]
  exact P.cellLen_le_maxStep _

/-- Decomposition of any cell sum over `Fin N` into coarse (`< M`) and fine (`≥ M`) subsums. -/
theorem sum_cells_split {G : Type*} [AddCommMonoid G] (M : ℕ) (hMN : M < N) (f : Fin N → G) :
    (∑ j : Fin N, f j) =
      (∑ j : Fin M, f ⟨j.val, Nat.lt_trans j.isLt hMN⟩) +
        ∑ j : Fin (N - M), f ⟨M + j.val, by omega⟩ := by
  let g : ℕ → G := fun k ↦ if hk : k < N then f ⟨k, hk⟩ else 0
  have h1 : (∑ j : Fin N, f j) = ∑ k ∈ Finset.range N, g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g, j.isLt]
  have h2 : (∑ j : Fin M, f ⟨j.val, Nat.lt_trans j.isLt hMN⟩) = ∑ k ∈ Finset.range M, g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [g, Nat.lt_trans j.isLt hMN]
  have h3 : (∑ j : Fin (N - M), f ⟨M + j.val, by omega⟩) =
      ∑ k ∈ Finset.range (N - M), g (M + k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjN : M + j.val < N := by omega
    simp [g, hjN]
  rw [h1, h2, h3, ← Finset.sum_range_add, Nat.add_sub_of_le hMN.le]

end Basic

end Partition1D

/-! ### 2. Layer-Adapted Piecewise-Uniform Shishkin Mesh on `[0, 1]` -/

section ShishkinMesh

/-- Shishkin mesh transition width `τ_t = (σ ε / α) ln N`. -/
noncomputable def shishkinTau (ε α σ : ℝ) (N : ℕ) : ℝ :=
  σ * ε / α * Real.log (N : ℝ)

/-- Unfolded definition of `shishkinTau`. -/
theorem shishkinTau_def (ε α σ : ℝ) (N : ℕ) :
    shishkinTau ε α σ N = σ * ε / α * Real.log (N : ℝ) := rfl

/-- Node coordinates `x_j` (`0 ≤ j ≤ N`) of the piecewise-uniform Shishkin mesh on `[0, 1]`. -/
noncomputable def shishkinNode (ε α σ : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if j.val ≤ N / 2 then
    2 * (1 - shishkinTau ε α σ N) / (N : ℝ) * (j.val : ℝ)
  else
    1 - shishkinTau ε α σ N +
      2 * shishkinTau ε α σ N / (N : ℝ) * ((j.val : ℝ) - (N / 2 : ℕ))

/-- Unfolded definition of `shishkinNode`. -/
theorem shishkinNode_def (ε α σ : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    shishkinNode ε α σ N j =
      if j.val ≤ N / 2 then
        2 * (1 - shishkinTau ε α σ N) / (N : ℝ) * (j.val : ℝ)
      else
        1 - shishkinTau ε α σ N +
          2 * shishkinTau ε α σ N / (N : ℝ) * ((j.val : ℝ) - (N / 2 : ℕ)) := rfl

/-- Coarse-region node formula (`j ≤ N / 2`) for `shishkinNode`. -/
theorem shishkinNode_of_le_half (ε α σ : ℝ) (N : ℕ) {j : Fin (N + 1)} (hj : j.val ≤ N / 2) :
    shishkinNode ε α σ N j = 2 * (1 - shishkinTau ε α σ N) / (N : ℝ) * (j.val : ℝ) := by
  simp [shishkinNode_def, hj]

/-- Fine-region node formula (`N / 2 < j`) for `shishkinNode`. -/
theorem shishkinNode_of_gt_half (ε α σ : ℝ) (N : ℕ) {j : Fin (N + 1)} (hj : N / 2 < j.val) :
    shishkinNode ε α σ N j =
      1 - shishkinTau ε α σ N +
        2 * shishkinTau ε α σ N / (N : ℝ) * ((j.val : ℝ) - (N / 2 : ℕ)) := by
  have hnot : ¬ j.val ≤ N / 2 := not_le.mpr hj
  simp [shishkinNode_def, hnot]

section ShishkinProperties

variable {ε α σ : ℝ} {N : ℕ}

/-- Positivity `0 < shishkinTau ε α σ N` for `4 ≤ N` and positive parameters `ε, α, σ`. -/
theorem shishkinTau_pos (hN : 4 ≤ N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) :
    0 < shishkinTau ε α σ N := by
  rw [shishkinTau_def]
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  positivity

/-- Lower bound `1 / 2 ≤ 1 - shishkinTau ε α σ N` under `shishkinTau ε α σ N ≤ 1 / 2`. -/
theorem one_half_le_one_sub_shishkinTau (hτ : shishkinTau ε α σ N ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ 1 - shishkinTau ε α σ N := by
  linarith

/-- Upper bound `1 - shishkinTau ε α σ N < 1` for `4 ≤ N` and positive parameters `ε, α, σ`. -/
theorem one_sub_shishkinTau_lt_one (hN : 4 ≤ N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) :
    1 - shishkinTau ε α σ N < 1 := by
  linarith [shishkinTau_pos hN hε hα hσ]

private lemma two_mul_natCast_half (hEven : Even N) : 2 * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by
  obtain ⟨m, rfl⟩ := hEven
  have hm : (m + m) / 2 = m := by omega
  rw [hm]
  push_cast
  ring

/-- At the transition index `N / 2`, `shishkinNode` equals `1 - shishkinTau ε α σ N`. -/
theorem shishkinNode_half (hN : 4 ≤ N) (hEven : Even N) :
    shishkinNode ε α σ N ⟨N / 2, by omega⟩ = 1 - shishkinTau ε α σ N := by
  rw [shishkinNode_of_le_half _ _ _ _ le_rfl]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hhalf := two_mul_natCast_half hEven
  calc
    2 * (1 - shishkinTau ε α σ N) / (N : ℝ) * ((N / 2 : ℕ) : ℝ)
        = (1 - shishkinTau ε α σ N) * (2 * ((N / 2 : ℕ) : ℝ)) / (N : ℝ) := by ring
    _ = (1 - shishkinTau ε α σ N) * (N : ℝ) / (N : ℝ) := by rw [hhalf]
    _ = 1 - shishkinTau ε α σ N := mul_div_cancel_right₀ _ hN0

/-- Fine-region formula holds uniformly for all `N / 2 ≤ j` (including the transition node
`j = N / 2`). -/
theorem shishkinNode_of_ge_half (hN : 4 ≤ N) (hEven : Even N) {j : Fin (N + 1)}
    (hj : N / 2 ≤ j.val) :
    shishkinNode ε α σ N j =
      1 - shishkinTau ε α σ N +
        2 * shishkinTau ε α σ N / (N : ℝ) * ((j.val : ℝ) - (N / 2 : ℕ)) := by
  rcases eq_or_lt_of_le hj with heq | hgt
  · have hj_eq : j = ⟨N / 2, by omega⟩ := Fin.ext heq.symm
    rw [hj_eq, shishkinNode_half hN hEven]
    simp
  · exact shishkinNode_of_gt_half ε α σ N hgt

/-- The piecewise-uniform Shishkin mesh on `[0, 1]` with `N` cells (`4 ≤ N`, `Even N`,
`shishkinTau ε α σ N ≤ 1 / 2`). -/
noncomputable def shishkinMesh (ε α σ : ℝ) (N : ℕ) (hN : 4 ≤ N) (hEven : Even N)
    (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) :
    Partition1D 0 1 N where
  hN := by omega
  node := shishkinNode ε α σ N
  node_zero := by simp [shishkinNode_def]
  node_last := by
    have hgt : N / 2 < (Fin.last N).val := by simp; omega
    rw [shishkinNode_of_gt_half _ _ _ _ hgt, Fin.val_last]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hhalf := two_mul_natCast_half hEven
    have hsub : (N : ℝ) - ((N / 2 : ℕ) : ℝ) = ((N / 2 : ℕ) : ℝ) := by linarith
    rw [hsub]
    calc
      1 - shishkinTau ε α σ N +
          2 * shishkinTau ε α σ N / (N : ℝ) * ((N / 2 : ℕ) : ℝ)
          = 1 - shishkinTau ε α σ N +
              shishkinTau ε α σ N * (2 * ((N / 2 : ℕ) : ℝ)) / (N : ℝ) := by ring
      _ = 1 - shishkinTau ε α σ N + shishkinTau ε α σ N * (N : ℝ) / (N : ℝ) := by rw [hhalf]
      _ = 1 := by rw [mul_div_cancel_right₀ _ hN0]; ring
  strictMono_node i j hij := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hτ_pos : 0 < shishkinTau ε α σ N := shishkinTau_pos hN hε hα hσ
    have h1_pos : 0 < 1 - shishkinTau ε α σ N := by linarith [one_half_le_one_sub_shishkinTau hτ]
    have hc_pos : 0 < 2 * (1 - shishkinTau ε α σ N) / (N : ℝ) := by positivity
    have hf_pos : 0 < 2 * shishkinTau ε α σ N / (N : ℝ) := by positivity
    by_cases hj : j.val ≤ N / 2
    · have hi : i.val ≤ N / 2 := le_trans (Fin.le_of_lt hij) hj
      rw [shishkinNode_of_le_half _ _ _ _ hi, shishkinNode_of_le_half _ _ _ _ hj]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hij) hc_pos
    · rw [not_le] at hj
      by_cases hi : N / 2 ≤ i.val
      · rw [shishkinNode_of_ge_half hN hEven hi, shishkinNode_of_ge_half hN hEven hj.le]
        have hij' : (i.val : ℝ) - (N / 2 : ℕ) < (j.val : ℝ) - (N / 2 : ℕ) := by
          have hij_real : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
          linarith
        linarith [mul_lt_mul_of_pos_left hij' hf_pos]
      · rw [not_le] at hi
        let m : Fin (N + 1) := ⟨N / 2, by omega⟩
        have him : shishkinNode ε α σ N i < shishkinNode ε α σ N m := by
          rw [shishkinNode_of_le_half _ _ _ _ hi.le, shishkinNode_of_le_half _ _ _ _ le_rfl]
          exact mul_lt_mul_of_pos_left (by exact_mod_cast hi) hc_pos
        have hmj : shishkinNode ε α σ N m < shishkinNode ε α σ N j := by
          rw [shishkinNode_of_ge_half hN hEven le_rfl, shishkinNode_of_ge_half hN hEven hj.le]
          have hmj' : ((m.val : ℝ) - (N / 2 : ℕ)) < (j.val : ℝ) - (N / 2 : ℕ) := by
            have hj_real : ((N / 2 : ℕ) : ℝ) < (j.val : ℝ) := by exact_mod_cast hj
            simpa [m] using hj_real
          linarith [mul_lt_mul_of_pos_left hmj' hf_pos]
        exact him.trans hmj

@[simp, grind =]
theorem shishkinMesh_node (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α) (hσ : 0 < σ)
    (hτ : shishkinTau ε α σ N ≤ 1 / 2) (j : Fin (N + 1)) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).node j = shishkinNode ε α σ N j := rfl

/-- Transition node `x_{N/2} = 1 - τ_t` of `shishkinMesh`. -/
@[grind =]
theorem shishkinMesh_node_half (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).node ⟨N / 2, by omega⟩ =
      1 - shishkinTau ε α σ N :=
  shishkinNode_half hN hEven

/-- Exact coarse-cell length `h_j = 2 (1 - τ_t) / N` for `j < N / 2`. -/
theorem shishkinMesh_cellLen_coarse (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {j : Fin N} (hj : j.val < N / 2) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cellLen j =
      2 * (1 - shishkinTau ε α σ N) / (N : ℝ) := by
  rw [Partition1D.cellLen_def, shishkinMesh_node, shishkinMesh_node,
    shishkinNode_of_le_half _ _ _ _ (by simp; omega),
    shishkinNode_of_le_half _ _ _ _ (by simp; omega)]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Coarse-cell step lower bound `1 / N ≤ h_j` for `j < N / 2`. -/
theorem one_div_le_shishkinMesh_cellLen_coarse (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε)
    (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {j : Fin N}
    (hj : j.val < N / 2) :
    1 / (N : ℝ) ≤ (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cellLen j := by
  rw [shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ hj]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact div_le_div_of_nonneg_right (by linarith) hN_pos.le

/-- Coarse-cell step upper bound `h_j ≤ 2 / N` for `j < N / 2`. -/
theorem shishkinMesh_cellLen_coarse_le_two_div (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε)
    (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {j : Fin N}
    (hj : j.val < N / 2) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cellLen j ≤ 2 / (N : ℝ) := by
  rw [shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ hj]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hτ_pos : 0 < shishkinTau ε α σ N := shishkinTau_pos hN hε hα hσ
  exact div_le_div_of_nonneg_right (by linarith) hN_pos.le

/-- Exact fine-cell length `h_j = 2 τ_t / N` for `N / 2 ≤ j`. -/
theorem shishkinMesh_cellLen_fine (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {j : Fin N} (hj : N / 2 ≤ j.val) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cellLen j =
      2 * shishkinTau ε α σ N / (N : ℝ) := by
  rw [Partition1D.cellLen_def, shishkinMesh_node, shishkinMesh_node,
    shishkinNode_of_ge_half hN hEven (by simp; omega),
    shishkinNode_of_ge_half hN hEven (by simp; omega)]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Expanded logarithmic fine-cell length `h_j = 2 σ ε / (α N) * ln N` for `N / 2 ≤ j`. -/
theorem shishkinMesh_cellLen_fine_eq_log (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {j : Fin N} (hj : N / 2 ≤ j.val) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cellLen j =
      2 * σ * ε / (α * (N : ℝ)) * Real.log (N : ℝ) := by
  rw [shishkinMesh_cellLen_fine hN hEven hε hα hσ hτ hj, shishkinTau_def]
  ring

/-- Every fine cell has step length at most every coarse cell (`2 τ_t / N ≤ 2 (1 - τ_t) / N`). -/
theorem shishkinMesh_cellLen_fine_le_coarse (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε)
    (hα : 0 < α) (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {jf jc : Fin N}
    (hjf : N / 2 ≤ jf.val) (hjc : jc.val < N / 2) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cellLen jf ≤
      (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cellLen jc := by
  rw [shishkinMesh_cellLen_fine hN hEven hε hα hσ hτ hjf,
    shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ hjc]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact div_le_div_of_nonneg_right (by linarith) hN_pos.le

/-- Exact maximum step of `shishkinMesh`: `maxStep = 2 (1 - τ_t) / N`. -/
theorem shishkinMesh_maxStep (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).maxStep =
      2 * (1 - shishkinTau ε α σ N) / (N : ℝ) := by
  let P := shishkinMesh ε α σ N hN hEven hε hα hσ hτ
  let j0 : Fin N := ⟨0, by omega⟩
  have hj0 : j0.val < N / 2 := by simp [j0]; omega
  refine le_antisymm ?_ ?_
  · rw [Partition1D.maxStep_le_iff]
    intro j
    by_cases hj : j.val < N / 2
    · rw [shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ hj]
    · rw [not_lt] at hj
      exact (shishkinMesh_cellLen_fine_le_coarse hN hEven hε hα hσ hτ hj hj0).trans_eq
        (shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ hj0)
  · rw [← shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ hj0]
    exact P.cellLen_le_maxStep j0

/-- Global mesh diameter bound `maxStep ≤ 2 / N` on `shishkinMesh`. -/
theorem shishkinMesh_maxStep_le_two_div (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).maxStep ≤ 2 / (N : ℝ) := by
  let j0 : Fin N := ⟨0, by omega⟩
  have hj0 : j0.val < N / 2 := by simp [j0]; omega
  rw [shishkinMesh_maxStep hN hEven hε hα hσ hτ,
    ← shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ hj0]
  exact shishkinMesh_cellLen_coarse_le_two_div hN hEven hε hα hσ hτ hj0

/-- Exact `minStep` at coarse nodes (`j < N / 2`): `Δh_j = 2 (1 - τ_t) / N`. -/
theorem shishkinMesh_minStep_of_lt_half (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {j : Fin (N + 1)} (hj : j.val < N / 2) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).minStep j =
      2 * (1 - shishkinTau ε α σ N) / (N : ℝ) := by
  by_cases hj0 : j.val = 0
  · have hjeq : j = 0 := Fin.ext hj0
    rw [hjeq, Partition1D.minStep_zero]
    exact shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ (by simp; omega)
  · rw [Partition1D.minStep_interior _ (by omega) (by omega),
      shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ (by simp; omega),
      shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ hj, min_self]

/-- Exact `minStep` at the transition node `j = N / 2`: `Δh_{N/2} = 2 τ_t / N`. -/
theorem shishkinMesh_minStep_half (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).minStep ⟨N / 2, by omega⟩ =
      2 * shishkinTau ε α σ N / (N : ℝ) := by
  rw [Partition1D.minStep_interior _ (by simp; omega) (by simp; omega)]
  have hc := shishkinMesh_cellLen_coarse hN hEven hε hα hσ hτ
    (j := ⟨N / 2 - 1, by omega⟩) (by simp; omega)
  have hf := shishkinMesh_cellLen_fine hN hEven hε hα hσ hτ
    (j := ⟨N / 2, by omega⟩) (by simp)
  have hle : (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cellLen ⟨N / 2, by omega⟩ ≤
      (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).cellLen ⟨N / 2 - 1, by omega⟩ :=
    shishkinMesh_cellLen_fine_le_coarse hN hEven hε hα hσ hτ (by simp) (by simp; omega)
  simpa [min_eq_right hle] using hf

/-- Exact `minStep` at fine nodes (`N / 2 < j`): `Δh_j = 2 τ_t / N`. -/
theorem shishkinMesh_minStep_of_gt_half (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {j : Fin (N + 1)} (hj : N / 2 < j.val) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).minStep j =
      2 * shishkinTau ε α σ N / (N : ℝ) := by
  by_cases hjlast : j.val = N
  · have hjeq : j = Fin.last N := Fin.ext hjlast
    rw [hjeq, Partition1D.minStep_last]
    exact shishkinMesh_cellLen_fine hN hEven hε hα hσ hτ (by simp; omega)
  · rw [Partition1D.minStep_interior _ (by omega) (by omega),
      shishkinMesh_cellLen_fine hN hEven hε hα hσ hτ (by simp; omega),
      shishkinMesh_cellLen_fine hN hEven hε hα hσ hτ (by simp; omega), min_self]

/-- Unified `minStep` formula across `N / 2 ≤ j`: `Δh_j = 2 τ_t / N`. -/
theorem shishkinMesh_minStep_of_ge_half (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {j : Fin (N + 1)} (hj : N / 2 ≤ j.val) :
    (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).minStep j =
      2 * shishkinTau ε α σ N / (N : ℝ) := by
  rcases eq_or_lt_of_le hj with heq | hgt
  · have hjeq : j = ⟨N / 2, by omega⟩ := Fin.ext heq.symm
    rw [hjeq]
    exact shishkinMesh_minStep_half hN hEven hε hα hσ hτ
  · exact shishkinMesh_minStep_of_gt_half hN hEven hε hα hσ hτ hgt

/-- Exact boundary-layer exponential decay at the Shishkin transition node `x_{N/2}`:
`exp(-α (1 - x_{N/2}) / ε) = N^{-σ}`. -/
theorem shishkinMesh_exp_transition (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) :
    Real.exp (-α * (1 - (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).node ⟨N / 2, by omega⟩) / ε) =
      (N : ℝ) ^ (-σ) := by
  rw [shishkinMesh_node_half hN hEven hε hα hσ hτ, sub_sub_cancel, shishkinTau_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [Real.rpow_def_of_pos hN_pos]
  congr 1
  field_simp [hε.ne', hα.ne']

/-- Pointwise exponential decay bound `exp(-α (1 - x) / ε) ≤ N^{-σ}` on the entire coarse region
`x ≤ x_{N/2}`. -/
theorem shishkinMesh_exp_le_of_le_half (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) {x : ℝ}
    (hx : x ≤ (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).node ⟨N / 2, by omega⟩) :
    Real.exp (-α * (1 - x) / ε) ≤ (N : ℝ) ^ (-σ) := by
  rw [← shishkinMesh_exp_transition hN hEven hε hα hσ hτ]
  refine Real.exp_le_exp.mpr ?_
  refine div_le_div_of_nonneg_right ?_ hε.le
  nlinarith

/-- Exponential decay bound at the first fine-mesh interior node `x_{N/2 + 1}`:
`exp(-α (1 - x_{N/2 + 1}) / ε) ≤ exp(2 σ) N^{-σ}`. -/
theorem shishkinMesh_exp_succ_half_le (hN : 4 ≤ N) (hEven : Even N) (hε : 0 < ε) (hα : 0 < α)
    (hσ : 0 < σ) (hτ : shishkinTau ε α σ N ≤ 1 / 2) :
    Real.exp
        (-α * (1 - (shishkinMesh ε α σ N hN hEven hε hα hσ hτ).node ⟨N / 2 + 1, by omega⟩) / ε) ≤
      Real.exp (2 * σ) * (N : ℝ) ^ (-σ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [shishkinMesh_node, shishkinNode_of_gt_half _ _ _ _ (by simp), Real.rpow_def_of_pos hN_pos,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsub : (((N / 2 + 1 : ℕ) : ℝ) - ((N / 2 : ℕ) : ℝ)) = 1 := by
    push_cast
    ring
  rw [hsub, mul_one, shishkinTau_def]
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) :=
    (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
  have hdiv_le : Real.log (N : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hlog_le
  have hexp_eq :
      -α * (1 - (1 - σ * ε / α * Real.log (N : ℝ) +
          2 * (σ * ε / α * Real.log (N : ℝ)) / (N : ℝ))) / ε =
        2 * σ * (Real.log (N : ℝ) / (N : ℝ)) + Real.log (N : ℝ) * (-σ) := by
    field_simp [hε.ne', hα.ne', hN_pos.ne']
    ring
  rw [hexp_eq]
  nlinarith

end ShishkinProperties

end ShishkinMesh

end Papers.arxiv_2402_08912
