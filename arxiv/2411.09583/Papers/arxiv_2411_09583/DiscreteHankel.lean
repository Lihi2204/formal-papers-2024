module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul G. Beckman, Michael O’Neil, "A
   Nonuniform Fast Hankel Transform", arXiv:2411.09583, https://arxiv.org/abs/2411.09583, DOI:
   https://doi.org/10.1137/25m1796758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09583.BlockDefs
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Hankel Transform and Block Matrix Decomposition

This module formalizes the Discrete Hankel Transform (DHT) matrix-vector product, rectangular
block submatrix extraction and scatter-add accumulation on `IndexBlock m n`, exact partition
summation over any disjoint covering family of blocks, and entrywise (`ℓ^∞`) and Euclidean (`ℓ^2`)
block-approximation error aggregation, all proved under standard Lean axioms.

## Source correspondence

* `src/intro.tex` (lines 84–93: `eq:DHT`), `src/overview.tex` (lines 2–12: matrix-vector form
  and block decomposition), `src/methods.tex`, and `src/nufht-algo.tex` (Algorithm `NUFHT`
  scatter-add loop) of `arXiv:2411.09583`.
-/

namespace Papers.arxiv_2411_09583

open scoped Matrix

public section

/-! ## Discrete Hankel Transform Matrix and Evaluation -/

/-- Discrete Hankel Transform matrix `A(j, k) = J_ν(ω_j r_k)` of order `ν`. -/
noncomputable def dhtMatrix (ν : ℝ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j k ↦ Real.besselJ ν (ω j * r k)

theorem dhtMatrix_def (ν : ℝ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ) :
    dhtMatrix ν ω r = Matrix.of fun j k ↦ Real.besselJ ν (ω j * r k) := by
  rfl

@[simp]
theorem dhtMatrix_apply (ν : ℝ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (j : Fin m) (k : Fin n) :
    dhtMatrix ν ω r j k = Real.besselJ ν (ω j * r k) := by
  rfl

/-- Discrete Hankel Transform `g = A *ᵥ c` of order `ν` with frequencies `ω`, nodes `r`, and
coefficients `c`. -/
noncomputable def discreteHankelTransform (ν : ℝ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (c : Fin n → ℝ) : Fin m → ℝ :=
  dhtMatrix ν ω r *ᵥ c

theorem discreteHankelTransform_def (ν : ℝ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (c : Fin n → ℝ) :
    discreteHankelTransform ν ω r c = dhtMatrix ν ω r *ᵥ c := by
  rfl

@[simp]
theorem discreteHankelTransform_apply (ν : ℝ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (c : Fin n → ℝ) (j : Fin m) :
    discreteHankelTransform ν ω r c j =
      ∑ k : Fin n, Real.besselJ ν (ω j * r k) * c k := by
  simp [discreteHankelTransform_def, Matrix.mulVec, dotProduct]

/-- Quadrature-weighted DHT coefficients `c_k = w_k f_k r_k`. -/
def dhtCoeffs {n : ℕ} (w f r : Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ w k * f k * r k

theorem dhtCoeffs_def {n : ℕ} (w f r : Fin n → ℝ) :
    dhtCoeffs w f r = fun k ↦ w k * f k * r k := by
  rfl

@[simp]
theorem dhtCoeffs_apply {n : ℕ} (w f r : Fin n → ℝ) (k : Fin n) :
    dhtCoeffs w f r k = w k * f k * r k := by
  rfl

/-- Quadrature-weighted form of the Discrete Hankel Transform:
`g_j = ∑ k, w_k f_k r_k J_ν(ω_j r_k)`. -/
theorem discreteHankelTransform_dhtCoeffs (ν : ℝ) {m n : ℕ} (ω : Fin m → ℝ)
    (w f r : Fin n → ℝ) (j : Fin m) :
    discreteHankelTransform ν ω r (dhtCoeffs w f r) j =
      ∑ k : Fin n, w k * f k * r k * Real.besselJ ν (ω j * r k) := by
  rw [discreteHankelTransform_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dhtCoeffs_apply, mul_comm]

/-! ## Block Index Embeddings, Submatrices, and Scatter-Add -/

namespace IndexBlock

/-- Decidable row membership on `IndexBlock m n`. -/
instance instDecidableMemRow {m n : ℕ} (b : IndexBlock m n) (j : Fin m) :
    Decidable (b.memRow j) :=
  decidable_of_iff (b.rowStart ≤ (j : ℕ) ∧ (j : ℕ) < b.rowEnd) (memRow_iff b j).symm

/-- Decidable column membership on `IndexBlock m n`. -/
instance instDecidableMemCol {m n : ℕ} (b : IndexBlock m n) (k : Fin n) :
    Decidable (b.memCol k) :=
  decidable_of_iff (b.colStart ≤ (k : ℕ) ∧ (k : ℕ) < b.colEnd) (memCol_iff b k).symm

/-- Embedding of local row index `Fin b.numRows` into global row index `Fin m`. -/
def rowEmbed {m n : ℕ} (b : IndexBlock m n) (j : Fin b.numRows) : Fin m :=
  ⟨b.rowStart + j.1, by
    have hlt : j.1 < b.rowEnd - b.rowStart := by rw [← numRows_def]; exact j.isLt
    have hmax := b.hRowMax
    omega⟩

@[simp]
theorem rowEmbed_val {m n : ℕ} (b : IndexBlock m n) (j : Fin b.numRows) :
    (b.rowEmbed j : ℕ) = b.rowStart + j.1 := by
  rfl

/-- Embedding of local column index `Fin b.numCols` into global column index `Fin n`. -/
def colEmbed {m n : ℕ} (b : IndexBlock m n) (k : Fin b.numCols) : Fin n :=
  ⟨b.colStart + k.1, by
    have hlt : k.1 < b.colEnd - b.colStart := by rw [← numCols_def]; exact k.isLt
    have hmax := b.hColMax
    omega⟩

@[simp]
theorem colEmbed_val {m n : ℕ} (b : IndexBlock m n) (k : Fin b.numCols) :
    (b.colEmbed k : ℕ) = b.colStart + k.1 := by
  rfl

/-- Every embedded local row lies in `b.memRow`. -/
theorem memRow_rowEmbed {m n : ℕ} (b : IndexBlock m n) (j : Fin b.numRows) :
    b.memRow (b.rowEmbed j) := by
  rw [memRow_iff, rowEmbed_val]
  have hlt : j.1 < b.rowEnd - b.rowStart := by rw [← numRows_def]; exact j.isLt
  omega

/-- Every embedded local column lies in `b.memCol`. -/
theorem memCol_colEmbed {m n : ℕ} (b : IndexBlock m n) (k : Fin b.numCols) :
    b.memCol (b.colEmbed k) := by
  rw [memCol_iff, colEmbed_val]
  have hlt : k.1 < b.colEnd - b.colStart := by rw [← numCols_def]; exact k.isLt
  omega

/-- No nonempty `IndexBlock` is rectangle-disjoint from itself. -/
theorem not_rectDisjoint_self {m n : ℕ} (b : IndexBlock m n) : ¬ RectDisjoint b b := by
  rw [rectDisjoint_def, rowDisjoint_def, colDisjoint_def]
  have hR := b.hRow
  have hC := b.hCol
  omega

end IndexBlock

/-- Restrict row coordinates `ω : Fin m → α` to the rows of block `b`. -/
def blockRowCoords {α : Type*} {m n : ℕ} (b : IndexBlock m n) (ω : Fin m → α) :
    Fin b.numRows → α :=
  fun j ↦ ω (b.rowEmbed j)

theorem blockRowCoords_def {α : Type*} {m n : ℕ} (b : IndexBlock m n) (ω : Fin m → α) :
    blockRowCoords b ω = fun j ↦ ω (b.rowEmbed j) := by
  rfl

@[simp]
theorem blockRowCoords_apply {α : Type*} {m n : ℕ} (b : IndexBlock m n) (ω : Fin m → α)
    (j : Fin b.numRows) :
    blockRowCoords b ω j = ω (b.rowEmbed j) := by
  rfl

/-- Restrict column coordinates `r : Fin n → α` to the columns of block `b`. -/
def blockColCoords {α : Type*} {m n : ℕ} (b : IndexBlock m n) (r : Fin n → α) :
    Fin b.numCols → α :=
  fun k ↦ r (b.colEmbed k)

theorem blockColCoords_def {α : Type*} {m n : ℕ} (b : IndexBlock m n) (r : Fin n → α) :
    blockColCoords b r = fun k ↦ r (b.colEmbed k) := by
  rfl

@[simp]
theorem blockColCoords_apply {α : Type*} {m n : ℕ} (b : IndexBlock m n) (r : Fin n → α)
    (k : Fin b.numCols) :
    blockColCoords b r k = r (b.colEmbed k) := by
  rfl

/-- Restrict a column vector `x : Fin n → α` to the column slice of block `b`. -/
def blockRestrictVec {α : Type*} {m n : ℕ} (b : IndexBlock m n) (x : Fin n → α) :
    Fin b.numCols → α :=
  fun k ↦ x (b.colEmbed k)

theorem blockRestrictVec_def {α : Type*} {m n : ℕ} (b : IndexBlock m n) (x : Fin n → α) :
    blockRestrictVec b x = fun k ↦ x (b.colEmbed k) := by
  rfl

@[simp]
theorem blockRestrictVec_apply {α : Type*} {m n : ℕ} (b : IndexBlock m n) (x : Fin n → α)
    (k : Fin b.numCols) :
    blockRestrictVec b x k = x (b.colEmbed k) := by
  rfl

/-- Extract the rectangular submatrix of `A` indexed by block `b`. -/
def blockSubmatrix {α : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) α) (b : IndexBlock m n) :
    Matrix (Fin b.numRows) (Fin b.numCols) α :=
  Matrix.of fun j k ↦ A (b.rowEmbed j) (b.colEmbed k)

theorem blockSubmatrix_def {α : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) α)
    (b : IndexBlock m n) :
    blockSubmatrix A b = Matrix.of fun j k ↦ A (b.rowEmbed j) (b.colEmbed k) := by
  rfl

@[simp]
theorem blockSubmatrix_apply {α : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) α)
    (b : IndexBlock m n) (j : Fin b.numRows) (k : Fin b.numCols) :
    blockSubmatrix A b j k = A (b.rowEmbed j) (b.colEmbed k) := by
  rfl

/-- Scatter a block output vector `y : Fin b.numRows → α` into global coordinates `Fin m`,
putting zero outside `b.memRow`. -/
def scatterBlockVec {α : Type*} [Zero α] {m n : ℕ} (b : IndexBlock m n)
    (y : Fin b.numRows → α) : Fin m → α :=
  fun j ↦
    if h : b.memRow j then
      y ⟨(j : ℕ) - b.rowStart, by
        rw [IndexBlock.memRow_iff] at h
        rw [IndexBlock.numRows_def]
        omega⟩
    else 0

theorem scatterBlockVec_def {α : Type*} [Zero α] {m n : ℕ} (b : IndexBlock m n)
    (y : Fin b.numRows → α) :
    scatterBlockVec b y =
      fun j ↦
        if h : b.memRow j then
          y ⟨(j : ℕ) - b.rowStart, by
            rw [IndexBlock.memRow_iff] at h
            rw [IndexBlock.numRows_def]
            omega⟩
        else 0 := by
  rfl

/-- Evaluation of `scatterBlockVec` at a row belonging to `b`. -/
theorem scatterBlockVec_apply_of_memRow {α : Type*} [Zero α] {m n : ℕ} (b : IndexBlock m n)
    (y : Fin b.numRows → α) {j : Fin m} (hj : b.memRow j) :
    scatterBlockVec b y j =
      y ⟨(j : ℕ) - b.rowStart, by
        rw [IndexBlock.memRow_iff] at hj
        rw [IndexBlock.numRows_def]
        omega⟩ := by
  rw [scatterBlockVec_def]
  dsimp only
  split_ifs
  rfl

/-- Evaluation of `scatterBlockVec` outside the row range of `b`. -/
theorem scatterBlockVec_apply_of_not_memRow {α : Type*} [Zero α] {m n : ℕ} (b : IndexBlock m n)
    (y : Fin b.numRows → α) {j : Fin m} (hj : ¬ b.memRow j) :
    scatterBlockVec b y j = 0 := by
  rw [scatterBlockVec_def]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hj

/-- Restricting the DHT matrix to block `b` yields the DHT matrix on the restricted row and
column coordinates. -/
theorem blockSubmatrix_dhtMatrix (ν : ℝ) {m n : ℕ} (ω : Fin m → ℝ) (r : Fin n → ℝ)
    (b : IndexBlock m n) :
    blockSubmatrix (dhtMatrix ν ω r) b =
      dhtMatrix ν (blockRowCoords b ω) (blockColCoords b r) := by
  ext j k
  simp

private lemma sum_colEmbed_eq_sum_ite {α : Type*} [AddCommMonoid α] {m n : ℕ}
    (b : IndexBlock m n) (f : Fin n → α) :
    ∑ k' : Fin b.numCols, f (b.colEmbed k') =
      ∑ k : Fin n, if b.memCol k then f k else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun k' ↦ b.colEmbed k') ?_ ?_ ?_ ?_
  · intro k' _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.memCol_colEmbed k'⟩
  · intro a _ c _ hac
    ext
    have hval := congr_arg Fin.val hac
    simp only [IndexBlock.colEmbed_val] at hval
    omega
  · intro k hk
    have hmem : b.memCol k := (Finset.mem_filter.mp hk).2
    rw [IndexBlock.memCol_iff] at hmem
    refine ⟨⟨(k : ℕ) - b.colStart, by rw [IndexBlock.numCols_def]; omega⟩, Finset.mem_univ _, ?_⟩
    ext
    simp only [IndexBlock.colEmbed_val]
    omega
  · intro k' _
    rfl

/-- Scattered block matrix-vector product at row `j` equals the column-masked row sum when
`b.memRow j`, and `0` otherwise. -/
theorem scatterBlockVec_mulVec_apply {α : Type*} [CommSemiring α] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) α) (b : IndexBlock m n) (x : Fin n → α) (j : Fin m) :
    scatterBlockVec b (blockSubmatrix A b *ᵥ blockRestrictVec b x) j =
      if b.memRow j then ∑ k : Fin n, (if b.memCol k then A j k * x k else 0) else 0 := by
  by_cases hj : b.memRow j
  · rw [scatterBlockVec_apply_of_memRow _ _ hj, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    have hrow : b.rowEmbed ⟨(j : ℕ) - b.rowStart, by
        rw [IndexBlock.memRow_iff] at hj
        rw [IndexBlock.numRows_def]
        omega⟩ = j := by
      ext
      rw [IndexBlock.memRow_iff] at hj
      simp only [IndexBlock.rowEmbed_val]
      omega
    simp only [Matrix.mulVec, dotProduct, blockSubmatrix_apply, blockRestrictVec_apply, hrow]
    exact sum_colEmbed_eq_sum_ite b (fun k ↦ A j k * x k)
  · rw [scatterBlockVec_apply_of_not_memRow _ _ hj, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]

/-! ## Exact Partition Decomposition -/

/-- A list of pairwise rectangle-disjoint blocks has no duplicates. -/
theorem nodup_of_pairwise_rectDisjoint {m n : ℕ} {B : List (IndexBlock m n)}
    (hpw : B.Pairwise IndexBlock.RectDisjoint) : B.Nodup := by
  rw [List.Nodup]
  exact hpw.imp fun {a b} h (hEq : a = b) ↦ IndexBlock.not_rectDisjoint_self b (hEq ▸ h)

/-- Within a pairwise rectangle-disjoint block list, all blocks containing a given row `j` are
pairwise column-disjoint. -/
theorem pairwise_colDisjoint_filter_memRow {m n : ℕ} {B : List (IndexBlock m n)}
    (hpw : B.Pairwise IndexBlock.RectDisjoint) (j : Fin m) :
    (B.filter fun b ↦ decide (b.memRow j)).Pairwise IndexBlock.ColDisjoint := by
  induction B with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    rw [List.filter_cons]
    by_cases ha : a.memRow j
    · simp only [decide_eq_true ha, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun b hb ↦ ?_, ih hpw.2⟩
      have hbt : b ∈ t := (List.mem_filter.mp hb).1
      have hbrow : b.memRow j := of_decide_eq_true (List.mem_filter.mp hb).2
      have hrect := hpw.1 b hbt
      rw [IndexBlock.rectDisjoint_def, IndexBlock.rowDisjoint_def] at hrect
      rw [IndexBlock.memRow_iff] at ha hbrow
      rcases hrect with (h1 | h2) | hcol
      · omega
      · omega
      · exact hcol
    · simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
      exact ih hpw.2

private lemma list_sum_apply {ι α : Type*} [AddCommMonoid α] (L : List (ι → α)) (i : ι) :
    L.sum i = (L.map fun v ↦ v i).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma list_map_sum_finset {β ι α : Type*} [AddCommMonoid α] (L : List β) (s : Finset ι)
    (f : β → ι → α) :
    (L.map fun b ↦ ∑ i ∈ s, f b i).sum = ∑ i ∈ s, (L.map fun b ↦ f b i).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [Finset.sum_add_distrib, ih]

private lemma list_map_ite_sum_eq_of_existsUnique {β α : Type*} [AddCommMonoid α]
    {L : List β} (hnd : L.Nodup) (P : β → Prop) [DecidablePred P]
    (huniq : ∃! b ∈ L, P b) (v : α) :
    (L.map fun b ↦ if P b then v else 0).sum = v := by
  induction L with
  | nil =>
    rcases huniq with ⟨b, ⟨hb, _⟩, _⟩
    simp at hb
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : P a
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
      have hzero : (t.map fun b ↦ if P b then v else 0).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        have hnot : ¬ P b := by
          intro hpb
          rcases huniq with ⟨b₀, _, hu⟩
          have ha0 : a = b₀ := hu a ⟨List.mem_cons_self, ha⟩
          have hb0 : b = b₀ := hu b ⟨List.mem_cons_of_mem a hb, hpb⟩
          exact hnd.1 (ha0 ▸ hb0 ▸ hb)
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
      rw [hzero, add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), zero_add]
      refine ih hnd.2 ?_
      rcases huniq with ⟨b₀, ⟨hb₀, hpb₀⟩, hu⟩
      have hb₀_mem : b₀ ∈ t := by
        rcases List.mem_cons.mp hb₀ with rfl | hmem
        · exact absurd hpb₀ ha
        · exact hmem
      exact ⟨b₀, ⟨hb₀_mem, hpb₀⟩, fun b ⟨hbt, hpb⟩ ↦ hu b ⟨List.mem_cons_of_mem a hbt, hpb⟩⟩

private lemma sum_block_cols_eq_of_partition {α : Type*} [AddCommMonoid α] {m n : ℕ}
    {B : List (IndexBlock m n)}
    (hcov : ∀ (j : Fin m) (k : Fin n), ∃! b ∈ B, (j, k) ∈ b)
    (hpw : B.Pairwise IndexBlock.RectDisjoint) (j : Fin m) (f : Fin n → α) :
    (B.map fun b ↦ if b.memRow j then ∑ k' : Fin b.numCols, f (b.colEmbed k') else 0).sum =
      ∑ k : Fin n, f k := by
  have hnd : B.Nodup := nodup_of_pairwise_rectDisjoint hpw
  have hstep :
      (B.map fun b ↦ if b.memRow j then ∑ k' : Fin b.numCols, f (b.colEmbed k') else 0) =
        B.map fun b ↦ ∑ k : Fin n, if (j, k) ∈ b then f k else 0 := by
    refine List.map_congr_left fun b _ ↦ ?_
    by_cases hj : b.memRow j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), sum_colEmbed_eq_sum_ite]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hiff : (j, k) ∈ b ↔ b.memCol k := by
        rw [IndexBlock.mem_iff, IndexBlock.memCol_iff]
        rw [IndexBlock.memRow_iff] at hj
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hj, h⟩⟩
      by_cases hk : b.memCol k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hk) h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
          ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hk)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : (j, k) ∉ b := by
        intro hmem
        rw [IndexBlock.mem_iff] at hmem
        exact hj ((IndexBlock.memRow_iff b j).mpr hmem.1)
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
  rw [hstep, list_map_sum_finset]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact list_map_ite_sum_eq_of_existsUnique hnd (fun b ↦ (j, k) ∈ b) (hcov j k) (f k)

/-- Exact block-matrix decomposition: if `B` is a pairwise rectangle-disjoint partition of
`Fin m × Fin n`, then `A *ᵥ x` equals the sum of the scattered block matrix-vector products
across `b ∈ B`. -/
theorem mulVec_eq_sum_scatterBlockVec {α : Type*} [CommSemiring α] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) α) (x : Fin n → α) {B : List (IndexBlock m n)}
    (hcov : ∀ (j : Fin m) (k : Fin n), ∃! b ∈ B, (j, k) ∈ b)
    (hpw : B.Pairwise IndexBlock.RectDisjoint) :
    A *ᵥ x =
      (B.map fun b ↦
        scatterBlockVec b (blockSubmatrix A b *ᵥ blockRestrictVec b x)).sum := by
  funext j
  rw [list_sum_apply, List.map_map]
  have hfn :
      (fun b : IndexBlock m n ↦
        scatterBlockVec b (blockSubmatrix A b *ᵥ blockRestrictVec b x) j) =
      (fun b : IndexBlock m n ↦
        if b.memRow j then ∑ k' : Fin b.numCols, A j (b.colEmbed k') * x (b.colEmbed k')
        else 0) := by
    funext b
    rw [scatterBlockVec_mulVec_apply]
    by_cases hj : b.memRow j
    · simp only [hj, ↓reduceIte]
      exact (sum_colEmbed_eq_sum_ite b (fun k ↦ A j k * x k)).symm
    · simp only [IndexBlock.memRow_iff] at hj
      simp [hj]
  change (A *ᵥ x) j = _
  simp only [Function.comp_def, hfn]
  rw [sum_block_cols_eq_of_partition hcov hpw j (fun k ↦ A j k * x k)]
  simp [Matrix.mulVec, dotProduct]

/-- Exact block-matrix decomposition of the Discrete Hankel Transform over any disjoint partition
`B` of `Fin m × Fin n`. -/
theorem discreteHankelTransform_eq_sum_blocks (ν : ℝ) {m n : ℕ}
    (ω : Fin m → ℝ) (r : Fin n → ℝ) (c : Fin n → ℝ) {B : List (IndexBlock m n)}
    (hcov : ∀ (j : Fin m) (k : Fin n), ∃! b ∈ B, (j, k) ∈ b)
    (hpw : B.Pairwise IndexBlock.RectDisjoint) :
    discreteHankelTransform ν ω r c =
      (B.map fun b ↦
        scatterBlockVec b
          (discreteHankelTransform ν (blockRowCoords b ω) (blockColCoords b r)
            (blockRestrictVec b c))).sum := by
  rw [discreteHankelTransform_def, mulVec_eq_sum_scatterBlockVec (dhtMatrix ν ω r) c hcov hpw]
  rfl

/-! ## Entrywise (`ℓ^∞`) and Euclidean (`ℓ^2`) Block Error Aggregation -/

private lemma abs_list_sum_le {ι : Type*} (L : List ι) (f : ι → ℝ) :
    |(L.map f).sum| ≤ (L.map fun x ↦ |f x|).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma list_map_sum_sub {ι : Type*} (L : List ι) (f g : ι → ℝ) :
    (L.map f).sum - (L.map g).sum = (L.map fun x ↦ f x - g x).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

private lemma list_map_mul_const_sum {ι : Type*} (L : List ι) (ε : ℝ) (f : ι → ℝ) :
    (L.map fun x ↦ ε * f x).sum = ε * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_sum_le {ι : Type*} (L : List ι) (f g : ι → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-- Entrywise (`ℓ^∞`) error aggregation across a disjoint block partition `B`: if each block
approximation `approxEval b` has entrywise error bounded by
`ε * ∑ k' : Fin b.numCols, |blockRestrictVec b c k'|`, then the scattered sum has entrywise error
at most `ε * ∑ k : Fin n, |c k|` at every row `j : Fin m`. -/
theorem blockApprox_abs_sub_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    {B : List (IndexBlock m n)}
    (hcov : ∀ (j : Fin m) (k : Fin n), ∃! b ∈ B, (j, k) ∈ b)
    (hpw : B.Pairwise IndexBlock.RectDisjoint)
    (approxEval : ∀ b : IndexBlock m n, Fin b.numRows → ℝ) {ε : ℝ}
    (herr : ∀ b ∈ B, ∀ j' : Fin b.numRows,
      |approxEval b j' - (blockSubmatrix A b *ᵥ blockRestrictVec b c) j'| ≤
        ε * ∑ k' : Fin b.numCols, |blockRestrictVec b c k'|)
    (j : Fin m) :
    |(B.map fun b ↦ scatterBlockVec b (approxEval b)).sum j - (A *ᵥ c) j| ≤
      ε * ∑ k : Fin n, |c k| := by
  rw [mulVec_eq_sum_scatterBlockVec A c hcov hpw, list_sum_apply, list_sum_apply,
    List.map_map, List.map_map, list_map_sum_sub]
  have htri :
      |(B.map fun b ↦
          scatterBlockVec b (approxEval b) j -
            scatterBlockVec b (blockSubmatrix A b *ᵥ blockRestrictVec b c) j).sum| ≤
        (B.map fun b ↦
          |scatterBlockVec b (approxEval b) j -
            scatterBlockVec b (blockSubmatrix A b *ᵥ blockRestrictVec b c) j|).sum :=
    abs_list_sum_le B _
  have hterm :
      (B.map fun b ↦
          |scatterBlockVec b (approxEval b) j -
            scatterBlockVec b (blockSubmatrix A b *ᵥ blockRestrictVec b c) j|).sum ≤
        (B.map fun b ↦
          ε * (if b.memRow j then ∑ k' : Fin b.numCols, |c (b.colEmbed k')| else 0)).sum := by
    refine list_map_sum_le B _ _ fun b hb ↦ ?_
    by_cases hj : b.memRow j
    · rw [scatterBlockVec_apply_of_memRow _ _ hj, scatterBlockVec_apply_of_memRow _ _ hj,
        ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      simpa only [blockRestrictVec_apply] using herr b hb ⟨(j : ℕ) - b.rowStart, by
        rw [IndexBlock.memRow_iff] at hj
        rw [IndexBlock.numRows_def]
        omega⟩
    · rw [scatterBlockVec_apply_of_not_memRow _ _ hj,
        scatterBlockVec_apply_of_not_memRow _ _ hj,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj), sub_self, abs_zero, mul_zero]
  have hcolsum :
      (B.map fun b ↦
          ε * (if b.memRow j then ∑ k' : Fin b.numCols, |c (b.colEmbed k')| else 0)).sum =
        ε * ∑ k : Fin n, |c k| := by
    rw [list_map_mul_const_sum, sum_block_cols_eq_of_partition hcov hpw j (fun k ↦ |c k|)]
  exact htri.trans (hterm.trans hcolsum.le)

/-- Euclidean (`ℓ^2`) error aggregation across a disjoint block partition `B` via Cauchy–Schwarz:
`‖approx - A c‖_2 ≤ ε * √(m * n) * ‖c‖_2`. -/
theorem blockApprox_l2_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ)
    {B : List (IndexBlock m n)}
    (hcov : ∀ (j : Fin m) (k : Fin n), ∃! b ∈ B, (j, k) ∈ b)
    (hpw : B.Pairwise IndexBlock.RectDisjoint)
    (approxEval : ∀ b : IndexBlock m n, Fin b.numRows → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ b ∈ B, ∀ j' : Fin b.numRows,
      |approxEval b j' - (blockSubmatrix A b *ᵥ blockRestrictVec b c) j'| ≤
        ε * ∑ k' : Fin b.numCols, |blockRestrictVec b c k'|) :
    let approx : Fin m → ℝ := (B.map fun b ↦ scatterBlockVec b (approxEval b)).sum
    Real.sqrt (∑ j : Fin m, (approx j - (A *ᵥ c) j) ^ 2) ≤
      ε * Real.sqrt (m * n : ℝ) * Real.sqrt (∑ k : Fin n, c k ^ 2) := by
  intro approx
  have hcs : (∑ k : Fin n, |c k|) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n, c k ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun k ↦ |c k|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hsq
    exact hsq
  have hrow_sq : ∀ j : Fin m,
      (approx j - (A *ᵥ c) j) ^ 2 ≤ ε ^ 2 * ((n : ℝ) * ∑ k : Fin n, c k ^ 2) := by
    intro j
    have habs : |approx j - (A *ᵥ c) j| ≤ ε * ∑ k : Fin n, |c k| :=
      blockApprox_abs_sub_le A c hcov hpw approxEval herr j
    have hnn : 0 ≤ ε * ∑ k : Fin n, |c k| :=
      mul_nonneg hε (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
    calc
      (approx j - (A *ᵥ c) j) ^ 2
        = |approx j - (A *ᵥ c) j| ^ 2 := (sq_abs _).symm
      _ ≤ (ε * ∑ k : Fin n, |c k|) ^ 2 := by nlinarith [abs_nonneg (approx j - (A *ᵥ c) j)]
      _ = ε ^ 2 * (∑ k : Fin n, |c k|) ^ 2 := by ring
      _ ≤ ε ^ 2 * ((n : ℝ) * ∑ k : Fin n, c k ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg ε)
  have hsum_sq :
      ∑ j : Fin m, (approx j - (A *ᵥ c) j) ^ 2 ≤
        (ε * Real.sqrt (m * n : ℝ) * Real.sqrt (∑ k : Fin n, c k ^ 2)) ^ 2 := by
    have h1 :
        ∑ j : Fin m, (approx j - (A *ᵥ c) j) ^ 2 ≤
          ∑ _j : Fin m, (ε ^ 2 * ((n : ℝ) * ∑ k : Fin n, c k ^ 2)) :=
      Finset.sum_le_sum fun j _ ↦ hrow_sq j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hmn_nn : (0 : ℝ) ≤ (m * n : ℝ) := by positivity
    have hcn_nn : 0 ≤ ∑ k : Fin n, c k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hrhs :
        (ε * Real.sqrt (m * n : ℝ) * Real.sqrt (∑ k : Fin n, c k ^ 2)) ^ 2 =
          (m : ℝ) * (ε ^ 2 * ((n : ℝ) * ∑ k : Fin n, c k ^ 2)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hmn_nn, Real.sq_sqrt hcn_nn]
      ring
    linarith
  have hrhs_nn : 0 ≤ ε * Real.sqrt (m * n : ℝ) * Real.sqrt (∑ k : Fin n, c k ^ 2) := by
    positivity
  exact Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsum_sq⟩

/-- Entrywise and Euclidean block-approximation error bounds specialized to the Discrete Hankel
Transform `discreteHankelTransform ν ω r c`. -/
theorem discreteHankelTransform_blockApprox_bounds (ν : ℝ) {m n : ℕ}
    (ω : Fin m → ℝ) (r : Fin n → ℝ) (c : Fin n → ℝ) {B : List (IndexBlock m n)}
    (hcov : ∀ (j : Fin m) (k : Fin n), ∃! b ∈ B, (j, k) ∈ b)
    (hpw : B.Pairwise IndexBlock.RectDisjoint)
    (approxEval : ∀ b : IndexBlock m n, Fin b.numRows → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ b ∈ B, ∀ j' : Fin b.numRows,
      |approxEval b j' -
        discreteHankelTransform ν (blockRowCoords b ω) (blockColCoords b r)
          (blockRestrictVec b c) j'| ≤
        ε * ∑ k' : Fin b.numCols, |blockRestrictVec b c k'|) :
    let approx : Fin m → ℝ := (B.map fun b ↦ scatterBlockVec b (approxEval b)).sum
    (∀ j : Fin m, |approx j - discreteHankelTransform ν ω r c j| ≤ ε * ∑ k : Fin n, |c k|) ∧
    Real.sqrt (∑ j : Fin m, (approx j - discreteHankelTransform ν ω r c j) ^ 2) ≤
      ε * Real.sqrt (m * n : ℝ) * Real.sqrt (∑ k : Fin n, c k ^ 2) := by
  have herr' : ∀ b ∈ B, ∀ j' : Fin b.numRows,
      |approxEval b j' - (blockSubmatrix (dhtMatrix ν ω r) b *ᵥ blockRestrictVec b c) j'| ≤
        ε * ∑ k' : Fin b.numCols, |blockRestrictVec b c k'| := by
    intro b hb j'
    rw [blockSubmatrix_dhtMatrix, ← discreteHankelTransform_def]
    exact herr b hb j'
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [discreteHankelTransform_def]
    exact blockApprox_abs_sub_le (dhtMatrix ν ω r) c hcov hpw approxEval herr' j
  · rw [discreteHankelTransform_def]
    exact blockApprox_l2_le (dhtMatrix ν ω r) c hcov hpw approxEval hε herr'

end

end Papers.arxiv_2411_09583
