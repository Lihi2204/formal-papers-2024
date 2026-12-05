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

public import CslibFrontier.DataStructure.BTree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FlexFlood: Core Data Structures, Grid Operations, and Standing Definitions

This module defines the multi-dimensional orthogonal range query problem, one-dimensional axis
partitions (`AxisPartition`) and their split/merge/equalize boundary updates, the `D`-dimensional
FlexFlood grid index (`GridIndex`) with `search`, `insert`, `erase`, `splitSlice`, `mergeSlices`,
and `equalizeSlices`, the Section 4 / Appendix B re-partitioning thresholds, and the standing
Assumption (2) predicates from `arXiv:2411.09205` (`main.tex`).
Per-cell B-tree storage directly reuses `Cslib.DataStructure.BTree` from `CslibFrontier`.

## Main definitions

- `Papers.arxiv_2411_09205.Hyperrectangle`: orthogonal range query hyper-rectangle in `ℝ^D`
  (`main.tex:108`).
- `Papers.arxiv_2411_09205.AxisPartition`: strictly increasing axis boundaries, with
  `binContains`, `binOverlaps`, `locateBin`, `splitAt`, `mergeAt`, and `equalizeAt`
  (`main.tex:113, 129-133`).
- `Papers.arxiv_2411_09205.GridIndex`: `D`-dimensional FlexFlood grid index supporting
  `search`, `insert`, `erase`, `splitSlice`, `mergeSlices`, and `equalizeSlices`
  (`main.tex:105-133, 336`).
- `Papers.arxiv_2411_09205.CellBTree`: abbreviation for `Cslib.DataStructure.BTree` modeling
  per-cell B-tree storage (`main.tex:115, 330`).
- `Papers.arxiv_2411_09205.baselineCount`, `splitThreshold`, `mergeEqualizeThreshold`,
  `switchThreshold`, `SatisfiesAssumptionTwo`, `SatisfiesAssumptionTwoLog2`: FlexFlood thresholds
  and Assumption (2) (`main.tex:118, 129-137, 268-271, 345`).
-/

public section

namespace Papers.arxiv_2411_09205

/-! ### Orthogonal Range Queries (`main.tex:105-111`) -/

/-- A `D`-dimensional axis-aligned hyper-rectangle defined by opposite diagonal endpoints `lower`
and `upper` (`main.tex:108`). -/
@[ext]
structure Hyperrectangle (D : ℕ) where
  /-- Componentwise lower endpoint `l ∈ ℝ^D`. -/
  lower : Fin D → ℝ
  /-- Componentwise upper endpoint `r ∈ ℝ^D`. -/
  upper : Fin D → ℝ

/-- Membership of a vector `v ∈ ℝ^D` in the orthogonal search hyper-rectangle `q`:
`∀ d, q.lower d ≤ v d ∧ v d ≤ q.upper d` (`main.tex:108`). -/
def Hyperrectangle.mem {D : ℕ} (q : Hyperrectangle D) (v : Fin D → ℝ) : Prop :=
  ∀ d : Fin D, q.lower d ≤ v d ∧ v d ≤ q.upper d

/-- Membership in `q` characterizes vectors bounded componentwise by `q.lower` and `q.upper`. -/
theorem Hyperrectangle.mem_iff {D : ℕ} (q : Hyperrectangle D) (v : Fin D → ℝ) :
    q.mem v ↔ ∀ d : Fin D, q.lower d ≤ v d ∧ v d ≤ q.upper d :=
  Iff.rfl

/-! ### One-Dimensional Axis Partitions (`main.tex:113, 129-133`) -/

/-- A one-dimensional partition of `ℝ` into `boundaries.length + 1` contiguous half-open bins
specified by a strictly increasing list of split coordinates. -/
@[ext]
structure AxisPartition where
  /-- Strictly increasing boundary coordinates separating adjacent bins along an axis. -/
  boundaries : List ℝ
  /-- Strict monotonicity of the boundary coordinates. -/
  strictMono : boundaries.Pairwise (· < ·)

/-- Number of bins along an axis partition (`boundaries.length + 1`, always `≥ 1`). -/
@[expose]
def AxisPartition.numBins (p : AxisPartition) : ℕ :=
  p.boundaries.length + 1

/-- Formula for `AxisPartition.numBins`. -/
theorem AxisPartition.numBins_eq (p : AxisPartition) :
    p.numBins = p.boundaries.length + 1 := by
  rfl

/-- The single-bin (unpartitioned) axis partition, used for the Flood sort axis (`x_d = 1`). -/
@[expose]
def AxisPartition.trivial : AxisPartition where
  boundaries := []
  strictMono := List.Pairwise.nil

/-- `AxisPartition.numBins` is always positive. -/
theorem AxisPartition.numBins_pos (p : AxisPartition) : 0 < p.numBins :=
  Nat.succ_pos _

/-- The trivial partition has exactly one bin. -/
@[simp]
theorem AxisPartition.numBins_trivial : AxisPartition.trivial.numBins = 1 :=
  rfl

/-- Containment of a real coordinate `x` in bin `b` of axis partition `p`:
if `b > 0`, then `boundaries[b - 1] ≤ x`; if `b < boundaries.length`, then `x < boundaries[b]`. -/
def AxisPartition.binContains (p : AxisPartition) (b : Fin p.numBins) (x : ℝ) : Prop :=
  (∀ h : 0 < b.1,
    p.boundaries[b.1 - 1]'(by have := b.2; dsimp [AxisPartition.numBins] at this; omega) ≤ x) ∧
  (∀ h : b.1 < p.boundaries.length, x < p.boundaries[b.1]'h)

/-- Characterization of `AxisPartition.binContains`. -/
theorem AxisPartition.binContains_iff (p : AxisPartition) (b : Fin p.numBins) (x : ℝ) :
    p.binContains b x ↔
      (∀ h : 0 < b.1,
        p.boundaries[b.1 - 1]'(by
          have := b.2; dsimp [AxisPartition.numBins] at this; omega) ≤ x) ∧
      (∀ h : b.1 < p.boundaries.length, x < p.boundaries[b.1]'h) :=
  Iff.rfl

/-- Whether bin `b` of axis partition `p` overlaps the closed interval `[l, r]`. -/
def AxisPartition.binOverlaps (p : AxisPartition) (b : Fin p.numBins) (l r : ℝ) : Prop :=
  l ≤ r ∧
  (∀ h : 0 < b.1,
    p.boundaries[b.1 - 1]'(by have := b.2; dsimp [AxisPartition.numBins] at this; omega) ≤ r) ∧
  (∀ h : b.1 < p.boundaries.length, l < p.boundaries[b.1]'h)

/-- Characterization of `AxisPartition.binOverlaps`. -/
theorem AxisPartition.binOverlaps_iff (p : AxisPartition) (b : Fin p.numBins) (l r : ℝ) :
    p.binOverlaps b l r ↔
      l ≤ r ∧
      (∀ h : 0 < b.1,
        p.boundaries[b.1 - 1]'(by
          have := b.2; dsimp [AxisPartition.numBins] at this; omega) ≤ r) ∧
      (∀ h : b.1 < p.boundaries.length, l < p.boundaries[b.1]'h) :=
  Iff.rfl

/-- Strict monotonicity of indexed boundary coordinates in an `AxisPartition`. -/
theorem AxisPartition.boundaries_lt_of_lt (p : AxisPartition) {i j : ℕ}
    (hi : i < p.boundaries.length) (hj : j < p.boundaries.length) (hij : i < j) :
    p.boundaries[i]'hi < p.boundaries[j]'hj :=
  List.pairwise_iff_getElem.mp p.strictMono i j hi hj hij

private noncomputable def locateBinAux : List ℝ → ℝ → ℕ
  | [], _ => 0
  | b :: bs, x => by
      classical
      exact if x < b then 0 else locateBinAux bs x + 1

private theorem locateBinAux_le_length (bs : List ℝ) (x : ℝ) :
    locateBinAux bs x ≤ bs.length := by
  induction bs with
  | nil => simp [locateBinAux]
  | cons b bs ih =>
    classical
    simp only [locateBinAux, List.length_cons]
    split_ifs <;> omega

private theorem locateBinAux_lower {bs : List ℝ} (hmono : bs.Pairwise (· < ·)) (x : ℝ)
    (hpos : 0 < locateBinAux bs x) :
    bs[locateBinAux bs x - 1]'(by have := locateBinAux_le_length bs x; omega) ≤ x := by
  induction bs with
  | nil => simp [locateBinAux] at hpos
  | cons b bs ih =>
    classical
    simp only [locateBinAux] at hpos ⊢
    split_ifs at hpos ⊢ with hlt
    · omega
    · simp only [Nat.add_sub_cancel]
      by_cases h0 : locateBinAux bs x = 0
      · simp only [h0, List.getElem_cons_zero]
        exact le_of_not_gt hlt
      · have hpos' : 0 < locateBinAux bs x := Nat.pos_of_ne_zero h0
        have hstep := ih (List.Pairwise.of_cons hmono) hpos'
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hidx : (b :: bs)[locateBinAux bs x]'(by
            have := locateBinAux_le_length bs x; simp; omega) =
            bs[locateBinAux bs x - 1]'(by
              have := locateBinAux_le_length bs x; omega) := by
          simp only [hk, List.getElem_cons_succ, Nat.succ_sub_one]
        rw [hidx]
        exact hstep

private theorem locateBinAux_upper {bs : List ℝ} (hmono : bs.Pairwise (· < ·)) (x : ℝ)
    (hlt : locateBinAux bs x < bs.length) :
    x < bs[locateBinAux bs x]'hlt := by
  induction bs with
  | nil => simp at hlt
  | cons b bs ih =>
    classical
    simp only [locateBinAux] at hlt ⊢
    split_ifs at hlt ⊢ with hx
    · simpa using hx
    · simp only [List.length_cons] at hlt
      have hlt' : locateBinAux bs x < bs.length := by omega
      simpa using ih (List.Pairwise.of_cons hmono) hlt'

/-- Unique bin of `p` containing coordinate `x`. -/
noncomputable def AxisPartition.locateBin (p : AxisPartition) (x : ℝ) : Fin p.numBins :=
  ⟨locateBinAux p.boundaries x, Nat.lt_succ_of_le (locateBinAux_le_length p.boundaries x)⟩

/-- Every coordinate `x` lies in its located bin `p.locateBin x`. -/
theorem AxisPartition.binContains_locateBin (p : AxisPartition) (x : ℝ) :
    p.binContains (p.locateBin x) x :=
  ⟨locateBinAux_lower p.strictMono x, locateBinAux_upper p.strictMono x⟩

/-- Bins of an `AxisPartition` are pairwise disjoint: at most one bin contains `x`. -/
theorem AxisPartition.binContains_unique (p : AxisPartition) {b₁ b₂ : Fin p.numBins} {x : ℝ}
    (h₁ : p.binContains b₁ x) (h₂ : p.binContains b₂ x) : b₁ = b₂ := by
  by_contra hne
  have hlt_or : b₁.1 < b₂.1 ∨ b₂.1 < b₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
  rcases hlt_or with hlt | hlt
  · have hb₁ : b₁.1 < p.boundaries.length := by
      have := b₂.2; dsimp [AxisPartition.numBins] at this; omega
    have hb₂pos : 0 < b₂.1 := by omega
    have hx₁ : x < p.boundaries[b₁.1]'hb₁ := h₁.2 hb₁
    have hx₂ : p.boundaries[b₂.1 - 1]'(by
        have := b₂.2; dsimp [AxisPartition.numBins] at this; omega) ≤ x := h₂.1 hb₂pos
    have hle : p.boundaries[b₁.1]'hb₁ ≤ p.boundaries[b₂.1 - 1]'(by
        have := b₂.2; dsimp [AxisPartition.numBins] at this; omega) := by
      by_cases heq : b₁.1 = b₂.1 - 1
      · simp [heq]
      · exact le_of_lt (p.boundaries_lt_of_lt hb₁ _ (by omega))
    linarith
  · have hb₂ : b₂.1 < p.boundaries.length := by
      have := b₁.2; dsimp [AxisPartition.numBins] at this; omega
    have hb₁pos : 0 < b₁.1 := by omega
    have hx₂ : x < p.boundaries[b₂.1]'hb₂ := h₂.2 hb₂
    have hx₁ : p.boundaries[b₁.1 - 1]'(by
        have := b₁.2; dsimp [AxisPartition.numBins] at this; omega) ≤ x := h₁.1 hb₁pos
    have hle : p.boundaries[b₂.1]'hb₂ ≤ p.boundaries[b₁.1 - 1]'(by
        have := b₁.2; dsimp [AxisPartition.numBins] at this; omega) := by
      by_cases heq : b₂.1 = b₁.1 - 1
      · simp [heq]
      · exact le_of_lt (p.boundaries_lt_of_lt hb₂ _ (by omega))
    linarith

/-- Characterization of `binContains`: `x` lies in bin `b` iff `b = p.locateBin x`. -/
theorem AxisPartition.binContains_eq_locateBin_iff (p : AxisPartition) (b : Fin p.numBins)
    (x : ℝ) : p.binContains b x ↔ b = p.locateBin x :=
  ⟨fun h ↦ p.binContains_unique h (p.binContains_locateBin x),
   fun h ↦ h ▸ p.binContains_locateBin x⟩

/-- If `x ∈ [l, r]` lies in bin `b`, then bin `b` overlaps `[l, r]`. -/
theorem AxisPartition.binOverlaps_of_binContains (p : AxisPartition) {b : Fin p.numBins}
    {x l r : ℝ} (hb : p.binContains b x) (hl : l ≤ x) (hr : x ≤ r) :
    p.binOverlaps b l r :=
  ⟨le_trans hl hr, fun h ↦ le_trans (hb.1 h) hr, fun h ↦ lt_of_le_of_lt hl (hb.2 h)⟩

private theorem pairwise_insert_boundary {bs : List ℝ} (hmono : bs.Pairwise (· < ·))
    (k : ℕ) (hk : k ≤ bs.length) (pivot : ℝ)
    (hlo : ∀ h : 0 < k, bs[k - 1]'(by omega) < pivot)
    (hhi : ∀ h : k < bs.length, pivot < bs[k]'h) :
    (bs.take k ++ pivot :: bs.drop k).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hmono.sublist (List.take_sublist k bs), ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨?_, hmono.sublist (List.drop_sublist k bs)⟩
    intro y hy
    rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
    have hj' : k + j < bs.length := by simp only [List.length_drop] at hj; omega
    have hklt : k < bs.length := by omega
    rw [List.getElem_drop]
    by_cases hj0 : j = 0
    · subst hj0; simpa using hhi hklt
    · exact lt_trans (hhi hklt) (List.pairwise_iff_getElem.mp hmono k (k + j) hklt hj' (by omega))
  · intro a ha b hb
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
    have hik : i < k := by
      simp only [List.length_take] at hi; omega
    have hi_bs : i < bs.length := by omega
    rw [List.getElem_take]
    have ha_lt_piv : bs[i]'hi_bs < pivot := by
      have hkpos : 0 < k := by omega
      by_cases heq : i = k - 1
      · subst heq; exact hlo hkpos
      · exact lt_trans (List.pairwise_iff_getElem.mp hmono i (k - 1) hi_bs (by omega) (by omega))
          (hlo hkpos)
    rcases List.mem_cons.mp hb with rfl | hb_drop
    · exact ha_lt_piv
    · rcases List.mem_iff_getElem.mp hb_drop with ⟨j, hj, rfl⟩
      have hj' : k + j < bs.length := by simp only [List.length_drop] at hj; omega
      rw [List.getElem_drop]
      exact List.pairwise_iff_getElem.mp hmono i (k + j) hi_bs hj' (by omega)

/-- Split bin `b` of axis partition `p` by inserting a new boundary `pivot` strictly inside bin `b`
(`main.tex:130, 336`). -/
def AxisPartition.splitAt (p : AxisPartition) (b : Fin p.numBins) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1,
      p.boundaries[b.1 - 1]'(by have := b.2; dsimp [AxisPartition.numBins] at this; omega) < pivot)
    (hhi : ∀ h : b.1 < p.boundaries.length, pivot < p.boundaries[b.1]'h) : AxisPartition where
  boundaries := p.boundaries.take b.1 ++ pivot :: p.boundaries.drop b.1
  strictMono :=
    pairwise_insert_boundary p.strictMono b.1
      (by have := b.2; dsimp [AxisPartition.numBins] at this; omega) pivot hlo hhi

/-- Splitting a bin increases `numBins` by `1`. -/
@[simp]
theorem AxisPartition.numBins_splitAt (p : AxisPartition) (b : Fin p.numBins) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1,
      p.boundaries[b.1 - 1]'(by have := b.2; dsimp [AxisPartition.numBins] at this; omega) < pivot)
    (hhi : ∀ h : b.1 < p.boundaries.length, pivot < p.boundaries[b.1]'h) :
    (p.splitAt b pivot hlo hhi).numBins = p.numBins + 1 := by
  have hb : b.1 ≤ p.boundaries.length := by
    have := b.2; dsimp [AxisPartition.numBins] at this; omega
  simp only [AxisPartition.numBins, AxisPartition.splitAt, List.length_append, List.length_cons,
    List.length_take, List.length_drop]
  omega

/-- Merge adjacent bins `b` and `b + 1` of axis partition `p` by removing boundary `b`
(`main.tex:131`). -/
def AxisPartition.mergeAt (p : AxisPartition) (b : Fin p.boundaries.length) : AxisPartition where
  boundaries := p.boundaries.take b.1 ++ p.boundaries.drop (b.1 + 1)
  strictMono := by
    have hsub : (p.boundaries.take b.1 ++ p.boundaries.drop (b.1 + 1)).Sublist p.boundaries := by
      have h1 : p.boundaries =
          p.boundaries.take b.1 ++ (p.boundaries[b.1]'b.2 :: p.boundaries.drop (b.1 + 1)) := by
        rw [List.getElem_cons_drop, List.take_append_drop]
      conv_rhs => rw [h1]
      exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
    exact p.strictMono.sublist hsub

/-- Merging two adjacent bins decreases `numBins` by `1`. -/
theorem AxisPartition.numBins_mergeAt (p : AxisPartition) (b : Fin p.boundaries.length) :
    (p.mergeAt b).numBins + 1 = p.numBins := by
  have hb : b.1 < p.boundaries.length := b.2
  simp only [AxisPartition.numBins, AxisPartition.mergeAt, List.length_append, List.length_take,
    List.length_drop]
  omega

private theorem pairwise_replace_boundary {bs : List ℝ} (hmono : bs.Pairwise (· < ·))
    (k : ℕ) (hk : k < bs.length) (pivot : ℝ)
    (hlo : ∀ h : 0 < k, bs[k - 1]'(by omega) < pivot)
    (hhi : ∀ h : k + 1 < bs.length, pivot < bs[k + 1]'h) :
    (bs.take k ++ pivot :: bs.drop (k + 1)).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hmono.sublist (List.take_sublist k bs), ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨?_, hmono.sublist (List.drop_sublist (k + 1) bs)⟩
    intro y hy
    rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
    have hj' : k + 1 + j < bs.length := by simp only [List.length_drop] at hj; omega
    have hk1 : k + 1 < bs.length := by omega
    rw [List.getElem_drop]
    by_cases hj0 : j = 0
    · subst hj0; simpa using hhi hk1
    · exact lt_trans (hhi hk1)
        (List.pairwise_iff_getElem.mp hmono (k + 1) (k + 1 + j) hk1 hj' (by omega))
  · intro a ha b hb
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
    have hik : i < k := by simp only [List.length_take] at hi; omega
    have hi_bs : i < bs.length := by omega
    rw [List.getElem_take]
    have ha_lt_piv : bs[i]'hi_bs < pivot := by
      have hkpos : 0 < k := by omega
      by_cases heq : i = k - 1
      · subst heq; exact hlo hkpos
      · exact lt_trans (List.pairwise_iff_getElem.mp hmono i (k - 1) hi_bs (by omega) (by omega))
          (hlo hkpos)
    rcases List.mem_cons.mp hb with rfl | hb_drop
    · exact ha_lt_piv
    · rcases List.mem_iff_getElem.mp hb_drop with ⟨j, hj, rfl⟩
      have hj' : k + 1 + j < bs.length := by simp only [List.length_drop] at hj; omega
      rw [List.getElem_drop]
      exact List.pairwise_iff_getElem.mp hmono i (k + 1 + j) hi_bs hj' (by omega)

/-- Equalize adjacent bins `b` and `b + 1` of axis partition `p` by moving boundary `b` to a new
coordinate `pivot` strictly between the neighboring boundaries (`main.tex:132`). -/
def AxisPartition.equalizeAt (p : AxisPartition) (b : Fin p.boundaries.length) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1, p.boundaries[b.1 - 1]'(by omega) < pivot)
    (hhi : ∀ h : b.1 + 1 < p.boundaries.length, pivot < p.boundaries[b.1 + 1]'h) :
    AxisPartition where
  boundaries := p.boundaries.take b.1 ++ pivot :: p.boundaries.drop (b.1 + 1)
  strictMono := pairwise_replace_boundary p.strictMono b.1 b.2 pivot hlo hhi

/-- Equalizing two adjacent bins preserves `numBins`. -/
@[simp]
theorem AxisPartition.numBins_equalizeAt (p : AxisPartition) (b : Fin p.boundaries.length)
    (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1, p.boundaries[b.1 - 1]'(by omega) < pivot)
    (hhi : ∀ h : b.1 + 1 < p.boundaries.length, pivot < p.boundaries[b.1 + 1]'h) :
    (p.equalizeAt b pivot hlo hhi).numBins = p.numBins := by
  have hb : b.1 < p.boundaries.length := b.2
  simp only [AxisPartition.numBins, AxisPartition.equalizeAt, List.length_append, List.length_cons,
    List.length_take, List.length_drop]
  omega

/-! ### Multi-Dimensional FlexFlood Grid Index (`main.tex:113-133`) -/

/-- A `D`-dimensional grid cell index assigning a bin along each axis `d : Fin D`. -/
abbrev CellCoord {D : ℕ} (partitions : Fin D → AxisPartition) :=
  ∀ d : Fin D, Fin (partitions d).numBins

/-- A `D`-dimensional grid index (updatable Flood / FlexFlood) consisting of one `AxisPartition`
per dimension and a finite set of vectors in each grid cell, obeying the spatial containment
invariant (`main.tex:113-118`). -/
@[ext]
structure GridIndex (D : ℕ) where
  /-- One-dimensional boundary partition along each axis `d : Fin D`. -/
  partitions : Fin D → AxisPartition
  /-- Stored vectors in each grid cell. -/
  cells : CellCoord partitions → Finset (Fin D → ℝ)
  /-- Spatial containment invariant: every vector stored in cell `idx` lies in bin `idx d` along
  every axis `d`. -/
  spatial_inv : ∀ (idx : CellCoord partitions) (v : Fin D → ℝ),
    v ∈ cells idx → ∀ d : Fin D, (partitions d).binContains (idx d) (v d)

/-- Total number of grid cells `X = ∏ d, x_d` (`main.tex:327`). -/
def GridIndex.totalCells {D : ℕ} (G : GridIndex D) : ℕ :=
  ∏ d : Fin D, (G.partitions d).numBins

/-- `GridIndex.totalCells` equals the product of per-axis bin counts. -/
theorem GridIndex.totalCells_eq {D : ℕ} (G : GridIndex D) :
    G.totalCells = ∏ d : Fin D, (G.partitions d).numBins := by
  rfl

/-- `GridIndex.totalCells` is always positive. -/
theorem GridIndex.totalCells_pos {D : ℕ} (G : GridIndex D) : 0 < G.totalCells :=
  Finset.prod_pos fun d _ ↦ (G.partitions d).numBins_pos

/-- The target cell coordinate containing vector `v ∈ ℝ^D`. -/
noncomputable def GridIndex.cellOf {D : ℕ} (G : GridIndex D) (v : Fin D → ℝ) :
    CellCoord G.partitions :=
  fun d ↦ (G.partitions d).locateBin (v d)

/-- Coordinate projection of `GridIndex.cellOf`. -/
@[simp]
theorem GridIndex.cellOf_apply {D : ℕ} (G : GridIndex D) (v : Fin D → ℝ) (d : Fin D) :
    G.cellOf v d = (G.partitions d).locateBin (v d) := by
  rfl

/-- All vectors currently stored across all cells of the grid index `G`. -/
noncomputable def GridIndex.points {D : ℕ} (G : GridIndex D) : Finset (Fin D → ℝ) := by
  classical
  exact Finset.univ.biUnion G.cells

/-- Membership characterization for `GridIndex.points`. -/
theorem GridIndex.mem_points_iff {D : ℕ} (G : GridIndex D) (v : Fin D → ℝ) :
    v ∈ G.points ↔ ∃ idx : CellCoord G.partitions, v ∈ G.cells idx := by
  classical
  simp [GridIndex.points]

/-- A stored vector `v ∈ G.cells idx` necessarily has `idx = G.cellOf v`. -/
theorem GridIndex.eq_cellOf_of_mem_cells {D : ℕ} (G : GridIndex D)
    {idx : CellCoord G.partitions} {v : Fin D → ℝ} (hv : v ∈ G.cells idx) :
    idx = G.cellOf v := by
  funext d
  exact ((G.partitions d).binContains_eq_locateBin_iff (idx d) (v d)).mp (G.spatial_inv idx v hv d)

/-- Membership in `G.points` is equivalent to membership in the unique cell `G.cellOf v`. -/
theorem GridIndex.mem_points_iff_mem_cellOf {D : ℕ} (G : GridIndex D) (v : Fin D → ℝ) :
    v ∈ G.points ↔ v ∈ G.cells (G.cellOf v) := by
  rw [G.mem_points_iff]
  constructor
  · rintro ⟨idx, hv⟩
    rwa [← G.eq_cellOf_of_mem_cells hv]
  · exact fun hv ↦ ⟨G.cellOf v, hv⟩

/-- Orthogonal range search on `G`: scans only cells whose bins overlap `[q.lower d, q.upper d]`
along every axis `d`, and filters vectors belonging to `q` (`main.tex:108, 113`). -/
noncomputable def GridIndex.search {D : ℕ} (G : GridIndex D) (q : Hyperrectangle D) :
    Finset (Fin D → ℝ) := by
  classical
  exact ((Finset.univ.filter fun idx : CellCoord G.partitions ↦
      ∀ d : Fin D, (G.partitions d).binOverlaps (idx d) (q.lower d) (q.upper d)).biUnion
    G.cells).filter (fun v ↦ q.mem v)

/-- Membership characterization for `GridIndex.search`. -/
theorem GridIndex.mem_search_iff {D : ℕ} (G : GridIndex D) (q : Hyperrectangle D)
    (v : Fin D → ℝ) :
    v ∈ G.search q ↔
      (∃ idx : CellCoord G.partitions,
        (∀ d : Fin D, (G.partitions d).binOverlaps (idx d) (q.lower d) (q.upper d)) ∧
        v ∈ G.cells idx) ∧
      q.mem v := by
  classical
  simp [GridIndex.search]

/-- Insert a vector `v ∈ ℝ^D` into its target cell `G.cellOf v` (idempotent if already present;
`main.tex:109`). -/
@[expose]
noncomputable def GridIndex.insert {D : ℕ} (G : GridIndex D) (v : Fin D → ℝ) : GridIndex D where
  partitions := G.partitions
  cells := fun idx ↦ by
    classical
    exact if idx = G.cellOf v then Insert.insert v (G.cells idx) else G.cells idx
  spatial_inv := fun idx w hw d ↦ by
    classical
    split_ifs at hw with hidx
    · rcases Finset.mem_insert.mp hw with rfl | hw'
      · rw [hidx, G.cellOf_apply]
        exact (G.partitions d).binContains_locateBin (w d)
      · exact G.spatial_inv idx w hw' d
    · exact G.spatial_inv idx w hw d

/-- `GridIndex.insert` preserves all axis partitions. -/
@[simp]
theorem GridIndex.partitions_insert {D : ℕ} (G : GridIndex D) (v : Fin D → ℝ) :
    (G.insert v).partitions = G.partitions := by
  rfl

/-- Membership in a cell of `G.insert v`. -/
theorem GridIndex.mem_cells_insert_iff {D : ℕ} (G : GridIndex D) (v w : Fin D → ℝ)
    (idx : CellCoord G.partitions) :
    w ∈ (G.insert v).cells idx ↔ (idx = G.cellOf v ∧ w = v) ∨ w ∈ G.cells idx := by
  classical
  dsimp [GridIndex.insert]
  split_ifs with hidx
  · rw [Finset.mem_insert]
    exact ⟨fun h ↦ h.elim (fun hw ↦ Or.inl ⟨hidx, hw⟩) Or.inr,
      fun h ↦ h.elim (fun hw ↦ Or.inl hw.2) Or.inr⟩
  · exact ⟨Or.inr, fun h ↦ h.elim (fun hw ↦ (hidx hw.1).elim) id⟩

/-- Erase a vector `v ∈ ℝ^D` from its target cell `G.cellOf v` (no-op if absent;
`main.tex:110`). -/
@[expose]
noncomputable def GridIndex.erase {D : ℕ} (G : GridIndex D) (v : Fin D → ℝ) : GridIndex D where
  partitions := G.partitions
  cells := fun idx ↦ by
    classical
    exact if idx = G.cellOf v then (G.cells idx).erase v else G.cells idx
  spatial_inv := fun idx w hw d ↦ by
    classical
    split_ifs at hw with hidx
    · exact G.spatial_inv idx w (Finset.mem_of_mem_erase hw) d
    · exact G.spatial_inv idx w hw d

/-- `GridIndex.erase` preserves all axis partitions. -/
@[simp]
theorem GridIndex.partitions_erase {D : ℕ} (G : GridIndex D) (v : Fin D → ℝ) :
    (G.erase v).partitions = G.partitions := by
  rfl

/-- Membership in a cell of `G.erase v`. -/
theorem GridIndex.mem_cells_erase_iff {D : ℕ} (G : GridIndex D) (v w : Fin D → ℝ)
    (idx : CellCoord G.partitions) :
    w ∈ (G.erase v).cells idx ↔ w ∈ G.cells idx ∧ w ≠ v := by
  classical
  dsimp [GridIndex.erase]
  split_ifs with hidx
  · rw [Finset.mem_erase, and_comm]
  · constructor
    · intro hw
      refine ⟨hw, ?_⟩
      rintro rfl
      exact hidx (G.eq_cellOf_of_mem_cells hw)
    · exact fun h ↦ h.1

/-- Reindex all stored points of `G` under a new family of axis partitions `partitions'`, assigning
each vector `v ∈ G.points` to its unique new cell. -/
@[expose]
noncomputable def GridIndex.reindex {D : ℕ} (G : GridIndex D)
    (partitions' : Fin D → AxisPartition) : GridIndex D where
  partitions := partitions'
  cells := fun idx ↦ by
    classical
    exact G.points.filter (fun v ↦ ∀ d : Fin D, (partitions' d).locateBin (v d) = idx d)
  spatial_inv := fun idx v hv d ↦ by
    classical
    have hmem := (Finset.mem_filter.mp hv).2 d
    rw [← hmem]
    exact (partitions' d).binContains_locateBin (v d)

/-- `GridIndex.reindex` sets the axis partitions to `partitions'`. -/
@[simp]
theorem GridIndex.partitions_reindex {D : ℕ} (G : GridIndex D)
    (partitions' : Fin D → AxisPartition) :
    (G.reindex partitions').partitions = partitions' := by
  rfl

/-- Membership in a cell of `G.reindex partitions'`. -/
theorem GridIndex.mem_cells_reindex_iff {D : ℕ} (G : GridIndex D)
    (partitions' : Fin D → AxisPartition) (idx : CellCoord partitions') (v : Fin D → ℝ) :
    v ∈ (G.reindex partitions').cells idx ↔
      v ∈ G.points ∧ ∀ d : Fin D, (partitions' d).locateBin (v d) = idx d := by
  classical
  simp [GridIndex.reindex]

/-- Split slice `b` along axis `d` at boundary `pivot` (`main.tex:130, 336`). -/
noncomputable def GridIndex.splitSlice {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).numBins) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1,
      (G.partitions d).boundaries[b.1 - 1]'(by
        have := b.2; dsimp [AxisPartition.numBins] at this; omega) < pivot)
    (hhi : ∀ h : b.1 < (G.partitions d).boundaries.length,
      pivot < (G.partitions d).boundaries[b.1]'h) : GridIndex D :=
  G.reindex (Function.update G.partitions d ((G.partitions d).splitAt b pivot hlo hhi))

/-- `GridIndex.splitSlice` is a reindexing under the split axis partition. -/
theorem GridIndex.splitSlice_eq_reindex {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).numBins) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1,
      (G.partitions d).boundaries[b.1 - 1]'(by
        have := b.2; dsimp [AxisPartition.numBins] at this; omega) < pivot)
    (hhi : ∀ h : b.1 < (G.partitions d).boundaries.length,
      pivot < (G.partitions d).boundaries[b.1]'h) :
    G.splitSlice d b pivot hlo hhi =
      G.reindex (Function.update G.partitions d ((G.partitions d).splitAt b pivot hlo hhi)) := by
  rfl

/-- Merge adjacent slices `b` and `b + 1` along axis `d` (`main.tex:131`). -/
noncomputable def GridIndex.mergeSlices {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).boundaries.length) : GridIndex D :=
  G.reindex (Function.update G.partitions d ((G.partitions d).mergeAt b))

/-- `GridIndex.mergeSlices` is a reindexing under the merged axis partition. -/
theorem GridIndex.mergeSlices_eq_reindex {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).boundaries.length) :
    G.mergeSlices d b =
      G.reindex (Function.update G.partitions d ((G.partitions d).mergeAt b)) := by
  rfl

/-- Equalize adjacent slices `b` and `b + 1` along axis `d` by moving boundary `b` to `pivot`
(`main.tex:132`). -/
noncomputable def GridIndex.equalizeSlices {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).boundaries.length) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1, (G.partitions d).boundaries[b.1 - 1]'(by omega) < pivot)
    (hhi : ∀ h : b.1 + 1 < (G.partitions d).boundaries.length,
      pivot < (G.partitions d).boundaries[b.1 + 1]'h) : GridIndex D :=
  G.reindex (Function.update G.partitions d ((G.partitions d).equalizeAt b pivot hlo hhi))

/-- `GridIndex.equalizeSlices` is a reindexing under the equalized axis partition. -/
theorem GridIndex.equalizeSlices_eq_reindex {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).boundaries.length) (pivot : ℝ)
    (hlo : ∀ h : 0 < b.1, (G.partitions d).boundaries[b.1 - 1]'(by omega) < pivot)
    (hhi : ∀ h : b.1 + 1 < (G.partitions d).boundaries.length,
      pivot < (G.partitions d).boundaries[b.1 + 1]'h) :
    G.equalizeSlices d b pivot hlo hhi =
      G.reindex (Function.update G.partitions d ((G.partitions d).equalizeAt b pivot hlo hhi)) := by
  rfl

/-- The set of all cells lying in slice `b` along axis `d`. -/
noncomputable def GridIndex.sliceCells {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).numBins) : Finset (CellCoord G.partitions) := by
  classical
  exact Finset.univ.filter (fun idx ↦ idx d = b)

/-- Total number of stored vectors in slice `b` along axis `d` (`main.tex:118, 336`). -/
noncomputable def GridIndex.sliceCount {D : ℕ} (G : GridIndex D) (d : Fin D)
    (b : Fin (G.partitions d).numBins) : ℕ :=
  ∑ idx ∈ G.sliceCells d b, (G.cells idx).card

/-- Distinct grid cells of `G` are pairwise disjoint. -/
theorem GridIndex.cells_pairwiseDisjoint {D : ℕ} (G : GridIndex D) :
    Set.PairwiseDisjoint (Finset.univ : Finset (CellCoord G.partitions)) G.cells := by
  intro idx₁ _ idx₂ _ hne
  change Disjoint (G.cells idx₁) (G.cells idx₂)
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne ((G.eq_cellOf_of_mem_cells hv₁).trans (G.eq_cellOf_of_mem_cells hv₂).symm)

/-- Total number of stored vectors equals the sum of cell sizes across all grid cells. -/
theorem GridIndex.card_points_eq_sum_cells {D : ℕ} (G : GridIndex D) :
    G.points.card = ∑ idx : CellCoord G.partitions, (G.cells idx).card := by
  classical
  dsimp [GridIndex.points]
  exact Finset.card_biUnion (fun idx₁ h₁ idx₂ h₂ hne ↦ G.cells_pairwiseDisjoint h₁ h₂ hne)

/-- Total number of stored vectors equals the sum of slice counts along any axis `d`. -/
theorem GridIndex.card_points_eq_sum_sliceCount {D : ℕ} (G : GridIndex D) (d : Fin D) :
    G.points.card = ∑ b : Fin (G.partitions d).numBins, G.sliceCount d b := by
  classical
  rw [G.card_points_eq_sum_cells]
  dsimp [GridIndex.sliceCount, GridIndex.sliceCells]
  exact (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (CellCoord G.partitions)))
    (t := (Finset.univ : Finset (Fin (G.partitions d).numBins)))
    (g := fun idx : CellCoord G.partitions ↦ idx d)
    (f := fun idx : CellCoord G.partitions ↦ (G.cells idx).card)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Empty grid index with a given family of axis partitions. -/
def GridIndex.empty {D : ℕ} (partitions : Fin D → AxisPartition) : GridIndex D where
  partitions := partitions
  cells := fun _ ↦ ∅
  spatial_inv := fun _ _ hv ↦ (Finset.notMem_empty _ hv).elim

/-- `GridIndex.empty` has the given axis partitions. -/
@[simp]
theorem GridIndex.partitions_empty {D : ℕ} (partitions : Fin D → AxisPartition) :
    (GridIndex.empty partitions).partitions = partitions := by
  rfl

/-- `GridIndex.empty` stores no points. -/
@[simp]
theorem GridIndex.points_empty {D : ℕ} (partitions : Fin D → AxisPartition) :
    (GridIndex.empty partitions).points = ∅ := by
  classical
  ext v
  simp [GridIndex.empty, GridIndex.points]

/-- A per-cell B-tree in updatable Flood / FlexFlood, directly reusing `Cslib.DataStructure.BTree`
(`main.tex:115, 330`). -/
abbrev CellBTree (α : Type*) (β : Type*) := Cslib.DataStructure.BTree α β

/-! ### Re-Partitioning Thresholds & Standing Assumptions (`main.tex:118-137, 268-271, 345`) -/

/-- Ideal baseline number of vectors per slice along axis `d`: `N / x_d` (`main.tex:118`). -/
noncomputable def baselineCount (N x : ℝ) : ℝ := N / x

/-- Formula for `baselineCount`. -/
theorem baselineCount_eq (N x : ℝ) : baselineCount N x = N / x := by rfl

/-- FlexFlood split threshold along axis `d`: `2N / x_d` (`main.tex:130`). -/
noncomputable def splitThreshold (N x : ℝ) : ℝ := 2 * N / x

/-- Formula for `splitThreshold`. -/
theorem splitThreshold_eq (N x : ℝ) : splitThreshold N x = 2 * N / x := by rfl

/-- FlexFlood merge / equalize trigger threshold along axis `d`: `N / (3 x_d)`
(`main.tex:131-132`). -/
noncomputable def mergeEqualizeThreshold (N x : ℝ) : ℝ := N / (3 * x)

/-- Formula for `mergeEqualizeThreshold`. -/
theorem mergeEqualizeThreshold_eq (N x : ℝ) : mergeEqualizeThreshold N x = N / (3 * x) := by rfl

/-- FlexFlood merge-vs-equalize neighbor threshold along axis `d`: `7N / (6 x_d)`
(`main.tex:131-132, 271`). -/
noncomputable def switchThreshold (N x : ℝ) : ℝ := 7 * N / (6 * x)

/-- Formula for `switchThreshold`. -/
theorem switchThreshold_eq (N x : ℝ) : switchThreshold N x = 7 * N / (6 * x) := by rfl

/-- Total cell count `X = ∏_{d=1}^D x_d` for real partition counts `x : Fin D → ℝ`
(`main.tex:327`). -/
def totalCellsReal {D : ℕ} (x : Fin D → ℝ) : ℝ :=
  ∏ d : Fin D, x d

/-- Formula for `totalCellsReal`. -/
theorem totalCellsReal_eq {D : ℕ} (x : Fin D → ℝ) :
    totalCellsReal x = ∏ d : Fin D, x d := by
  rfl

/-- Positivity of `totalCellsReal` when every axis has positive partition count. -/
theorem totalCellsReal_pos {D : ℕ} {x : Fin D → ℝ} (hx : ∀ d, 0 < x d) :
    0 < totalCellsReal x :=
  Finset.prod_pos fun d _ ↦ hx d

/-- Sum of axis partition counts `∑_{d=1}^D x_d` (`main.tex:345`). -/
def sumPartitionsReal {D : ℕ} (x : Fin D → ℝ) : ℝ :=
  ∑ d : Fin D, x d

/-- Formula for `sumPartitionsReal`. -/
theorem sumPartitionsReal_eq {D : ℕ} (x : Fin D → ℝ) :
    sumPartitionsReal x = ∑ d : Fin D, x d := by
  rfl

/-- Assumption (2) of FlexFlood with natural logarithm:
`(\prod_{d=1}^D x_d)(\sum_{d=1}^D x_d) ≤ D · N · log N` (`main.tex:137, 345`). -/
def SatisfiesAssumptionTwo {D : ℕ} (x : Fin D → ℝ) (N : ℝ) : Prop :=
  totalCellsReal x * sumPartitionsReal x ≤ (D : ℝ) * N * Real.log N

/-- Characterization of `SatisfiesAssumptionTwo`. -/
theorem satisfiesAssumptionTwo_iff {D : ℕ} (x : Fin D → ℝ) (N : ℝ) :
    SatisfiesAssumptionTwo x N ↔
      (∏ d : Fin D, x d) * (∑ d : Fin D, x d) ≤ (D : ℝ) * N * Real.log N :=
  Iff.rfl

/-- Assumption (2) of FlexFlood with base-2 logarithm (matching Table 1 numeric entries):
`(\prod_{d=1}^D x_d)(\sum_{d=1}^D x_d) ≤ D · N · log₂ N` (`main.tex:165-168, 345`). -/
def SatisfiesAssumptionTwoLog2 {D : ℕ} (x : Fin D → ℝ) (N : ℝ) : Prop :=
  totalCellsReal x * sumPartitionsReal x ≤ (D : ℝ) * N * Real.logb 2 N

/-- Characterization of `SatisfiesAssumptionTwoLog2`. -/
theorem satisfiesAssumptionTwoLog2_iff {D : ℕ} (x : Fin D → ℝ) (N : ℝ) :
    SatisfiesAssumptionTwoLog2 x N ↔
      (∏ d : Fin D, x d) * (∑ d : Fin D, x d) ≤ (D : ℝ) * N * Real.logb 2 N :=
  Iff.rfl

end Papers.arxiv_2411_09205

end
