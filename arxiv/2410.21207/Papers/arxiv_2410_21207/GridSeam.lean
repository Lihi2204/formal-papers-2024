module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Owais Aijaz, Syed Muhammad Ali,
and Yousuf Uyghur, "Analysis of Different Algorithmic Design Techniques for Seam
Carving", arXiv:2410.21207 (v1), https://arxiv.org/abs/2410.21207v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv-2410.21207/README.md. -/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Image Grids, Energy Maps, Seams, Seam Removal, and Object-Removal Masking

Foundational formalization of discrete image grids, canonical leftmost minimizers on finite column
sets, clamped pixel neighborhoods, vertical and horizontal seams, cumulative seam energy and
transpose duality, discrete $\ell_1$ dual-gradient and forward-energy neighbor cost maps, single
and iterative seam removal, and negative-energy object-removal masking from Owais Aijaz, Syed
Muhammad Ali, and Yousuf Uyghur, *Analysis of Different Algorithmic Design Techniques for Seam
Carving* (`arXiv:2410.21207v1`).

## Main declarations

- **Canonical leftmost minimizer (`Finset`)**:
  - `Finset.minArgmin`: canonical leftmost index in a nonempty `s : Finset (Fin m)` minimizing
    `f : Fin m → R`, with `Finset.minArgmin_mem`, `Finset.apply_minArgmin`,
    `Finset.apply_minArgmin_le`, `Finset.minArgmin_le_of_eq_inf'`, and
    `Finset.minArgmin_eq_of_strict_min`.
- **Clamped grid neighbors and adjacent column neighborhoods (`Fin`)**:
  - `Fin.clampSucc`, `Fin.clampPred`: upper- and lower-clamped grid neighbors on `Fin k`.
  - `Fin.adjCols`: at-most-three-element adjacent column neighborhood
    `{j' : Fin m | |(j' : ℤ) - (j : ℤ)| ≤ 1}`, with `Fin.adjCols_eq_clamp`,
    `Fin.card_adjCols_le_three`, `Fin.adjCols_eq_of_interior`, and
    `Fin.inf'_adjCols_eq_of_interior`.
- **Seams, cumulative energy, optimality, and transpose duality (`Matrix`)**:
  - `Matrix.IsVerticalSeam`, `Matrix.IsHorizontalSeam`, `Matrix.verticalSeamEnergy`,
    `Matrix.horizontalSeamEnergy`, `Matrix.IsMinVerticalSeam`, `Matrix.IsMinHorizontalSeam`.
  - `Matrix.isMinHorizontalSeam_iff_transpose`: reduction of horizontal minimum-seam search to
    vertical minimum-seam search on the transposed energy matrix.
  - `Matrix.IsMinVerticalSeam.verticalSeamEnergy_eq`, `Matrix.exists_isMinVerticalSeam`.
- **Discrete gradient and forward-energy cost maps (`Matrix`)**:
  - `Matrix.l1GradientEnergy` and `Matrix.l1GradientEnergy_eq_zero_iff_const`: discrete `e1`
    dual-gradient energy and its characterization of spatially constant images.
  - `Matrix.forwardCostUp`, `Matrix.forwardCostLeft`, `Matrix.forwardCostRight`: newly-created
    neighbor cost maps for forward-energy seam carving.
- **Seam removal, iterative retargeting, and object-removal masking (`Matrix`)**:
  - `Matrix.removeVerticalSeam`, `Matrix.removeHorizontalSeam`, `Matrix.carveVerticalSeams`, with
    column-shift characterizations (`Matrix.removeVerticalSeam_apply_of_lt`,
    `Matrix.removeVerticalSeam_apply_of_le`) and row-sum conservation
    (`Matrix.sum_removeVerticalSeam_row_add`).
  - `Matrix.maskedEnergy` and `Matrix.IsMinVerticalSeam.exists_mem_mask_of_negVal_lt`: assigning a
    sufficiently negative energy value on a nonempty mask forces every minimum vertical seam to
    intersect the masked region.

## Source correspondence

- `arXiv:2410.21207v1`, Section 2.1.1 (Forward Energy Calculation): `Matrix.forwardCostUp`,
  `Matrix.forwardCostLeft`, `Matrix.forwardCostRight`.
- `arXiv:2410.21207v1`, Section 2.1.8 (Object Removal): `Matrix.maskedEnergy`,
  `Matrix.IsMinVerticalSeam.exists_mem_mask_of_negVal_lt`.
- `arXiv:2410.21207v1`, Section 3.1 (Energy Mapping): `Matrix.l1GradientEnergy`,
  `Matrix.l1GradientEnergy_eq_zero_iff_const`.
- `arXiv:2410.21207v1`, Section 3.2 (Seam Identification): `Fin.adjCols`,
  `Matrix.IsVerticalSeam`, `Matrix.IsHorizontalSeam`, `Matrix.verticalSeamEnergy`,
  `Matrix.horizontalSeamEnergy`, `Matrix.IsMinVerticalSeam`, `Matrix.IsMinHorizontalSeam`,
  `Matrix.exists_isMinVerticalSeam`.
- `arXiv:2410.21207v1`, Section 3.3 (Removal of Seams) and Section 4 (Design Techniques /
  Assumptions): `Matrix.isMinHorizontalSeam_iff_transpose`, `Matrix.removeVerticalSeam`,
  `Matrix.removeVerticalSeam_apply_of_lt`, `Matrix.removeVerticalSeam_apply_of_le`,
  `Matrix.sum_removeVerticalSeam_row_add`, `Matrix.removeHorizontalSeam`,
  `Matrix.carveVerticalSeams`.
-/

@[expose] public section

namespace Papers.arxiv_2410_21207

namespace Finset

section MinArgmin

variable {m : ℕ} {R : Type*} [LinearOrder R] (s : Finset (Fin m)) (hs : s.Nonempty) (f : Fin m → R)

/-- Canonical leftmost minimizer of `f : Fin m → R` over a nonempty `s : Finset (Fin m)`, defined
as the least index in `{j ∈ s | f j = s.inf' hs f}` under the canonical order on `Fin m`. -/
noncomputable def minArgmin : Fin m :=
  by
    classical
    exact (s.filter fun j ↦ f j = s.inf' hs f).min' (by
      obtain ⟨j, hj, hfj⟩ := s.exists_mem_eq_inf' hs f
      exact ⟨j, _root_.Finset.mem_filter.mpr ⟨hj, hfj.symm⟩⟩)

/-- Explicit characterization of `Finset.minArgmin` as `Finset.min'` on the minimizer subset. -/
theorem minArgmin_def :
    minArgmin s hs f =
      (s.filter fun j ↦ f j = s.inf' hs f).min'
        (let ⟨j, hj, hfj⟩ := s.exists_mem_eq_inf' hs f
         ⟨j, _root_.Finset.mem_filter.mpr ⟨hj, hfj.symm⟩⟩) := by
  unfold minArgmin
  congr 1

@[simp]
theorem minArgmin_mem : minArgmin s hs f ∈ s := by
  rw [minArgmin_def]
  exact _root_.Finset.mem_of_mem_filter _ (_root_.Finset.min'_mem _ _)

/-- Evaluating `f` at `minArgmin s hs f` attains the minimum `s.inf' hs f`. -/
@[grind =_]
theorem apply_minArgmin : f (minArgmin s hs f) = s.inf' hs f := by
  have hmem := _root_.Finset.min'_mem (s.filter fun j ↦ f j = s.inf' hs f)
    (let ⟨j, hj, hfj⟩ := s.exists_mem_eq_inf' hs f
     ⟨j, _root_.Finset.mem_filter.mpr ⟨hj, hfj.symm⟩⟩)
  rw [minArgmin_def]
  exact (_root_.Finset.mem_filter.mp hmem).2

/-- `Finset.minArgmin` attains a value no greater than `f j` for every `j ∈ s`. -/
theorem apply_minArgmin_le : ∀ j ∈ s, f (minArgmin s hs f) ≤ f j := by
  intro j hj
  rw [apply_minArgmin s hs f]
  exact _root_.Finset.inf'_le f hj

/-- Among all elements of `s` attaining `s.inf' hs f`, `Finset.minArgmin` selects the smallest
index. -/
theorem minArgmin_le_of_eq_inf' :
    ∀ {j : Fin m}, j ∈ s → f j = s.inf' hs f → minArgmin s hs f ≤ j := by
  intro j hj hfj
  rw [minArgmin_def]
  exact _root_.Finset.min'_le _ j (_root_.Finset.mem_filter.mpr ⟨hj, hfj⟩)

/-- If `j ∈ s` is a strict minimizer of `f` on `s`, then `minArgmin s hs f = j`. -/
theorem minArgmin_eq_of_strict_min :
    ∀ {j : Fin m}, j ∈ s → (∀ j' ∈ s, j' ≠ j → f j < f j') → minArgmin s hs f = j := by
  intro j hj hstrict
  by_contra hne
  have hlt : f j < f (minArgmin s hs f) := hstrict (minArgmin s hs f) (minArgmin_mem s hs f) hne
  exact not_le_of_gt hlt (apply_minArgmin_le s hs f j hj)

end MinArgmin

end Finset

namespace Fin

section ClampAndAdjCols

/-- Upper-clamped grid index in `Fin k`, mapping `i` to `i + 1` when `i + 1 < k` and fixing the
upper boundary. -/
def clampSucc {k : ℕ} (i : Fin k) : Fin k :=
  if h : i.1 + 1 < k then ⟨i.1 + 1, h⟩ else i

/-- Lower-clamped grid index in `Fin k`, mapping `i` to `i - 1` when `0 < i` and fixing `0`. -/
def clampPred {k : ℕ} (i : Fin k) : Fin k :=
  if 0 < i.1 then ⟨i.1 - 1, by omega⟩ else i

/-- Definitional unfolding of `Fin.clampSucc`. -/
theorem clampSucc_def {k : ℕ} (i : Fin k) :
    clampSucc i = if h : i.1 + 1 < k then ⟨i.1 + 1, h⟩ else i :=
  rfl

/-- Definitional unfolding of `Fin.clampPred`. -/
theorem clampPred_def {k : ℕ} (i : Fin k) :
    clampPred i = if 0 < i.1 then ⟨i.1 - 1, by omega⟩ else i :=
  rfl

@[simp, grind =]
theorem val_clampSucc {k : ℕ} (i : Fin k) :
    (clampSucc i : ℕ) = if i.1 + 1 < k then i.1 + 1 else i.1 := by
  rw [clampSucc_def]
  split_ifs <;> rfl

@[simp, grind =]
theorem val_clampPred {k : ℕ} (i : Fin k) : (clampPred i : ℕ) = i.1 - 1 := by
  rw [clampPred_def]
  split_ifs with h
  · rfl
  · simp only [not_lt, Nat.le_zero] at h
    omega

/-- When `i + 1 < k`, `Fin.clampSucc` increments `i` by `1`. -/
theorem clampSucc_of_lt {k : ℕ} (i : Fin k) (h : i.1 + 1 < k) :
    clampSucc i = ⟨i.1 + 1, h⟩ := by
  simp [clampSucc, h]

/-- When `i + 1 ≥ k`, `Fin.clampSucc` fixes `i`. -/
theorem clampSucc_eq_self_of_le {k : ℕ} (i : Fin k) (h : k ≤ i.1 + 1) :
    clampSucc i = i := by
  simp [clampSucc, not_lt.mpr h]

/-- When `0 < i`, `Fin.clampPred` decrements `i` by `1`. -/
theorem clampPred_of_pos {k : ℕ} (i : Fin k) (h : 0 < i.1) :
    clampPred i = ⟨i.1 - 1, by omega⟩ := by
  simp [clampPred, h]

@[simp]
theorem clampPred_zero {k : ℕ} [NeZero k] : clampPred (0 : Fin k) = 0 := by
  ext
  simp

@[simp]
theorem clampSucc_last (k : ℕ) : clampSucc (Fin.last k) = Fin.last k := by
  ext
  simp

/-- Set of columns in `Fin m` differing from `j` by at most `1` pixel. -/
def adjCols {m : ℕ} (j : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j' : Fin m ↦ |(j' : ℤ) - (j : ℤ)| ≤ 1

/-- Definitional unfolding of `Fin.adjCols`. -/
theorem adjCols_def {m : ℕ} (j : Fin m) :
    adjCols j = Finset.univ.filter fun j' : Fin m ↦ |(j' : ℤ) - (j : ℤ)| ≤ 1 :=
  rfl

@[simp, grind =]
theorem mem_adjCols {m : ℕ} {j j' : Fin m} :
    j' ∈ adjCols j ↔ |(j' : ℤ) - (j : ℤ)| ≤ 1 := by
  simp [adjCols]

/-- Every column belongs to its own adjacent-column neighborhood. -/
theorem self_mem_adjCols {m : ℕ} (j : Fin m) : j ∈ adjCols j := by
  simp

/-- The adjacent-column neighborhood `adjCols j` is always nonempty. -/
theorem adjCols_nonempty {m : ℕ} (j : Fin m) : (adjCols j).Nonempty :=
  ⟨j, self_mem_adjCols j⟩

/-- Column adjacency within `±1` is symmetric. -/
theorem mem_adjCols_comm {m : ℕ} {j j' : Fin m} :
    j' ∈ adjCols j ↔ j ∈ adjCols j' := by
  rw [mem_adjCols, mem_adjCols, abs_sub_comm]

/-- For every column `j : Fin m` (interior or boundary), `adjCols j` equals
`{clampPred j, j, clampSucc j}`. -/
theorem adjCols_eq_clamp {m : ℕ} (j : Fin m) :
    adjCols j = {clampPred j, j, clampSucc j} := by
  ext j'
  simp only [mem_adjCols, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, val_clampPred,
    val_clampSucc]
  rw [abs_le]
  constructor
  · intro ⟨hlo, hhi⟩
    split_ifs <;> omega
  · intro hmem
    rcases hmem with h1 | h2 | h3
    · omega
    · omega
    · split_ifs at h3 <;> omega

/-- Every column has at most `3` adjacent columns in `Fin m`. -/
theorem card_adjCols_le_three {m : ℕ} (j : Fin m) : (adjCols j).card ≤ 3 := by
  rw [adjCols_eq_clamp]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (by simp)))

/-- For an interior column (`0 < j` and `j + 1 < m`), `adjCols j` consists of the three distinct
neighbors `j - 1`, `j`, and `j + 1`. -/
theorem adjCols_eq_of_interior {m : ℕ} (j : Fin m) (hj0 : 0 < j.1) (hjm : j.1 + 1 < m) :
    adjCols j = {⟨j.1 - 1, by omega⟩, j, ⟨j.1 + 1, hjm⟩} := by
  rw [adjCols_eq_clamp, clampPred_of_pos j hj0, clampSucc_of_lt j hjm]

/-- Minimum of `f` over `adjCols j` expressed via `clampPred`, `j`, and `clampSucc`. -/
theorem inf'_adjCols_eq_clamp {m : ℕ} {R : Type*} [LinearOrder R] (j : Fin m) (f : Fin m → R) :
    (adjCols j).inf' (adjCols_nonempty j) f =
      min (f (clampPred j)) (min (f j) (f (clampSucc j))) := by
  have hne2 : ({j, clampSucc j} : Finset (Fin m)).Nonempty := by simp
  have hne1 : ({clampSucc j} : Finset (Fin m)).Nonempty := by simp
  have hne3 : ({clampPred j, j, clampSucc j} : Finset (Fin m)).Nonempty := by simp
  have heq : (adjCols j).inf' (adjCols_nonempty j) f =
      ({clampPred j, j, clampSucc j} : Finset (Fin m)).inf' hne3 f := by
    congr 1
    exact adjCols_eq_clamp j
  rw [heq, Finset.inf'_insert (H := hne2), Finset.inf'_insert (H := hne1), Finset.inf'_singleton]

/-- For an interior column (`0 < j` and `j + 1 < m`), `Finset.inf'` over `adjCols j` equals the
three-way minimum `min (f (j - 1)) (min (f j) (f (j + 1)))`. -/
theorem inf'_adjCols_eq_of_interior {m : ℕ} {R : Type*} [LinearOrder R]
    (j : Fin m) (hj0 : 0 < j.1) (hjm : j.1 + 1 < m) (f : Fin m → R) :
    (adjCols j).inf' (adjCols_nonempty j) f =
      min (f ⟨j.1 - 1, by omega⟩) (min (f j) (f ⟨j.1 + 1, hjm⟩)) := by
  rw [inf'_adjCols_eq_clamp, clampPred_of_pos j hj0, clampSucc_of_lt j hjm]

end ClampAndAdjCols

end Fin

namespace Matrix

open scoped BigOperators

section Seams

/-- A vertical seam on an `n × m` grid selects one column in each row such that consecutive rows
differ in column index by at most `1`. -/
def IsVerticalSeam {n m : ℕ} (s : Fin n → Fin m) : Prop :=
  ∀ (i : Fin n) (hi : i.1 + 1 < n), |(s ⟨i.1 + 1, hi⟩ : ℤ) - (s i : ℤ)| ≤ 1

/-- A horizontal seam on an `n × m` grid selects one row in each column such that consecutive
columns differ in row index by at most `1`. -/
def IsHorizontalSeam {n m : ℕ} (s : Fin m → Fin n) : Prop :=
  ∀ (j : Fin m) (hj : j.1 + 1 < m), |(s ⟨j.1 + 1, hj⟩ : ℤ) - (s j : ℤ)| ≤ 1

/-- Definitional unfolding of `Matrix.IsVerticalSeam`. -/
theorem isVerticalSeam_def {n m : ℕ} (s : Fin n → Fin m) :
    IsVerticalSeam s =
      ∀ (i : Fin n) (hi : i.1 + 1 < n), |(s ⟨i.1 + 1, hi⟩ : ℤ) - (s i : ℤ)| ≤ 1 :=
  rfl

@[simp, grind =]
theorem isVerticalSeam_iff {n m : ℕ} {s : Fin n → Fin m} :
    IsVerticalSeam s ↔
      ∀ (i : Fin n) (hi : i.1 + 1 < n), |(s ⟨i.1 + 1, hi⟩ : ℤ) - (s i : ℤ)| ≤ 1 :=
  Iff.rfl

/-- Definitional unfolding of `Matrix.IsHorizontalSeam`. -/
theorem isHorizontalSeam_def {n m : ℕ} (s : Fin m → Fin n) :
    IsHorizontalSeam s =
      ∀ (j : Fin m) (hj : j.1 + 1 < m), |(s ⟨j.1 + 1, hj⟩ : ℤ) - (s j : ℤ)| ≤ 1 :=
  rfl

/-- Unfolding equivalence for `Matrix.IsHorizontalSeam`. -/
theorem isHorizontalSeam_iff {n m : ℕ} {s : Fin m → Fin n} :
    IsHorizontalSeam s ↔
      ∀ (j : Fin m) (hj : j.1 + 1 < m), |(s ⟨j.1 + 1, hj⟩ : ℤ) - (s j : ℤ)| ≤ 1 :=
  Iff.rfl

@[simp]
theorem isHorizontalSeam_iff_isVerticalSeam {n m : ℕ} {s : Fin m → Fin n} :
    IsHorizontalSeam s ↔ IsVerticalSeam s :=
  Iff.rfl

/-- Characterization of a vertical seam via membership in `Fin.adjCols` at each consecutive row. -/
theorem isVerticalSeam_iff_mem_adjCols {n m : ℕ} {s : Fin n → Fin m} :
    IsVerticalSeam s ↔ ∀ (i : Fin n) (hi : i.1 + 1 < n), s ⟨i.1 + 1, hi⟩ ∈ Fin.adjCols (s i) := by
  simp

/-- Every constant column path `fun _ ↦ j` is a vertical seam. -/
theorem isVerticalSeam_const {n m : ℕ} (j : Fin m) : IsVerticalSeam (fun _ : Fin n ↦ j) := by
  simp

/-- Every path on a `0`-row grid is vacuously a vertical seam. -/
theorem isVerticalSeam_zero {m : ℕ} (s : Fin 0 → Fin m) : IsVerticalSeam s := by
  intro i
  exact i.elim0

/-- Every path on a `1`-row grid is vacuously a vertical seam. -/
theorem isVerticalSeam_one {m : ℕ} (s : Fin 1 → Fin m) : IsVerticalSeam s := by
  intro i hi
  omega

end Seams

section SeamEnergy

section AddCommMonoid

variable {n m : ℕ} {R : Type*} [AddCommMonoid R]

/-- Total cumulative energy of a vertical seam `s : Fin n → Fin m` across all rows of `E`. -/
def verticalSeamEnergy (E : Matrix (Fin n) (Fin m) R) (s : Fin n → Fin m) : R :=
  ∑ i : Fin n, E i (s i)

/-- Total cumulative energy of a horizontal seam `s : Fin m → Fin n` across all columns of `E`. -/
def horizontalSeamEnergy (E : Matrix (Fin n) (Fin m) R) (s : Fin m → Fin n) : R :=
  ∑ j : Fin m, E (s j) j

/-- Definitional unfolding of `Matrix.verticalSeamEnergy`. -/
theorem verticalSeamEnergy_def (E : Matrix (Fin n) (Fin m) R) (s : Fin n → Fin m) :
    verticalSeamEnergy E s = ∑ i : Fin n, E i (s i) :=
  rfl

/-- Definitional unfolding of `Matrix.horizontalSeamEnergy`. -/
theorem horizontalSeamEnergy_def (E : Matrix (Fin n) (Fin m) R) (s : Fin m → Fin n) :
    horizontalSeamEnergy E s = ∑ j : Fin m, E (s j) j :=
  rfl

@[simp, grind =]
theorem verticalSeamEnergy_transpose (E : Matrix (Fin n) (Fin m) R) (s : Fin m → Fin n) :
    verticalSeamEnergy E.transpose s = horizontalSeamEnergy E s :=
  rfl

@[simp, grind =]
theorem horizontalSeamEnergy_transpose (E : Matrix (Fin n) (Fin m) R) (s : Fin n → Fin m) :
    horizontalSeamEnergy E.transpose s = verticalSeamEnergy E s :=
  rfl

end AddCommMonoid

section MinSeam

variable {n m : ℕ} {R : Type*}

/-- `s` is a minimum-energy vertical seam of `E` if `s` is a vertical seam whose cumulative energy
is less than or equal to that of every vertical seam of `E`. -/
def IsMinVerticalSeam [AddCommMonoid R] [LE R]
    (E : Matrix (Fin n) (Fin m) R) (s : Fin n → Fin m) : Prop :=
  IsVerticalSeam s ∧ ∀ s' : Fin n → Fin m, IsVerticalSeam s' →
    verticalSeamEnergy E s ≤ verticalSeamEnergy E s'

/-- `s` is a minimum-energy horizontal seam of `E` if `s` is a horizontal seam whose cumulative
energy is less than or equal to that of every horizontal seam of `E`. -/
def IsMinHorizontalSeam [AddCommMonoid R] [LE R]
    (E : Matrix (Fin n) (Fin m) R) (s : Fin m → Fin n) : Prop :=
  IsHorizontalSeam s ∧ ∀ s' : Fin m → Fin n, IsHorizontalSeam s' →
    horizontalSeamEnergy E s ≤ horizontalSeamEnergy E s'

/-- Definitional unfolding of `Matrix.IsMinVerticalSeam`. -/
theorem isMinVerticalSeam_def [AddCommMonoid R] [LE R]
    (E : Matrix (Fin n) (Fin m) R) (s : Fin n → Fin m) :
    IsMinVerticalSeam E s =
      (IsVerticalSeam s ∧ ∀ s' : Fin n → Fin m, IsVerticalSeam s' →
        verticalSeamEnergy E s ≤ verticalSeamEnergy E s') :=
  rfl

@[simp, grind =]
theorem isMinVerticalSeam_iff [AddCommMonoid R] [LE R]
    {E : Matrix (Fin n) (Fin m) R} {s : Fin n → Fin m} :
    IsMinVerticalSeam E s ↔
      IsVerticalSeam s ∧ ∀ s' : Fin n → Fin m, IsVerticalSeam s' →
        verticalSeamEnergy E s ≤ verticalSeamEnergy E s' :=
  Iff.rfl

/-- Definitional unfolding of `Matrix.IsMinHorizontalSeam`. -/
theorem isMinHorizontalSeam_def [AddCommMonoid R] [LE R]
    (E : Matrix (Fin n) (Fin m) R) (s : Fin m → Fin n) :
    IsMinHorizontalSeam E s =
      (IsHorizontalSeam s ∧ ∀ s' : Fin m → Fin n, IsHorizontalSeam s' →
        horizontalSeamEnergy E s ≤ horizontalSeamEnergy E s') :=
  rfl

/-- Unfolding equivalence for `Matrix.IsMinHorizontalSeam`. -/
@[grind =]
theorem isMinHorizontalSeam_iff [AddCommMonoid R] [LE R]
    {E : Matrix (Fin n) (Fin m) R} {s : Fin m → Fin n} :
    IsMinHorizontalSeam E s ↔
      IsHorizontalSeam s ∧ ∀ s' : Fin m → Fin n, IsHorizontalSeam s' →
        horizontalSeamEnergy E s ≤ horizontalSeamEnergy E s' :=
  Iff.rfl

/-- Horizontal minimum-seam search on `E` is equivalent to vertical minimum-seam search on
`E.transpose`. -/
@[simp, grind =]
theorem isMinHorizontalSeam_iff_transpose [AddCommMonoid R] [LE R]
    {E : Matrix (Fin n) (Fin m) R} {s : Fin m → Fin n} :
    IsMinHorizontalSeam E s ↔ IsMinVerticalSeam E.transpose s :=
  Iff.rfl

/-- Any two minimum vertical seams of `E` have equal cumulative seam energy. -/
theorem IsMinVerticalSeam.verticalSeamEnergy_eq [AddCommMonoid R] [PartialOrder R]
    {E : Matrix (Fin n) (Fin m) R} {s s' : Fin n → Fin m}
    (hs : IsMinVerticalSeam E s) (hs' : IsMinVerticalSeam E s') :
    verticalSeamEnergy E s = verticalSeamEnergy E s' :=
  le_antisymm (hs.2 s' hs'.1) (hs'.2 s hs.1)

/-- Every energy matrix with at least one column (`[NeZero m]`) admits a minimum vertical seam. -/
theorem exists_isMinVerticalSeam [NeZero m] [AddCommMonoid R] [LinearOrder R]
    (E : Matrix (Fin n) (Fin m) R) :
    ∃ s : Fin n → Fin m, IsMinVerticalSeam E s := by
  classical
  let seams : Finset (Fin n → Fin m) := Finset.univ.filter IsVerticalSeam
  have hne : seams.Nonempty :=
    ⟨fun _ ↦ 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isVerticalSeam_const 0⟩⟩
  obtain ⟨s, hs_mem, hs_min⟩ := Finset.exists_min_image seams (verticalSeamEnergy E) hne
  refine ⟨s, (Finset.mem_filter.mp hs_mem).2, fun s' hs' ↦ ?_⟩
  exact hs_min s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'⟩)

/-- Every energy matrix with at least one row (`[NeZero n]`) admits a minimum horizontal seam. -/
theorem exists_isMinHorizontalSeam [NeZero n] [AddCommMonoid R] [LinearOrder R]
    (E : Matrix (Fin n) (Fin m) R) :
    ∃ s : Fin m → Fin n, IsMinHorizontalSeam E s := by
  simpa only [isMinHorizontalSeam_iff_transpose] using exists_isMinVerticalSeam E.transpose

end MinSeam

end SeamEnergy

section EnergyFunctions

section Seminormed

variable {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]

/-- Discrete `e1` dual-gradient energy map of an image `I : Matrix (Fin n) (Fin m) V`, summing the
forward horizontal and vertical finite-difference norms with clamped upper boundaries. -/
def l1GradientEnergy (I : Matrix (Fin n) (Fin m) V) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ‖I i (Fin.clampSucc j) - I i j‖ + ‖I (Fin.clampSucc i) j - I i j‖

/-- Definitional unfolding of `Matrix.l1GradientEnergy`. -/
theorem l1GradientEnergy_def (I : Matrix (Fin n) (Fin m) V) :
    l1GradientEnergy I =
      Matrix.of fun i j ↦ ‖I i (Fin.clampSucc j) - I i j‖ + ‖I (Fin.clampSucc i) j - I i j‖ :=
  rfl

@[simp, grind =]
theorem l1GradientEnergy_apply (I : Matrix (Fin n) (Fin m) V) (i : Fin n) (j : Fin m) :
    l1GradientEnergy I i j =
      ‖I i (Fin.clampSucc j) - I i j‖ + ‖I (Fin.clampSucc i) j - I i j‖ :=
  rfl

/-- Every entry of `Matrix.l1GradientEnergy` is nonnegative. -/
theorem l1GradientEnergy_nonneg (I : Matrix (Fin n) (Fin m) V) (i : Fin n) (j : Fin m) :
    0 ≤ l1GradientEnergy I i j :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp]
theorem l1GradientEnergy_const (c : V) :
    l1GradientEnergy (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c) = 0 := by
  ext i j
  simp

/-- Shifting all pixels of an image by a uniform constant preserves `Matrix.l1GradientEnergy`. -/
theorem l1GradientEnergy_add_const (I : Matrix (Fin n) (Fin m) V) (c : V) :
    l1GradientEnergy (I + Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c) = l1GradientEnergy I := by
  ext i j
  simp [add_sub_add_right_eq_sub]

/-- Forward-energy neighbor cost `C_U` incurred when a vertical seam moves straight up, creating a
horizontal adjacency between `(i, j - 1)` and `(i, j + 1)`. -/
def forwardCostUp (I : Matrix (Fin n) (Fin m) V) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ‖I i (Fin.clampSucc j) - I i (Fin.clampPred j)‖

/-- Forward-energy neighbor cost `C_L` incurred when a vertical seam steps from `(i - 1, j - 1)` to
`(i, j)`, creating horizontal adjacency `(i, j - 1)`--`(i, j + 1)` and vertical adjacency
`(i - 1, j)`--`(i, j - 1)`. -/
def forwardCostLeft (I : Matrix (Fin n) (Fin m) V) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ‖I i (Fin.clampSucc j) - I i (Fin.clampPred j)‖ +
      ‖I (Fin.clampPred i) j - I i (Fin.clampPred j)‖

/-- Forward-energy neighbor cost `C_R` incurred when a vertical seam steps from `(i - 1, j + 1)` to
`(i, j)`, creating horizontal adjacency `(i, j - 1)`--`(i, j + 1)` and vertical adjacency
`(i - 1, j)`--`(i, j + 1)`. -/
def forwardCostRight (I : Matrix (Fin n) (Fin m) V) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ‖I i (Fin.clampSucc j) - I i (Fin.clampPred j)‖ +
      ‖I (Fin.clampPred i) j - I i (Fin.clampSucc j)‖

/-- Definitional unfolding of `Matrix.forwardCostUp`. -/
theorem forwardCostUp_def (I : Matrix (Fin n) (Fin m) V) :
    forwardCostUp I = Matrix.of fun i j ↦ ‖I i (Fin.clampSucc j) - I i (Fin.clampPred j)‖ :=
  rfl

/-- Definitional unfolding of `Matrix.forwardCostLeft`. -/
theorem forwardCostLeft_def (I : Matrix (Fin n) (Fin m) V) :
    forwardCostLeft I =
      Matrix.of fun i j ↦
        ‖I i (Fin.clampSucc j) - I i (Fin.clampPred j)‖ +
          ‖I (Fin.clampPred i) j - I i (Fin.clampPred j)‖ :=
  rfl

/-- Definitional unfolding of `Matrix.forwardCostRight`. -/
theorem forwardCostRight_def (I : Matrix (Fin n) (Fin m) V) :
    forwardCostRight I =
      Matrix.of fun i j ↦
        ‖I i (Fin.clampSucc j) - I i (Fin.clampPred j)‖ +
          ‖I (Fin.clampPred i) j - I i (Fin.clampSucc j)‖ :=
  rfl

@[simp, grind =]
theorem forwardCostUp_apply (I : Matrix (Fin n) (Fin m) V) (i : Fin n) (j : Fin m) :
    forwardCostUp I i j = ‖I i (Fin.clampSucc j) - I i (Fin.clampPred j)‖ :=
  rfl

@[simp, grind =]
theorem forwardCostLeft_apply (I : Matrix (Fin n) (Fin m) V) (i : Fin n) (j : Fin m) :
    forwardCostLeft I i j =
      ‖I i (Fin.clampSucc j) - I i (Fin.clampPred j)‖ +
        ‖I (Fin.clampPred i) j - I i (Fin.clampPred j)‖ :=
  rfl

@[simp, grind =]
theorem forwardCostRight_apply (I : Matrix (Fin n) (Fin m) V) (i : Fin n) (j : Fin m) :
    forwardCostRight I i j =
      ‖I i (Fin.clampSucc j) - I i (Fin.clampPred j)‖ +
        ‖I (Fin.clampPred i) j - I i (Fin.clampSucc j)‖ :=
  rfl

/-- Every entry of `Matrix.forwardCostUp` is nonnegative. -/
theorem forwardCostUp_nonneg (I : Matrix (Fin n) (Fin m) V) (i : Fin n) (j : Fin m) :
    0 ≤ forwardCostUp I i j := by
  rw [forwardCostUp_apply]
  exact norm_nonneg _

/-- Every entry of `Matrix.forwardCostLeft` is nonnegative. -/
theorem forwardCostLeft_nonneg (I : Matrix (Fin n) (Fin m) V) (i : Fin n) (j : Fin m) :
    0 ≤ forwardCostLeft I i j := by
  rw [forwardCostLeft_apply]
  exact add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Every entry of `Matrix.forwardCostRight` is nonnegative. -/
theorem forwardCostRight_nonneg (I : Matrix (Fin n) (Fin m) V) (i : Fin n) (j : Fin m) :
    0 ≤ forwardCostRight I i j := by
  rw [forwardCostRight_apply]
  exact add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `Matrix.forwardCostUp` is bounded above by `Matrix.forwardCostLeft` at every pixel. -/
theorem forwardCostUp_le_forwardCostLeft (I : Matrix (Fin n) (Fin m) V) (i : Fin n) (j : Fin m) :
    forwardCostUp I i j ≤ forwardCostLeft I i j := by
  rw [forwardCostUp_apply, forwardCostLeft_apply]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- `Matrix.forwardCostUp` is bounded above by `Matrix.forwardCostRight` at every pixel. -/
theorem forwardCostUp_le_forwardCostRight (I : Matrix (Fin n) (Fin m) V) (i : Fin n) (j : Fin m) :
    forwardCostUp I i j ≤ forwardCostRight I i j := by
  rw [forwardCostUp_apply, forwardCostRight_apply]
  exact le_add_of_nonneg_right (norm_nonneg _)

@[simp]
theorem forwardCostUp_const (c : V) :
    forwardCostUp (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c) = 0 := by
  ext i j
  simp

@[simp]
theorem forwardCostLeft_const (c : V) :
    forwardCostLeft (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c) = 0 := by
  ext i j
  simp

@[simp]
theorem forwardCostRight_const (c : V) :
    forwardCostRight (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c) = 0 := by
  ext i j
  simp

end Seminormed

section Normed

private lemma eq_of_succ_eq {k : ℕ} {α : Type*} (f : Fin k → α)
    (hf : ∀ (x : Fin k) (hx : x.1 + 1 < k), f ⟨x.1 + 1, hx⟩ = f x) (x y : Fin k) :
    f x = f y := by
  have hzero : ∀ (d : ℕ) (hd : d < k), f ⟨d, hd⟩ = f ⟨0, Nat.zero_lt_of_lt x.2⟩ := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hd' : d < k := Nat.lt_of_succ_lt hd
      exact (hf ⟨d, hd'⟩ hd).trans (ih hd')
  exact (hzero x.1 x.2).trans (hzero y.1 y.2).symm

/-- Scaling an image by `a : ℝ` scales `Matrix.l1GradientEnergy` by `|a|`. -/
theorem l1GradientEnergy_smul {n m : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ) (I : Matrix (Fin n) (Fin m) V) :
    l1GradientEnergy (a • I) = |a| • l1GradientEnergy I := by
  ext i j
  simp only [Matrix.smul_apply, l1GradientEnergy_apply, ← smul_sub, norm_smul,
    Real.norm_eq_abs, smul_eq_mul, mul_add]

/-- The `e1` dual-gradient energy map vanishes identically if and only if the image is spatially
constant across all pixels. -/
theorem l1GradientEnergy_eq_zero_iff_const {n m : ℕ} {V : Type*} [NormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) :
    l1GradientEnergy I = 0 ↔ ∀ i₁ j₁ i₂ j₂, I i₁ j₁ = I i₂ j₂ := by
  constructor
  · intro h0 i₁ j₁ i₂ j₂
    have hrow : ∀ (j : Fin m) (hj : j.1 + 1 < m), I i₁ ⟨j.1 + 1, hj⟩ = I i₁ j := by
      intro j hj
      have hij : l1GradientEnergy I i₁ j = 0 :=
        (congr_arg (fun M ↦ M i₁ j) h0).trans (Matrix.zero_apply i₁ j)
      rw [l1GradientEnergy_apply, Fin.clampSucc_of_lt j hj] at hij
      have hnorm : ‖I i₁ ⟨j.1 + 1, hj⟩ - I i₁ j‖ = 0 :=
        le_antisymm (by linarith [norm_nonneg (I (Fin.clampSucc i₁) j - I i₁ j)]) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    have hcol : ∀ (i : Fin n) (hi : i.1 + 1 < n), I ⟨i.1 + 1, hi⟩ j₂ = I i j₂ := by
      intro i hi
      have hij : l1GradientEnergy I i j₂ = 0 :=
        (congr_arg (fun M ↦ M i j₂) h0).trans (Matrix.zero_apply i j₂)
      rw [l1GradientEnergy_apply, Fin.clampSucc_of_lt i hi] at hij
      have hnorm : ‖I ⟨i.1 + 1, hi⟩ j₂ - I i j₂‖ = 0 :=
        le_antisymm (by linarith [norm_nonneg (I i (Fin.clampSucc j₂) - I i j₂)]) (norm_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    exact (eq_of_succ_eq (fun j ↦ I i₁ j) hrow j₁ j₂).trans
      (eq_of_succ_eq (fun i ↦ I i j₂) hcol i₁ i₂)
  · intro hconst
    ext i j
    simp [hconst i (Fin.clampSucc j) i j, hconst (Fin.clampSucc i) j i j]

end Normed

end EnergyFunctions

section SeamRemoval

/-- Removes one pixel `(i, s i)` per row from an `n × (m + 1)` image `I`, shifting all pixels to
the right of `s i` left by one column to yield an `n × m` image. -/
def removeVerticalSeam {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin (m + 1)) α) (s : Fin n → Fin (m + 1)) :
    Matrix (Fin n) (Fin m) α :=
  Matrix.of fun i j ↦ I i ((s i).succAbove j)

/-- Definitional unfolding of `Matrix.removeVerticalSeam`. -/
theorem removeVerticalSeam_def {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin (m + 1)) α) (s : Fin n → Fin (m + 1)) :
    removeVerticalSeam I s = Matrix.of fun i j ↦ I i ((s i).succAbove j) :=
  rfl

@[simp, grind =]
theorem removeVerticalSeam_apply {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin (m + 1)) α) (s : Fin n → Fin (m + 1)) (i : Fin n) (j : Fin m) :
    removeVerticalSeam I s i j = I i ((s i).succAbove j) :=
  rfl

/-- Pixels strictly to the left of `s i` stay at the same column index after removing `s`. -/
theorem removeVerticalSeam_apply_of_lt {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin (m + 1)) α) {s : Fin n → Fin (m + 1)} {i : Fin n} {j : Fin m}
    (h : j.1 < (s i).1) :
    removeVerticalSeam I s i j = I i ⟨j.1, by omega⟩ := by
  have hlt : j.castSucc < s i := h
  rw [removeVerticalSeam_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]
  rfl

/-- Pixels at or to the right of column index `s i` come from column `j + 1` of the original
image, shifting left by one column upon seam removal. -/
theorem removeVerticalSeam_apply_of_le {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin (m + 1)) α) {s : Fin n → Fin (m + 1)} {i : Fin n} {j : Fin m}
    (h : (s i).1 ≤ j.1) :
    removeVerticalSeam I s i j = I i ⟨j.1 + 1, by omega⟩ := by
  have hle : s i ≤ j.castSucc := h
  rw [removeVerticalSeam_apply, Fin.succAbove_of_le_castSucc _ _ hle]
  rfl

/-- Row-sum conservation under vertical seam removal: summing row `i` after removing `(i, s i)`
plus the removed entry `I i (s i)` recovers the full row sum of `I`. -/
theorem sum_removeVerticalSeam_row_add {n m : ℕ} {R : Type*} [AddCommMonoid R]
    (I : Matrix (Fin n) (Fin (m + 1)) R) (s : Fin n → Fin (m + 1)) (i : Fin n) :
    (∑ j : Fin m, removeVerticalSeam I s i j) + I i (s i) = ∑ j : Fin (m + 1), I i j := by
  rw [Fin.sum_univ_succAbove (fun j ↦ I i j) (s i), add_comm]
  rfl

/-- Total matrix-sum conservation under vertical seam removal: the sum of entries of
`removeVerticalSeam I s` plus `verticalSeamEnergy I s` equals the total sum of `I`. -/
theorem sum_removeVerticalSeam_add {n m : ℕ} {R : Type*} [AddCommMonoid R]
    (I : Matrix (Fin n) (Fin (m + 1)) R) (s : Fin n → Fin (m + 1)) :
    (∑ i : Fin n, ∑ j : Fin m, removeVerticalSeam I s i j) + verticalSeamEnergy I s =
      ∑ i : Fin n, ∑ j : Fin (m + 1), I i j := by
  rw [verticalSeamEnergy_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ sum_removeVerticalSeam_row_add I s i

/-- Removes one pixel `(s j, j)` per column from an `(n + 1) × m` image `I`, shifting all pixels
below `s j` up by one row to yield an `n × m` image. -/
def removeHorizontalSeam {n m : ℕ} {α : Type*}
    (I : Matrix (Fin (n + 1)) (Fin m) α) (s : Fin m → Fin (n + 1)) :
    Matrix (Fin n) (Fin m) α :=
  Matrix.of fun i j ↦ I ((s j).succAbove i) j

/-- Definitional unfolding of `Matrix.removeHorizontalSeam`. -/
theorem removeHorizontalSeam_def {n m : ℕ} {α : Type*}
    (I : Matrix (Fin (n + 1)) (Fin m) α) (s : Fin m → Fin (n + 1)) :
    removeHorizontalSeam I s = Matrix.of fun i j ↦ I ((s j).succAbove i) j :=
  rfl

@[simp, grind =]
theorem removeHorizontalSeam_apply {n m : ℕ} {α : Type*}
    (I : Matrix (Fin (n + 1)) (Fin m) α) (s : Fin m → Fin (n + 1)) (i : Fin n) (j : Fin m) :
    removeHorizontalSeam I s i j = I ((s j).succAbove i) j :=
  rfl

@[simp]
theorem transpose_removeHorizontalSeam {n m : ℕ} {α : Type*}
    (I : Matrix (Fin (n + 1)) (Fin m) α) (s : Fin m → Fin (n + 1)) :
    (removeHorizontalSeam I s).transpose = removeVerticalSeam I.transpose s :=
  rfl

/-- Iteratively removes `k` vertical seams from an `n × (m + k)` image using a width-indexed seam
selector `sel`, producing a retargeted `n × m` image. -/
def carveVerticalSeams {n m : ℕ} {α : Type*} :
    ∀ (k : ℕ), Matrix (Fin n) (Fin (m + k)) α →
      (∀ w : ℕ, Matrix (Fin n) (Fin (w + 1)) α → Fin n → Fin (w + 1)) →
      Matrix (Fin n) (Fin m) α
  | 0, I, _ => I
  | k + 1, I, sel => carveVerticalSeams k (removeVerticalSeam I (sel (m + k) I)) sel

@[simp]
theorem carveVerticalSeams_zero {n m : ℕ} {α : Type*} (I : Matrix (Fin n) (Fin m) α)
    (sel : ∀ w : ℕ, Matrix (Fin n) (Fin (w + 1)) α → Fin n → Fin (w + 1)) :
    carveVerticalSeams 0 I sel = I :=
  rfl

@[simp]
theorem carveVerticalSeams_succ {n m : ℕ} {α : Type*} (k : ℕ)
    (I : Matrix (Fin n) (Fin (m + (k + 1))) α)
    (sel : ∀ w : ℕ, Matrix (Fin n) (Fin (w + 1)) α → Fin n → Fin (w + 1)) :
    carveVerticalSeams (k + 1) I sel =
      carveVerticalSeams k (removeVerticalSeam I (sel (m + k) I)) sel :=
  rfl

end SeamRemoval

section ObjectRemovalMask

/-- Masked energy matrix for object removal, replacing `E i j` with `negVal` on pixels
`(i, j) ∈ mask` and preserving `E i j` elsewhere. -/
noncomputable def maskedEnergy {n m : ℕ} {R : Type*}
    (E : Matrix (Fin n) (Fin m) R) (mask : Set (Fin n × Fin m)) (negVal : R) :
    Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦ @ite _ ((i, j) ∈ mask) (Classical.propDecidable _) negVal (E i j)

/-- Definitional unfolding of `Matrix.maskedEnergy`. -/
theorem maskedEnergy_def {n m : ℕ} {R : Type*}
    (E : Matrix (Fin n) (Fin m) R) (mask : Set (Fin n × Fin m)) (negVal : R) :
    maskedEnergy E mask negVal =
      Matrix.of fun i j ↦ @ite _ ((i, j) ∈ mask) (Classical.propDecidable _) negVal (E i j) :=
  rfl

@[simp]
theorem maskedEnergy_apply_of_mem {n m : ℕ} {R : Type*}
    (E : Matrix (Fin n) (Fin m) R) {mask : Set (Fin n × Fin m)} (negVal : R)
    {i : Fin n} {j : Fin m} (h : (i, j) ∈ mask) :
    maskedEnergy E mask negVal i j = negVal := by
  simp [maskedEnergy, h]

@[simp]
theorem maskedEnergy_apply_of_notMem {n m : ℕ} {R : Type*}
    (E : Matrix (Fin n) (Fin m) R) {mask : Set (Fin n × Fin m)} (negVal : R)
    {i : Fin n} {j : Fin m} (h : (i, j) ∉ mask) :
    maskedEnergy E mask negVal i j = E i j := by
  simp [maskedEnergy, h]

/-- If `E` has nonnegative entries, `(i₀, j₀) ∈ mask`, and `negVal < -∑ i, E i j₀`, then every
minimum vertical seam `s` of `maskedEnergy E mask negVal` passes through at least one pixel of
`mask`. -/
theorem IsMinVerticalSeam.exists_mem_mask_of_negVal_lt {n m : ℕ} {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {E : Matrix (Fin n) (Fin m) R} {mask : Set (Fin n × Fin m)} {negVal : R}
    {s : Fin n → Fin m} (hs : IsMinVerticalSeam (maskedEnergy E mask negVal) s)
    (hE : ∀ i j, 0 ≤ E i j) {i₀ : Fin n} {j₀ : Fin m} (hmask : (i₀, j₀) ∈ mask)
    (hneg : negVal < -∑ i : Fin n, E i j₀) :
    ∃ i : Fin n, (i, s i) ∈ mask := by
  classical
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, E i j₀ :=
    Finset.sum_nonneg fun i _ ↦ hE i j₀
  have hneg_lt_zero : negVal < 0 :=
    hneg.trans_le (neg_nonpos.mpr hsum_nonneg)
  have hle_col : ∀ i : Fin n, maskedEnergy E mask negVal i j₀ ≤ E i j₀ := by
    intro i
    by_cases hi : (i, j₀) ∈ mask
    · rw [maskedEnergy_apply_of_mem E negVal hi]
      exact hneg_lt_zero.le.trans (hE i j₀)
    · rw [maskedEnergy_apply_of_notMem E negVal hi]
  have hs0_lt :
      verticalSeamEnergy (maskedEnergy E mask negVal) (fun _ ↦ j₀) < 0 := by
    rw [verticalSeamEnergy_def,
      ← Finset.add_sum_erase Finset.univ (fun i ↦ maskedEnergy E mask negVal i j₀)
        (Finset.mem_univ i₀),
      maskedEnergy_apply_of_mem E negVal hmask]
    have herase_le :
        ∑ i ∈ Finset.univ.erase i₀, maskedEnergy E mask negVal i j₀ ≤
          ∑ i : Fin n, E i j₀ := by
      calc
        ∑ i ∈ Finset.univ.erase i₀, maskedEnergy E mask negVal i j₀
          ≤ ∑ i ∈ Finset.univ.erase i₀, E i j₀ :=
            Finset.sum_le_sum fun i _ ↦ hle_col i
        _ ≤ E i₀ j₀ + ∑ i ∈ Finset.univ.erase i₀, E i j₀ :=
            le_add_of_nonneg_left (hE i₀ j₀)
        _ = ∑ i : Fin n, E i j₀ :=
            Finset.add_sum_erase Finset.univ (fun i ↦ E i j₀) (Finset.mem_univ i₀)
    calc
      negVal + ∑ i ∈ Finset.univ.erase i₀, maskedEnergy E mask negVal i j₀
        ≤ negVal + ∑ i : Fin n, E i j₀ := add_le_add_right herase_le negVal
      _ < (-∑ i : Fin n, E i j₀) + ∑ i : Fin n, E i j₀ :=
          add_lt_add_of_lt_of_le hneg le_rfl
      _ = 0 := neg_add_cancel _
  by_contra hnone
  push Not at hnone
  have hs_nonneg : 0 ≤ verticalSeamEnergy (maskedEnergy E mask negVal) s := by
    rw [verticalSeamEnergy_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [maskedEnergy_apply_of_notMem E negVal (hnone i)]
    exact hE i (s i)
  have hs_le : verticalSeamEnergy (maskedEnergy E mask negVal) s ≤
      verticalSeamEnergy (maskedEnergy E mask negVal) (fun _ ↦ j₀) :=
    hs.2 (fun _ ↦ j₀) (isVerticalSeam_const j₀)
  exact not_lt_of_ge (hs_nonneg.trans hs_le) hs0_lt

end ObjectRemovalMask

end Matrix

end Papers.arxiv_2410_21207
