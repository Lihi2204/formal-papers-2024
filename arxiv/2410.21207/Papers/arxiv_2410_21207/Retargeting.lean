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

public import Papers.arxiv_2410_21207.GridSeam

import Mathlib.Algebra.BigOperators.Fin

/-!
# Image Rotation Reduction, Forward-Energy Recurrence, Seam Insertion, and Mask Retargeting

This module formalizes the geometric reductions and retargeting operations accompanying vertical
seam carving in Owais Aijaz, Syed Muhammad Ali, and Yousuf Uyghur, *Analysis of Different
Algorithmic Design Techniques for Seam Carving* (`arXiv:2410.21207v1`):

1. **90-degree image rotation reduction (`rotate90`, `rotate270`, `rotate90Equiv`, `rotSeam`)**:
   clockwise and counterclockwise 90-degree discrete image rotations, seam reversal correspondence,
   invariance of cumulative seam energy, reduction of minimum horizontal seam search to minimum
   vertical seam search on the rotated image (`isMinHorizontalSeam_iff_rotate90`), and equivariance
   of horizontal and vertical seam removal (`rotate90_removeHorizontalSeam`).
2. **Forward-energy post-removal neighbor identities and accumulated cost table
   (`forwardStepCost`, `forwardCostTable`)**: exact identification of `forwardCostUp`,
   `forwardCostLeft`, and `forwardCostRight` with the finite-difference norms of newly adjacent
   pixels created in `I.removeVerticalSeam s`, together with the forward-energy dynamic programming
   cost table, its interior three-way minimum recurrence, nonnegativity, and vanishing
   characterization on spatially constant images.
3. **Seam insertion for image enlargement (`insertVerticalSeam`, `insertAvgVerticalSeam`)**:
   row-wise pixel insertion via `Fin.insertNth`, column-shift formulas, exact retraction identities
   between `removeVerticalSeam` and `insertVerticalSeam`, row-sum conservation, and neighbor-average
   seam insertion preserving constant images.
4. **Object-removal finite mask update (`removeVerticalSeamFinsetMask`)**: pullback of a finite
   object-removal mask across `removeVerticalSeam`, compatibility with `maskedEnergy`, exact
   removed-pixel count balance, and strict decrease of remaining masked pixel count along every
   minimum vertical seam of `E.maskedEnergy (↑mask) negVal`.

## Main declarations

- **90-degree rotation reduction (`Matrix`)**:
  - `Matrix.rotate90`, `Matrix.rotate270`, `Matrix.rotate90Equiv`, `Matrix.rotSeam`.
  - `Matrix.isVerticalSeam_rotSeam_iff`, `Matrix.verticalSeamEnergy_rotate90`,
    `Matrix.isMinHorizontalSeam_iff_rotate90`, `Matrix.rotate90_removeHorizontalSeam`.
- **Forward-energy post-removal identities and cost table (`Matrix`)**:
  - `Matrix.norm_removeVerticalSeam_horiz_eq_forwardCostUp`,
    `Matrix.norm_removeVerticalSeam_stepLeft_eq_forwardCostLeft`,
    `Matrix.norm_removeVerticalSeam_stepRight_eq_forwardCostRight`.
  - `Matrix.forwardStepCost`, `Matrix.forwardCostTable`,
    `Matrix.forwardCostTable_succ`, `Matrix.forwardCostTable_succ_of_interior`,
    `Matrix.forwardCostTable_nonneg`, `Matrix.forwardCostTable_const`,
    `Matrix.forwardCostTable_l1GradientEnergy_eq_zero_iff_const`.
- **Seam insertion and image enlargement (`Matrix`)**:
  - `Matrix.insertVerticalSeam`, `Matrix.removeVerticalSeam_insertVerticalSeam`,
    `Matrix.insertVerticalSeam_removeVerticalSeam`, `Matrix.sum_insertVerticalSeam_row`.
  - `Matrix.insertAvgVerticalSeam`, `Matrix.removeVerticalSeam_insertAvgVerticalSeam`,
    `Matrix.insertAvgVerticalSeam_const`.
- **Object-removal mask update (`Matrix`)**:
  - `Matrix.removeVerticalSeamFinsetMask`, `Matrix.maskedEnergy_removeVerticalSeam`,
    `Matrix.card_removeVerticalSeamFinsetMask_add_eq`,
    `Matrix.card_removeVerticalSeamFinsetMask_le`,
    `Matrix.card_removeVerticalSeamFinsetMask_lt_of_exists_mem`,
    `Matrix.card_removeVerticalSeamFinsetMask_lt_of_isMinVerticalSeam`.

## Source correspondence

- `arXiv:2410.21207v1`, Section 2.1.1 (`sample-sigplan.tex`, lines 217–220, Forward Energy
  Calculation): `Matrix.norm_removeVerticalSeam_horiz_eq_forwardCostUp`,
  `Matrix.norm_removeVerticalSeam_stepLeft_eq_forwardCostLeft`,
  `Matrix.norm_removeVerticalSeam_stepRight_eq_forwardCostRight`, `Matrix.forwardStepCost`,
  `Matrix.forwardCostTable`, `Matrix.forwardCostTable_succ_of_interior`,
  `Matrix.forwardCostTable_nonneg`, `Matrix.forwardCostTable_l1GradientEnergy_eq_zero_iff_const`.
- `arXiv:2410.21207v1`, Section 2.1.3 (`sample-sigplan.tex`, lines 225–226, Image Enlargement)
  and Section 3.3 (lines 304–308): `Matrix.insertVerticalSeam`,
  `Matrix.removeVerticalSeam_insertVerticalSeam`, `Matrix.insertVerticalSeam_removeVerticalSeam`,
  `Matrix.insertAvgVerticalSeam`, `Matrix.removeVerticalSeam_insertAvgVerticalSeam`,
  `Matrix.insertAvgVerticalSeam_const`.
- `arXiv:2410.21207v1`, Section 2.1.8 (`sample-sigplan.tex`, lines 240–241, Object Removal):
  `Matrix.removeVerticalSeamFinsetMask`, `Matrix.maskedEnergy_removeVerticalSeam`,
  `Matrix.card_removeVerticalSeamFinsetMask_le`,
  `Matrix.card_removeVerticalSeamFinsetMask_lt_of_exists_mem`,
  `Matrix.card_removeVerticalSeamFinsetMask_lt_of_isMinVerticalSeam`.
- `arXiv:2410.21207v1`, Section 4 (`sample-sigplan.tex`, lines 312–313, Design Techniques):
  `Matrix.rotate90`, `Matrix.rotate270`, `Matrix.rotate90Equiv`, `Matrix.rotSeam`,
  `Matrix.isVerticalSeam_rotSeam_iff`, `Matrix.verticalSeamEnergy_rotate90`,
  `Matrix.isMinHorizontalSeam_iff_rotate90`, `Matrix.rotate90_removeHorizontalSeam`.
-/

@[expose] public section

namespace Papers.arxiv_2410_21207

namespace Matrix

open scoped BigOperators

/-! ### 1. 90-Degree Image Rotation Reduction -/

section Rotation

/-- Clockwise 90-degree rotation of an `n × m` grid `I`, mapping pixel `(i.rev, j)` to `(j, i)` to
produce an `m × n` grid. -/
def rotate90 {n m : ℕ} {α : Type*} (I : Matrix (Fin n) (Fin m) α) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun j i ↦ I i.rev j

/-- Counterclockwise 90-degree (270-degree clockwise) rotation of an `m × n` grid `I`, inverse to
`Matrix.rotate90`. -/
def rotate270 {n m : ℕ} {α : Type*} (I : Matrix (Fin m) (Fin n) α) : Matrix (Fin n) (Fin m) α :=
  Matrix.of fun i j ↦ I j i.rev

/-- Definitional unfolding of `Matrix.rotate90`. -/
theorem rotate90_def {n m : ℕ} {α : Type*} (I : Matrix (Fin n) (Fin m) α) :
    rotate90 I = Matrix.of fun j i ↦ I i.rev j :=
  rfl

/-- Definitional unfolding of `Matrix.rotate270`. -/
theorem rotate270_def {n m : ℕ} {α : Type*} (I : Matrix (Fin m) (Fin n) α) :
    rotate270 I = Matrix.of fun i j ↦ I j i.rev :=
  rfl

@[simp, grind =]
theorem rotate90_apply {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin m) α) (j : Fin m) (i : Fin n) :
    rotate90 I j i = I i.rev j :=
  rfl

@[simp, grind =]
theorem rotate270_apply {n m : ℕ} {α : Type*}
    (I : Matrix (Fin m) (Fin n) α) (i : Fin n) (j : Fin m) :
    rotate270 I i j = I j i.rev :=
  rfl

@[simp]
theorem rotate270_rotate90 {n m : ℕ} {α : Type*} (I : Matrix (Fin n) (Fin m) α) :
    rotate270 (rotate90 I) = I := by
  ext i j
  simp

@[simp]
theorem rotate90_rotate270 {n m : ℕ} {α : Type*} (I : Matrix (Fin m) (Fin n) α) :
    rotate90 (rotate270 I) = I := by
  ext j i
  simp

/-- Bundled equivalence between `n × m` and `m × n` matrices given by clockwise 90-degree rotation
and its inverse `Matrix.rotate270`. -/
def rotate90Equiv {n m : ℕ} {α : Type*} :
    Matrix (Fin n) (Fin m) α ≃ Matrix (Fin m) (Fin n) α where
  toFun := rotate90
  invFun := rotate270
  left_inv := rotate270_rotate90
  right_inv := rotate90_rotate270

@[simp]
theorem rotate90Equiv_apply {n m : ℕ} {α : Type*} (I : Matrix (Fin n) (Fin m) α) :
    rotate90Equiv I = rotate90 I :=
  rfl

@[simp]
theorem rotate90Equiv_symm_apply {n m : ℕ} {α : Type*} (I : Matrix (Fin m) (Fin n) α) :
    rotate90Equiv.symm I = rotate270 I :=
  rfl

/-- Seam index transformation induced by clockwise 90-degree rotation, mapping a row selector
`s : Fin m → Fin n` on an `n × m` grid to the column selector `j ↦ (s j).rev` on the rotated
`m × n` grid. -/
def rotSeam {n m : ℕ} (s : Fin m → Fin n) : Fin m → Fin n :=
  fun j ↦ (s j).rev

/-- Definitional unfolding of `Matrix.rotSeam`. -/
theorem rotSeam_def {n m : ℕ} (s : Fin m → Fin n) :
    rotSeam s = fun j ↦ (s j).rev :=
  rfl

@[simp, grind =]
theorem rotSeam_apply {n m : ℕ} (s : Fin m → Fin n) (j : Fin m) :
    rotSeam s j = (s j).rev :=
  rfl

@[simp]
theorem rotSeam_rotSeam {n m : ℕ} (s : Fin m → Fin n) :
    rotSeam (rotSeam s) = s := by
  ext j
  simp

/-- Applying `Matrix.rotSeam` yields a vertical seam on an `m × n` grid if and only if `s` is a
horizontal seam on the original `n × m` grid. -/
theorem isVerticalSeam_rotSeam_iff {n m : ℕ} {s : Fin m → Fin n} :
    IsVerticalSeam (rotSeam s) ↔ IsHorizontalSeam s := by
  rw [isVerticalSeam_iff, isHorizontalSeam_iff]
  refine forall₂_congr fun j hj ↦ ?_
  have h1 : (s ⟨j.1 + 1, hj⟩).1 < n := (s ⟨j.1 + 1, hj⟩).2
  have h2 : (s j).1 < n := (s j).2
  simp only [rotSeam_apply, Fin.val_rev, abs_le]
  omega

/-- The vertical seam energy of `rotSeam s` on `rotate90 I` equals the horizontal seam energy of
`s` on `I`. -/
@[simp, grind =]
theorem verticalSeamEnergy_rotate90 {n m : ℕ} {R : Type*} [AddCommMonoid R]
    (I : Matrix (Fin n) (Fin m) R) (s : Fin m → Fin n) :
    verticalSeamEnergy (rotate90 I) (rotSeam s) = horizontalSeamEnergy I s := by
  rw [verticalSeamEnergy_def, horizontalSeamEnergy_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Horizontal minimum-seam search on an `n × m` matrix `I` is equivalent to vertical minimum-seam
search for `rotSeam s` on the 90-degree rotated matrix `rotate90 I`. -/
theorem isMinHorizontalSeam_iff_rotate90 {n m : ℕ} {R : Type*} [AddCommMonoid R] [LE R]
    {I : Matrix (Fin n) (Fin m) R} {s : Fin m → Fin n} :
    IsMinHorizontalSeam I s ↔ IsMinVerticalSeam (rotate90 I) (rotSeam s) := by
  rw [isMinHorizontalSeam_iff, isMinVerticalSeam_iff, isVerticalSeam_rotSeam_iff,
    verticalSeamEnergy_rotate90]
  refine and_congr_right fun _ ↦ ⟨fun hmin t ht ↦ ?_, fun hmin s' hs' ↦ ?_⟩
  · have ht' : IsHorizontalSeam (rotSeam t) :=
      isVerticalSeam_rotSeam_iff.mp (by simpa only [rotSeam_rotSeam] using ht)
    calc
      horizontalSeamEnergy I s ≤ horizontalSeamEnergy I (rotSeam t) := hmin (rotSeam t) ht'
      _ = verticalSeamEnergy (rotate90 I) (rotSeam (rotSeam t)) :=
        (verticalSeamEnergy_rotate90 I (rotSeam t)).symm
      _ = verticalSeamEnergy (rotate90 I) t := by rw [rotSeam_rotSeam]
  · simpa only [verticalSeamEnergy_rotate90] using
      hmin (rotSeam s') (isVerticalSeam_rotSeam_iff.mpr hs')

/-- Removing a horizontal seam `s` and rotating 90 degrees clockwise coincides with rotating 90
degrees first and removing the corresponding vertical seam `rotSeam s`. -/
@[simp]
theorem rotate90_removeHorizontalSeam {n m : ℕ} {α : Type*}
    (I : Matrix (Fin (n + 1)) (Fin m) α) (s : Fin m → Fin (n + 1)) :
    rotate90 (removeHorizontalSeam I s) = removeVerticalSeam (rotate90 I) (rotSeam s) := by
  ext j i
  rw [rotate90_apply, removeHorizontalSeam_apply, removeVerticalSeam_apply, rotate90_apply,
    rotSeam_apply, Fin.succAbove_rev_right]

end Rotation

/-! ### 2. Forward-Energy Post-Removal Neighbor Identities and Accumulated Cost Table -/

section ForwardEnergy

/-- When a vertical seam `s` removes an interior pixel `(i, s i)` (`0 < (s i).1` and
`(s i).1 < m`), the norm difference between the newly horizontally adjacent pixels at columns
`(s i).1 - 1` and `(s i).1` of `removeVerticalSeam I s` equals `forwardCostUp I i (s i)`. -/
theorem norm_removeVerticalSeam_horiz_eq_forwardCostUp {n m : ℕ} {V : Type*}
    [SeminormedAddCommGroup V] (I : Matrix (Fin n) (Fin (m + 1)) V)
    (s : Fin n → Fin (m + 1)) (i : Fin n) (hs0 : 0 < (s i).1) (hs : (s i).1 < m) :
    ‖removeVerticalSeam I s i ⟨(s i).1, hs⟩ -
        removeVerticalSeam I s i ⟨(s i).1 - 1, by omega⟩‖ =
      forwardCostUp I i (s i) := by
  have hle : (s i).1 ≤ (⟨(s i).1, hs⟩ : Fin m).1 := le_rfl
  have hlt : (⟨(s i).1 - 1, by omega⟩ : Fin m).1 < (s i).1 := by
    simp only
    omega
  rw [removeVerticalSeam_apply_of_le I hle, removeVerticalSeam_apply_of_lt I hlt,
    forwardCostUp_apply, Fin.clampSucc_of_lt (s i) (Nat.succ_lt_succ hs),
    Fin.clampPred_of_pos (s i) hs0]

/-- When a vertical seam `s` steps from column `(s i).1 - 1` in row `i - 1` to an interior column
`s i` (`(s i).1 < m`) in row `i` (`0 < i.1`), the sum of the newly created horizontal and vertical
neighbor norms in `removeVerticalSeam I s` equals `forwardCostLeft I i (s i)`. -/
theorem norm_removeVerticalSeam_stepLeft_eq_forwardCostLeft {n m : ℕ} {V : Type*}
    [SeminormedAddCommGroup V] (I : Matrix (Fin n) (Fin (m + 1)) V)
    (s : Fin n → Fin (m + 1)) (i : Fin n) (hi : 0 < i.1) (hs : (s i).1 < m)
    (hstep : (s ⟨i.1 - 1, by omega⟩).1 + 1 = (s i).1) :
    ‖removeVerticalSeam I s i ⟨(s i).1, hs⟩ -
        removeVerticalSeam I s i ⟨(s i).1 - 1, by omega⟩‖ +
      ‖removeVerticalSeam I s ⟨i.1 - 1, by omega⟩ ⟨(s i).1 - 1, by omega⟩ -
        removeVerticalSeam I s i ⟨(s i).1 - 1, by omega⟩‖ =
      forwardCostLeft I i (s i) := by
  have hs0 : 0 < (s i).1 := by omega
  have hhoriz := norm_removeVerticalSeam_horiz_eq_forwardCostUp I s i hs0 hs
  have hprev_le :
      (s ⟨i.1 - 1, by omega⟩).1 ≤ (⟨(s i).1 - 1, by omega⟩ : Fin m).1 := by
    simp only
    omega
  have hcur_lt : (⟨(s i).1 - 1, by omega⟩ : Fin m).1 < (s i).1 := by
    simp only
    omega
  have hprev_col : (⟨(s i).1 - 1 + 1, by omega⟩ : Fin (m + 1)) = s i := by
    ext
    simp only
    omega
  rw [hhoriz, forwardCostUp_apply, removeVerticalSeam_apply_of_le I hprev_le,
    removeVerticalSeam_apply_of_lt I hcur_lt, forwardCostLeft_apply,
    Fin.clampPred_of_pos i hi, Fin.clampPred_of_pos (s i) hs0, hprev_col]

/-- When a vertical seam `s` steps from column `(s i).1 + 1` in row `i - 1` to an interior column
`s i` (`0 < (s i).1` and `(s i).1 < m`) in row `i` (`0 < i.1`), the sum of the newly created
horizontal and vertical neighbor norms in `removeVerticalSeam I s` equals
`forwardCostRight I i (s i)`. -/
theorem norm_removeVerticalSeam_stepRight_eq_forwardCostRight {n m : ℕ} {V : Type*}
    [SeminormedAddCommGroup V] (I : Matrix (Fin n) (Fin (m + 1)) V)
    (s : Fin n → Fin (m + 1)) (i : Fin n) (hi : 0 < i.1)
    (hs0 : 0 < (s i).1) (hs : (s i).1 < m)
    (hstep : (s ⟨i.1 - 1, by omega⟩).1 = (s i).1 + 1) :
    ‖removeVerticalSeam I s i ⟨(s i).1, hs⟩ -
        removeVerticalSeam I s i ⟨(s i).1 - 1, by omega⟩‖ +
      ‖removeVerticalSeam I s ⟨i.1 - 1, by omega⟩ ⟨(s i).1, hs⟩ -
        removeVerticalSeam I s i ⟨(s i).1, hs⟩‖ =
      forwardCostRight I i (s i) := by
  have hhoriz := norm_removeVerticalSeam_horiz_eq_forwardCostUp I s i hs0 hs
  have hprev_lt : (⟨(s i).1, hs⟩ : Fin m).1 < (s ⟨i.1 - 1, by omega⟩).1 := by
    simp only
    omega
  have hcur_le : (s i).1 ≤ (⟨(s i).1, hs⟩ : Fin m).1 := le_rfl
  rw [hhoriz, forwardCostUp_apply, removeVerticalSeam_apply_of_lt I hprev_lt,
    removeVerticalSeam_apply_of_le I hcur_le, forwardCostRight_apply,
    Fin.clampPred_of_pos i hi, Fin.clampSucc_of_lt (s i) (Nat.succ_lt_succ hs)]

/-- Directional forward-energy step cost at row `r + 1` for a vertical seam transitioning from
column `k` in row `r` to column `j` in row `r + 1`, selecting `forwardCostLeft` when
`k.1 + 1 = j.1`, `forwardCostUp` when `k = j`, and `forwardCostRight` otherwise. -/
noncomputable def forwardStepCost {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (r : ℕ) (hr : r + 1 < n) (k j : Fin m) : ℝ :=
  if k.1 + 1 = j.1 then forwardCostLeft I ⟨r + 1, hr⟩ j
  else if k = j then forwardCostUp I ⟨r + 1, hr⟩ j
  else forwardCostRight I ⟨r + 1, hr⟩ j

/-- Definitional unfolding of `Matrix.forwardStepCost`. -/
theorem forwardStepCost_def {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (r : ℕ) (hr : r + 1 < n) (k j : Fin m) :
    forwardStepCost I r hr k j =
      if k.1 + 1 = j.1 then forwardCostLeft I ⟨r + 1, hr⟩ j
      else if k = j then forwardCostUp I ⟨r + 1, hr⟩ j
      else forwardCostRight I ⟨r + 1, hr⟩ j :=
  rfl

/-- Evaluating `Matrix.forwardStepCost` on a left-diagonal transition `k.1 + 1 = j.1` yields
`Matrix.forwardCostLeft`. -/
theorem forwardStepCost_of_stepLeft {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (r : ℕ) (hr : r + 1 < n) {k j : Fin m}
    (h : k.1 + 1 = j.1) :
    forwardStepCost I r hr k j = forwardCostLeft I ⟨r + 1, hr⟩ j := by
  simp [forwardStepCost, h]

@[simp]
theorem forwardStepCost_self {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (r : ℕ) (hr : r + 1 < n) (j : Fin m) :
    forwardStepCost I r hr j j = forwardCostUp I ⟨r + 1, hr⟩ j := by
  simp [forwardStepCost]

/-- Evaluating `Matrix.forwardStepCost` on a right-diagonal transition `j.1 + 1 = k.1` yields
`Matrix.forwardCostRight`. -/
theorem forwardStepCost_of_stepRight {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (r : ℕ) (hr : r + 1 < n) {k j : Fin m}
    (h : j.1 + 1 = k.1) :
    forwardStepCost I r hr k j = forwardCostRight I ⟨r + 1, hr⟩ j := by
  have h1 : k.1 + 1 ≠ j.1 := by omega
  have h2 : k ≠ j := by
    intro hkj
    subst hkj
    omega
  simp [forwardStepCost, h1, h2]

/-- Every forward-energy transition cost `Matrix.forwardStepCost` is nonnegative. -/
theorem forwardStepCost_nonneg {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (r : ℕ) (hr : r + 1 < n) (k j : Fin m) :
    0 ≤ forwardStepCost I r hr k j := by
  rw [forwardStepCost_def]
  split_ifs
  · exact forwardCostLeft_nonneg I ⟨r + 1, hr⟩ j
  · exact forwardCostUp_nonneg I ⟨r + 1, hr⟩ j
  · exact forwardCostRight_nonneg I ⟨r + 1, hr⟩ j

@[simp]
theorem forwardStepCost_const {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (c : V) (r : ℕ) (hr : r + 1 < n) (k j : Fin m) :
    forwardStepCost (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c) r hr k j = 0 := by
  rw [forwardStepCost_def]
  split_ifs <;> simp

/-- Forward-energy accumulated minimum-cost table on an `n × m` image `I` with base energy matrix
`E`, setting row `0` to `E ⟨0, hn⟩ j` and row `r + 1` to `E ⟨r + 1, hr⟩ j` plus the minimum over
`k ∈ Fin.adjCols j` of the previous-row accumulated cost plus `forwardStepCost I r hr k j`. -/
noncomputable def forwardCostTable {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (E : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i ↦
    Nat.rec (motive := fun r ↦ r < n → Fin m → ℝ)
      (fun hr j ↦ E ⟨0, hr⟩ j)
      (fun r ih hr j ↦
        E ⟨r + 1, hr⟩ j +
          (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) fun k ↦
            ih (Nat.lt_of_succ_lt hr) k + forwardStepCost I r hr k j)
      i.1 i.2

/-- Definitional unfolding of `Matrix.forwardCostTable`. -/
theorem forwardCostTable_def {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (E : Matrix (Fin n) (Fin m) ℝ) :
    forwardCostTable I E =
      Matrix.of fun i ↦
        Nat.rec (motive := fun r ↦ r < n → Fin m → ℝ)
          (fun hr j ↦ E ⟨0, hr⟩ j)
          (fun r ih hr j ↦
            E ⟨r + 1, hr⟩ j +
              (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) fun k ↦
                ih (Nat.lt_of_succ_lt hr) k + forwardStepCost I r hr k j)
          i.1 i.2 :=
  rfl

@[simp, grind =]
theorem forwardCostTable_zero {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (E : Matrix (Fin n) (Fin m) ℝ)
    (hn : 0 < n) (j : Fin m) :
    forwardCostTable I E ⟨0, hn⟩ j = E ⟨0, hn⟩ j :=
  rfl

/-- Row-by-row dynamic programming recurrence for `Matrix.forwardCostTable` across all columns
(interior and boundary). -/
@[simp, grind =]
theorem forwardCostTable_succ {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (E : Matrix (Fin n) (Fin m) ℝ)
    (r : ℕ) (hr : r + 1 < n) (j : Fin m) :
    forwardCostTable I E ⟨r + 1, hr⟩ j =
      E ⟨r + 1, hr⟩ j +
        (Fin.adjCols j).inf' (Fin.adjCols_nonempty j) fun k ↦
          forwardCostTable I E ⟨r, Nat.lt_of_succ_lt hr⟩ k + forwardStepCost I r hr k j :=
  rfl

/-- At an interior column (`0 < j.1` and `j.1 + 1 < m`), `Matrix.forwardCostTable` satisfies the
three-way minimum recurrence over `(j - 1, forwardCostLeft)`, `(j, forwardCostUp)`, and
`(j + 1, forwardCostRight)`. -/
theorem forwardCostTable_succ_of_interior {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) (E : Matrix (Fin n) (Fin m) ℝ)
    (r : ℕ) (hr : r + 1 < n) {j : Fin m} (hj0 : 0 < j.1) (hjm : j.1 + 1 < m) :
    forwardCostTable I E ⟨r + 1, hr⟩ j =
      E ⟨r + 1, hr⟩ j +
        min (forwardCostTable I E ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨j.1 - 1, by omega⟩ +
            forwardCostLeft I ⟨r + 1, hr⟩ j)
          (min (forwardCostTable I E ⟨r, Nat.lt_of_succ_lt hr⟩ j +
              forwardCostUp I ⟨r + 1, hr⟩ j)
            (forwardCostTable I E ⟨r, Nat.lt_of_succ_lt hr⟩ ⟨j.1 + 1, hjm⟩ +
              forwardCostRight I ⟨r + 1, hr⟩ j)) := by
  have hleft : (⟨j.1 - 1, by omega⟩ : Fin m).1 + 1 = j.1 := by
    simp only
    omega
  have hright : j.1 + 1 = (⟨j.1 + 1, hjm⟩ : Fin m).1 := rfl
  rw [forwardCostTable_succ, Fin.inf'_adjCols_eq_of_interior j hj0 hjm,
    forwardStepCost_of_stepLeft I r hr hleft, forwardStepCost_self I r hr j,
    forwardStepCost_of_stepRight I r hr hright]

/-- If the base energy `E` is entrywise nonnegative, every entry of `forwardCostTable I E` is
nonnegative and dominates `E i j`. -/
theorem le_forwardCostTable_of_nonneg {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) {E : Matrix (Fin n) (Fin m) ℝ}
    (hE : ∀ i j, 0 ≤ E i j) (i : Fin n) (j : Fin m) :
    E i j ≤ forwardCostTable I E i j := by
  obtain ⟨r, hr⟩ := i
  induction r generalizing j with
  | zero => exact le_rfl
  | succ r ih =>
    rw [forwardCostTable_succ]
    refine le_add_of_nonneg_right ((Finset.le_inf'_iff _ _).mpr fun k _ ↦ ?_)
    exact add_nonneg ((hE ⟨r, Nat.lt_of_succ_lt hr⟩ k).trans (ih k (Nat.lt_of_succ_lt hr)))
      (forwardStepCost_nonneg I r hr k j)

/-- If `E` has nonnegative entries, then `forwardCostTable I E` is entrywise nonnegative. -/
theorem forwardCostTable_nonneg {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V]
    (I : Matrix (Fin n) (Fin m) V) {E : Matrix (Fin n) (Fin m) ℝ}
    (hE : ∀ i j, 0 ≤ E i j) (i : Fin n) (j : Fin m) :
    0 ≤ forwardCostTable I E i j :=
  (hE i j).trans (le_forwardCostTable_of_nonneg I hE i j)

@[simp]
theorem forwardCostTable_const_zero {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V] (c : V) :
    forwardCostTable (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c) 0 = 0 := by
  ext ⟨r, hr⟩ j
  rw [Matrix.zero_apply]
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [forwardCostTable_succ, Matrix.zero_apply, zero_add]
    have hfun :
        (fun k : Fin m ↦
          forwardCostTable (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c) 0
              ⟨r, Nat.lt_of_succ_lt hr⟩ k +
            forwardStepCost (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c) r hr k j) =
          fun _ ↦ 0 := by
      ext k
      rw [ih (Nat.lt_of_succ_lt hr) k, forwardStepCost_const, add_zero]
    rw [hfun]
    exact le_antisymm (Finset.inf'_le (fun _ ↦ (0 : ℝ)) (Fin.self_mem_adjCols j))
      ((Finset.le_inf'_iff _ _).mpr fun _ _ ↦ le_rfl)

/-- On any spatially constant image, `Matrix.forwardCostTable` with `Matrix.l1GradientEnergy`
vanishes identically. -/
theorem forwardCostTable_const {n m : ℕ} {V : Type*} [SeminormedAddCommGroup V] (c : V) :
    forwardCostTable (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c)
      (l1GradientEnergy (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c)) = 0 := by
  rw [l1GradientEnergy_const, forwardCostTable_const_zero]

/-- On a normed pixel space, `forwardCostTable I (l1GradientEnergy I)` vanishes identically if and
only if the image `I` is spatially constant across all pixels. -/
theorem forwardCostTable_l1GradientEnergy_eq_zero_iff_const {n m : ℕ} {V : Type*}
    [NormedAddCommGroup V] (I : Matrix (Fin n) (Fin m) V) :
    forwardCostTable I (l1GradientEnergy I) = 0 ↔ ∀ i₁ j₁ i₂ j₂, I i₁ j₁ = I i₂ j₂ := by
  rw [← l1GradientEnergy_eq_zero_iff_const]
  constructor
  · intro h0
    ext i j
    have hle := le_forwardCostTable_of_nonneg I (l1GradientEnergy_nonneg I) i j
    have hval : forwardCostTable I (l1GradientEnergy I) i j = 0 :=
      (congr_arg (fun M ↦ M i j) h0).trans (Matrix.zero_apply i j)
    exact le_antisymm (hle.trans_eq hval) (l1GradientEnergy_nonneg I i j)
  · intro hE
    rw [l1GradientEnergy_eq_zero_iff_const] at hE
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i
      exact i.elim0
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · ext _ j
        exact j.elim0
      · have hI : I = Matrix.of fun _ _ ↦ I ⟨0, hn⟩ ⟨0, hm⟩ := by
          ext i j
          exact hE i j ⟨0, hn⟩ ⟨0, hm⟩
        rw [hI, forwardCostTable_const]

end ForwardEnergy

/-! ### 3. Seam Insertion for Image Enlargement -/

section SeamInsertion

/-- Inserts one pixel `vals i` at column `s i` in each row `i` of an `n × m` image `I`, shifting
all pixels at or to the right of `s i` right by one column to produce an `n × (m + 1)` image. -/
def insertVerticalSeam {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin m) α) (s : Fin n → Fin (m + 1)) (vals : Fin n → α) :
    Matrix (Fin n) (Fin (m + 1)) α :=
  Matrix.of fun i j ↦ Fin.insertNth (α := fun _ ↦ α) (s i) (vals i) (I i) j

/-- Definitional unfolding of `Matrix.insertVerticalSeam`. -/
theorem insertVerticalSeam_def {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin m) α) (s : Fin n → Fin (m + 1)) (vals : Fin n → α) :
    insertVerticalSeam I s vals =
      Matrix.of fun i j ↦ Fin.insertNth (α := fun _ ↦ α) (s i) (vals i) (I i) j :=
  rfl

@[simp, grind =]
theorem insertVerticalSeam_apply {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin m) α) (s : Fin n → Fin (m + 1)) (vals : Fin n → α)
    (i : Fin n) (j : Fin (m + 1)) :
    insertVerticalSeam I s vals i j = Fin.insertNth (α := fun _ ↦ α) (s i) (vals i) (I i) j :=
  rfl

/-- Evaluating `insertVerticalSeam I s vals` at the inserted seam column `s i` yields `vals i`. -/
theorem insertVerticalSeam_apply_seam {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin m) α) (s : Fin n → Fin (m + 1)) (vals : Fin n → α) (i : Fin n) :
    insertVerticalSeam I s vals i (s i) = vals i := by
  simp

/-- Evaluating `insertVerticalSeam I s vals` at `(s i).succAbove j` recovers `I i j`. -/
theorem insertVerticalSeam_apply_succAbove {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin m) α) (s : Fin n → Fin (m + 1)) (vals : Fin n → α)
    (i : Fin n) (j : Fin m) :
    insertVerticalSeam I s vals i ((s i).succAbove j) = I i j := by
  simp

/-- Columns strictly to the left of the inserted seam coordinate `s i` retain their original pixel
values `I i ⟨j.1, _⟩`. -/
theorem insertVerticalSeam_apply_of_lt {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin m) α) {s : Fin n → Fin (m + 1)} (vals : Fin n → α)
    {i : Fin n} {j : Fin (m + 1)} (h : j.1 < (s i).1) :
    insertVerticalSeam I s vals i j = I i ⟨j.1, by omega⟩ := by
  let j' : Fin m := ⟨j.1, by omega⟩
  have hlt : j'.castSucc < s i := h
  have hj : (s i).succAbove j' = j := by
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  calc
    insertVerticalSeam I s vals i j = insertVerticalSeam I s vals i ((s i).succAbove j') :=
      congr_arg (insertVerticalSeam I s vals i) hj.symm
    _ = I i j' := insertVerticalSeam_apply_succAbove I s vals i j'

/-- Columns strictly to the right of the inserted seam coordinate `s i` receive the shifted pixel
`I i ⟨j.1 - 1, _⟩` from one column to the left. -/
theorem insertVerticalSeam_apply_of_gt {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin m) α) {s : Fin n → Fin (m + 1)} (vals : Fin n → α)
    {i : Fin n} {j : Fin (m + 1)} (h : (s i).1 < j.1) :
    insertVerticalSeam I s vals i j = I i ⟨j.1 - 1, by omega⟩ := by
  let j' : Fin m := ⟨j.1 - 1, by omega⟩
  have hle : s i ≤ j'.castSucc := by
    change (s i).1 ≤ j.1 - 1
    omega
  have hj : (s i).succAbove j' = j := by
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    ext
    simp only [Fin.val_succ, j']
    omega
  calc
    insertVerticalSeam I s vals i j = insertVerticalSeam I s vals i ((s i).succAbove j') :=
      congr_arg (insertVerticalSeam I s vals i) hj.symm
    _ = I i j' := insertVerticalSeam_apply_succAbove I s vals i j'

/-- Removing a vertical seam `s` immediately after inserting `vals` along `s` recovers `I`. -/
@[simp]
theorem removeVerticalSeam_insertVerticalSeam {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin m) α) (s : Fin n → Fin (m + 1)) (vals : Fin n → α) :
    removeVerticalSeam (insertVerticalSeam I s vals) s = I := by
  ext i j
  simp

/-- Reinserting the original seam values `fun i ↦ I i (s i)` along `s` after removing `s` restores
the `n × (m + 1)` image `I`. -/
@[simp]
theorem insertVerticalSeam_removeVerticalSeam {n m : ℕ} {α : Type*}
    (I : Matrix (Fin n) (Fin (m + 1)) α) (s : Fin n → Fin (m + 1)) :
    insertVerticalSeam (removeVerticalSeam I s) s (fun i ↦ I i (s i)) = I := by
  ext i j
  rcases Fin.eq_self_or_eq_succAbove (s i) j with rfl | ⟨k, rfl⟩
  · simp
  · simp

/-- Row-sum conservation under vertical seam insertion: summing row `i` of
`insertVerticalSeam I s vals` equals `vals i` plus the row sum of `I`. -/
theorem sum_insertVerticalSeam_row {n m : ℕ} {R : Type*} [AddCommMonoid R]
    (I : Matrix (Fin n) (Fin m) R) (s : Fin n → Fin (m + 1)) (vals : Fin n → R) (i : Fin n) :
    ∑ j : Fin (m + 1), insertVerticalSeam I s vals i j = vals i + ∑ j : Fin m, I i j := by
  rw [Fin.sum_univ_succAbove (fun j ↦ insertVerticalSeam I s vals i j) (s i)]
  simp

/-- Enlarges an `n × m` image `I` to `n × (m + 1)` along `s : Fin n → Fin m` by inserting at
`(s i).castSucc` in each row `i` the average
`(1 / 2 : ℝ) • (I i (Fin.clampPred (s i)) + I i (Fin.clampSucc (s i)))` of its clamped left and
right neighbors. -/
noncomputable def insertAvgVerticalSeam {n m : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (I : Matrix (Fin n) (Fin m) V) (s : Fin n → Fin m) :
    Matrix (Fin n) (Fin (m + 1)) V :=
  insertVerticalSeam I (fun i ↦ (s i).castSucc)
    (fun i ↦ (1 / 2 : ℝ) • (I i (Fin.clampPred (s i)) + I i (Fin.clampSucc (s i))))

/-- Definitional unfolding of `Matrix.insertAvgVerticalSeam`. -/
theorem insertAvgVerticalSeam_def {n m : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (I : Matrix (Fin n) (Fin m) V) (s : Fin n → Fin m) :
    insertAvgVerticalSeam I s =
      insertVerticalSeam I (fun i ↦ (s i).castSucc)
        (fun i ↦ (1 / 2 : ℝ) • (I i (Fin.clampPred (s i)) + I i (Fin.clampSucc (s i)))) :=
  rfl

@[simp]
theorem removeVerticalSeam_insertAvgVerticalSeam {n m : ℕ} {V : Type*}
    [AddCommMonoid V] [Module ℝ V] (I : Matrix (Fin n) (Fin m) V) (s : Fin n → Fin m) :
    removeVerticalSeam (insertAvgVerticalSeam I s) (fun i ↦ (s i).castSucc) = I := by
  rw [insertAvgVerticalSeam_def, removeVerticalSeam_insertVerticalSeam]

/-- Neighbor-averaged vertical seam insertion maps any spatially constant `n × m` image to the
constant `n × (m + 1)` image with the same pixel value. -/
@[simp]
theorem insertAvgVerticalSeam_const {n m : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (c : V) (s : Fin n → Fin m) :
    insertAvgVerticalSeam (Matrix.of fun (_ : Fin n) (_ : Fin m) ↦ c) s =
      Matrix.of fun (_ : Fin n) (_ : Fin (m + 1)) ↦ c := by
  have havg : (1 / 2 : ℝ) • (c + c) = c := by
    have htwo : c + c = (2 : ℝ) • c := by
      calc
        c + c = (1 : ℝ) • c + (1 : ℝ) • c := by rw [one_smul]
        _ = ((1 : ℝ) + 1) • c := (add_smul 1 1 c).symm
        _ = (2 : ℝ) • c := by norm_num
    rw [htwo, smul_smul]
    norm_num
  ext i j
  rw [insertAvgVerticalSeam_def]
  rcases Fin.eq_self_or_eq_succAbove ((s i).castSucc) j with rfl | ⟨k, rfl⟩
  · simpa using havg
  · simp

end SeamInsertion

/-! ### 4. Mask Update Under Object-Removal Seam Carving -/

section MaskUpdate

/-- Updates a finite object-removal pixel mask `mask : Finset (Fin n × Fin (m + 1))` upon removing
a vertical seam `s : Fin n → Fin (m + 1)`, retaining those coordinates `(i, j)` in the retargeted
`n × m` grid whose pre-removal pixel `(i, (s i).succAbove j)` belonged to `mask`. -/
def removeVerticalSeamFinsetMask {n m : ℕ}
    (mask : Finset (Fin n × Fin (m + 1))) (s : Fin n → Fin (m + 1)) :
    Finset (Fin n × Fin m) :=
  Finset.univ.filter fun p ↦ (p.1, (s p.1).succAbove p.2) ∈ mask

/-- Definitional unfolding of `Matrix.removeVerticalSeamFinsetMask`. -/
theorem removeVerticalSeamFinsetMask_def {n m : ℕ}
    (mask : Finset (Fin n × Fin (m + 1))) (s : Fin n → Fin (m + 1)) :
    removeVerticalSeamFinsetMask mask s =
      Finset.univ.filter fun p ↦ (p.1, (s p.1).succAbove p.2) ∈ mask :=
  rfl

@[simp, grind =]
theorem mem_removeVerticalSeamFinsetMask_iff {n m : ℕ}
    {mask : Finset (Fin n × Fin (m + 1))} {s : Fin n → Fin (m + 1)} {p : Fin n × Fin m} :
    p ∈ removeVerticalSeamFinsetMask mask s ↔ (p.1, (s p.1).succAbove p.2) ∈ mask := by
  simp [removeVerticalSeamFinsetMask]

@[simp]
theorem removeVerticalSeamFinsetMask_empty {n m : ℕ} (s : Fin n → Fin (m + 1)) :
    removeVerticalSeamFinsetMask (∅ : Finset (Fin n × Fin (m + 1))) s = ∅ := by
  ext p
  simp

/-- Removing a vertical seam `s` from `maskedEnergy E (↑mask) negVal` agrees with first removing
`s` from `E` and then applying `maskedEnergy` with the updated mask
`removeVerticalSeamFinsetMask mask s`. -/
theorem maskedEnergy_removeVerticalSeam {n m : ℕ} {R : Type*}
    (E : Matrix (Fin n) (Fin (m + 1)) R) (mask : Finset (Fin n × Fin (m + 1)))
    (negVal : R) (s : Fin n → Fin (m + 1)) :
    maskedEnergy (removeVerticalSeam E s)
        (removeVerticalSeamFinsetMask mask s : Set (Fin n × Fin m)) negVal =
      removeVerticalSeam (maskedEnergy E (mask : Set (Fin n × Fin (m + 1))) negVal) s := by
  ext i j
  rw [removeVerticalSeam_apply]
  by_cases h : (i, (s i).succAbove j) ∈ mask
  · have h' : (i, j) ∈ (removeVerticalSeamFinsetMask mask s : Set (Fin n × Fin m)) := by
      simp [h]
    rw [maskedEnergy_apply_of_mem _ negVal h',
      maskedEnergy_apply_of_mem E negVal (Finset.mem_coe.mpr h)]
  · have h' : (i, j) ∉ (removeVerticalSeamFinsetMask mask s : Set (Fin n × Fin m)) := by
      simp [h]
    have hcoe : (i, (s i).succAbove j) ∉ (mask : Set (Fin n × Fin (m + 1))) :=
      Finset.mem_coe.not.mpr h
    rw [maskedEnergy_apply_of_notMem _ negVal h', maskedEnergy_apply_of_notMem E negVal hcoe,
      removeVerticalSeam_apply]

/-- Exact pixel-count balance for `Matrix.removeVerticalSeamFinsetMask`: the cardinality of the
updated mask plus the number of rows `i` where `(i, s i) ∈ mask` equals `mask.card`. -/
theorem card_removeVerticalSeamFinsetMask_add_eq {n m : ℕ}
    (mask : Finset (Fin n × Fin (m + 1))) (s : Fin n → Fin (m + 1)) :
    (removeVerticalSeamFinsetMask mask s).card +
        (Finset.univ.filter fun i : Fin n ↦ (i, s i) ∈ mask).card =
      mask.card := by
  have hoff :
      (removeVerticalSeamFinsetMask mask s).card =
        (mask.filter fun q ↦ q.2 ≠ s q.1).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, (s p.1).succAbove p.2)) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr
        ⟨mem_removeVerticalSeamFinsetMask_iff.mp hp, Fin.succAbove_ne (s p.1) p.2⟩
    · intro p₁ _ p₂ _ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      cases p₁
      cases p₂
      dsimp only at h1 h2
      subst h1
      exact Prod.ext rfl (Fin.succAbove_right_injective h2)
    · intro ⟨i, k⟩ hq
      obtain ⟨hk_mem, hk_ne⟩ := Finset.mem_filter.mp hq
      dsimp only at hk_ne
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk_ne
      exact ⟨(i, j), mem_removeVerticalSeamFinsetMask_iff.mpr hk_mem, rfl⟩
  have hon :
      (Finset.univ.filter fun i : Fin n ↦ (i, s i) ∈ mask).card =
        (mask.filter fun q ↦ q.2 = s q.1).card := by
    refine Finset.card_bij (fun i _ ↦ (i, s i)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩
    · intro i₁ _ i₂ _ heq
      exact (Prod.mk.inj heq).1
    · intro ⟨i, k⟩ hq
      obtain ⟨hk_mem, hk_eq⟩ := Finset.mem_filter.mp hq
      dsimp only at hk_eq
      subst hk_eq
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk_mem⟩, rfl⟩
  rw [hoff, hon, add_comm, Finset.card_filter_add_card_filter_not]

/-- Updating a finite mask upon removing a vertical seam never increases the number of masked
pixels. -/
theorem card_removeVerticalSeamFinsetMask_le {n m : ℕ}
    (mask : Finset (Fin n × Fin (m + 1))) (s : Fin n → Fin (m + 1)) :
    (removeVerticalSeamFinsetMask mask s).card ≤ mask.card := by
  have h := card_removeVerticalSeamFinsetMask_add_eq mask s
  omega

/-- Whenever a vertical seam `s` intersects `mask` in at least one row (`∃ i, (i, s i) ∈ mask`),
updating `mask` along `s` strictly decreases its cardinality. -/
theorem card_removeVerticalSeamFinsetMask_lt_of_exists_mem {n m : ℕ}
    {mask : Finset (Fin n × Fin (m + 1))} {s : Fin n → Fin (m + 1)}
    (h : ∃ i : Fin n, (i, s i) ∈ mask) :
    (removeVerticalSeamFinsetMask mask s).card < mask.card := by
  obtain ⟨i, hi⟩ := h
  have hpos : 0 < (Finset.univ.filter fun i' : Fin n ↦ (i', s i') ∈ mask).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hsum := card_removeVerticalSeamFinsetMask_add_eq mask s
  omega

/-- Every minimum vertical seam of `maskedEnergy E (↑mask) negVal` with nonnegative `E`,
`(i₀, j₀) ∈ mask`, and `negVal < -∑ i, E i j₀` strictly reduces the remaining masked pixel count
upon seam removal. -/
theorem card_removeVerticalSeamFinsetMask_lt_of_isMinVerticalSeam {n m : ℕ} {R : Type*}
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {E : Matrix (Fin n) (Fin (m + 1)) R} {mask : Finset (Fin n × Fin (m + 1))} {negVal : R}
    {s : Fin n → Fin (m + 1)}
    (hs : IsMinVerticalSeam (maskedEnergy E (mask : Set (Fin n × Fin (m + 1))) negVal) s)
    (hE : ∀ i j, 0 ≤ E i j) {i₀ : Fin n} {j₀ : Fin (m + 1)} (hmask : (i₀, j₀) ∈ mask)
    (hneg : negVal < -∑ i : Fin n, E i j₀) :
    (removeVerticalSeamFinsetMask mask s).card < mask.card :=
  card_removeVerticalSeamFinsetMask_lt_of_exists_mem
    (hs.exists_mem_mask_of_negVal_lt hE (Finset.mem_coe.mpr hmask) hneg)

end MaskUpdate

end Matrix

end Papers.arxiv_2410_21207
