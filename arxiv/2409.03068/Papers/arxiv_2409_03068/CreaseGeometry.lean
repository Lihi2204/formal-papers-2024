module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the 2-Dimensional Paperfolding Sequence", arXiv:2409.03068v1 (arXiv:2409.03068),
   https://arxiv.org/abs/2409.03068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03068.Prerequisites
public import PaperLib.Combinatorics.OrigamiFlatFold.Basic
public import PaperLib.Combinatorics.OrigamiFlatFold.StampGrid

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Geometric 2-Dimensional Paperfolding Crease Structures and Quadrant Coding

This module formalizes the geometric 2-dimensional paperfolding crease structures, coordinate
reflections, unit-cell crease decorations of the 4-letter coding alphabet, and the exact
correspondence between decorated substitution patterns and the upper-right quadrant of the
unfolded paper in Lean under standard Lean axioms:

1. Mountain--valley crease structures `CreasePattern L` on the Cartesian square `[0, L] × [0, L]`,
   bridged bijectively via `CreasePattern.equivMVAssignment` to `MVAssignment (StampCrease L L)` on
   the canonical grid crease carrier `OrigamiFlatFold.StampCrease`, with fast kernel-reducible
   decidable equality, finite enumeration, and crease counts `2 * 2^n * (2^n - 1)`.
2. Reflections `CreasePattern.reflectX`, `CreasePattern.reflectY`, and `CreasePattern.reflectXY`
   across the horizontal and vertical coordinate axes (reversing crease orientation via
   `OrigamiFlatFold.CreaseSign.flip`), together with involutivity, commutativity, and quadrant
   assembly equivariance.
3. The recursive 2-dimensional paperfolding crease structure `paperfoldCreases n` (`\mathcal{S}_n`)
   assembled from four reflected `2^n × 2^n` quadrants and central mountain/valley half-axes, plus
   explicit verification of `\mathcal{S}_1`, `\mathcal{S}_2`, and `\mathcal{S}_3`.
4. Unit-cell left/bottom crease decorations `leftCrease` and `bottomCrease` of `LetterB`, decorated
   `L × L` grids `DecoratedGrid L` (`decoratePattern`), extraction of the upper-right quadrant
   `upperRightQuadrant n` of `\mathcal{S}_{n+1}`, and the main correspondence theorem proving that
   decorating `tileS n` yields `upperRightQuadrant n` for all `n ≥ 1` (and `n = 0`).

## Main declarations

* `Papers.«arxiv-2409.03068».CreasePattern`,
  `Papers.«arxiv-2409.03068».CreasePattern.equivMVAssignment`
* `Papers.«arxiv-2409.03068».CreasePattern.reflectX`,
  `Papers.«arxiv-2409.03068».CreasePattern.reflectY`,
  `Papers.«arxiv-2409.03068».CreasePattern.reflectXY`
* `Papers.«arxiv-2409.03068».CreasePattern.quadAssemble`,
  `Papers.«arxiv-2409.03068».paperfoldCreases`
* `Papers.«arxiv-2409.03068».leftCrease`, `Papers.«arxiv-2409.03068».bottomCrease`,
  `Papers.«arxiv-2409.03068».DecoratedGrid`, `Papers.«arxiv-2409.03068».decoratePattern`
* `Papers.«arxiv-2409.03068».upperRightQuadrant`,
  `Papers.«arxiv-2409.03068».decoratePattern_supertile`,
  `Papers.«arxiv-2409.03068».decoratePattern_tileS_eq_upperRightQuadrant`

## Source correspondence

* Section 2 (`\label{sec:prerequisites}`, `arXiv:2409.03068v1`), lines 75--147: Figure 1
  (`\label{fig:firstpaperfold}`), reflections `\mathcal{S}_n^x`, `\mathcal{S}_n^y`,
  `\mathcal{S}_n^{xy}`, Figure 2 (`\label{fig:recdefofSn}`), and Figure 3
  (`\label{fig:firstSnFold}`, `caliS1.tex`--`caliS3.tex`).
* Section 2 (`\label{sec:prerequisites}`, `arXiv:2409.03068v1`), lines 229--250: decorations of
  `\mathcal{B}` (`decorations.tex`), Figure 5 (`\label{fig:firstSndec}`, `S1.tex`--`S3.tex`), and
  the upper-right quadrant representation of `S_n` inside `\mathcal{S}_{n+1}`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03068

open OrigamiFlatFold

/-! ### 1. Square Grid Crease Counts and `CreasePattern L` -/

/-- An `[0, L] × [0, L]` square grid has `2 * L * (L - 1)` interior unit creases in
`OrigamiFlatFold.StampCrease L L`. -/
private theorem card_stampCrease_sq (L : ℕ) :
    Fintype.card (StampCrease L L) = 2 * L * (L - 1) := by
  rw [OrigamiFlatFold.card_stampCrease, Nat.mul_comm (L - 1) L, ← Nat.two_mul, ← Nat.mul_assoc]

/-- A `2^n × 2^n` paperfolding grid has `2 * 2^n * (2^n - 1)` interior unit creases. -/
theorem card_stampCrease_two_pow (n : ℕ) :
    Fintype.card (StampCrease (2 ^ n) (2 ^ n)) = 2 * 2 ^ n * (2 ^ n - 1) :=
  card_stampCrease_sq (2 ^ n)

/-- Crease counts `0, 4, 24, 112` for the initial `2^n × 2^n` grids (`n = 0, 1, 2, 3`). -/
theorem card_stampCrease_initial :
    Fintype.card (StampCrease (2 ^ 0) (2 ^ 0)) = 0 ∧
      Fintype.card (StampCrease (2 ^ 1) (2 ^ 1)) = 4 ∧
      Fintype.card (StampCrease (2 ^ 2) (2 ^ 2)) = 24 ∧
      Fintype.card (StampCrease (2 ^ 3) (2 ^ 3)) = 112 := by
  simp only [card_stampCrease_sq]
  decide

/-- An interior mountain--valley crease pattern on the Cartesian square `[0, L] × [0, L]`,
assigning a `CreaseSign` to each vertical segment `(i.1 + 1, [j.1, j.1 + 1])` and each horizontal
segment `([i.1, i.1 + 1], j.1 + 1)`. -/
@[ext]
structure CreasePattern (L : ℕ) where
  /-- Crease sign on the interior vertical segment `x = i.1 + 1`, `y ∈ [j.1, j.1 + 1]`. -/
  vert : Fin (L - 1) → Fin L → CreaseSign
  /-- Crease sign on the interior horizontal segment `x ∈ [i.1, i.1 + 1]`, `y = j.1 + 1`. -/
  horiz : Fin L → Fin (L - 1) → CreaseSign

/-- Short-circuiting boolean equality check on columns `< j` of row `i` of a 2D crease table. -/
def CreasePattern.rowEq {m n : ℕ} (f g : Fin m → Fin n → CreaseSign) (i : Fin m) :
    (j : ℕ) → j ≤ n → Bool
  | 0, _ => true
  | j + 1, hj => (f i ⟨j, hj⟩ == g i ⟨j, hj⟩) && CreasePattern.rowEq f g i j (Nat.le_of_succ_le hj)

/-- Short-circuiting boolean equality check on rows `< i` of a 2D crease table. -/
def CreasePattern.rowsEq {m n : ℕ} (f g : Fin m → Fin n → CreaseSign) :
    (i : ℕ) → i ≤ m → Bool
  | 0, _ => true
  | i + 1, hi =>
    CreasePattern.rowEq f g ⟨i, hi⟩ n (Nat.le_refl n) &&
      CreasePattern.rowsEq f g i (Nat.le_of_succ_le hi)

private theorem CreasePattern.rowEq_self {m n : ℕ} (f : Fin m → Fin n → CreaseSign) (i : Fin m) :
    ∀ (j : ℕ) (hj : j ≤ n), CreasePattern.rowEq f f i j hj = true
  | 0, _ => rfl
  | j + 1, hj => by
    simp [CreasePattern.rowEq, CreasePattern.rowEq_self f i j (Nat.le_of_succ_le hj)]

private theorem CreasePattern.rowsEq_self {m n : ℕ} (f : Fin m → Fin n → CreaseSign) :
    ∀ (i : ℕ) (hi : i ≤ m), CreasePattern.rowsEq f f i hi = true
  | 0, _ => rfl
  | i + 1, hi => by
    simp [CreasePattern.rowsEq, CreasePattern.rowEq_self,
      CreasePattern.rowsEq_self f i (Nat.le_of_succ_le hi)]

private theorem CreasePattern.eq_of_rowEq {m n : ℕ} {f g : Fin m → Fin n → CreaseSign}
    {i : Fin m} :
    ∀ {j : ℕ} {hj : j ≤ n}, CreasePattern.rowEq f g i j hj = true →
      ∀ (c : Fin n), c.1 < j → f i c = g i c
  | 0, _, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | j + 1, hj, h, c, hc => by
    simp only [CreasePattern.rowEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
    · exact CreasePattern.eq_of_rowEq h.2 c hlt
    · have hc_eq : c = ⟨j, hj⟩ := Fin.ext heq
      exact hc_eq ▸ h.1

private theorem CreasePattern.eq_of_rowsEq {m n : ℕ} {f g : Fin m → Fin n → CreaseSign} :
    ∀ {i : ℕ} {hi : i ≤ m}, CreasePattern.rowsEq f g i hi = true →
      ∀ (r : Fin m), r.1 < i → ∀ (c : Fin n), f r c = g r c
  | 0, _, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | i + 1, hi, h, r, hr, c => by
    simp only [CreasePattern.rowsEq, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · exact CreasePattern.eq_of_rowsEq h.2 r hlt c
    · have hr_eq : r = ⟨i, hi⟩ := Fin.ext heq
      exact hr_eq ▸ CreasePattern.eq_of_rowEq h.1 c c.2

/-- Fast short-circuiting kernel-reducible `DecidableEq` instance on `CreasePattern L`. -/
instance CreasePattern.instDecidableEq {L : ℕ} : DecidableEq (CreasePattern L) :=
  fun P Q ↦
    if h : (CreasePattern.rowsEq P.vert Q.vert (L - 1) (Nat.le_refl _) &&
        CreasePattern.rowsEq P.horiz Q.horiz L (Nat.le_refl _)) = true then
      isTrue (by
        simp only [Bool.and_eq_true] at h
        exact CreasePattern.ext
          (funext fun i ↦ funext fun j ↦ CreasePattern.eq_of_rowsEq h.1 i i.2 j)
          (funext fun i ↦ funext fun j ↦ CreasePattern.eq_of_rowsEq h.2 i i.2 j))
    else
      isFalse (fun hPQ ↦ h (by
        subst hPQ
        simp [CreasePattern.rowsEq_self]))

/-- Equivalence between `CreasePattern L` and its pair of vertical and horizontal crease tables. -/
def CreasePattern.equivProd (L : ℕ) :
    CreasePattern L ≃
      (Fin (L - 1) → Fin L → CreaseSign) × (Fin L → Fin (L - 1) → CreaseSign) where
  toFun P := (P.vert, P.horiz)
  invFun p := ⟨p.1, p.2⟩
  left_inv P := by cases P; rfl
  right_inv p := by cases p; rfl

/-- Equivalence between Cartesian `CreasePattern L` and `MVAssignment (StampCrease L L)` on the
canonical `L × L` stamp-grid crease carrier, identifying top-down row-column `(r, c)` with the
Cartesian unit cell `[c, c + 1] × [L - 1 - r, L - r]`. -/
def CreasePattern.equivMVAssignment (L : ℕ) :
    CreasePattern L ≃ MVAssignment (StampCrease L L) where
  toFun P
    | .horiz r c => P.horiz c ⟨L - 2 - r.1, by have := r.2; omega⟩
    | .vert r c => P.vert c ⟨L - 1 - r.1, by have := r.2; omega⟩
  invFun f :=
    { vert := fun i j ↦ f (.vert ⟨L - 1 - j.1, by have := j.2; omega⟩ i)
      horiz := fun i j ↦ f (.horiz ⟨L - 2 - j.1, by have := j.2; omega⟩ i) }
  left_inv P := by
    ext i j
    · exact congr_arg (P.vert i) (Fin.ext (by dsimp only; have := j.2; omega))
    · exact congr_arg (P.horiz i) (Fin.ext (by dsimp only; have := j.2; omega))
  right_inv f := by
    funext e
    cases e with
    | horiz r c =>
      exact congr_arg f
        (congr_arg (fun r' ↦ StampCrease.horiz r' c) (Fin.ext (by dsimp only; have := r.2; omega)))
    | vert r c =>
      exact congr_arg f
        (congr_arg (fun r' ↦ StampCrease.vert r' c) (Fin.ext (by dsimp only; have := r.2; omega)))

/-- Evaluation of `CreasePattern.equivMVAssignment` on a horizontal stamp-grid crease. -/
@[simp]
theorem CreasePattern.equivMVAssignment_horiz {L : ℕ} (P : CreasePattern L)
    (r : Fin (L - 1)) (c : Fin L) :
    CreasePattern.equivMVAssignment L P (.horiz r c) =
      P.horiz c ⟨L - 2 - r.1, by have := r.2; omega⟩ := rfl

/-- Evaluation of `CreasePattern.equivMVAssignment` on a vertical stamp-grid crease. -/
@[simp]
theorem CreasePattern.equivMVAssignment_vert {L : ℕ} (P : CreasePattern L)
    (r : Fin L) (c : Fin (L - 1)) :
    CreasePattern.equivMVAssignment L P (.vert r c) =
      P.vert c ⟨L - 1 - r.1, by have := r.2; omega⟩ := rfl

/-- Finite enumeration instance on `CreasePattern L`. -/
instance CreasePattern.instFintype {L : ℕ} : Fintype (CreasePattern L) :=
  Fintype.ofEquiv _ (CreasePattern.equivProd L).symm

/-- Default crease pattern on `[0, L] × [0, L]` with valley creases on all interior segments. -/
instance CreasePattern.instInhabited {L : ℕ} : Inhabited (CreasePattern L) :=
  ⟨⟨fun _ _ ↦ .valley, fun _ _ ↦ .valley⟩⟩

/-- Total number of interior crease patterns on `[0, L] × [0, L]` is `2 ^ (2 * L * (L - 1))`. -/
@[simp]
theorem card_creasePattern (L : ℕ) :
    Fintype.card (CreasePattern L) = 2 ^ (2 * L * (L - 1)) := by
  rw [Fintype.card_congr (CreasePattern.equivMVAssignment L), Fintype.card_fun,
    CreaseSign.card_eq_two, card_stampCrease_sq]

/-- The unique unfolded crease pattern on the unit square `[0, 1] × [0, 1]` with zero interior
creases. -/
def CreasePattern.empty : CreasePattern 1 where
  vert i := Fin.elim0 i
  horiz _ j := Fin.elim0 j

/-- On `[0, 1] × [0, 1]`, there are no interior creases, so `CreasePattern 1` is a subsingleton. -/
instance CreasePattern.instSubsingletonOne : Subsingleton (CreasePattern 1) where
  allEq P Q := by
    ext i j
    · exact Fin.elim0 i
    · exact Fin.elim0 j

/-- `CreasePattern 1` has `CreasePattern.empty` as its unique inhabitant. -/
instance CreasePattern.instUniqueOne : Unique (CreasePattern 1) where
  default := CreasePattern.empty
  uniq _ := Subsingleton.elim _ _

/-- Casts `CreasePattern L` along `L = L'` via `Fin.cast`. -/
def CreasePattern.cast {L L' : ℕ} (h : L = L') : CreasePattern L ≃ CreasePattern L' where
  toFun P :=
    { vert := fun i j ↦ P.vert (i.cast (congr_arg (· - 1) h.symm)) (j.cast h.symm)
      horiz := fun i j ↦ P.horiz (i.cast h.symm) (j.cast (congr_arg (· - 1) h.symm)) }
  invFun Q :=
    { vert := fun i j ↦ Q.vert (i.cast (congr_arg (· - 1) h)) (j.cast h)
      horiz := fun i j ↦ Q.horiz (i.cast h) (j.cast (congr_arg (· - 1) h)) }
  left_inv P := by ext i j <;> rfl
  right_inv Q := by ext i j <;> rfl

/-- Vertical crease lookup on `CreasePattern.cast`. -/
@[simp, grind =]
theorem CreasePattern.cast_vert {L L' : ℕ} (h : L = L') (P : CreasePattern L)
    (i : Fin (L' - 1)) (j : Fin L') :
    (P.cast h).vert i j = P.vert (i.cast (congr_arg (· - 1) h.symm)) (j.cast h.symm) := rfl

/-- Horizontal crease lookup on `CreasePattern.cast`. -/
@[simp, grind =]
theorem CreasePattern.cast_horiz {L L' : ℕ} (h : L = L') (P : CreasePattern L)
    (i : Fin L') (j : Fin (L' - 1)) :
    (P.cast h).horiz i j = P.horiz (i.cast h.symm) (j.cast (congr_arg (· - 1) h.symm)) := rfl

/-! ### 2. Coordinate Reflections `reflectX`, `reflectY`, and `reflectXY` -/

/-- Reflection `\mathcal{S}^x` of a crease pattern across the horizontal axis (`y ↔ L - y`),
reversing all mountain and valley orientations via `CreaseSign.flip`. -/
def CreasePattern.reflectX {L : ℕ} (P : CreasePattern L) : CreasePattern L where
  vert i j := (P.vert i ⟨L - 1 - j.1, by have := j.2; omega⟩).flip
  horiz i j := (P.horiz i ⟨L - 2 - j.1, by have := j.2; omega⟩).flip

/-- Vertical crease formula for `CreasePattern.reflectX`. -/
@[simp, grind =]
theorem CreasePattern.reflectX_vert {L : ℕ} (P : CreasePattern L)
    (i : Fin (L - 1)) (j : Fin L) :
    P.reflectX.vert i j = (P.vert i ⟨L - 1 - j.1, by have := j.2; omega⟩).flip := rfl

/-- Horizontal crease formula for `CreasePattern.reflectX`. -/
@[simp, grind =]
theorem CreasePattern.reflectX_horiz {L : ℕ} (P : CreasePattern L)
    (i : Fin L) (j : Fin (L - 1)) :
    P.reflectX.horiz i j = (P.horiz i ⟨L - 2 - j.1, by have := j.2; omega⟩).flip := rfl

/-- Reflection `\mathcal{S}^y` of a crease pattern across the vertical axis (`x ↔ L - x`),
reversing all mountain and valley orientations via `CreaseSign.flip`. -/
def CreasePattern.reflectY {L : ℕ} (P : CreasePattern L) : CreasePattern L where
  vert i j := (P.vert ⟨L - 2 - i.1, by have := i.2; omega⟩ j).flip
  horiz i j := (P.horiz ⟨L - 1 - i.1, by have := i.2; omega⟩ j).flip

/-- Vertical crease formula for `CreasePattern.reflectY`. -/
@[simp, grind =]
theorem CreasePattern.reflectY_vert {L : ℕ} (P : CreasePattern L)
    (i : Fin (L - 1)) (j : Fin L) :
    P.reflectY.vert i j = (P.vert ⟨L - 2 - i.1, by have := i.2; omega⟩ j).flip := rfl

/-- Horizontal crease formula for `CreasePattern.reflectY`. -/
@[simp, grind =]
theorem CreasePattern.reflectY_horiz {L : ℕ} (P : CreasePattern L)
    (i : Fin L) (j : Fin (L - 1)) :
    P.reflectY.horiz i j = (P.horiz ⟨L - 1 - i.1, by have := i.2; omega⟩ j).flip := rfl

/-- Combined reflection `\mathcal{S}^{xy} := (\mathcal{S}^x)^y` across both axes (`180°` point
inversion `(x, y) ↔ (L - x, L - y)`), flipping signs twice and thus preserving crease signs. -/
def CreasePattern.reflectXY {L : ℕ} (P : CreasePattern L) : CreasePattern L where
  vert i j := P.vert ⟨L - 2 - i.1, by have := i.2; omega⟩ ⟨L - 1 - j.1, by have := j.2; omega⟩
  horiz i j := P.horiz ⟨L - 1 - i.1, by have := i.2; omega⟩ ⟨L - 2 - j.1, by have := j.2; omega⟩

/-- Vertical crease formula for `CreasePattern.reflectXY`. -/
@[simp, grind =]
theorem CreasePattern.reflectXY_vert {L : ℕ} (P : CreasePattern L)
    (i : Fin (L - 1)) (j : Fin L) :
    P.reflectXY.vert i j =
      P.vert ⟨L - 2 - i.1, by have := i.2; omega⟩ ⟨L - 1 - j.1, by have := j.2; omega⟩ := rfl

/-- Horizontal crease formula for `CreasePattern.reflectXY`. -/
@[simp, grind =]
theorem CreasePattern.reflectXY_horiz {L : ℕ} (P : CreasePattern L)
    (i : Fin L) (j : Fin (L - 1)) :
    P.reflectXY.horiz i j =
      P.horiz ⟨L - 1 - i.1, by have := i.2; omega⟩ ⟨L - 2 - j.1, by have := j.2; omega⟩ := rfl

/-- Reflecting twice across the horizontal axis returns the original crease pattern. -/
@[simp]
theorem CreasePattern.reflectX_reflectX {L : ℕ} (P : CreasePattern L) :
    P.reflectX.reflectX = P := by
  ext i j
  · simp only [reflectX_vert, CreaseSign.flip_flip]
    congr 1
    exact Fin.ext (by dsimp only; have := j.2; omega)
  · simp only [reflectX_horiz, CreaseSign.flip_flip]
    congr 1
    exact Fin.ext (by dsimp only; have := j.2; omega)

/-- Reflecting twice across the vertical axis returns the original crease pattern. -/
@[simp]
theorem CreasePattern.reflectY_reflectY {L : ℕ} (P : CreasePattern L) :
    P.reflectY.reflectY = P := by
  ext i j
  · simp only [reflectY_vert, CreaseSign.flip_flip]
    exact congr_fun (congr_arg P.vert (Fin.ext (by dsimp only; have := i.2; omega))) j
  · simp only [reflectY_horiz, CreaseSign.flip_flip]
    exact congr_fun (congr_arg P.horiz (Fin.ext (by dsimp only; have := i.2; omega))) j

/-- Reflecting across `x` and then `y` equals `reflectXY`. -/
@[simp]
theorem CreasePattern.reflectY_reflectX_eq_reflectXY {L : ℕ} (P : CreasePattern L) :
    P.reflectX.reflectY = P.reflectXY := by
  ext i j <;> simp

/-- Reflecting across `y` and then `x` equals `reflectXY`. -/
@[simp]
theorem CreasePattern.reflectX_reflectY_eq_reflectXY {L : ℕ} (P : CreasePattern L) :
    P.reflectY.reflectX = P.reflectXY := by
  ext i j <;> simp

/-- Horizontal and vertical reflections commute on `CreasePattern L`. -/
theorem CreasePattern.reflectX_reflectY_comm {L : ℕ} (P : CreasePattern L) :
    P.reflectY.reflectX = P.reflectX.reflectY := by
  rw [reflectX_reflectY_eq_reflectXY, reflectY_reflectX_eq_reflectXY]

/-- Reflecting twice via `reflectXY` returns the original crease pattern. -/
@[simp]
theorem CreasePattern.reflectXY_reflectXY {L : ℕ} (P : CreasePattern L) :
    P.reflectXY.reflectXY = P := by
  rw [← reflectY_reflectX_eq_reflectXY, ← reflectX_reflectY_eq_reflectXY,
    reflectX_reflectX, reflectY_reflectY]

/-- Composing `reflectXY` with `reflectX` yields `reflectY`. -/
@[simp]
theorem CreasePattern.reflectX_reflectXY {L : ℕ} (P : CreasePattern L) :
    P.reflectXY.reflectX = P.reflectY := by
  rw [← reflectX_reflectY_eq_reflectXY, reflectX_reflectX]

/-- Composing `reflectXY` with `reflectY` yields `reflectX`. -/
@[simp]
theorem CreasePattern.reflectY_reflectXY {L : ℕ} (P : CreasePattern L) :
    P.reflectXY.reflectY = P.reflectX := by
  rw [← reflectY_reflectX_eq_reflectXY, reflectY_reflectY]

/-- Composing `reflectX` with `reflectXY` yields `reflectY`. -/
@[simp]
theorem CreasePattern.reflectXY_reflectX {L : ℕ} (P : CreasePattern L) :
    P.reflectX.reflectXY = P.reflectY := by
  rw [← reflectY_reflectX_eq_reflectXY, reflectX_reflectX]

/-- Composing `reflectY` with `reflectXY` yields `reflectX`. -/
@[simp]
theorem CreasePattern.reflectXY_reflectY {L : ℕ} (P : CreasePattern L) :
    P.reflectY.reflectXY = P.reflectX := by
  rw [← reflectX_reflectY_eq_reflectXY, reflectY_reflectY]

/-- Dimension casting commutes with `reflectX`. -/
@[simp]
theorem CreasePattern.reflectX_cast {L L' : ℕ} (h : L = L') (P : CreasePattern L) :
    (P.cast h).reflectX = P.reflectX.cast h := by
  subst h; rfl

/-- Dimension casting commutes with `reflectY`. -/
@[simp]
theorem CreasePattern.reflectY_cast {L L' : ℕ} (h : L = L') (P : CreasePattern L) :
    (P.cast h).reflectY = P.reflectY.cast h := by
  subst h; rfl

/-- Dimension casting commutes with `reflectXY`. -/
@[simp]
theorem CreasePattern.reflectXY_cast {L L' : ℕ} (h : L = L') (P : CreasePattern L) :
    (P.cast h).reflectXY = P.reflectXY.cast h := by
  subst h; rfl

/-! ### 3. Quadrant Assembly and Recursive Paperfolding Creases `\mathcal{S}_n` -/

/-- Assembles four `L × L` quadrant crease patterns (`ul`, `ur`, `ll`, `lr`) together with the
central vertical axis (`x = L`, split into `vBot` on `[0, L)` and `vTop` on `[L, 2L)`) and central
horizontal axis (`y = L`, split into `hLeft` on `[0, L)` and `hRight` on `[L, 2L)`) into a
`CreasePattern (2 * L)`. -/
def CreasePattern.quadAssemble {L : ℕ}
    (ul ur ll lr : CreasePattern L)
    (vBot vTop hLeft hRight : Fin L → CreaseSign) : CreasePattern (2 * L) where
  vert i j :=
    if hi : i.1 + 1 < L then
      if hj : j.1 < L then
        ll.vert ⟨i.1, by omega⟩ ⟨j.1, hj⟩
      else
        ul.vert ⟨i.1, by omega⟩ ⟨j.1 - L, by have := j.2; omega⟩
    else if hi_eq : i.1 + 1 = L then
      if hj : j.1 < L then
        vBot ⟨j.1, hj⟩
      else
        vTop ⟨j.1 - L, by have := j.2; omega⟩
    else
      if hj : j.1 < L then
        lr.vert ⟨i.1 - L, by have := i.2; omega⟩ ⟨j.1, hj⟩
      else
        ur.vert ⟨i.1 - L, by have := i.2; omega⟩ ⟨j.1 - L, by have := j.2; omega⟩
  horiz i j :=
    if hj : j.1 + 1 < L then
      if hi : i.1 < L then
        ll.horiz ⟨i.1, hi⟩ ⟨j.1, by omega⟩
      else
        lr.horiz ⟨i.1 - L, by have := i.2; omega⟩ ⟨j.1, by omega⟩
    else if hj_eq : j.1 + 1 = L then
      if hi : i.1 < L then
        hLeft ⟨i.1, hi⟩
      else
        hRight ⟨i.1 - L, by have := i.2; omega⟩
    else
      if hi : i.1 < L then
        ul.horiz ⟨i.1, hi⟩ ⟨j.1 - L, by have := j.2; omega⟩
      else
        ur.horiz ⟨i.1 - L, by have := i.2; omega⟩ ⟨j.1 - L, by have := j.2; omega⟩

/-- Action of `reflectX` on a quadrant-assembled `CreasePattern (2 * L)`. -/
theorem CreasePattern.reflectX_quadAssemble {L : ℕ}
    (ul ur ll lr : CreasePattern L)
    (vBot vTop hLeft hRight : Fin L → CreaseSign) :
    (quadAssemble ul ur ll lr vBot vTop hLeft hRight).reflectX =
      quadAssemble ll.reflectX lr.reflectX ul.reflectX ur.reflectX
        (fun j ↦ (vTop ⟨L - 1 - j.1, by have := j.2; omega⟩).flip)
        (fun j ↦ (vBot ⟨L - 1 - j.1, by have := j.2; omega⟩).flip)
        (fun i ↦ (hLeft i).flip)
        (fun i ↦ (hRight i).flip) := by
  ext i j
  · simp only [reflectX_vert, quadAssemble]
    by_cases hi : i.1 + 1 < L
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j.1 < L
      · have hj' : ¬ (2 * L - 1 - j.1 < L) := by omega
        simp only [hj, hj', ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp only; omega)
      · have hj' : 2 * L - 1 - j.1 < L := by have := j.2; omega
        simp only [hj, hj', ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp only; omega)
    · simp only [hi, ↓reduceDIte]
      by_cases hi_eq : i.1 + 1 = L
      · simp only [hi_eq, ↓reduceDIte]
        by_cases hj : j.1 < L
        · have hj' : ¬ (2 * L - 1 - j.1 < L) := by omega
          simp only [hj, hj', ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)
        · have hj' : 2 * L - 1 - j.1 < L := by have := j.2; omega
          simp only [hj, hj', ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)
      · simp only [hi_eq, ↓reduceDIte]
        by_cases hj : j.1 < L
        · have hj' : ¬ (2 * L - 1 - j.1 < L) := by omega
          simp only [hj, hj', ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)
        · have hj' : 2 * L - 1 - j.1 < L := by have := j.2; omega
          simp only [hj, hj', ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)
  · simp only [reflectX_horiz, quadAssemble]
    by_cases hj : j.1 + 1 < L
    · have hj1 : ¬ (2 * L - 2 - j.1 + 1 < L) := by omega
      have hj2 : ¬ (2 * L - 2 - j.1 + 1 = L) := by omega
      simp only [hj, hj1, hj2, ↓reduceDIte]
      by_cases hi : i.1 < L
      · simp only [hi, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp only; omega)
      · simp only [hi, ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp only; omega)
    · simp only [hj, ↓reduceDIte]
      by_cases hj_eq : j.1 + 1 = L
      · have hj1 : ¬ (2 * L - 2 - j.1 + 1 < L) := by omega
        have hj2 : 2 * L - 2 - j.1 + 1 = L := by omega
        simp only [hj1, ↓reduceDIte]
        simp only [hj_eq, hj2, ↓reduceDIte]
        split_ifs <;> rfl
      · have hj1 : 2 * L - 2 - j.1 + 1 < L := by have := j.2; omega
        simp only [hj_eq, hj1, ↓reduceDIte]
        by_cases hi : i.1 < L
        · simp only [hi, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)
        · simp only [hi, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)

/-- Action of `reflectY` on a quadrant-assembled `CreasePattern (2 * L)`. -/
theorem CreasePattern.reflectY_quadAssemble {L : ℕ}
    (ul ur ll lr : CreasePattern L)
    (vBot vTop hLeft hRight : Fin L → CreaseSign) :
    (quadAssemble ul ur ll lr vBot vTop hLeft hRight).reflectY =
      quadAssemble ur.reflectY ul.reflectY lr.reflectY ll.reflectY
        (fun j ↦ (vBot j).flip)
        (fun j ↦ (vTop j).flip)
        (fun i ↦ (hRight ⟨L - 1 - i.1, by have := i.2; omega⟩).flip)
        (fun i ↦ (hLeft ⟨L - 1 - i.1, by have := i.2; omega⟩).flip) := by
  ext i j
  · simp only [reflectY_vert, quadAssemble]
    by_cases hi : i.1 + 1 < L
    · have hi1 : ¬ (2 * L - 2 - i.1 + 1 < L) := by omega
      have hi2 : ¬ (2 * L - 2 - i.1 + 1 = L) := by omega
      simp only [hi, hi1, hi2, ↓reduceDIte]
      by_cases hj : j.1 < L
      · simp only [hj, ↓reduceDIte]
        exact congr_arg CreaseSign.flip
          (congr_fun (congr_arg lr.vert (Fin.ext (by dsimp only; omega))) _)
      · simp only [hj, ↓reduceDIte]
        exact congr_arg CreaseSign.flip
          (congr_fun (congr_arg ur.vert (Fin.ext (by dsimp only; omega))) _)
    · simp only [hi, ↓reduceDIte]
      by_cases hi_eq : i.1 + 1 = L
      · have hi1 : ¬ (2 * L - 2 - i.1 + 1 < L) := by omega
        have hi2 : 2 * L - 2 - i.1 + 1 = L := by omega
        simp only [hi1, ↓reduceDIte]
        simp only [hi_eq, hi2, ↓reduceDIte]
        split_ifs <;> rfl
      · have hi1 : 2 * L - 2 - i.1 + 1 < L := by have := i.2; omega
        simp only [hi_eq, hi1, ↓reduceDIte]
        by_cases hj : j.1 < L
        · simp only [hj, ↓reduceDIte]
          exact congr_arg CreaseSign.flip
            (congr_fun (congr_arg ll.vert (Fin.ext (by dsimp only; omega))) _)
        · simp only [hj, ↓reduceDIte]
          exact congr_arg CreaseSign.flip
            (congr_fun (congr_arg ul.vert (Fin.ext (by dsimp only; omega))) _)
  · simp only [reflectY_horiz, quadAssemble]
    by_cases hj : j.1 + 1 < L
    · simp only [hj, ↓reduceDIte]
      by_cases hi : i.1 < L
      · have hi' : ¬ (2 * L - 1 - i.1 < L) := by omega
        simp only [hi, hi', ↓reduceDIte]
        exact congr_arg CreaseSign.flip
          (congr_fun (congr_arg lr.horiz (Fin.ext (by dsimp only; omega))) _)
      · have hi' : 2 * L - 1 - i.1 < L := by have := i.2; omega
        simp only [hi, hi', ↓reduceDIte]
        exact congr_arg CreaseSign.flip
          (congr_fun (congr_arg ll.horiz (Fin.ext (by dsimp only; omega))) _)
    · simp only [hj, ↓reduceDIte]
      by_cases hj_eq : j.1 + 1 = L
      · simp only [hj_eq, ↓reduceDIte]
        by_cases hi : i.1 < L
        · have hi' : ¬ (2 * L - 1 - i.1 < L) := by omega
          simp only [hi, hi', ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)
        · have hi' : 2 * L - 1 - i.1 < L := by have := i.2; omega
          simp only [hi, hi', ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)
      · simp only [hj_eq, ↓reduceDIte]
        by_cases hi : i.1 < L
        · have hi' : ¬ (2 * L - 1 - i.1 < L) := by omega
          simp only [hi, hi', ↓reduceDIte]
          exact congr_arg CreaseSign.flip
            (congr_fun (congr_arg ur.horiz (Fin.ext (by dsimp only; omega))) _)
        · have hi' : 2 * L - 1 - i.1 < L := by have := i.2; omega
          simp only [hi, hi', ↓reduceDIte]
          exact congr_arg CreaseSign.flip
            (congr_fun (congr_arg ul.horiz (Fin.ext (by dsimp only; omega))) _)

/-- Action of `reflectXY` on a quadrant-assembled `CreasePattern (2 * L)`. -/
theorem CreasePattern.reflectXY_quadAssemble {L : ℕ}
    (ul ur ll lr : CreasePattern L)
    (vBot vTop hLeft hRight : Fin L → CreaseSign) :
    (quadAssemble ul ur ll lr vBot vTop hLeft hRight).reflectXY =
      quadAssemble lr.reflectXY ll.reflectXY ur.reflectXY ul.reflectXY
        (fun j ↦ vTop ⟨L - 1 - j.1, by have := j.2; omega⟩)
        (fun j ↦ vBot ⟨L - 1 - j.1, by have := j.2; omega⟩)
        (fun i ↦ hRight ⟨L - 1 - i.1, by have := i.2; omega⟩)
        (fun i ↦ hLeft ⟨L - 1 - i.1, by have := i.2; omega⟩) := by
  rw [← reflectY_reflectX_eq_reflectXY, reflectX_quadAssemble, reflectY_quadAssemble]
  simp only [reflectY_reflectX_eq_reflectXY, CreaseSign.flip_flip]

/-- The recursive 2-dimensional paperfolding crease structure `\mathcal{S}_n` on `[0, 2^n]^2`,
starting from the unfolded square `\mathcal{S}_0` and assembling `\mathcal{S}_{n+1}` from four
reflected quadrants together with a mountain fold along the negative `x`-axis and valley folds
along the remaining three central half-axes. -/
def paperfoldCreases : (n : ℕ) → CreasePattern (2 ^ n)
  | 0 => CreasePattern.empty
  | n + 1 =>
    let S := paperfoldCreases n
    (CreasePattern.quadAssemble
      S.reflectY S S.reflectXY S.reflectX
      (fun _ ↦ .valley) (fun _ ↦ .valley)
      (fun _ ↦ .mountain) (fun _ ↦ .valley)).cast
      ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm)

/-- Base case `\mathcal{S}_0 = CreasePattern.empty`. -/
@[simp]
theorem paperfoldCreases_zero : paperfoldCreases 0 = CreasePattern.empty := rfl

/-- Recursive quadrant-assembly unfolding of `paperfoldCreases (n + 1)`. -/
theorem paperfoldCreases_succ (n : ℕ) :
    paperfoldCreases (n + 1) =
      (CreasePattern.quadAssemble
        (paperfoldCreases n).reflectY (paperfoldCreases n)
        (paperfoldCreases n).reflectXY (paperfoldCreases n).reflectX
        (fun _ ↦ .valley) (fun _ ↦ .valley)
        (fun _ ↦ .mountain) (fun _ ↦ .valley)).cast
        ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm) := rfl

/-! ### 4. Explicit Verification of `\mathcal{S}_1`, `\mathcal{S}_2`, and `\mathcal{S}_3` -/

/-- Helper constructing a length-2 lookup on `Fin 2`. -/
def mkVec2 {α : Type*} (a0 a1 : α) : Fin 2 → α
  | ⟨0, _⟩ => a0 | ⟨_, _⟩ => a1

/-- Helper constructing a length-3 lookup on `Fin 3`. -/
def mkVec3 {α : Type*} (a0 a1 a2 : α) : Fin 3 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨_, _⟩ => a2

/-- Helper constructing a length-7 lookup on `Fin 7`. -/
def mkVec7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 : α) : Fin 7 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨_, _⟩ => a6

/-- Explicit crease table for `\mathcal{S}_1` on `[0, 2] × [0, 2]`. -/
def caliS1Pattern : CreasePattern 2 where
  vert _ := mkVec2 .valley .valley
  horiz i _ := mkVec2 .mountain .valley i

/-- Explicit crease table for `\mathcal{S}_2` on `[0, 4] × [0, 4]`. -/
def caliS2Pattern : CreasePattern 4 where
  vert := mkVec3
    (mkVec4 .valley .valley .mountain .mountain)
    (mkVec4 .valley .valley .valley .valley)
    (mkVec4 .mountain .mountain .valley .valley)
  horiz i j :=
    mkVec3
      (mkVec4 .valley .mountain .valley .mountain)
      (mkVec4 .mountain .mountain .valley .valley)
      (mkVec4 .mountain .valley .mountain .valley)
      j i

/-- Explicit crease table for `\mathcal{S}_3` on `[0, 8] × [0, 8]`. -/
def caliS3Pattern : CreasePattern 8 where
  vert := mkVec7
    (mkVec8 .valley .valley .mountain .mountain .valley .valley .mountain .mountain)
    (mkVec8 .valley .valley .valley .valley .mountain .mountain .mountain .mountain)
    (mkVec8 .mountain .mountain .valley .valley .mountain .mountain .valley .valley)
    (mkVec8 .valley .valley .valley .valley .valley .valley .valley .valley)
    (mkVec8 .valley .valley .mountain .mountain .valley .valley .mountain .mountain)
    (mkVec8 .mountain .mountain .mountain .mountain .valley .valley .valley .valley)
    (mkVec8 .mountain .mountain .valley .valley .mountain .mountain .valley .valley)
  horiz i j :=
    mkVec7
      (mkVec8 .valley .mountain .valley .mountain .valley .mountain .valley .mountain)
      (mkVec8 .valley .valley .mountain .mountain .valley .valley .mountain .mountain)
      (mkVec8 .mountain .valley .mountain .valley .mountain .valley .mountain .valley)
      (mkVec8 .mountain .mountain .mountain .mountain .valley .valley .valley .valley)
      (mkVec8 .valley .mountain .valley .mountain .valley .mountain .valley .mountain)
      (mkVec8 .mountain .mountain .valley .valley .mountain .mountain .valley .valley)
      (mkVec8 .mountain .valley .mountain .valley .mountain .valley .mountain .valley)
      j i

/-- Verification that `paperfoldCreases 1` matches `caliS1Pattern`. -/
theorem paperfoldCreases_one_eq_caliS1Pattern :
    paperfoldCreases 1 = caliS1Pattern := by decide

/-- Verification that `paperfoldCreases 2` matches `caliS2Pattern`. -/
theorem paperfoldCreases_two_eq_caliS2Pattern :
    paperfoldCreases 2 = caliS2Pattern := by decide

/-- Verification that `paperfoldCreases 3` matches `caliS3Pattern`. -/
theorem paperfoldCreases_three_eq_caliS3Pattern :
    paperfoldCreases 3 = caliS3Pattern := by decide

/-! ### 5. Decorations of `LetterB`, `DecoratedGrid`, and the Upper-Right Quadrant Theorem -/

/-- Left vertical edge crease assigned to each letter of `LetterB` on `[0, 1] × [0, 1]`. -/
def leftCrease : LetterB → CreaseSign
  | .b0 | .b1 => .mountain
  | .b2 | .b3 => .valley

/-- Bottom horizontal edge crease assigned to each letter of `LetterB` on `[0, 1] × [0, 1]`. -/
def bottomCrease : LetterB → CreaseSign
  | .b0 | .b2 => .mountain
  | .b1 | .b3 => .valley

/-- Letter `.b0` carries a mountain crease on its left vertical edge. -/
@[simp, grind =]
theorem leftCrease_b0 : leftCrease .b0 = .mountain := rfl

/-- Letter `.b1` carries a mountain crease on its left vertical edge. -/
@[simp, grind =]
theorem leftCrease_b1 : leftCrease .b1 = .mountain := rfl

/-- Letter `.b2` carries a valley crease on its left vertical edge. -/
@[simp, grind =]
theorem leftCrease_b2 : leftCrease .b2 = .valley := rfl

/-- Letter `.b3` carries a valley crease on its left vertical edge. -/
@[simp, grind =]
theorem leftCrease_b3 : leftCrease .b3 = .valley := rfl

/-- Letter `.b0` carries a mountain crease on its bottom horizontal edge. -/
@[simp, grind =]
theorem bottomCrease_b0 : bottomCrease .b0 = .mountain := rfl

/-- Letter `.b1` carries a valley crease on its bottom horizontal edge. -/
@[simp, grind =]
theorem bottomCrease_b1 : bottomCrease .b1 = .valley := rfl

/-- Letter `.b2` carries a mountain crease on its bottom horizontal edge. -/
@[simp, grind =]
theorem bottomCrease_b2 : bottomCrease .b2 = .mountain := rfl

/-- Letter `.b3` carries a valley crease on its bottom horizontal edge. -/
@[simp, grind =]
theorem bottomCrease_b3 : bottomCrease .b3 = .valley := rfl

/-- Bijection identifying `LetterB` with pairs `(leftCrease, bottomCrease)` of unit-cell creases. -/
def letterBEquivCreasePair : LetterB ≃ CreaseSign × CreaseSign where
  toFun b := (leftCrease b, bottomCrease b)
  invFun
    | (.mountain, .mountain) => .b0
    | (.mountain, .valley) => .b1
    | (.valley, .mountain) => .b2
    | (.valley, .valley) => .b3
  left_inv b := by cases b <;> rfl
  right_inv p := by rcases p with ⟨l, d⟩; cases l <;> cases d <;> rfl

/-- A crease-decorated `[0, L] × [0, L]` grid consisting of its interior `CreasePattern L` together
with its left boundary vertical creases (`x = 0`) and bottom boundary horizontal creases (`y = 0`).
-/
@[ext]
structure DecoratedGrid (L : ℕ) where
  /-- Interior vertical and horizontal creases in `(0, L) × (0, L)`. -/
  interior : CreasePattern L
  /-- Left boundary vertical creases at `x = 0`, `y ∈ [j.1, j.1 + 1]`. -/
  leftBound : Fin L → CreaseSign
  /-- Bottom boundary horizontal creases at `x ∈ [i.1, i.1 + 1]`, `y = 0`. -/
  bottomBound : Fin L → CreaseSign

/-- Short-circuiting boolean equality check on `< i` entries of a 1D crease vector. -/
def DecoratedGrid.vecEq {n : ℕ} (f g : Fin n → CreaseSign) : (i : ℕ) → i ≤ n → Bool
  | 0, _ => true
  | i + 1, hi => (f ⟨i, hi⟩ == g ⟨i, hi⟩) && DecoratedGrid.vecEq f g i (Nat.le_of_succ_le hi)

private theorem DecoratedGrid.vecEq_self {n : ℕ} (f : Fin n → CreaseSign) :
    ∀ (i : ℕ) (hi : i ≤ n), DecoratedGrid.vecEq f f i hi = true
  | 0, _ => rfl
  | i + 1, hi => by simp [DecoratedGrid.vecEq, DecoratedGrid.vecEq_self f i (Nat.le_of_succ_le hi)]

private theorem DecoratedGrid.eq_of_vecEq {n : ℕ} {f g : Fin n → CreaseSign} :
    ∀ {i : ℕ} {hi : i ≤ n}, DecoratedGrid.vecEq f g i hi = true →
      ∀ (k : Fin n), k.1 < i → f k = g k
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | i + 1, hi, h, k, hk => by
    simp only [DecoratedGrid.vecEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact DecoratedGrid.eq_of_vecEq h.2 k hlt
    · have hk_eq : k = ⟨i, hi⟩ := Fin.ext heq
      exact hk_eq ▸ h.1

/-- Fast short-circuiting kernel-reducible `DecidableEq` instance on `DecoratedGrid L`. -/
instance DecoratedGrid.instDecidableEq {L : ℕ} : DecidableEq (DecoratedGrid L) :=
  fun D E ↦
    if h : D.interior = E.interior then
      if hb : (DecoratedGrid.vecEq D.leftBound E.leftBound L (Nat.le_refl _) &&
          DecoratedGrid.vecEq D.bottomBound E.bottomBound L (Nat.le_refl _)) = true then
        isTrue (by
          simp only [Bool.and_eq_true] at hb
          exact DecoratedGrid.ext h
            (funext fun j ↦ DecoratedGrid.eq_of_vecEq hb.1 j j.2)
            (funext fun i ↦ DecoratedGrid.eq_of_vecEq hb.2 i i.2))
      else
        isFalse (fun hDE ↦ hb (by subst hDE; simp [DecoratedGrid.vecEq_self]))
    else
      isFalse (fun hDE ↦ h (congr_arg DecoratedGrid.interior hDE))

/-- Equivalence between `DecoratedGrid L` and its triple of components. -/
def DecoratedGrid.equivProd (L : ℕ) :
    DecoratedGrid L ≃ CreasePattern L × (Fin L → CreaseSign) × (Fin L → CreaseSign) where
  toFun D := (D.interior, D.leftBound, D.bottomBound)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv D := by cases D; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

/-- Finite enumeration instance on `DecoratedGrid L`. -/
instance DecoratedGrid.instFintype {L : ℕ} : Fintype (DecoratedGrid L) :=
  Fintype.ofEquiv _ (DecoratedGrid.equivProd L).symm

/-- Default `DecoratedGrid L` with valley creases everywhere. -/
instance DecoratedGrid.instInhabited {L : ℕ} : Inhabited (DecoratedGrid L) :=
  ⟨⟨default, fun _ ↦ .valley, fun _ ↦ .valley⟩⟩

/-- Casts `DecoratedGrid L` along `L = L'`. -/
def DecoratedGrid.cast {L L' : ℕ} (h : L = L') : DecoratedGrid L ≃ DecoratedGrid L' where
  toFun D :=
    { interior := D.interior.cast h
      leftBound := fun j ↦ D.leftBound (j.cast h.symm)
      bottomBound := fun i ↦ D.bottomBound (i.cast h.symm) }
  invFun E :=
    { interior := E.interior.cast h.symm
      leftBound := fun j ↦ E.leftBound (j.cast h)
      bottomBound := fun i ↦ E.bottomBound (i.cast h) }
  left_inv D := by ext <;> rfl
  right_inv E := by ext <;> rfl

/-- Decorates an `L × L` pattern (`1 ≤ L`) over `LetterB` by placing each entry `P r c` on the
Cartesian unit cell `[c, c + 1] × [L - 1 - r, L - r]` with its left and bottom edge creases. -/
def decoratePattern {L : ℕ} (hL : 1 ≤ L) (P : Pattern LetterB L L) : DecoratedGrid L where
  interior :=
    { vert := fun i j ↦
        leftCrease (P ⟨L - 1 - j.1, by have := j.2; omega⟩ ⟨i.1 + 1, by have := i.2; omega⟩)
      horiz := fun i j ↦
        bottomCrease (P ⟨L - 2 - j.1, by have := j.2; omega⟩ i) }
  leftBound j := leftCrease (P ⟨L - 1 - j.1, by have := j.2; omega⟩ ⟨0, hL⟩)
  bottomBound i := bottomCrease (P ⟨L - 1, by omega⟩ i)

/-- Equivalence between `Pattern LetterB L L` and `DecoratedGrid L` for `1 ≤ L`, showing that
unit-cell crease decoration uniquely encodes every `L × L` pattern over `LetterB`. -/
def decoratePatternEquiv {L : ℕ} (hL : 1 ≤ L) : Pattern LetterB L L ≃ DecoratedGrid L where
  toFun := decoratePattern hL
  invFun D :=
    { entry := fun r c ↦
        let l :=
          if hc : c.1 = 0 then
            D.leftBound ⟨L - 1 - r.1, by have := r.2; omega⟩
          else
            D.interior.vert ⟨c.1 - 1, by have := c.2; omega⟩
              ⟨L - 1 - r.1, by have := r.2; omega⟩
        let b :=
          if hr : r.1 = L - 1 then
            D.bottomBound c
          else
            D.interior.horiz c ⟨L - 2 - r.1, by have := r.2; omega⟩
        letterBEquivCreasePair.symm (l, b) }
  left_inv P := by
    ext r c
    simp only [decoratePattern]
    have hl :
        (if hc : c.1 = 0 then
          leftCrease (P ⟨L - 1 - (L - 1 - r.1), by have := r.2; omega⟩ ⟨0, hL⟩)
        else
          leftCrease (P ⟨L - 1 - (L - 1 - r.1), by have := r.2; omega⟩
            ⟨c.1 - 1 + 1, by have := c.2; omega⟩)) = leftCrease (P r c) := by
      split_ifs with hc
      · congr 2 <;> exact Fin.ext (by dsimp only; have := r.2; omega)
      · congr 2 <;> exact Fin.ext (by dsimp only; have := r.2; have := c.2; omega)
    have hb :
        (if hr : r.1 = L - 1 then
          bottomCrease (P ⟨L - 1, by omega⟩ c)
        else
          bottomCrease (P ⟨L - 2 - (L - 2 - r.1), by have := r.2; omega⟩ c)) =
          bottomCrease (P r c) := by
      split_ifs with hr
      · congr 2; exact Fin.ext (by dsimp only; omega)
      · congr 2; exact Fin.ext (by dsimp only; have := r.2; omega)
    rw [hl, hb]
    exact letterBEquivCreasePair.symm_apply_apply (P r c)
  right_inv D := by
    have hfst : ∀ l b : CreaseSign, leftCrease (letterBEquivCreasePair.symm (l, b)) = l := by
      intro l b; cases l <;> cases b <;> rfl
    have hsnd : ∀ l b : CreaseSign, bottomCrease (letterBEquivCreasePair.symm (l, b)) = b := by
      intro l b; cases l <;> cases b <;> rfl
    ext i j
    · simp only [decoratePattern, hfst]
      have hc : ¬ (i.1 + 1 = 0) := by omega
      simp only [hc, ↓reduceDIte]
      exact congr_arg₂ D.interior.vert
        (Fin.ext (by dsimp only; omega))
        (Fin.ext (by dsimp only; have := j.2; omega))
    · simp only [decoratePattern, hsnd]
      have hr : ¬ (L - 2 - j.1 = L - 1) := by have := j.2; omega
      simp only [hr, ↓reduceDIte]
      exact congr_arg (D.interior.horiz i) (Fin.ext (by dsimp only; have := j.2; omega))
    · simp only [decoratePattern, hfst, ↓reduceDIte]
      exact congr_arg D.leftBound (Fin.ext (by dsimp only; have := i.2; omega))
    · simp only [decoratePattern, hsnd, ↓reduceDIte]

/-- Quadrant decomposition of `decoratePattern` on a `(2 * L) × (2 * L)` pattern in terms of its
four `L × L` subpatterns (top-left, top-right, bottom-left, bottom-right). -/
theorem decoratePattern_two_mul {L : ℕ} (hL : 1 ≤ L) (P : Pattern LetterB (2 * L) (2 * L)) :
    let tl := decoratePattern hL (P.subpattern 0 0 L L (by omega) (by omega))
    let tr := decoratePattern hL (P.subpattern 0 L L L (by omega) (by omega))
    let bl := decoratePattern hL (P.subpattern L 0 L L (by omega) (by omega))
    let br := decoratePattern hL (P.subpattern L L L L (by omega) (by omega))
    decoratePattern (by omega : 1 ≤ 2 * L) P =
      { interior := CreasePattern.quadAssemble
          tl.interior tr.interior bl.interior br.interior
          br.leftBound tr.leftBound tl.bottomBound tr.bottomBound
        leftBound := fun j ↦
          if hj : j.1 < L then bl.leftBound ⟨j.1, hj⟩
          else tl.leftBound ⟨j.1 - L, by have := j.2; omega⟩
        bottomBound := fun i ↦
          if hi : i.1 < L then bl.bottomBound ⟨i.1, hi⟩
          else br.bottomBound ⟨i.1 - L, by have := i.2; omega⟩ } := by
  ext i j
  · simp only [decoratePattern, CreasePattern.quadAssemble, Pattern.subpattern_apply]
    by_cases hi : i.1 + 1 < L
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j.1 < L
      · simp only [hj, ↓reduceDIte]
        congr 2 <;> exact Fin.ext (by dsimp only; omega)
      · simp only [hj, ↓reduceDIte]
        congr 2 <;> exact Fin.ext (by dsimp only; have := j.2; omega)
    · simp only [hi, ↓reduceDIte]
      by_cases hi_eq : i.1 + 1 = L
      · simp only [hi_eq, ↓reduceDIte]
        by_cases hj : j.1 < L
        · simp only [hj, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; omega)
        · simp only [hj, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp only; have := j.2; omega)
      · simp only [hi_eq, ↓reduceDIte]
        by_cases hj : j.1 < L
        · simp only [hj, ↓reduceDIte]
          congr 2 <;> exact Fin.ext (by dsimp only; have := i.2; omega)
        · simp only [hj, ↓reduceDIte]
          congr 2 <;> exact Fin.ext (by dsimp only; have := i.2; have := j.2; omega)
  · simp only [decoratePattern, CreasePattern.quadAssemble, Pattern.subpattern_apply]
    by_cases hj : j.1 + 1 < L
    · simp only [hj, ↓reduceDIte]
      by_cases hi : i.1 < L
      · simp only [hi, ↓reduceDIte]
        congr 2 <;> exact Fin.ext (by dsimp only; omega)
      · simp only [hi, ↓reduceDIte]
        congr 2 <;> exact Fin.ext (by dsimp only; have := i.2; omega)
    · simp only [hj, ↓reduceDIte]
      by_cases hj_eq : j.1 + 1 = L
      · simp only [hj_eq, ↓reduceDIte]
        by_cases hi : i.1 < L
        · simp only [hi, ↓reduceDIte]
          congr 2 <;> exact Fin.ext (by dsimp only; omega)
        · simp only [hi, ↓reduceDIte]
          congr 2 <;> exact Fin.ext (by dsimp only; have := i.2; omega)
      · simp only [hj_eq, ↓reduceDIte]
        by_cases hi : i.1 < L
        · simp only [hi, ↓reduceDIte]
          congr 2 <;> exact Fin.ext (by dsimp only; have := j.2; omega)
        · simp only [hi, ↓reduceDIte]
          congr 2 <;> exact Fin.ext (by dsimp only; have := i.2; have := j.2; omega)
  · simp only [decoratePattern, Pattern.subpattern_apply]
    by_cases hi : i.1 < L
    · simp only [hi, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp only; omega)
    · simp only [hi, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp only; have := i.2; omega)
  · simp only [decoratePattern, Pattern.subpattern_apply]
    by_cases hi : i.1 < L
    · simp only [hi, ↓reduceDIte]
      congr 2 <;> exact Fin.ext (by dsimp only; omega)
    · simp only [hi, ↓reduceDIte]
      congr 2 <;> exact Fin.ext (by dsimp only; have := i.2; omega)

/-- Extracts the upper-right quadrant `[2^n, 2^(n+1)) × [2^n, 2^(n+1))` of `\mathcal{S}_{n+1}`,
including the positive `y`-axis (`x = 2^n`) as its left boundary and the positive `x`-axis
(`y = 2^n`) as its bottom boundary. -/
def upperRightQuadrant (n : ℕ) : DecoratedGrid (2 ^ n) :=
  let P := paperfoldCreases (n + 1)
  { interior :=
      { vert := fun i j ↦
          P.vert ⟨2 ^ n + i.1, by have := i.2; have := Nat.pow_succ 2 n; omega⟩
            ⟨2 ^ n + j.1, by have := j.2; have := Nat.pow_succ 2 n; omega⟩
        horiz := fun i j ↦
          P.horiz ⟨2 ^ n + i.1, by have := i.2; have := Nat.pow_succ 2 n; omega⟩
            ⟨2 ^ n + j.1, by have := j.2; have := Nat.pow_succ 2 n; omega⟩ }
    leftBound := fun j ↦
      P.vert ⟨2 ^ n - 1, by have := Nat.two_pow_pos n; have := Nat.pow_succ 2 n; omega⟩
        ⟨2 ^ n + j.1, by have := j.2; have := Nat.pow_succ 2 n; omega⟩
    bottomBound := fun i ↦
      P.horiz ⟨2 ^ n + i.1, by have := i.2; have := Nat.pow_succ 2 n; omega⟩
        ⟨2 ^ n - 1, by have := Nat.two_pow_pos n; have := Nat.pow_succ 2 n; omega⟩ }

/-- `upperRightQuadrant n` consists of `paperfoldCreases n` on the interior and valley creases
along both its left (`x = 2^n`) and bottom (`y = 2^n`) half-axis boundaries. -/
theorem upperRightQuadrant_eq (n : ℕ) :
    upperRightQuadrant n =
      { interior := paperfoldCreases n
        leftBound := fun _ ↦ .valley
        bottomBound := fun _ ↦ .valley } := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  ext i j
  · simp only [upperRightQuadrant, paperfoldCreases_succ, CreasePattern.cast_vert,
      CreasePattern.quadAssemble, Fin.val_cast]
    have hi1 : ¬ (2 ^ n + i.1 + 1 < 2 ^ n) := by omega
    have hi2 : ¬ (2 ^ n + i.1 + 1 = 2 ^ n) := by omega
    have hj1 : ¬ (2 ^ n + j.1 < 2 ^ n) := by omega
    simp only [hi1, hi2, hj1, ↓reduceDIte]
    congr 1 <;> exact Fin.ext (by dsimp only; omega)
  · simp only [upperRightQuadrant, paperfoldCreases_succ, CreasePattern.cast_horiz,
      CreasePattern.quadAssemble, Fin.val_cast]
    have hj1 : ¬ (2 ^ n + j.1 + 1 < 2 ^ n) := by omega
    have hj2 : ¬ (2 ^ n + j.1 + 1 = 2 ^ n) := by omega
    have hi1 : ¬ (2 ^ n + i.1 < 2 ^ n) := by omega
    simp only [hj1, hj2, hi1, ↓reduceDIte]
    congr 1 <;> exact Fin.ext (by dsimp only; omega)
  · simp only [upperRightQuadrant, paperfoldCreases_succ, CreasePattern.cast_vert,
      CreasePattern.quadAssemble, Fin.val_cast]
    have hi1 : ¬ (2 ^ n - 1 + 1 < 2 ^ n) := by omega
    have hi2 : 2 ^ n - 1 + 1 = 2 ^ n := by omega
    have hj1 : ¬ (2 ^ n + i.1 < 2 ^ n) := by omega
    simp only [hi1, ↓reduceDIte]
    simp only [hi2, hj1, ↓reduceDIte]
  · simp only [upperRightQuadrant, paperfoldCreases_succ, CreasePattern.cast_horiz,
      CreasePattern.quadAssemble, Fin.val_cast]
    have hj1 : ¬ (2 ^ n - 1 + 1 < 2 ^ n) := by omega
    have hj2 : 2 ^ n - 1 + 1 = 2 ^ n := by omega
    have hi1 : ¬ (2 ^ n + i.1 < 2 ^ n) := by omega
    simp only [hj1, ↓reduceDIte]
    simp only [hj2, hi1, ↓reduceDIte]

/-- Left boundary crease sign associated with a supertile seed letter `a : LetterA`. -/
def supertileLeftCrease : LetterA → CreaseSign
  | .A | .B | .C | .D | .E | .F | .G | .H => .mountain
  | .I | .J | .K | .L | .M | .N | .O | .P => .valley

/-- Bottom boundary crease sign associated with a supertile seed letter `a : LetterA`. -/
def supertileBottomCrease : LetterA → CreaseSign
  | .A | .C | .E | .G | .I | .K | .M | .O => .mountain
  | .B | .D | .F | .H | .J | .L | .N | .P => .valley

/-- Interior crease pattern of the `2^(k+1) × 2^(k+1)` decorated supertile `φ(μ^k(a))`:
`\mathcal{S}_{k+1}` for `{E, F, M, N}`, `\mathcal{S}_{k+1}^y` for `{A, B, I, J}`,
`\mathcal{S}_{k+1}^x` for `{C, D, K, L}`, and `\mathcal{S}_{k+1}^{xy}` for `{G, H, O, P}`. -/
def supertileInteriorCreases (k : ℕ) : LetterA → CreasePattern (2 ^ (k + 1))
  | .E | .F | .M | .N => paperfoldCreases (k + 1)
  | .A | .B | .I | .J => (paperfoldCreases (k + 1)).reflectY
  | .C | .D | .K | .L => (paperfoldCreases (k + 1)).reflectX
  | .G | .H | .O | .P => (paperfoldCreases (k + 1)).reflectXY

/-- Coded `2^(k+1) × 2^(k+1)` supertile pattern `φ(μ^k(a))` over `LetterB`. -/
def codedSupertile (k : ℕ) (a : LetterA) : Pattern LetterB (2 ^ (k + 1)) (2 ^ (k + 1)) :=
  (phiSubst (supertile k a)).castTo
    ((Nat.mul_comm 2 (2 ^ k)).trans (Nat.pow_succ 2 k).symm)
    ((Nat.mul_comm 2 (2 ^ k)).trans (Nat.pow_succ 2 k).symm)

private theorem codedSupertile_succ_quadrants (k : ℕ) (a : LetterA) :
    let hpow : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) :=
      (Nat.mul_comm 2 (2 ^ (k + 1))).trans (Nat.pow_succ 2 (k + 1)).symm
    let P : Pattern LetterB (2 * 2 ^ (k + 1)) (2 * 2 ^ (k + 1)) :=
      (codedSupertile (k + 1) a).castTo hpow.symm hpow.symm
    P.subpattern 0 0 (2 ^ (k + 1)) (2 ^ (k + 1)) (by omega) (by omega) =
        codedSupertile k (mu a 0 0) ∧
      P.subpattern 0 (2 ^ (k + 1)) (2 ^ (k + 1)) (2 ^ (k + 1)) (by omega) (by omega) =
        codedSupertile k (mu a 0 1) ∧
      P.subpattern (2 ^ (k + 1)) 0 (2 ^ (k + 1)) (2 ^ (k + 1)) (by omega) (by omega) =
        codedSupertile k (mu a 1 0) ∧
      P.subpattern (2 ^ (k + 1)) (2 ^ (k + 1)) (2 ^ (k + 1)) (2 ^ (k + 1)) (by omega) (by omega) =
        codedSupertile k (mu a 1 1) := by
  have h1 : 2 * 2 ^ k = 2 ^ (k + 1) :=
    (Nat.mul_comm 2 (2 ^ k)).trans (Nat.pow_succ 2 k).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [codedSupertile, Pattern.subpattern_apply, Pattern.cast_apply, expandBlock_apply,
      Fin.val_cast, Nat.zero_add]
    have htl := congr_fun₂ (congr_arg Pattern.entry (supertile_succ_topLeft k a))
      ⟨i.1 / 2, by have := i.2; omega⟩ ⟨j.1 / 2, by have := j.2; omega⟩
    simp only [Pattern.subpattern_apply, Nat.zero_add] at htl
    rw [← htl]
  · ext i j
    simp only [codedSupertile, Pattern.subpattern_apply, Pattern.cast_apply, expandBlock_apply,
      Fin.val_cast, Nat.zero_add]
    have htr := congr_fun₂ (congr_arg Pattern.entry (supertile_succ_topRight k a))
      ⟨i.1 / 2, by have := i.2; omega⟩ ⟨j.1 / 2, by have := j.2; omega⟩
    simp only [Pattern.subpattern_apply, Nat.zero_add] at htr
    rw [← htr]
    have hj_div : (⟨(2 ^ (k + 1) + j.1) / 2, by have := j.2; omega⟩ : Fin (2 ^ (k + 1))) =
        ⟨2 ^ k + j.1 / 2, by have := j.2; omega⟩ := Fin.ext (by dsimp only; omega)
    have hj_mod : (⟨(2 ^ (k + 1) + j.1) % 2, by omega⟩ : Fin 2) = ⟨j.1 % 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hj_div, hj_mod]
  · ext i j
    simp only [codedSupertile, Pattern.subpattern_apply, Pattern.cast_apply, expandBlock_apply,
      Fin.val_cast, Nat.zero_add]
    have hbl := congr_fun₂ (congr_arg Pattern.entry (supertile_succ_botLeft k a))
      ⟨i.1 / 2, by have := i.2; omega⟩ ⟨j.1 / 2, by have := j.2; omega⟩
    simp only [Pattern.subpattern_apply, Nat.zero_add] at hbl
    rw [← hbl]
    have hi_div : (⟨(2 ^ (k + 1) + i.1) / 2, by have := i.2; omega⟩ : Fin (2 ^ (k + 1))) =
        ⟨2 ^ k + i.1 / 2, by have := i.2; omega⟩ := Fin.ext (by dsimp only; omega)
    have hi_mod : (⟨(2 ^ (k + 1) + i.1) % 2, by omega⟩ : Fin 2) = ⟨i.1 % 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hi_div, hi_mod]
  · ext i j
    simp only [codedSupertile, Pattern.subpattern_apply, Pattern.cast_apply, expandBlock_apply,
      Fin.val_cast]
    have hbr := congr_fun₂ (congr_arg Pattern.entry (supertile_succ_botRight k a))
      ⟨i.1 / 2, by have := i.2; omega⟩ ⟨j.1 / 2, by have := j.2; omega⟩
    simp only [Pattern.subpattern_apply] at hbr
    rw [← hbr]
    have hi_div : (⟨(2 ^ (k + 1) + i.1) / 2, by have := i.2; omega⟩ : Fin (2 ^ (k + 1))) =
        ⟨2 ^ k + i.1 / 2, by have := i.2; omega⟩ := Fin.ext (by dsimp only; omega)
    have hj_div : (⟨(2 ^ (k + 1) + j.1) / 2, by have := j.2; omega⟩ : Fin (2 ^ (k + 1))) =
        ⟨2 ^ k + j.1 / 2, by have := j.2; omega⟩ := Fin.ext (by dsimp only; omega)
    have hi_mod : (⟨(2 ^ (k + 1) + i.1) % 2, by omega⟩ : Fin 2) = ⟨i.1 % 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hj_mod : (⟨(2 ^ (k + 1) + j.1) % 2, by omega⟩ : Fin 2) = ⟨j.1 % 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hi_div, hj_div, hi_mod, hj_mod]

private theorem decoratePattern_cast {L L' : ℕ} (hL : 1 ≤ L) (h : L = L')
    (P : Pattern LetterB L L) :
    decoratePattern (h ▸ hL) (P.castTo h h) = (decoratePattern hL P).cast h := by
  subst h; rfl

private theorem supertileInteriorCreases_mu_quadrants (k : ℕ) (a : LetterA) :
    supertileInteriorCreases k (mu a 0 0) = (paperfoldCreases (k + 1)).reflectY ∧
      supertileInteriorCreases k (mu a 0 1) = paperfoldCreases (k + 1) ∧
      supertileInteriorCreases k (mu a 1 0) = (paperfoldCreases (k + 1)).reflectXY ∧
      supertileInteriorCreases k (mu a 1 1) = (paperfoldCreases (k + 1)).reflectX := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem supertileBound_mu_outer (a : LetterA) :
    supertileLeftCrease (mu a 0 0) = supertileLeftCrease a ∧
      supertileLeftCrease (mu a 1 0) = supertileLeftCrease a ∧
      supertileBottomCrease (mu a 1 0) = supertileBottomCrease a ∧
      supertileBottomCrease (mu a 1 1) = supertileBottomCrease a := by
  cases a <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem supertileInteriorCreases_succ_assemble (k : ℕ) (a : LetterA) :
    (CreasePattern.quadAssemble
      (paperfoldCreases (k + 1)).reflectY
      (paperfoldCreases (k + 1))
      (paperfoldCreases (k + 1)).reflectXY
      (paperfoldCreases (k + 1)).reflectX
      (fun _ ↦ supertileLeftCrease (mu a 1 1))
      (fun _ ↦ supertileLeftCrease (mu a 0 1))
      (fun _ ↦ supertileBottomCrease (mu a 0 0))
      (fun _ ↦ supertileBottomCrease (mu a 0 1))).cast
      ((Nat.mul_comm 2 (2 ^ (k + 1))).trans (Nat.pow_succ 2 (k + 1)).symm) =
      supertileInteriorCreases (k + 1) a := by
  let hpow := (Nat.mul_comm 2 (2 ^ (k + 1))).trans (Nat.pow_succ 2 (k + 1)).symm
  let S := paperfoldCreases (k + 1)
  have hE_eq : paperfoldCreases (k + 2) =
      (CreasePattern.quadAssemble S.reflectY S S.reflectXY S.reflectX
        (fun _ ↦ .valley) (fun _ ↦ .valley) (fun _ ↦ .mountain) (fun _ ↦ .valley)).cast hpow :=
    paperfoldCreases_succ (k + 1)
  have hA_eq : (paperfoldCreases (k + 2)).reflectY =
      (CreasePattern.quadAssemble S.reflectY S S.reflectXY S.reflectX
        (fun _ ↦ .mountain) (fun _ ↦ .mountain) (fun _ ↦ .mountain) (fun _ ↦ .valley)).cast hpow :=
    by
      rw [hE_eq, CreasePattern.reflectY_cast, CreasePattern.reflectY_quadAssemble]
      simp only [CreasePattern.reflectY_reflectY, CreasePattern.reflectY_reflectX_eq_reflectXY,
        CreasePattern.reflectY_reflectXY, CreaseSign.flip_valley, CreaseSign.flip_mountain]
  have hC_eq : (paperfoldCreases (k + 2)).reflectX =
      (CreasePattern.quadAssemble S.reflectY S S.reflectXY S.reflectX
        (fun _ ↦ .mountain) (fun _ ↦ .mountain) (fun _ ↦ .valley) (fun _ ↦ .mountain)).cast hpow :=
    by
      rw [hE_eq, CreasePattern.reflectX_cast, CreasePattern.reflectX_quadAssemble]
      simp only [CreasePattern.reflectX_reflectXY, CreasePattern.reflectX_reflectX,
        CreasePattern.reflectX_reflectY_eq_reflectXY, CreaseSign.flip_valley,
        CreaseSign.flip_mountain]
  have hG_eq : (paperfoldCreases (k + 2)).reflectXY =
      (CreasePattern.quadAssemble S.reflectY S S.reflectXY S.reflectX
        (fun _ ↦ .valley) (fun _ ↦ .valley) (fun _ ↦ .valley) (fun _ ↦ .mountain)).cast hpow :=
    by
      rw [hE_eq, CreasePattern.reflectXY_cast, CreasePattern.reflectXY_quadAssemble]
      simp only [CreasePattern.reflectXY_reflectX, CreasePattern.reflectXY_reflectXY,
        CreasePattern.reflectXY_reflectY]
  cases a <;>
    first
    | exact hE_eq.symm
    | exact hA_eq.symm
    | exact hC_eq.symm
    | exact hG_eq.symm

/-- Simultaneous characterization of the decorated `2^(k+1) × 2^(k+1)` supertile `φ(μ^k(a))`
for all `16` letters `a : LetterA` and all `k : ℕ`. -/
theorem decoratePattern_supertile (k : ℕ) (a : LetterA) :
    decoratePattern Nat.one_le_two_pow (codedSupertile k a) =
      { interior := supertileInteriorCreases k a
        leftBound := fun _ ↦ supertileLeftCrease a
        bottomBound := fun _ ↦ supertileBottomCrease a } := by
  induction k generalizing a with
  | zero =>
    cases a <;> decide
  | succ k ih =>
    have hpow : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) :=
      (Nat.mul_comm 2 (2 ^ (k + 1))).trans (Nat.pow_succ 2 (k + 1)).symm
    let P : Pattern LetterB (2 * 2 ^ (k + 1)) (2 * 2 ^ (k + 1)) :=
      (codedSupertile (k + 1) a).castTo hpow.symm hpow.symm
    have hP_cast : codedSupertile (k + 1) a = P.castTo hpow hpow := by
      ext i j; simp [P]
    rw [hP_cast, decoratePattern_cast (by have := Nat.two_pow_pos (k + 1); omega) hpow P]
    obtain ⟨htl, htr, hbl, hbr⟩ := codedSupertile_succ_quadrants k a
    obtain ⟨hi00, hi01, hi10, hi11⟩ := supertileInteriorCreases_mu_quadrants k a
    obtain ⟨hl00, hl10, hb10, hb11⟩ := supertileBound_mu_outer a
    have hdec := decoratePattern_two_mul (Nat.one_le_two_pow (n := k + 1)) P
    dsimp only at hdec
    rw [htl, htr, hbl, hbr, ih (mu a 0 0), ih (mu a 0 1), ih (mu a 1 0), ih (mu a 1 1),
      hi00, hi01, hi10, hi11, hl00, hl10, hb10, hb11] at hdec
    rw [hdec]
    simp only [DecoratedGrid.cast, Equiv.coe_fn_mk]
    rw [supertileInteriorCreases_succ_assemble k a]
    congr 1 <;> funext x <;> split_ifs <;> rfl

/-- For every `n ≥ 1`, decorating the `2^n × 2^n` coded substitution pattern `tileS n`
(`S_n = φ(T_{n-1})`) yields the upper-right quadrant of `\mathcal{S}_{n+1}`
(`paperfoldCreases (n + 1)`). -/
theorem decoratePattern_tileS_eq_upperRightQuadrant_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    decoratePattern Nat.one_le_two_pow (tileS n) = upperRightQuadrant n := by
  cases n with
  | zero => omega
  | succ k =>
    change decoratePattern Nat.one_le_two_pow (codedSupertile k .N) = upperRightQuadrant (k + 1)
    rw [decoratePattern_supertile k .N, upperRightQuadrant_eq]
    rfl

/-- Unconditional form of the upper-right quadrant correspondence holding for all `n : ℕ`
(including `n = 0`, where `tileS 0` is the top-right unit cell `.b3`). -/
@[simp]
theorem decoratePattern_tileS_eq_upperRightQuadrant (n : ℕ) :
    decoratePattern Nat.one_le_two_pow (tileS n) = upperRightQuadrant n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [tileS_zero, upperRightQuadrant_eq]
    decide
  · exact decoratePattern_tileS_eq_upperRightQuadrant_of_one_le hn

/-- Explicit decorated `2 × 2` crease grid for `S_1`. -/
def fig5S1 : DecoratedGrid 2 where
  interior := caliS1Pattern
  leftBound := mkVec2 .valley .valley
  bottomBound := mkVec2 .valley .valley

/-- Explicit decorated `4 × 4` crease grid for `S_2`. -/
def fig5S2 : DecoratedGrid 4 where
  interior := caliS2Pattern
  leftBound := mkVec4 .valley .valley .valley .valley
  bottomBound := mkVec4 .valley .valley .valley .valley

/-- Explicit decorated `8 × 8` crease grid for `S_3`. -/
def fig5S3 : DecoratedGrid 8 where
  interior := caliS3Pattern
  leftBound := mkVec8 .valley .valley .valley .valley .valley .valley .valley .valley
  bottomBound := mkVec8 .valley .valley .valley .valley .valley .valley .valley .valley

/-- Verification that decorating `tileS 1` matches `fig5S1`. -/
theorem decoratePattern_tileS_one_eq_fig5S1 :
    decoratePattern Nat.one_le_two_pow (tileS 1) = fig5S1 := by decide

/-- Verification that decorating `tileS 2` matches `fig5S2`. -/
theorem decoratePattern_tileS_two_eq_fig5S2 :
    decoratePattern Nat.one_le_two_pow (tileS 2) = fig5S2 := by decide

/-- Verification that decorating `tileS 3` matches `fig5S3`. -/
theorem decoratePattern_tileS_three_eq_fig5S3 :
    decoratePattern Nat.one_le_two_pow (tileS 3) = fig5S3 := by decide

end Papers.arxiv_2409_03068
