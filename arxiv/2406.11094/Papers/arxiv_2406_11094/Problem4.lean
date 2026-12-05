module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Evan Chen, "Report on the 12th
   Annual USA Junior Mathematical Olympiad", arXiv:2406.11094 (v1),
   https://arxiv.org/abs/2406.11094v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimum Lattice Moves for a Triangle of Area $2021$

Formalization of the fourth problem (proposed by Brandon Wang) and its official solution from
Bela Bajnok and Evan Chen, *Report on the 12th Annual USA Junior Mathematical Olympiad*
(`arXiv:2406.11094v1`).

## Main declarations

- `Papers.arxiv_2406_11094.latticePoint`: canonical embedding of `ℤ × ℤ` into
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2406_11094.PinMoveStep` and `Papers.arxiv_2406_11094.ReachableInMoves`: single
  unit-distance lattice moves and `n`-step reachability from `((0, 0), (0, 0), (0, 0))`.
- `Papers.arxiv_2406_11094.triangleArea`: Euclidean area of a lattice triangle, bridged to
  `Affine.Triangle.volume` via `Polygon.signedArea` and the shoelace formula.
- `Papers.arxiv_2406_11094.achievable_128`: reachability of `A = (-3, -18)`, `B = (61, 0)`,
  `C = (0, 46)` in `128` moves with triangle area `2021`.
- `Papers.arxiv_2406_11094.planeTriangleArea_le_half_bbox`: the bounding-box area bound
  $\mathrm{Area}(\triangle ABC) \le \frac{1}{2}\ell w$ via the corner reduction.
- `Papers.arxiv_2406_11094.lower_bound_128`: every `n`-move configuration with triangle area
  `2021` satisfies `128 ≤ n`.
- `Papers.arxiv_2406_11094.problem4_isLeast`: `128` is the least number of moves required to
  form a lattice triangle of area `2021`.

## Source correspondence

- `JMO_CMJ_09_10.tex`, lines 177–223 (Problem 4 and Solution).
- `fig-jmo4-bbox.pdf` (bounding box diagram).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_11094

open EuclideanGeometry
open scoped EuclideanGeometry

/-! ### Integer Lattice Embedding and Single Moves -/

/-- Canonical embedding of an integer lattice point `p : ℤ × ℤ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def latticePoint (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

/-- Definitional expansion of `latticePoint`. -/
theorem latticePoint_def (p : ℤ × ℤ) :
    latticePoint p = WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] := by rfl

/-- First coordinate of `latticePoint p`. -/
@[simp] theorem latticePoint_apply_zero (p : ℤ × ℤ) : latticePoint p 0 = (p.1 : ℝ) := by rfl

/-- Second coordinate of `latticePoint p`. -/
@[simp] theorem latticePoint_apply_one (p : ℤ × ℤ) : latticePoint p 1 = (p.2 : ℝ) := by rfl

/-- Two lattice points `p, q : ℤ × ℤ` are adjacent if one coordinate differs by `1` and the other
is unchanged. -/
def LatticeAdj (p q : ℤ × ℤ) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)

/-- Definitional expansion of `LatticeAdj`. -/
theorem latticeAdj_def (p q : ℤ × ℤ) :
    LatticeAdj p q ↔
      (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1) := by rfl

/-- Two lattice points satisfy `LatticeAdj` if and only if their Euclidean distance is `1`. -/
theorem latticeAdj_iff_dist_eq_one (p q : ℤ × ℤ) :
    LatticeAdj p q ↔ dist (latticePoint p) (latticePoint q) = 1 := by
  have hdist_sq :
      dist (latticePoint p) (latticePoint q) ^ 2 =
        ((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp [Real.dist_eq]
  constructor
  · intro hadj
    have hnonneg : 0 ≤ dist (latticePoint p) (latticePoint q) := dist_nonneg
    have hsq1 : dist (latticePoint p) (latticePoint q) ^ 2 = 1 := by
      rw [hdist_sq]
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [h1, h2]
    nlinarith
  · intro hd
    have hsq_real : ((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2 = 1 := by
      rw [← hdist_sq, hd, one_pow]
    have hsq_int : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1 := by exact_mod_cast hsq_real
    have h1 : (p.1 - q.1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.2 - q.2)]
    have h2 : (p.2 - q.2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p.1 - q.1)]
    have h1_bounds : -1 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have h2_bounds : -1 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hcases1 : p.1 - q.1 = -1 ∨ p.1 - q.1 = 0 ∨ p.1 - q.1 = 1 := by omega
    have hcases2 : p.2 - q.2 = -1 ∨ p.2 - q.2 = 0 ∨ p.2 - q.2 = 1 := by omega
    rw [latticeAdj_def]
    rcases hcases1 with hd1 | hd1 | hd1 <;> rcases hcases2 with hd2 | hd2 | hd2
    · exfalso; rw [hd1, hd2] at hsq_int; norm_num at hsq_int
    · exact Or.inl ⟨by omega, by omega⟩
    · exfalso; rw [hd1, hd2] at hsq_int; norm_num at hsq_int
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exfalso; rw [hd1, hd2] at hsq_int; norm_num at hsq_int
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exfalso; rw [hd1, hd2] at hsq_int; norm_num at hsq_int
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exfalso; rw [hd1, hd2] at hsq_int; norm_num at hsq_int

/-- A single move changes one of the three pins `A, B, C : ℤ × ℤ` to an adjacent lattice point
while keeping the other two pins fixed. -/
inductive PinMoveStep :
    (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) → Prop
  | moveA {A A' B C : ℤ × ℤ} (h : LatticeAdj A A') : PinMoveStep (A, B, C) (A', B, C)
  | moveB {A B B' C : ℤ × ℤ} (h : LatticeAdj B B') : PinMoveStep (A, B, C) (A, B', C)
  | moveC {A B C C' : ℤ × ℤ} (h : LatticeAdj C C') : PinMoveStep (A, B, C) (A, B, C')

/-- Configuration `(A, B, C)` is reachable from `((0, 0), (0, 0), (0, 0))` in `n` moves. -/
inductive ReachableInMoves : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → Prop
  | zero : ReachableInMoves 0 (0, 0) (0, 0) (0, 0)
  | succ {n : ℕ} {A B C A' B' C' : ℤ × ℤ}
      (hreach : ReachableInMoves n A B C)
      (hstep : PinMoveStep (A, B, C) (A', B', C')) :
      ReachableInMoves (n + 1) A' B' C'

/-! ### Canonical Euclidean Triangle Area and Shoelace Formula -/

/-- Unsigned area of the triangle with vertices `p, q, r : EuclideanSpace ℝ (Fin 2)`, defined via
`Polygon.signedArea` with respect to `EuclideanGeometry.stdPlaneOrientation`. -/
noncomputable def planeTriangleArea (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |(⟨![p, q, r]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea stdPlaneOrientation|

/-- Definitional expansion of `planeTriangleArea`. -/
theorem planeTriangleArea_def (p q r : EuclideanSpace ℝ (Fin 2)) :
    planeTriangleArea p q r =
      |(⟨![p, q, r]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea stdPlaneOrientation| := by
  rfl

/-- Shoelace determinant formula for `planeTriangleArea p q r`. -/
theorem planeTriangleArea_eq_shoelace (p q r : EuclideanSpace ℝ (Fin 2)) :
    planeTriangleArea p q r =
      (1 / 2 : ℝ) * |(q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)| := by
  rw [planeTriangleArea_def, Polygon.signedArea_three, stdPlaneOrientation_areaForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    vsub_eq_sub, PiLp.sub_apply]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  norm_num
  congr 2
  ring

/-- `planeTriangleArea` agrees with `Affine.Triangle.volume` on every nondegenerate triangle in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planeTriangleArea_eq_volume (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    planeTriangleArea (t.points 0) (t.points 1) (t.points 2) = t.volume := by
  have hpoly : (⟨![t.points 0, t.points 1, t.points 2]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3) =
      t.toPolygon := by
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [planeTriangleArea_def, hpoly, t.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation]

/-- `planeTriangleArea` vanishes on any collinear (affinely dependent) triple of points. -/
theorem planeTriangleArea_eq_zero_of_not_affineIndependent
    {p q r : EuclideanSpace ℝ (Fin 2)} (h : ¬ AffineIndependent ℝ ![p, q, r]) :
    planeTriangleArea p q r = 0 := by
  rw [planeTriangleArea_def, Polygon.signedArea_three]
  have hzero : stdPlaneOrientation.areaForm (q -ᵥ p) (r -ᵥ p) = 0 := by
    by_contra hne
    exact h ((stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent p q r).mp hne)
  have h0 : (⟨![p, q, r]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3) 0 = p := rfl
  have h1 : (⟨![p, q, r]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3) 1 = q := rfl
  have h2 : (⟨![p, q, r]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3) 2 = r := rfl
  rw [h0, h1, h2, hzero]
  simp

/-- `planeTriangleArea` is always nonnegative. -/
theorem planeTriangleArea_nonneg (p q r : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ planeTriangleArea p q r := by
  rw [planeTriangleArea_def]
  exact abs_nonneg _

/-- Swapping the first two vertices preserves `planeTriangleArea`. -/
theorem planeTriangleArea_swap_left (p q r : EuclideanSpace ℝ (Fin 2)) :
    planeTriangleArea q p r = planeTriangleArea p q r := by
  rw [planeTriangleArea_eq_shoelace, planeTriangleArea_eq_shoelace]
  have h : (p 0 - q 0) * (r 1 - q 1) - (r 0 - q 0) * (p 1 - q 1) =
      -((q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)) := by ring
  rw [h, abs_neg]

/-- Swapping the last two vertices preserves `planeTriangleArea`. -/
theorem planeTriangleArea_swap_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    planeTriangleArea p r q = planeTriangleArea p q r := by
  rw [planeTriangleArea_eq_shoelace, planeTriangleArea_eq_shoelace]
  have h : (r 0 - p 0) * (q 1 - p 1) - (q 0 - p 0) * (r 1 - p 1) =
      -((q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)) := by ring
  rw [h, abs_neg]

/-- Cyclically rotating the vertices preserves `planeTriangleArea`. -/
theorem planeTriangleArea_rotate (p q r : EuclideanSpace ℝ (Fin 2)) :
    planeTriangleArea q r p = planeTriangleArea p q r :=
  calc
    planeTriangleArea q r p = planeTriangleArea q p r := planeTriangleArea_swap_right q p r
    _ = planeTriangleArea p q r := planeTriangleArea_swap_left p q r

/-- Area of the triangle formed by three integer lattice points `A, B, C : ℤ × ℤ`. -/
noncomputable def triangleArea (A B C : ℤ × ℤ) : ℝ :=
  planeTriangleArea (latticePoint A) (latticePoint B) (latticePoint C)

/-- Definitional expansion of `triangleArea`. -/
theorem triangleArea_def (A B C : ℤ × ℤ) :
    triangleArea A B C = planeTriangleArea (latticePoint A) (latticePoint B) (latticePoint C) := by
  rfl

/-- Shoelace formula for `triangleArea` in integer coordinates. -/
theorem triangleArea_eq_shoelace (A B C : ℤ × ℤ) :
    triangleArea A B C =
      (1 / 2 : ℝ) *
        |((B.1 : ℝ) - A.1) * ((C.2 : ℝ) - A.2) - ((C.1 : ℝ) - A.1) * ((B.2 : ℝ) - A.2)| := by
  rw [triangleArea_def, planeTriangleArea_eq_shoelace]
  simp

/-! ### Part 1: Achievability in 128 Moves -/

private lemma reachableInMoves_shiftA_right {n : ℕ} {xA yA : ℤ} {B C : ℤ × ℤ} (k : ℕ)
    (hreach : ReachableInMoves n (xA, yA) B C) :
    ReachableInMoves (n + k) (xA + (k : ℤ), yA) B C := by
  induction k with
  | zero =>
    simpa using hreach
  | succ k ih =>
    have hstep : PinMoveStep ((xA + (k : ℤ), yA), B, C) ((xA + ((k + 1 : ℕ) : ℤ), yA), B, C) := by
      refine PinMoveStep.moveA (Or.inl ⟨?_, rfl⟩)
      push_cast
      ring
    simpa [Nat.add_assoc] using ReachableInMoves.succ ih hstep

private lemma reachableInMoves_shiftA_left {n : ℕ} {xA yA : ℤ} {B C : ℤ × ℤ} (k : ℕ)
    (hreach : ReachableInMoves n (xA, yA) B C) :
    ReachableInMoves (n + k) (xA - (k : ℤ), yA) B C := by
  induction k with
  | zero =>
    simpa using hreach
  | succ k ih =>
    have hstep : PinMoveStep ((xA - (k : ℤ), yA), B, C) ((xA - ((k + 1 : ℕ) : ℤ), yA), B, C) := by
      refine PinMoveStep.moveA (Or.inr (Or.inl ⟨?_, rfl⟩))
      push_cast
      ring
    simpa [Nat.add_assoc] using ReachableInMoves.succ ih hstep

private lemma reachableInMoves_shiftA_down {n : ℕ} {xA yA : ℤ} {B C : ℤ × ℤ} (k : ℕ)
    (hreach : ReachableInMoves n (xA, yA) B C) :
    ReachableInMoves (n + k) (xA, yA - (k : ℤ)) B C := by
  induction k with
  | zero =>
    simpa using hreach
  | succ k ih =>
    have hstep : PinMoveStep ((xA, yA - (k : ℤ)), B, C) ((xA, yA - ((k + 1 : ℕ) : ℤ)), B, C) := by
      refine PinMoveStep.moveA (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩)))
      push_cast
      ring
    simpa [Nat.add_assoc] using ReachableInMoves.succ ih hstep

private lemma reachableInMoves_shiftB_right {n : ℕ} {A : ℤ × ℤ} {xB yB : ℤ} {C : ℤ × ℤ} (k : ℕ)
    (hreach : ReachableInMoves n A (xB, yB) C) :
    ReachableInMoves (n + k) A (xB + (k : ℤ), yB) C := by
  induction k with
  | zero =>
    simpa using hreach
  | succ k ih =>
    have hstep : PinMoveStep (A, (xB + (k : ℤ), yB), C) (A, (xB + ((k + 1 : ℕ) : ℤ), yB), C) := by
      refine PinMoveStep.moveB (Or.inl ⟨?_, rfl⟩)
      push_cast
      ring
    simpa [Nat.add_assoc] using ReachableInMoves.succ ih hstep

private lemma reachableInMoves_shiftC_up {n : ℕ} {A B : ℤ × ℤ} {xC yC : ℤ} (k : ℕ)
    (hreach : ReachableInMoves n A B (xC, yC)) :
    ReachableInMoves (n + k) A B (xC, yC + (k : ℤ)) := by
  induction k with
  | zero =>
    simpa using hreach
  | succ k ih =>
    have hstep : PinMoveStep (A, B, (xC, yC + (k : ℤ))) (A, B, (xC, yC + ((k + 1 : ℕ) : ℤ))) := by
      refine PinMoveStep.moveC (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
      push_cast
      ring
    simpa [Nat.add_assoc] using ReachableInMoves.succ ih hstep

/-- Explicit 128-move construction from the paper: `A = (-3, -18)`, `B = (61, 0)`, `C = (0, 46)`
is reachable in `3 + 18 + 61 + 0 + 0 + 46 = 128` moves and spans a triangle of area
`(61 * 46 + 18 * 61 + 3 * 46) / 2 = 2021`. -/
theorem achievable_128 :
    ReachableInMoves 128 (-3, -18) (61, 0) (0, 46) ∧
      triangleArea (-3, -18) (61, 0) (0, 46) = 2021 := by
  constructor
  · have h1 : ReachableInMoves 3 (-3, 0) (0, 0) (0, 0) :=
      reachableInMoves_shiftA_left 3 ReachableInMoves.zero
    have h2 : ReachableInMoves 21 (-3, -18) (0, 0) (0, 0) :=
      reachableInMoves_shiftA_down 18 h1
    have h3 : ReachableInMoves 82 (-3, -18) (61, 0) (0, 0) :=
      reachableInMoves_shiftB_right 61 h2
    exact reachableInMoves_shiftC_up 46 h3
  · rw [triangleArea_eq_shoelace]
    norm_num

/-! ### Part 2: Axis-Parallel Bounding Box Lemma -/

/-- Minimum `x`-coordinate of the axis-parallel bounding box of `p, q, r`. -/
def bboxXMin (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min (p 0) (min (q 0) (r 0))

/-- Maximum `x`-coordinate of the axis-parallel bounding box of `p, q, r`. -/
def bboxXMax (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (p 0) (max (q 0) (r 0))

/-- Minimum `y`-coordinate of the axis-parallel bounding box of `p, q, r`. -/
def bboxYMin (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min (p 1) (min (q 1) (r 1))

/-- Maximum `y`-coordinate of the axis-parallel bounding box of `p, q, r`. -/
def bboxYMax (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (p 1) (max (q 1) (r 1))

/-- Width `w = x_max - x_min` of the axis-parallel bounding box of `p, q, r`. -/
def bboxWidth (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bboxXMax p q r - bboxXMin p q r

/-- Height (length) `ℓ = y_max - y_min` of the axis-parallel bounding box of `p, q, r`. -/
def bboxHeight (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bboxYMax p q r - bboxYMin p q r

private lemma bboxXMin_swap_left (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxXMin q p r = bboxXMin p q r := by
  simp only [bboxXMin, min_left_comm]

private lemma bboxXMax_swap_left (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxXMax q p r = bboxXMax p q r := by
  simp only [bboxXMax, max_left_comm]

private lemma bboxYMin_swap_left (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxYMin q p r = bboxYMin p q r := by
  simp only [bboxYMin, min_left_comm]

private lemma bboxYMax_swap_left (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxYMax q p r = bboxYMax p q r := by
  simp only [bboxYMax, max_left_comm]

private lemma bboxWidth_swap_left (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxWidth q p r = bboxWidth p q r := by
  simp only [bboxWidth, bboxXMax_swap_left, bboxXMin_swap_left]

private lemma bboxHeight_swap_left (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxHeight q p r = bboxHeight p q r := by
  simp only [bboxHeight, bboxYMax_swap_left, bboxYMin_swap_left]

private lemma bboxXMin_swap_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxXMin p r q = bboxXMin p q r := by
  simp only [bboxXMin, min_comm (q 0) (r 0)]

private lemma bboxXMax_swap_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxXMax p r q = bboxXMax p q r := by
  simp only [bboxXMax, max_comm (q 0) (r 0)]

private lemma bboxYMin_swap_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxYMin p r q = bboxYMin p q r := by
  simp only [bboxYMin, min_comm (q 1) (r 1)]

private lemma bboxYMax_swap_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxYMax p r q = bboxYMax p q r := by
  simp only [bboxYMax, max_comm (q 1) (r 1)]

private lemma bboxWidth_swap_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxWidth p r q = bboxWidth p q r := by
  simp only [bboxWidth, bboxXMax_swap_right, bboxXMin_swap_right]

private lemma bboxHeight_swap_right (p q r : EuclideanSpace ℝ (Fin 2)) :
    bboxHeight p r q = bboxHeight p q r := by
  simp only [bboxHeight, bboxYMax_swap_right, bboxYMin_swap_right]

private lemma pigeonhole_corner_real (x1 x2 x3 y1 y2 y3 : ℝ) :
    ((x1 = min x1 (min x2 x3) ∨ x1 = max x1 (max x2 x3)) ∧
      (y1 = min y1 (min y2 y3) ∨ y1 = max y1 (max y2 y3))) ∨
    ((x2 = min x1 (min x2 x3) ∨ x2 = max x1 (max x2 x3)) ∧
      (y2 = min y1 (min y2 y3) ∨ y2 = max y1 (max y2 y3))) ∨
    ((x3 = min x1 (min x2 x3) ∨ x3 = max x1 (max x2 x3)) ∧
      (y3 = min y1 (min y2 y3) ∨ y3 = max y1 (max y2 y3))) := by
  simp only [min_def, max_def]
  split_ifs <;> simp_all <;> linarith

private lemma exists_corner_vertex (p q r : EuclideanSpace ℝ (Fin 2)) :
    ∃ a b c : EuclideanSpace ℝ (Fin 2),
      planeTriangleArea a b c = planeTriangleArea p q r ∧
      bboxWidth a b c = bboxWidth p q r ∧
      bboxHeight a b c = bboxHeight p q r ∧
      (a 0 = bboxXMin a b c ∨ a 0 = bboxXMax a b c) ∧
      (a 1 = bboxYMin a b c ∨ a 1 = bboxYMax a b c) := by
  rcases pigeonhole_corner_real (p 0) (q 0) (r 0) (p 1) (q 1) (r 1) with hp | hq | hr
  · exact ⟨p, q, r, rfl, rfl, rfl, hp.1, hp.2⟩
  · refine ⟨q, p, r, planeTriangleArea_swap_left p q r, bboxWidth_swap_left p q r,
      bboxHeight_swap_left p q r, ?_, ?_⟩
    · rw [bboxXMin_swap_left, bboxXMax_swap_left]; exact hq.1
    · rw [bboxYMin_swap_left, bboxYMax_swap_left]; exact hq.2
  · have harea : planeTriangleArea r p q = planeTriangleArea p q r :=
      calc
        planeTriangleArea r p q = planeTriangleArea p r q := planeTriangleArea_swap_left p r q
        _ = planeTriangleArea p q r := planeTriangleArea_swap_right p q r
    have hw : bboxWidth r p q = bboxWidth p q r :=
      calc
        bboxWidth r p q = bboxWidth p r q := bboxWidth_swap_left p r q
        _ = bboxWidth p q r := bboxWidth_swap_right p q r
    have hh : bboxHeight r p q = bboxHeight p q r :=
      calc
        bboxHeight r p q = bboxHeight p r q := bboxHeight_swap_left p r q
        _ = bboxHeight p q r := bboxHeight_swap_right p q r
    refine ⟨r, p, q, harea, hw, hh, ?_, ?_⟩
    · rw [bboxXMin_swap_left, bboxXMin_swap_right, bboxXMax_swap_left, bboxXMax_swap_right]
      exact hr.1
    · rw [bboxYMin_swap_left, bboxYMin_swap_right, bboxYMax_swap_left, bboxYMax_swap_right]
      exact hr.2

/-- **Bounding box area lemma** (`JMO_CMJ_09_10.tex:214-217`, `fig-jmo4-bbox.pdf`):
the area of triangle `ABC` is at most half the area `(1 / 2) * ℓ * w` of its axis-parallel
bounding box. -/
theorem planeTriangleArea_le_half_bbox (p q r : EuclideanSpace ℝ (Fin 2)) :
    planeTriangleArea p q r ≤ (1 / 2 : ℝ) * bboxHeight p q r * bboxWidth p q r := by
  obtain ⟨A, B, C, harea_eq, hw_eq, hh_eq, hAx, hAy⟩ := exists_corner_vertex p q r
  rw [← harea_eq, ← hw_eq, ← hh_eq]
  set xmin := bboxXMin A B C
  set xmax := bboxXMax A B C
  set ymin := bboxYMin A B C
  set ymax := bboxYMax A B C
  set xopp := xmin + xmax - A 0
  set yopp := ymin + ymax - A 1
  have hw_abs : |xopp - A 0| = bboxWidth A B C := by
    have hle : xmin ≤ xmax := le_trans (min_le_left _ _) (le_max_left _ _)
    rcases hAx with h | h
    · have hdiff : xopp - A 0 = xmax - xmin := by dsimp [xopp]; linarith
      rw [hdiff, abs_of_nonneg (sub_nonneg.mpr hle)]
      rfl
    · have hdiff : xopp - A 0 = -(xmax - xmin) := by dsimp [xopp]; linarith
      rw [hdiff, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]
      rfl
  have hh_abs : |yopp - A 1| = bboxHeight A B C := by
    have hle : ymin ≤ ymax := le_trans (min_le_left _ _) (le_max_left _ _)
    rcases hAy with h | h
    · have hdiff : yopp - A 1 = ymax - ymin := by dsimp [yopp]; linarith
      rw [hdiff, abs_of_nonneg (sub_nonneg.mpr hle)]
      rfl
    · have hdiff : yopp - A 1 = -(ymax - ymin) := by dsimp [yopp]; linarith
      rw [hdiff, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)]
      rfl
  have h_box_area : |yopp - A 1| * |xopp - A 0| = (ymax - ymin) * (xmax - xmin) := by
    rw [hh_abs, hw_abs]
    rfl
  -- Case 1: if one vertex is at the opposite corner `Y = (xopp, yopp)`, then
  -- `planeTriangleArea A Y D ≤ (1 / 2) * bboxHeight A B C * bboxWidth A B C` for any `D` in the
  -- box.
  have h_opp_corner : ∀ D : EuclideanSpace ℝ (Fin 2),
      xmin ≤ D 0 → D 0 ≤ xmax → ymin ≤ D 1 → D 1 ≤ ymax →
      (1 / 2 : ℝ) * |(xopp - A 0) * (D 1 - A 1) - (D 0 - A 0) * (yopp - A 1)| ≤
        (1 / 2 : ℝ) * bboxHeight A B C * bboxWidth A B C := by
    intro D hDx0 hDx1 hDy0 hDy1
    have hprod_bound :
        |(xopp - A 0) * (D 1 - A 1) - (D 0 - A 0) * (yopp - A 1)| ≤
          |yopp - A 1| * |xopp - A 0| := by
      rw [h_box_area, abs_le]
      rcases hAx with hxA | hxA <;> rcases hAy with hyA | hyA
      · have hsx : xopp - A 0 = xmax - xmin := by dsimp [xopp]; linarith
        have hsy : yopp - A 1 = ymax - ymin := by dsimp [yopp]; linarith
        have hu0 : 0 ≤ (xopp - A 0) * (D 1 - A 1) := by
          rw [hsx]; exact mul_nonneg (by linarith) (by linarith)
        have hu1 : (xopp - A 0) * (D 1 - A 1) ≤ (ymax - ymin) * (xmax - xmin) := by
          rw [hsx]; nlinarith
        have hv0 : 0 ≤ (D 0 - A 0) * (yopp - A 1) := by
          rw [hsy]; exact mul_nonneg (by linarith) (by linarith)
        have hv1 : (D 0 - A 0) * (yopp - A 1) ≤ (ymax - ymin) * (xmax - xmin) := by
          rw [hsy]; nlinarith
        constructor <;> linarith
      · have hsx : xopp - A 0 = xmax - xmin := by dsimp [xopp]; linarith
        have hsy : yopp - A 1 = -(ymax - ymin) := by dsimp [yopp]; linarith
        have hu0 : (xopp - A 0) * (D 1 - A 1) ≤ 0 := by
          rw [hsx]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have hu1 : -((ymax - ymin) * (xmax - xmin)) ≤ (xopp - A 0) * (D 1 - A 1) := by
          rw [hsx]; nlinarith
        have hv0 : (D 0 - A 0) * (yopp - A 1) ≤ 0 := by
          rw [hsy]; nlinarith
        have hv1 : -((ymax - ymin) * (xmax - xmin)) ≤ (D 0 - A 0) * (yopp - A 1) := by
          rw [hsy]; nlinarith
        constructor <;> linarith
      · have hsx : xopp - A 0 = -(xmax - xmin) := by dsimp [xopp]; linarith
        have hsy : yopp - A 1 = ymax - ymin := by dsimp [yopp]; linarith
        have hu0 : (xopp - A 0) * (D 1 - A 1) ≤ 0 := by
          rw [hsx]; nlinarith
        have hu1 : -((ymax - ymin) * (xmax - xmin)) ≤ (xopp - A 0) * (D 1 - A 1) := by
          rw [hsx]; nlinarith
        have hv0 : (D 0 - A 0) * (yopp - A 1) ≤ 0 := by
          rw [hsy]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have hv1 : -((ymax - ymin) * (xmax - xmin)) ≤ (D 0 - A 0) * (yopp - A 1) := by
          rw [hsy]; nlinarith
        constructor <;> linarith
      · have hsx : xopp - A 0 = -(xmax - xmin) := by dsimp [xopp]; linarith
        have hsy : yopp - A 1 = -(ymax - ymin) := by dsimp [yopp]; linarith
        have hu0 : 0 ≤ (xopp - A 0) * (D 1 - A 1) := by
          rw [hsx]; nlinarith
        have hu1 : (xopp - A 0) * (D 1 - A 1) ≤ (ymax - ymin) * (xmax - xmin) := by
          rw [hsx]; nlinarith
        have hv0 : 0 ≤ (D 0 - A 0) * (yopp - A 1) := by
          rw [hsy]; nlinarith
        have hv1 : (D 0 - A 0) * (yopp - A 1) ≤ (ymax - ymin) * (xmax - xmin) := by
          rw [hsy]; nlinarith
        constructor <;> linarith
    rw [← hh_abs, ← hw_abs]
    linarith
  -- Case 2: if `B'` lies on side `XY` (`B' 0 = xopp`) and `C'` lies on side `YZ`
  -- (`C' 1 = yopp`), then `planeTriangleArea A B' C' ≤ planeTriangleArea A B' Z = (1/2) * ℓ * w`.
  have h_sides_XY_YZ : ∀ B' C' : EuclideanSpace ℝ (Fin 2),
      B' 0 = xopp → ymin ≤ B' 1 → B' 1 ≤ ymax →
      C' 1 = yopp → xmin ≤ C' 0 → C' 0 ≤ xmax →
      planeTriangleArea A B' C' ≤ (1 / 2 : ℝ) * bboxHeight A B C * bboxWidth A B C := by
    intro B' C' hBx hBy0 hBy1 hCy hCx0 hCx1
    rw [planeTriangleArea_eq_shoelace, hBx, hCy]
    have hdet :
        |(xopp - A 0) * (yopp - A 1) - (C' 0 - A 0) * (B' 1 - A 1)| ≤
          |yopp - A 1| * |xopp - A 0| := by
      rw [h_box_area, abs_le]
      rcases hAx with hxA | hxA <;> rcases hAy with hyA | hyA
      · have hsx : xopp - A 0 = xmax - xmin := by dsimp [xopp]; linarith
        have hsy : yopp - A 1 = ymax - ymin := by dsimp [yopp]; linarith
        have h1 : 0 ≤ (C' 0 - A 0) * (B' 1 - A 1) := mul_nonneg (by linarith) (by linarith)
        have h2 : (C' 0 - A 0) * (B' 1 - A 1) ≤ (xmax - xmin) * (ymax - ymin) := by nlinarith
        rw [hsx, hsy]
        constructor <;> linarith
      · have hsx : xopp - A 0 = xmax - xmin := by dsimp [xopp]; linarith
        have hsy : yopp - A 1 = -(ymax - ymin) := by dsimp [yopp]; linarith
        have h1 : (C' 0 - A 0) * (B' 1 - A 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have h2 : -((xmax - xmin) * (ymax - ymin)) ≤ (C' 0 - A 0) * (B' 1 - A 1) := by nlinarith
        rw [hsx, hsy]
        constructor <;> linarith
      · have hsx : xopp - A 0 = -(xmax - xmin) := by dsimp [xopp]; linarith
        have hsy : yopp - A 1 = ymax - ymin := by dsimp [yopp]; linarith
        have h1 : (C' 0 - A 0) * (B' 1 - A 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have h2 : -((xmax - xmin) * (ymax - ymin)) ≤ (C' 0 - A 0) * (B' 1 - A 1) := by nlinarith
        rw [hsx, hsy]
        constructor <;> linarith
      · have hsx : xopp - A 0 = -(xmax - xmin) := by dsimp [xopp]; linarith
        have hsy : yopp - A 1 = -(ymax - ymin) := by dsimp [yopp]; linarith
        have h1 : 0 ≤ (C' 0 - A 0) * (B' 1 - A 1) := by nlinarith
        have h2 : (C' 0 - A 0) * (B' 1 - A 1) ≤ (xmax - xmin) * (ymax - ymin) := by nlinarith
        rw [hsx, hsy]
        constructor <;> linarith
    rw [← hh_abs, ← hw_abs]
    linarith
  have hBx0 : xmin ≤ B 0 := min_le_of_right_le (min_le_left _ _)
  have hBx1 : B 0 ≤ xmax := le_max_of_le_right (le_max_left _ _)
  have hBy0 : ymin ≤ B 1 := min_le_of_right_le (min_le_left _ _)
  have hBy1 : B 1 ≤ ymax := le_max_of_le_right (le_max_left _ _)
  have hCx0 : xmin ≤ C 0 := min_le_of_right_le (min_le_right _ _)
  have hCx1 : C 0 ≤ xmax := le_max_of_le_right (le_max_right _ _)
  have hCy0 : ymin ≤ C 1 := min_le_of_right_le (min_le_right _ _)
  have hCy1 : C 1 ≤ ymax := le_max_of_le_right (le_max_right _ _)
  have h_opp_x : B 0 = xopp ∨ C 0 = xopp := by
    rcases hAx with hxA | hxA
    · have hmax : A 0 = xmax ∨ B 0 = xmax ∨ C 0 = xmax := by
        dsimp [xmax, bboxXMax]
        simp only [max_def]
        split_ifs <;> simp
      rcases hmax with hAmax | hBmax | hCmax
      · left; dsimp [xopp]; linarith
      · left; dsimp [xopp]; linarith
      · right; dsimp [xopp]; linarith
    · have hmin : A 0 = xmin ∨ B 0 = xmin ∨ C 0 = xmin := by
        dsimp [xmin, bboxXMin]
        simp only [min_def]
        split_ifs <;> simp
      rcases hmin with hAmin | hBmin | hCmin
      · left; dsimp [xopp]; linarith
      · left; dsimp [xopp]; linarith
      · right; dsimp [xopp]; linarith
  have h_opp_y : B 1 = yopp ∨ C 1 = yopp := by
    rcases hAy with hyA | hyA
    · have hmax : A 1 = ymax ∨ B 1 = ymax ∨ C 1 = ymax := by
        dsimp [ymax, bboxYMax]
        simp only [max_def]
        split_ifs <;> simp
      rcases hmax with hAmax | hBmax | hCmax
      · left; dsimp [yopp]; linarith
      · left; dsimp [yopp]; linarith
      · right; dsimp [yopp]; linarith
    · have hmin : A 1 = ymin ∨ B 1 = ymin ∨ C 1 = ymin := by
        dsimp [ymin, bboxYMin]
        simp only [min_def]
        split_ifs <;> simp
      rcases hmin with hAmin | hBmin | hCmin
      · left; dsimp [yopp]; linarith
      · left; dsimp [yopp]; linarith
      · right; dsimp [yopp]; linarith
  rcases h_opp_x with hBx | hCx <;> rcases h_opp_y with hBy | hCy
  · rw [planeTriangleArea_eq_shoelace, hBx, hBy]
    exact h_opp_corner C hCx0 hCx1 hCy0 hCy1
  · exact h_sides_XY_YZ B C hBx hBy0 hBy1 hCy hCx0 hCx1
  · rw [← planeTriangleArea_swap_right]
    exact h_sides_XY_YZ C B hCx hCy0 hCy1 hBy hBx0 hBx1
  · rw [← planeTriangleArea_swap_right, planeTriangleArea_eq_shoelace, hCx, hCy]
    exact h_opp_corner B hBx0 hBx1 hBy0 hBy1

/-! ### Part 3: Move Bound and AM–GM Lower Bound -/

/-- Integer width `x_max - x_min` of the bounding box of three lattice points `A, B, C`. -/
def intBboxWidth (A B C : ℤ × ℤ) : ℤ :=
  max A.1 (max B.1 C.1) - min A.1 (min B.1 C.1)

/-- Integer height `y_max - y_min` of the bounding box of three lattice points `A, B, C`. -/
def intBboxHeight (A B C : ℤ × ℤ) : ℤ :=
  max A.2 (max B.2 C.2) - min A.2 (min B.2 C.2)

private lemma intBboxWidth_cast (A B C : ℤ × ℤ) :
    (intBboxWidth A B C : ℝ) = bboxWidth (latticePoint A) (latticePoint B) (latticePoint C) := by
  simp [intBboxWidth, bboxWidth, bboxXMax, bboxXMin, Int.cast_max, Int.cast_min]

private lemma intBboxHeight_cast (A B C : ℤ × ℤ) :
    (intBboxHeight A B C : ℝ) =
      bboxHeight (latticePoint A) (latticePoint B) (latticePoint C) := by
  simp [intBboxHeight, bboxHeight, bboxYMax, bboxYMin, Int.cast_max, Int.cast_min]

private lemma int_span3_step_first {x x' y z : ℤ} (h : x' = x + 1 ∨ x' = x - 1) :
    max x' (max y z) - min x' (min y z) ≤ max x (max y z) - min x (min y z) + 1 := by
  omega

private lemma int_span3_comm12 (x y z : ℤ) :
    max y (max x z) - min y (min x z) = max x (max y z) - min x (min y z) := by
  simp only [max_left_comm, min_left_comm]

private lemma int_span3_comm13 (x y z : ℤ) :
    max z (max y x) - min z (min y x) = max x (max y z) - min x (min y z) := by
  omega

private lemma intBbox_step_le {A B C A' B' C' : ℤ × ℤ}
    (hstep : PinMoveStep (A, B, C) (A', B', C')) :
    intBboxHeight A' B' C' + intBboxWidth A' B' C' ≤
      intBboxHeight A B C + intBboxWidth A B C + 1 := by
  dsimp only [intBboxHeight, intBboxWidth]
  rcases hstep with hadj | hadj | hadj
  · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; linarith [int_span3_step_first (y := B.1) (z := C.1) (Or.inl h1)]
    · rw [h2]; linarith [int_span3_step_first (y := B.1) (z := C.1) (Or.inr h1)]
    · rw [h1]; linarith [int_span3_step_first (y := B.2) (z := C.2) (Or.inl h2)]
    · rw [h1]; linarith [int_span3_step_first (y := B.2) (z := C.2) (Or.inr h2)]
  · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, ← int_span3_comm12 A.1 B'.1 C.1, ← int_span3_comm12 A.1 B.1 C.1]
      linarith [int_span3_step_first (y := A.1) (z := C.1) (Or.inl h1)]
    · rw [h2, ← int_span3_comm12 A.1 B'.1 C.1, ← int_span3_comm12 A.1 B.1 C.1]
      linarith [int_span3_step_first (y := A.1) (z := C.1) (Or.inr h1)]
    · rw [h1, ← int_span3_comm12 A.2 B'.2 C.2, ← int_span3_comm12 A.2 B.2 C.2]
      linarith [int_span3_step_first (y := A.2) (z := C.2) (Or.inl h2)]
    · rw [h1, ← int_span3_comm12 A.2 B'.2 C.2, ← int_span3_comm12 A.2 B.2 C.2]
      linarith [int_span3_step_first (y := A.2) (z := C.2) (Or.inr h2)]
  · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, ← int_span3_comm13 A.1 B.1 C'.1, ← int_span3_comm13 A.1 B.1 C.1]
      linarith [int_span3_step_first (y := B.1) (z := A.1) (Or.inl h1)]
    · rw [h2, ← int_span3_comm13 A.1 B.1 C'.1, ← int_span3_comm13 A.1 B.1 C.1]
      linarith [int_span3_step_first (y := B.1) (z := A.1) (Or.inr h1)]
    · rw [h1, ← int_span3_comm13 A.2 B.2 C'.2, ← int_span3_comm13 A.2 B.2 C.2]
      linarith [int_span3_step_first (y := B.2) (z := A.2) (Or.inl h2)]
    · rw [h1, ← int_span3_comm13 A.2 B.2 C'.2, ← int_span3_comm13 A.2 B.2 C.2]
      linarith [int_span3_step_first (y := B.2) (z := A.2) (Or.inr h2)]

/-- After `n` moves from `((0, 0), (0, 0), (0, 0))`, the sum `ℓ + w` of the bounding box
dimensions is at most `n`. -/
theorem bboxHeight_add_bboxWidth_le_of_reachable {n : ℕ} {A B C : ℤ × ℤ}
    (hreach : ReachableInMoves n A B C) :
    bboxHeight (latticePoint A) (latticePoint B) (latticePoint C) +
      bboxWidth (latticePoint A) (latticePoint B) (latticePoint C) ≤ (n : ℝ) := by
  have hint : intBboxHeight A B C + intBboxWidth A B C ≤ (n : ℤ) := by
    induction hreach with
    | zero =>
      simp [intBboxHeight, intBboxWidth]
    | @succ k A B C A' B' C' _ hstep ih =>
      have hstep_le := intBbox_step_le hstep
      omega
  rw [← intBboxHeight_cast, ← intBboxWidth_cast]
  exact_mod_cast hint

/-- **Lower bound (`JMO_CMJ_09_10.tex:218-222`)**: if triangle `ABC` has area `2021` and is
reachable in `n` moves, then `128 ≤ n`. -/
theorem lower_bound_128 {n : ℕ} {A B C : ℤ × ℤ}
    (hreach : ReachableInMoves n A B C) (harea : triangleArea A B C = 2021) :
    128 ≤ n := by
  set w := bboxWidth (latticePoint A) (latticePoint B) (latticePoint C)
  set l := bboxHeight (latticePoint A) (latticePoint B) (latticePoint C)
  have h1 : (2021 : ℝ) ≤ (1 / 2 : ℝ) * l * w := by
    rw [← harea, triangleArea_def]
    exact planeTriangleArea_le_half_bbox (latticePoint A) (latticePoint B) (latticePoint C)
  have h2 : (1 / 2 : ℝ) * l * w ≤ (1 / 8 : ℝ) * (l + w) ^ 2 := by
    nlinarith [sq_nonneg (l - w)]
  have hlw_nonneg : 0 ≤ l + w := by
    have hw0 : 0 ≤ w := by
      dsimp [w, bboxWidth, bboxXMax, bboxXMin]
      linarith [min_le_left (latticePoint A 0) (min (latticePoint B 0) (latticePoint C 0)),
        le_max_left (latticePoint A 0) (max (latticePoint B 0) (latticePoint C 0))]
    have hl0 : 0 ≤ l := by
      dsimp [l, bboxHeight, bboxYMax, bboxYMin]
      linarith [min_le_left (latticePoint A 1) (min (latticePoint B 1) (latticePoint C 1)),
        le_max_left (latticePoint A 1) (max (latticePoint B 1) (latticePoint C 1))]
    linarith
  have h3 : l + w ≤ (n : ℝ) := bboxHeight_add_bboxWidth_le_of_reachable hreach
  have h4 : (1 / 8 : ℝ) * (l + w) ^ 2 ≤ (1 / 8 : ℝ) * (n : ℝ) ^ 2 := by
    nlinarith
  have hnsq : (16168 : ℝ) ≤ (n : ℝ) ^ 2 := by linarith
  by_contra hlt
  push Not at hlt
  have hnle : (n : ℝ) ≤ 127 := by exact_mod_cast Nat.le_of_lt_succ hlt
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-! ### Part 4: Main Theorem -/

/-- **Problem 4 (`arXiv:2406.11094v1`, JMO 2021 Problem 4)**: the least number of unit-distance
lattice moves required to move three pins from the origin `(0, 0)` to the vertices of a triangle
of area `2021` is `128`. -/
theorem problem4_isLeast :
    IsLeast {n : ℕ | ∃ A B C : ℤ × ℤ, ReachableInMoves n A B C ∧ triangleArea A B C = 2021} 128 :=
  ⟨⟨(-3, -18), (61, 0), (0, 46), achievable_128⟩,
    fun _ ⟨_, _, _, hreach, harea⟩ ↦ lower_bound_128 hreach harea⟩

/-- Characterization of lower bounds on the number of moves needed to achieve triangle area
`2021`. -/
theorem problem4_lower_bound_iff (m : ℕ) :
    m ∈ lowerBounds
      {n : ℕ | ∃ A B C : ℤ × ℤ, ReachableInMoves n A B C ∧ triangleArea A B C = 2021} ↔
      m ≤ 128 :=
  ⟨fun hm ↦ hm problem4_isLeast.1, fun hm _ hn ↦ le_trans hm (problem4_isLeast.2 hn)⟩

/-- Infimum characterization of the minimum number of moves (`sInf = 128`). -/
theorem problem4_sInf_eq :
    sInf {n : ℕ | ∃ A B C : ℤ × ℤ, ReachableInMoves n A B C ∧ triangleArea A B C = 2021} = 128 :=
  problem4_isLeast.csInf_eq

end Papers.arxiv_2406_11094
