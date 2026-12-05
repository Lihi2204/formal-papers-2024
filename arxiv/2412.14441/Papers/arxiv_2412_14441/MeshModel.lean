module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine-Grained 2-D and 3-D Mesh-Connected Computer Models

This module formalizes the synchronous fine-grained 2-dimensional and 3-dimensional mesh-connected
computer models from Section 2 (`sec:basic`) and Section 3 (`sec:mult`) of Quentin F. Stout,
"Fine-Grained Computation in 3-Space: Matrix Multiplication and Graph Problems"
(`arXiv:2412.14441`).

## Main definitions

* `Papers.arxiv_2412_14441.Coord2D`, `Papers.arxiv_2412_14441.Coord3D`: processor coordinates
  in square `L × L` and cubical `L × L × L` meshes.
* `Papers.arxiv_2412_14441.Dir2D`, `Papers.arxiv_2412_14441.Dir3D`: the 4 and 6 grid-adjacent
  neighbor directions.
* `Papers.arxiv_2412_14441.dist2D`, `Papers.arxiv_2412_14441.dist3D`: Manhattan (`L₁`) distance
  between mesh processors.
* `Papers.arxiv_2412_14441.Mesh2D`, `Papers.arxiv_2412_14441.Mesh3D`: synchronous nearest-
  neighbor mesh programs and execution semantics (`run`).
* `Papers.arxiv_2412_14441.AlgebraicMesh2D`, `Papers.arxiv_2412_14441.AlgebraicMesh3D`:
  polymorphic black-box `(⊕, ⊗)` fine-grained mesh programs with constant register count and
  bounded per-step operations.
* `Papers.arxiv_2412_14441.RingMesh3D`: polymorphic fine-grained 3-D mesh programs over an
  arbitrary ring with constant register count.
* `Papers.arxiv_2412_14441.generalMatMul`: general `(⊕, ⊗)` matrix multiplication for an
  associative operation `⊕` and arbitrary binary operation `⊗`.

## Main results

* `Papers.arxiv_2412_14441.mesh2D_lightCone`, `Papers.arxiv_2412_14441.mesh3D_lightCone`:
  causal light-cone bounds — processor state after `T` steps depends only on initial inputs within
  `L₁` distance `T`.
* `Papers.arxiv_2412_14441.card_ball2D_le`, `Papers.arxiv_2412_14441.card_ball3D_le`:
  volume bounds `(2 * r + 1)^2` and `(2 * r + 1)^3` on Manhattan balls.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Grid Coordinates, Neighbors, and Manhattan Distance -/

/-- Coordinates of a processor in a square `L × L` 2-dimensional mesh. -/
abbrev Coord2D (L : ℕ) : Type := Fin L × Fin L

/-- Coordinates of a processor in a cubical `L × L × L` 3-dimensional mesh. -/
abbrev Coord3D (L : ℕ) : Type := Fin L × Fin L × Fin L

/-- The 4 orthogonal neighbor directions in a 2-dimensional mesh. -/
inductive Dir2D : Type
  | xp | xm | yp | ym
  deriving DecidableEq

/-- The 6 orthogonal neighbor directions in a 3-dimensional mesh. -/
inductive Dir3D : Type
  | xp | xm | yp | ym | zp | zm
  deriving DecidableEq

/-- Equivalence between `Dir2D` and `Fin 4`. -/
@[expose] def Dir2D.equivFin : Dir2D ≃ Fin 4 where
  toFun
    | .xp => 0
    | .xm => 1
    | .yp => 2
    | .ym => 3
  invFun
    | ⟨0, _⟩ => .xp
    | ⟨1, _⟩ => .xm
    | ⟨2, _⟩ => .yp
    | ⟨3, _⟩ => .ym
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Equivalence between `Dir3D` and `Fin 6`. -/
@[expose] def Dir3D.equivFin : Dir3D ≃ Fin 6 where
  toFun
    | .xp => 0
    | .xm => 1
    | .yp => 2
    | .ym => 3
    | .zp => 4
    | .zm => 5
  invFun
    | ⟨0, _⟩ => .xp
    | ⟨1, _⟩ => .xm
    | ⟨2, _⟩ => .yp
    | ⟨3, _⟩ => .ym
    | ⟨4, _⟩ => .zp
    | ⟨5, _⟩ => .zm
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeDir2D : Fintype Dir2D := Fintype.ofEquiv (Fin 4) Dir2D.equivFin.symm

instance instFintypeDir3D : Fintype Dir3D := Fintype.ofEquiv (Fin 6) Dir3D.equivFin.symm

/-- The cardinality of 2-D mesh neighbor directions is 4. -/
@[simp] theorem card_dir2D : Fintype.card Dir2D = 4 := by
  rw [Fintype.card_congr Dir2D.equivFin, Fintype.card_fin]

/-- The cardinality of 3-D mesh neighbor directions is 6. -/
@[simp] theorem card_dir3D : Fintype.card Dir3D = 6 := by
  rw [Fintype.card_congr Dir3D.equivFin, Fintype.card_fin]

/-- The number of processors in a square `L × L` 2-D mesh is `L ^ 2`. -/
theorem card_coord2D (L : ℕ) : Fintype.card (Coord2D L) = L ^ 2 := by
  simp [Coord2D, sq]

/-- The number of processors in a cubical `L × L × L` 3-D mesh is `L ^ 3`. -/
theorem card_coord3D (L : ℕ) : Fintype.card (Coord3D L) = L ^ 3 := by
  simp only [Coord3D, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Immediate neighbor of a 2-D mesh processor in direction `d`, or `none` off the boundary. -/
@[expose] def neighbor2D {L : ℕ} (p : Coord2D L) (d : Dir2D) : Option (Coord2D L) :=
  match d with
  | .xp => if h : p.1.val + 1 < L then some (⟨p.1.val + 1, h⟩, p.2) else none
  | .xm => if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none
  | .yp => if h : p.2.val + 1 < L then some (p.1, ⟨p.2.val + 1, h⟩) else none
  | .ym => if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none

@[simp] theorem neighbor2D_xp {L : ℕ} (p : Coord2D L) :
    neighbor2D p .xp = if h : p.1.val + 1 < L then some (⟨p.1.val + 1, h⟩, p.2) else none := rfl

@[simp] theorem neighbor2D_xm {L : ℕ} (p : Coord2D L) :
    neighbor2D p .xm = if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none := rfl

@[simp] theorem neighbor2D_yp {L : ℕ} (p : Coord2D L) :
    neighbor2D p .yp = if h : p.2.val + 1 < L then some (p.1, ⟨p.2.val + 1, h⟩) else none := rfl

@[simp] theorem neighbor2D_ym {L : ℕ} (p : Coord2D L) :
    neighbor2D p .ym = if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none := rfl

/-- Immediate neighbor of a 3-D mesh processor in direction `d`, or `none` off the boundary. -/
@[expose] def neighbor3D {L : ℕ} (p : Coord3D L) (d : Dir3D) : Option (Coord3D L) :=
  match d with
  | .xp => if h : p.1.val + 1 < L then some (⟨p.1.val + 1, h⟩, p.2.1, p.2.2) else none
  | .xm => if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2) else none
  | .yp => if h : p.2.1.val + 1 < L then some (p.1, ⟨p.2.1.val + 1, h⟩, p.2.2) else none
  | .ym => if h : 0 < p.2.1.val then some (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2) else none
  | .zp => if h : p.2.2.val + 1 < L then some (p.1, p.2.1, ⟨p.2.2.val + 1, h⟩) else none
  | .zm => if h : 0 < p.2.2.val then some (p.1, p.2.1, ⟨p.2.2.val - 1, by omega⟩) else none

@[simp] theorem neighbor3D_xp {L : ℕ} (p : Coord3D L) :
    neighbor3D p .xp =
      if h : p.1.val + 1 < L then some (⟨p.1.val + 1, h⟩, p.2.1, p.2.2) else none := rfl

@[simp] theorem neighbor3D_xm {L : ℕ} (p : Coord3D L) :
    neighbor3D p .xm =
      if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2.1, p.2.2) else none := rfl

@[simp] theorem neighbor3D_yp {L : ℕ} (p : Coord3D L) :
    neighbor3D p .yp =
      if h : p.2.1.val + 1 < L then some (p.1, ⟨p.2.1.val + 1, h⟩, p.2.2) else none := rfl

@[simp] theorem neighbor3D_ym {L : ℕ} (p : Coord3D L) :
    neighbor3D p .ym =
      if h : 0 < p.2.1.val then some (p.1, ⟨p.2.1.val - 1, by omega⟩, p.2.2) else none := rfl

@[simp] theorem neighbor3D_zp {L : ℕ} (p : Coord3D L) :
    neighbor3D p .zp =
      if h : p.2.2.val + 1 < L then some (p.1, p.2.1, ⟨p.2.2.val + 1, h⟩) else none := rfl

@[simp] theorem neighbor3D_zm {L : ℕ} (p : Coord3D L) :
    neighbor3D p .zm =
      if h : 0 < p.2.2.val then some (p.1, p.2.1, ⟨p.2.2.val - 1, by omega⟩) else none := rfl

/-- Manhattan (`L₁`) distance between two 2-D mesh processors. -/
@[expose] def dist2D {L : ℕ} (p q : Coord2D L) : ℕ :=
  Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val

/-- Manhattan (`L₁`) distance between two 3-D mesh processors. -/
@[expose] def dist3D {L : ℕ} (p q : Coord3D L) : ℕ :=
  Nat.dist p.1.val q.1.val + Nat.dist p.2.1.val q.2.1.val + Nat.dist p.2.2.val q.2.2.val

theorem dist3D_eq {L : ℕ} (p q : Coord3D L) :
    dist3D p q =
      Nat.dist p.1.val q.1.val + Nat.dist p.2.1.val q.2.1.val + Nat.dist p.2.2.val q.2.2.val := rfl

@[simp] theorem dist2D_self {L : ℕ} (p : Coord2D L) : dist2D p p = 0 := by
  simp [dist2D]

@[simp] theorem dist3D_self {L : ℕ} (p : Coord3D L) : dist3D p p = 0 := by
  simp [dist3D]

theorem dist2D_comm {L : ℕ} (p q : Coord2D L) : dist2D p q = dist2D q p := by
  simp only [dist2D, Nat.dist_comm]

theorem dist3D_comm {L : ℕ} (p q : Coord3D L) : dist3D p q = dist3D q p := by
  simp only [dist3D, Nat.dist_comm]

private theorem nat_dist_triangle (a b c : ℕ) : Nat.dist a c ≤ Nat.dist a b + Nat.dist b c := by
  dsimp only [Nat.dist]
  omega

theorem dist2D_triangle {L : ℕ} (p q r : Coord2D L) :
    dist2D p r ≤ dist2D p q + dist2D q r := by
  have h1 := nat_dist_triangle p.1.val q.1.val r.1.val
  have h2 := nat_dist_triangle p.2.val q.2.val r.2.val
  dsimp only [dist2D]
  omega

theorem dist3D_triangle {L : ℕ} (p q r : Coord3D L) :
    dist3D p r ≤ dist3D p q + dist3D q r := by
  have h1 := nat_dist_triangle p.1.val q.1.val r.1.val
  have h2 := nat_dist_triangle p.2.1.val q.2.1.val r.2.1.val
  have h3 := nat_dist_triangle p.2.2.val q.2.2.val r.2.2.val
  dsimp only [dist3D]
  omega

theorem dist2D_eq_zero {L : ℕ} {p q : Coord2D L} (h : dist2D p q = 0) : p = q := by
  dsimp only [dist2D] at h
  have h1 : Nat.dist p.1.val q.1.val = 0 := by omega
  have h2 : Nat.dist p.2.val q.2.val = 0 := by omega
  exact Prod.ext (Fin.ext (Nat.eq_of_dist_eq_zero h1)) (Fin.ext (Nat.eq_of_dist_eq_zero h2))

theorem dist3D_eq_zero {L : ℕ} {p q : Coord3D L} (h : dist3D p q = 0) : p = q := by
  dsimp only [dist3D] at h
  have h1 : Nat.dist p.1.val q.1.val = 0 := by omega
  have h2 : Nat.dist p.2.1.val q.2.1.val = 0 := by omega
  have h3 : Nat.dist p.2.2.val q.2.2.val = 0 := by omega
  exact Prod.ext (Fin.ext (Nat.eq_of_dist_eq_zero h1))
    (Prod.ext (Fin.ext (Nat.eq_of_dist_eq_zero h2)) (Fin.ext (Nat.eq_of_dist_eq_zero h3)))

/-- Every immediate 2-D neighbor lies at Manhattan distance exactly 1. -/
theorem dist2D_of_neighbor2D {L : ℕ} {p q : Coord2D L} {d : Dir2D}
    (h : neighbor2D p d = some q) : dist2D p q = 1 := by
  cases d <;> simp only [neighbor2D] at h <;> split at h <;> simp_all only [Option.some.injEq,
    reduceCtorEq] <;> subst h <;> simp only [dist2D, Nat.dist] <;> omega

/-- Every immediate 3-D neighbor lies at Manhattan distance exactly 1. -/
theorem dist3D_of_neighbor3D {L : ℕ} {p q : Coord3D L} {d : Dir3D}
    (h : neighbor3D p d = some q) : dist3D p q = 1 := by
  cases d <;> simp only [neighbor3D] at h <;> split at h <;> simp_all only [Option.some.injEq,
    reduceCtorEq] <;> subst h <;> simp only [dist3D, Nat.dist] <;> omega

/-- Every 2-D neighbor relation is symmetric: if `dist2D p q = 1`, `q` is a `neighbor2D` of `p`. -/
theorem exists_dir2D_of_dist2D_eq_one {L : ℕ} {p q : Coord2D L} (h : dist2D p q = 1) :
    ∃ d : Dir2D, neighbor2D p d = some q := by
  dsimp only [dist2D, Nat.dist] at h
  by_cases h1 : q.1.val = p.1.val + 1
  · refine ⟨.xp, ?_⟩
    simp only [neighbor2D_xp, h1 ▸ q.1.isLt, dite_true, Option.some.injEq]; ext <;> dsimp <;> omega
  · by_cases h2 : p.1.val = q.1.val + 1
    · refine ⟨.xm, ?_⟩
      simp only [neighbor2D_xm, show 0 < p.1.val by omega, dite_true, Option.some.injEq]
      ext <;> dsimp <;> omega
    · by_cases h3 : q.2.val = p.2.val + 1
      · refine ⟨.yp, ?_⟩
        simp only [neighbor2D_yp, h3 ▸ q.2.isLt, dite_true, Option.some.injEq]
        ext <;> dsimp <;> omega
      · refine ⟨.ym, ?_⟩
        simp only [neighbor2D_ym, show 0 < p.2.val by omega, dite_true, Option.some.injEq]
        ext <;> dsimp <;> omega

/-- Every 3-D Manhattan-distance-1 pair is connected by one of the 6 directions. -/
theorem exists_dir3D_of_dist3D_eq_one {L : ℕ} {p q : Coord3D L} (h : dist3D p q = 1) :
    ∃ d : Dir3D, neighbor3D p d = some q := by
  dsimp only [dist3D, Nat.dist] at h
  by_cases h1 : q.1.val = p.1.val + 1
  · refine ⟨.xp, ?_⟩
    simp only [neighbor3D_xp, h1 ▸ q.1.isLt, dite_true, Option.some.injEq]; ext <;> dsimp <;> omega
  · by_cases h2 : p.1.val = q.1.val + 1
    · refine ⟨.xm, ?_⟩
      simp only [neighbor3D_xm, show 0 < p.1.val by omega, dite_true, Option.some.injEq]
      ext <;> dsimp <;> omega
    · by_cases h3 : q.2.1.val = p.2.1.val + 1
      · refine ⟨.yp, ?_⟩
        simp only [neighbor3D_yp, h3 ▸ q.2.1.isLt, dite_true, Option.some.injEq]
        ext <;> dsimp <;> omega
      · by_cases h4 : p.2.1.val = q.2.1.val + 1
        · refine ⟨.ym, ?_⟩
          simp only [neighbor3D_ym, show 0 < p.2.1.val by omega, dite_true, Option.some.injEq]
          ext <;> dsimp <;> omega
        · by_cases h5 : q.2.2.val = p.2.2.val + 1
          · refine ⟨.zp, ?_⟩
            simp only [neighbor3D_zp, h5 ▸ q.2.2.isLt, dite_true, Option.some.injEq]
            ext <;> dsimp <;> omega
          · refine ⟨.zm, ?_⟩
            simp only [neighbor3D_zm, show 0 < p.2.2.val by omega, dite_true, Option.some.injEq]
            ext <;> dsimp <;> omega

/-! ### Manhattan Ball Volume Bounds -/

private theorem card_nat_dist_le (L c r : ℕ) :
    (Finset.univ.filter fun x : Fin L => Nat.dist x.val c ≤ r).card ≤ 2 * r + 1 := by
  let f : Fin L → Fin (2 * r + 1) := fun x =>
    if h : x.val + r - c < 2 * r + 1 then ⟨x.val + r - c, h⟩ else ⟨0, by omega⟩
  have hinj : Set.InjOn f {x : Fin L | Nat.dist x.val c ≤ r} := by
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq, Nat.dist] at hx hy
    have hfx : x.val + r - c < 2 * r + 1 := by omega
    have hfy : y.val + r - c < 2 * r + 1 := by omega
    simp only [f, hfx, hfy, dite_true, Fin.mk.injEq] at hxy
    exact Fin.ext (by omega)
  calc
    (Finset.univ.filter fun x : Fin L => Nat.dist x.val c ≤ r).card
        = ((Finset.univ.filter fun x : Fin L => Nat.dist x.val c ≤ r).image f).card := by
          symm
          exact Finset.card_image_of_injOn (fun x hx y hy hxy =>
            hinj (by simpa using hx) (by simpa using hy) hxy)
    _ ≤ (Finset.univ : Finset (Fin (2 * r + 1))).card := Finset.card_le_univ _
    _ = 2 * r + 1 := Fintype.card_fin _

/-- The Manhattan ball of radius `r` in a 2-D mesh has at most `(2 * r + 1) ^ 2` processors. -/
theorem card_ball2D_le {L : ℕ} (p : Coord2D L) (r : ℕ) :
    (Finset.univ.filter fun q : Coord2D L => dist2D p q ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  let S1 := Finset.univ.filter fun x : Fin L => Nat.dist x.val p.1.val ≤ r
  let S2 := Finset.univ.filter fun y : Fin L => Nat.dist y.val p.2.val ≤ r
  have hsub : (Finset.univ.filter fun q : Coord2D L => dist2D p q ≤ r) ⊆ S1 ×ˢ S2 := by
    intro q hq
    have hq' : Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val ≤ r :=
      (Finset.mem_filter.mp hq).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · rw [Nat.dist_comm]; omega
    · rw [Nat.dist_comm]; omega
  calc
    (Finset.univ.filter fun q : Coord2D L => dist2D p q ≤ r).card
        ≤ (S1 ×ˢ S2).card := Finset.card_le_card hsub
    _ = S1.card * S2.card := Finset.card_product S1 S2
    _ ≤ (2 * r + 1) * (2 * r + 1) := Nat.mul_le_mul (card_nat_dist_le _ _ _)
        (card_nat_dist_le _ _ _)
    _ = (2 * r + 1) ^ 2 := (sq _).symm

/-- The Manhattan ball of radius `r` in a 3-D mesh has at most `(2 * r + 1) ^ 3` processors. -/
theorem card_ball3D_le {L : ℕ} (p : Coord3D L) (r : ℕ) :
    (Finset.univ.filter fun q : Coord3D L => dist3D p q ≤ r).card ≤ (2 * r + 1) ^ 3 := by
  let S1 := Finset.univ.filter fun x : Fin L => Nat.dist x.val p.1.val ≤ r
  let S2 := Finset.univ.filter fun y : Fin L => Nat.dist y.val p.2.1.val ≤ r
  let S3 := Finset.univ.filter fun z : Fin L => Nat.dist z.val p.2.2.val ≤ r
  have hsub : (Finset.univ.filter fun q : Coord3D L => dist3D p q ≤ r) ⊆ S1 ×ˢ (S2 ×ˢ S3) := by
    intro q hq
    have hq' : Nat.dist p.1.val q.1.val + Nat.dist p.2.1.val q.2.1.val +
        Nat.dist p.2.2.val q.2.2.val ≤ r := (Finset.mem_filter.mp hq).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    · rw [Nat.dist_comm]; omega
    · rw [Nat.dist_comm]; omega
    · rw [Nat.dist_comm]; omega
  calc
    (Finset.univ.filter fun q : Coord3D L => dist3D p q ≤ r).card
        ≤ (S1 ×ˢ (S2 ×ˢ S3)).card := Finset.card_le_card hsub
    _ = S1.card * (S2.card * S3.card) := by rw [Finset.card_product, Finset.card_product]
    _ ≤ (2 * r + 1) * ((2 * r + 1) * (2 * r + 1)) :=
        Nat.mul_le_mul (card_nat_dist_le _ _ _)
          (Nat.mul_le_mul (card_nat_dist_le _ _ _) (card_nat_dist_le _ _ _))
    _ = (2 * r + 1) ^ 3 := by ring

/-! ### General Synchronous 2-D and 3-D Mesh Programs -/

/-- A synchronous program on an `L × L` 2-D mesh with local processor state type `State`.
At step `t`, each processor `p` updates its state using only `t`, `p`, its own state, and the
states of its at most 4 immediate orthogonal neighbors. -/
structure Mesh2D (L : ℕ) (State : Type*) where
  /-- Number of synchronous time steps executed by the program. -/
  steps : ℕ
  /-- Synchronous local transition function at step `t` and processor `p`. -/
  trans : ℕ → Coord2D L → State → (Dir2D → Option State) → State

/-- A synchronous program on an `L × L × L` 3-D mesh with local processor state type `State`.
At step `t`, each processor `p` updates its state using only `t`, `p`, its own state, and the
states of its at most 6 immediate orthogonal neighbors. -/
structure Mesh3D (L : ℕ) (State : Type*) where
  /-- Number of synchronous time steps executed by the program. -/
  steps : ℕ
  /-- Synchronous local transition function at step `t` and processor `p`. -/
  trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State

/-- Execute one synchronous step `t` of a 2-D mesh transition function. -/
@[expose] def Mesh2D.step {L : ℕ} {State : Type*}
    (trans : ℕ → Coord2D L → State → (Dir2D → Option State) → State) (t : ℕ)
    (cfg : Coord2D L → State) : Coord2D L → State :=
  fun p => trans t p (cfg p) (fun d => (neighbor2D p d).map cfg)

/-- Execute `k` synchronous steps of a 2-D mesh transition function starting at time `0`. -/
@[expose] def Mesh2D.runSteps {L : ℕ} {State : Type*}
    (trans : ℕ → Coord2D L → State → (Dir2D → Option State) → State) :
    ℕ → (Coord2D L → State) → (Coord2D L → State)
  | 0, cfg => cfg
  | t + 1, cfg => Mesh2D.step trans t (Mesh2D.runSteps trans t cfg)

/-- Execute a 2-D mesh program for all `P.steps` steps. -/
@[expose] def Mesh2D.run {L : ℕ} {State : Type*} (P : Mesh2D L State)
    (cfg : Coord2D L → State) : Coord2D L → State :=
  Mesh2D.runSteps P.trans P.steps cfg

/-- Execute one synchronous step `t` of a 3-D mesh transition function. -/
@[expose] def Mesh3D.step {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State) (t : ℕ)
    (cfg : Coord3D L → State) : Coord3D L → State :=
  fun p => trans t p (cfg p) (fun d => (neighbor3D p d).map cfg)

/-- Execute `k` synchronous steps of a 3-D mesh transition function starting at time `0`. -/
@[expose] def Mesh3D.runSteps {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State) :
    ℕ → (Coord3D L → State) → (Coord3D L → State)
  | 0, cfg => cfg
  | t + 1, cfg => Mesh3D.step trans t (Mesh3D.runSteps trans t cfg)

/-- Execute a 3-D mesh program for all `P.steps` steps. -/
@[expose] def Mesh3D.run {L : ℕ} {State : Type*} (P : Mesh3D L State)
    (cfg : Coord3D L → State) : Coord3D L → State :=
  Mesh3D.runSteps P.trans P.steps cfg

theorem Mesh2D.step_apply {L : ℕ} {State : Type*}
    (trans : ℕ → Coord2D L → State → (Dir2D → Option State) → State) (t : ℕ)
    (cfg : Coord2D L → State) (p : Coord2D L) :
    Mesh2D.step trans t cfg p = trans t p (cfg p) (fun d => (neighbor2D p d).map cfg) := rfl

theorem Mesh2D.run_eq_runSteps {L : ℕ} {State : Type*} (P : Mesh2D L State)
    (cfg : Coord2D L → State) : P.run cfg = Mesh2D.runSteps P.trans P.steps cfg := rfl

theorem Mesh3D.step_apply {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State) (t : ℕ)
    (cfg : Coord3D L → State) (p : Coord3D L) :
    Mesh3D.step trans t cfg p = trans t p (cfg p) (fun d => (neighbor3D p d).map cfg) := rfl

theorem Mesh3D.run_eq_runSteps {L : ℕ} {State : Type*} (P : Mesh3D L State)
    (cfg : Coord3D L → State) : P.run cfg = Mesh3D.runSteps P.trans P.steps cfg := rfl

@[simp] theorem Mesh2D.runSteps_zero {L : ℕ} {State : Type*}
    (trans : ℕ → Coord2D L → State → (Dir2D → Option State) → State) (cfg : Coord2D L → State) :
    Mesh2D.runSteps trans 0 cfg = cfg := rfl

@[simp] theorem Mesh2D.runSteps_succ {L : ℕ} {State : Type*}
    (trans : ℕ → Coord2D L → State → (Dir2D → Option State) → State) (t : ℕ)
    (cfg : Coord2D L → State) :
    Mesh2D.runSteps trans (t + 1) cfg = Mesh2D.step trans t (Mesh2D.runSteps trans t cfg) := rfl

@[simp] theorem Mesh3D.runSteps_zero {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State) (cfg : Coord3D L → State) :
    Mesh3D.runSteps trans 0 cfg = cfg := rfl

@[simp] theorem Mesh3D.runSteps_succ {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State) (t : ℕ)
    (cfg : Coord3D L → State) :
    Mesh3D.runSteps trans (t + 1) cfg = Mesh3D.step trans t (Mesh3D.runSteps trans t cfg) := rfl

/-- Causal light-cone bound for 2-D meshes: the state at processor `p` after `t` steps depends
only on initial states at processors within Manhattan distance `t` of `p`. -/
theorem mesh2D_lightCone {L : ℕ} {State : Type*}
    (trans : ℕ → Coord2D L → State → (Dir2D → Option State) → State)
    (t : ℕ) {cfg₁ cfg₂ : Coord2D L → State} (p : Coord2D L)
    (h : ∀ q, dist2D p q ≤ t → cfg₁ q = cfg₂ q) :
    Mesh2D.runSteps trans t cfg₁ p = Mesh2D.runSteps trans t cfg₂ p := by
  induction t generalizing p with
  | zero => exact h p (by simp)
  | succ t ih =>
    simp only [Mesh2D.runSteps_succ, Mesh2D.step]
    have hself : Mesh2D.runSteps trans t cfg₁ p = Mesh2D.runSteps trans t cfg₂ p :=
      ih p fun q hq => h q (Nat.le_succ_of_le hq)
    have hnbr : (fun d => (neighbor2D p d).map (Mesh2D.runSteps trans t cfg₁)) =
        (fun d => (neighbor2D p d).map (Mesh2D.runSteps trans t cfg₂)) := by
      funext d
      cases hd : neighbor2D p d with
      | none => rfl
      | some q =>
        simp only [Option.map_some]
        congr 1
        refine ih q fun r hr => h r ?_
        have h1 : dist2D p q = 1 := dist2D_of_neighbor2D hd
        have htri := dist2D_triangle p q r
        omega
    rw [hself, hnbr]

/-- Causal light-cone bound for 3-D meshes: the state at processor `p` after `t` steps depends
only on initial states at processors within Manhattan distance `t` of `p`. -/
theorem mesh3D_lightCone {L : ℕ} {State : Type*}
    (trans : ℕ → Coord3D L → State → (Dir3D → Option State) → State)
    (t : ℕ) {cfg₁ cfg₂ : Coord3D L → State} (p : Coord3D L)
    (h : ∀ q, dist3D p q ≤ t → cfg₁ q = cfg₂ q) :
    Mesh3D.runSteps trans t cfg₁ p = Mesh3D.runSteps trans t cfg₂ p := by
  induction t generalizing p with
  | zero => exact h p (by simp)
  | succ t ih =>
    simp only [Mesh3D.runSteps_succ, Mesh3D.step]
    have hself : Mesh3D.runSteps trans t cfg₁ p = Mesh3D.runSteps trans t cfg₂ p :=
      ih p fun q hq => h q (Nat.le_succ_of_le hq)
    have hnbr : (fun d => (neighbor3D p d).map (Mesh3D.runSteps trans t cfg₁)) =
        (fun d => (neighbor3D p d).map (Mesh3D.runSteps trans t cfg₂)) := by
      funext d
      cases hd : neighbor3D p d with
      | none => rfl
      | some q =>
        simp only [Option.map_some]
        congr 1
        refine ih q fun r hr => h r ?_
        have h1 : dist3D p q = 1 := dist3D_of_neighbor3D hd
        have htri := dist3D_triangle p q r
        omega
    rw [hself, hnbr]

/-! ### Combinators for Synchronous 3-D Mesh Programs -/

/-- No-op 3-D mesh program taking `0` steps. -/
def Mesh3D.noop (L : ℕ) (State : Type*) : Mesh3D L State where
  steps := 0
  trans := fun _ _ s _ => s

@[simp] theorem Mesh3D.steps_noop (L : ℕ) (State : Type*) :
    (Mesh3D.noop L State).steps = 0 := by rfl

@[simp] theorem Mesh3D.run_noop {L : ℕ} {State : Type*} (cfg : Coord3D L → State) :
    (Mesh3D.noop L State).run cfg = cfg := by rfl

/-- Purely local 1-step transformation on a 3-D mesh (no neighbor communication). -/
def Mesh3D.localStep {L : ℕ} {State : Type*} (f : Coord3D L → State → State) : Mesh3D L State where
  steps := 1
  trans := fun _ p s _ => f p s

@[simp] theorem Mesh3D.steps_localStep {L : ℕ} {State : Type*} (f : Coord3D L → State → State) :
    (Mesh3D.localStep f).steps = 1 := by rfl

@[simp] theorem Mesh3D.run_localStep {L : ℕ} {State : Type*} (f : Coord3D L → State → State)
    (cfg : Coord3D L → State) : (Mesh3D.localStep f).run cfg = fun p => f p (cfg p) := by rfl

/-- Sequential composition of two 3-D mesh programs. -/
def Mesh3D.seq {L : ℕ} {State : Type*} (P Q : Mesh3D L State) : Mesh3D L State where
  steps := P.steps + Q.steps
  trans := fun t p s nbr =>
    if t < P.steps then P.trans t p s nbr else Q.trans (t - P.steps) p s nbr

private theorem Mesh3D.runSteps_seq_left {L : ℕ} {State : Type*} (P Q : Mesh3D L State) :
    ∀ k ≤ P.steps, ∀ cfg,
      Mesh3D.runSteps (P.seq Q).trans k cfg = Mesh3D.runSteps P.trans k cfg
  | 0, _, _ => rfl
  | k + 1, hk, cfg => by
    have hlt : k < P.steps := by omega
    have ih := Mesh3D.runSteps_seq_left P Q k (by omega) cfg
    funext p
    simp only [Mesh3D.runSteps_succ, Mesh3D.step, ih]
    simp [Mesh3D.seq, hlt]

private theorem Mesh3D.runSteps_seq_right {L : ℕ} {State : Type*} (P Q : Mesh3D L State) :
    ∀ k cfg,
      Mesh3D.runSteps (P.seq Q).trans (P.steps + k) cfg =
        Mesh3D.runSteps Q.trans k (P.run cfg)
  | 0, cfg => Mesh3D.runSteps_seq_left P Q P.steps le_rfl cfg
  | k + 1, cfg => by
    have hnot : ¬ (P.steps + k < P.steps) := by omega
    have hsub : P.steps + k - P.steps = k := by omega
    have ih := Mesh3D.runSteps_seq_right P Q k cfg
    rw [show P.steps + (k + 1) = (P.steps + k) + 1 by omega]
    funext p
    simp only [Mesh3D.runSteps_succ, Mesh3D.step, ih]
    simp [Mesh3D.seq, hnot, hsub]

@[simp] theorem Mesh3D.steps_seq {L : ℕ} {State : Type*} (P Q : Mesh3D L State) :
    (P.seq Q).steps = P.steps + Q.steps := by rfl

@[simp] theorem Mesh3D.run_seq {L : ℕ} {State : Type*} (P Q : Mesh3D L State)
    (cfg : Coord3D L → State) : (P.seq Q).run cfg = Q.run (P.run cfg) :=
  Mesh3D.runSteps_seq_right P Q Q.steps cfg

/-- Sequential composition of a list of 3-D mesh programs. -/
def Mesh3D.seqList {L : ℕ} {State : Type*} : List (Mesh3D L State) → Mesh3D L State
  | [] => Mesh3D.noop L State
  | P :: Ps => P.seq (Mesh3D.seqList Ps)

theorem Mesh3D.steps_seqList {L : ℕ} {State : Type*} (Ps : List (Mesh3D L State)) :
    (Mesh3D.seqList Ps).steps = (Ps.map Mesh3D.steps).sum := by
  induction Ps with
  | nil => simp [Mesh3D.seqList]
  | cons P Ps ih => simp [Mesh3D.seqList, ih]

theorem Mesh3D.run_seqList {L : ℕ} {State : Type*} (Ps : List (Mesh3D L State))
    (cfg : Coord3D L → State) :
    (Mesh3D.seqList Ps).run cfg = Ps.foldl (fun c P => P.run c) cfg := by
  induction Ps generalizing cfg with
  | nil => simp [Mesh3D.seqList]
  | cons P Ps ih => simp [Mesh3D.seqList, ih]

/-- Repeat a 3-D mesh program `k` times sequentially. -/
def Mesh3D.repeatProg {L : ℕ} {State : Type*} (P : Mesh3D L State) : ℕ → Mesh3D L State
  | 0 => Mesh3D.noop L State
  | k + 1 => (P.repeatProg k).seq P

@[simp] theorem Mesh3D.steps_repeatProg {L : ℕ} {State : Type*} (P : Mesh3D L State) (k : ℕ) :
    (P.repeatProg k).steps = k * P.steps := by
  induction k with
  | zero => simp [Mesh3D.repeatProg]
  | succ k ih =>
    simp only [Mesh3D.repeatProg, Mesh3D.steps_seq, ih]
    ring

@[simp] theorem Mesh3D.run_repeatProg {L : ℕ} {State : Type*} (P : Mesh3D L State) (k : ℕ)
    (cfg : Coord3D L → State) : (P.repeatProg k).run cfg = P.run^[k] cfg := by
  induction k with
  | zero => simp [Mesh3D.repeatProg]
  | succ k ih => simp [Mesh3D.repeatProg, Function.iterate_succ_apply', ih]

/-- Embed a single subcube program of side `S` at offset `(ox, oy, oz)` inside a larger `L`-mesh.
Processors outside `[ox, ox + S) × [oy, oy + S) × [oz, oz + S)` stay unchanged. -/
def Mesh3D.embedBlock {L S : ℕ} {State : Type*} (ox oy oz : ℕ) (P : Mesh3D S State) :
    Mesh3D L State where
  steps := P.steps
  trans := fun t p s nbr =>
    if hx : ox ≤ p.1.val ∧ p.1.val < ox + S then
      if hy : oy ≤ p.2.1.val ∧ p.2.1.val < oy + S then
        if hz : oz ≤ p.2.2.val ∧ p.2.2.val < oz + S then
          let lp : Coord3D S := (⟨p.1.val - ox, by omega⟩, ⟨p.2.1.val - oy, by omega⟩,
            ⟨p.2.2.val - oz, by omega⟩)
          P.trans t lp s (fun d =>
            match neighbor3D lp d with
            | none => none
            | some _ => nbr d)
        else s
      else s
    else s

/-- Step count of `Mesh3D.embedBlock`. -/
@[simp] theorem Mesh3D.steps_embedBlock {L S : ℕ} {State : Type*} (ox oy oz : ℕ)
    (P : Mesh3D S State) : (Mesh3D.embedBlock (L := L) ox oy oz P).steps = P.steps := by rfl

/-- Coordinate embedding from a subcube `Coord3D S` into `Coord3D L` at offset `(ox, oy, oz)`. -/
@[expose] def shiftCoord3D {L S : ℕ} (ox oy oz : ℕ)
    (hbound : ox + S ≤ L ∧ oy + S ≤ L ∧ oz + S ≤ L) (lp : Coord3D S) : Coord3D L :=
  (⟨ox + lp.1.val, by omega⟩, ⟨oy + lp.2.1.val, by omega⟩, ⟨oz + lp.2.2.val, by omega⟩)

@[simp] theorem shiftCoord3D_fst_val {L S : ℕ} (ox oy oz : ℕ)
    (hbound : ox + S ≤ L ∧ oy + S ≤ L ∧ oz + S ≤ L) (lp : Coord3D S) :
    (shiftCoord3D ox oy oz hbound lp).1.val = ox + lp.1.val := rfl

@[simp] theorem shiftCoord3D_snd_fst_val {L S : ℕ} (ox oy oz : ℕ)
    (hbound : ox + S ≤ L ∧ oy + S ≤ L ∧ oz + S ≤ L) (lp : Coord3D S) :
    (shiftCoord3D ox oy oz hbound lp).2.1.val = oy + lp.2.1.val := rfl

@[simp] theorem shiftCoord3D_snd_snd_val {L S : ℕ} (ox oy oz : ℕ)
    (hbound : ox + S ≤ L ∧ oy + S ≤ L ∧ oz + S ≤ L) (lp : Coord3D S) :
    (shiftCoord3D ox oy oz hbound lp).2.2.val = oz + lp.2.2.val := rfl

private theorem neighbor3D_shiftCoord3D {L S : ℕ} {ox oy oz : ℕ}
    (hbound : ox + S ≤ L ∧ oy + S ≤ L ∧ oz + S ≤ L) (lp lq : Coord3D S) (d : Dir3D)
    (h : neighbor3D lp d = some lq) :
    neighbor3D (shiftCoord3D ox oy oz hbound lp) d = some (shiftCoord3D ox oy oz hbound lq) := by
  cases d <;> simp only [neighbor3D] at h <;> split at h <;>
    simp_all only [Option.some.injEq, reduceCtorEq] <;> subst h <;>
    dsimp only [neighbor3D, shiftCoord3D]
  · simp only [show ox + lp.1.val + 1 < L by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega
  · simp only [show 0 < ox + lp.1.val by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega
  · simp only [show oy + lp.2.1.val + 1 < L by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega
  · simp only [show 0 < oy + lp.2.1.val by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega
  · simp only [show oz + lp.2.2.val + 1 < L by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega
  · simp only [show 0 < oz + lp.2.2.val by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega

/-- Executing an embedded subcube program leaves all processors outside the subcube unchanged,
and matches `P.run` on the restricted subcube configuration inside the subcube. -/
theorem Mesh3D.runSteps_embedBlock {L S : ℕ} {State : Type*} (ox oy oz : ℕ)
    (hbound : ox + S ≤ L ∧ oy + S ≤ L ∧ oz + S ≤ L) (P : Mesh3D S State)
    (t : ℕ) (cfg : Coord3D L → State) :
    (∀ lp : Coord3D S,
      Mesh3D.runSteps (P.embedBlock ox oy oz).trans t cfg (shiftCoord3D ox oy oz hbound lp) =
        Mesh3D.runSteps P.trans t (fun q => cfg (shiftCoord3D ox oy oz hbound q)) lp) ∧
    (∀ p : Coord3D L,
      ¬ (ox ≤ p.1.val ∧ p.1.val < ox + S ∧ oy ≤ p.2.1.val ∧ p.2.1.val < oy + S ∧
         oz ≤ p.2.2.val ∧ p.2.2.val < oz + S) →
      Mesh3D.runSteps (P.embedBlock ox oy oz).trans t cfg p = cfg p) := by
  induction t with
  | zero => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨ihIn, ihOut⟩ := ih
    constructor
    · intro lp
      have hx : ox ≤ (shiftCoord3D ox oy oz hbound lp).1.val ∧
          (shiftCoord3D ox oy oz hbound lp).1.val < ox + S := by simp [shiftCoord3D]
      have hy : oy ≤ (shiftCoord3D ox oy oz hbound lp).2.1.val ∧
          (shiftCoord3D ox oy oz hbound lp).2.1.val < oy + S := by simp [shiftCoord3D]
      have hz : oz ≤ (shiftCoord3D ox oy oz hbound lp).2.2.val ∧
          (shiftCoord3D ox oy oz hbound lp).2.2.val < oz + S := by simp [shiftCoord3D]
      have hlp : (⟨(shiftCoord3D ox oy oz hbound lp).1.val - ox, by omega⟩,
          ⟨(shiftCoord3D ox oy oz hbound lp).2.1.val - oy, by omega⟩,
          ⟨(shiftCoord3D ox oy oz hbound lp).2.2.val - oz, by omega⟩) = lp := by
        simp [shiftCoord3D]
      set prev := Mesh3D.runSteps (P.embedBlock ox oy oz).trans t cfg
      change (P.embedBlock ox oy oz).trans t (shiftCoord3D ox oy oz hbound lp)
        (prev (shiftCoord3D ox oy oz hbound lp))
        (fun d => (neighbor3D (shiftCoord3D ox oy oz hbound lp) d).map prev) = _
      dsimp only [Mesh3D.embedBlock]
      split_ifs
      · rw [hlp, ihIn lp]
        congr 1
        funext d
        cases hd : neighbor3D lp d with
        | none => rfl
        | some lq =>
          rw [neighbor3D_shiftCoord3D hbound lp lq d hd, Option.map_some, Option.map_some, ihIn lq]
    · intro p hp
      set prev := Mesh3D.runSteps (P.embedBlock ox oy oz).trans t cfg
      change (P.embedBlock ox oy oz).trans t p (prev p) (fun d => (neighbor3D p d).map prev) = _
      dsimp only [Mesh3D.embedBlock]
      split_ifs with hx hy hz
      · exact False.elim (hp ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩)
      · exact ihOut p hp
      · exact ihOut p hp
      · exact ihOut p hp

/-- Run a family of `M × M × M` disjoint subcube programs of side `S` and common duration `T`
in parallel inside a `L × L × L` 3-D mesh starting at `(ox, oy, oz)`. -/
def Mesh3D.parallelGrid {L M S : ℕ} {State : Type*} (ox oy oz : ℕ)
    (T : ℕ) (P : Coord3D M → Mesh3D S State) : Mesh3D L State where
  steps := T
  trans := fun t p s nbr =>
    if hx : ox ≤ p.1.val ∧ p.1.val < ox + M * S then
      if hy : oy ≤ p.2.1.val ∧ p.2.1.val < oy + M * S then
        if hz : oz ≤ p.2.2.val ∧ p.2.2.val < oz + M * S then
          have hS : 0 < S := by
            by_contra h0
            have hS0 : S = 0 := by omega
            subst hS0
            omega
          let b : Coord3D M :=
            (⟨(p.1.val - ox) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
             ⟨(p.2.1.val - oy) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
             ⟨(p.2.2.val - oz) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩)
          let lp : Coord3D S :=
            (⟨(p.1.val - ox) % S, Nat.mod_lt _ hS⟩,
             ⟨(p.2.1.val - oy) % S, Nat.mod_lt _ hS⟩,
             ⟨(p.2.2.val - oz) % S, Nat.mod_lt _ hS⟩)
          (P b).trans t lp s (fun d =>
            match neighbor3D lp d with
            | none => none
            | some _ => nbr d)
        else s
      else s
    else s

/-- Step count of `Mesh3D.parallelGrid`. -/
@[simp] theorem Mesh3D.steps_parallelGrid {L M S : ℕ} {State : Type*} (ox oy oz : ℕ) (T : ℕ)
    (P : Coord3D M → Mesh3D S State) :
    (Mesh3D.parallelGrid (L := L) ox oy oz T P).steps = T := by rfl

/-- Coordinate of local point `lp` in block `b` of a parallel grid starting at `(ox, oy, oz)`. -/
@[expose] def gridCoord3D {L M S : ℕ} (ox oy oz : ℕ)
    (hbound : ox + M * S ≤ L ∧ oy + M * S ≤ L ∧ oz + M * S ≤ L)
    (b : Coord3D M) (lp : Coord3D S) : Coord3D L :=
  (⟨ox + b.1.val * S + lp.1.val, by
      have : b.1.val * S + lp.1.val < M * S := by
        calc b.1.val * S + lp.1.val < b.1.val * S + S := by omega
          _ = (b.1.val + 1) * S := by ring
          _ ≤ M * S := Nat.mul_le_mul_right S b.1.isLt
      omega⟩,
   ⟨oy + b.2.1.val * S + lp.2.1.val, by
      have : b.2.1.val * S + lp.2.1.val < M * S := by
        calc b.2.1.val * S + lp.2.1.val < b.2.1.val * S + S := by omega
          _ = (b.2.1.val + 1) * S := by ring
          _ ≤ M * S := Nat.mul_le_mul_right S b.2.1.isLt
      omega⟩,
   ⟨oz + b.2.2.val * S + lp.2.2.val, by
      have : b.2.2.val * S + lp.2.2.val < M * S := by
        calc b.2.2.val * S + lp.2.2.val < b.2.2.val * S + S := by omega
          _ = (b.2.2.val + 1) * S := by ring
          _ ≤ M * S := Nat.mul_le_mul_right S b.2.2.isLt
      omega⟩)

@[simp] theorem gridCoord3D_fst_val {L M S : ℕ} (ox oy oz : ℕ)
    (hbound : ox + M * S ≤ L ∧ oy + M * S ≤ L ∧ oz + M * S ≤ L)
    (b : Coord3D M) (lp : Coord3D S) :
    (gridCoord3D ox oy oz hbound b lp).1.val = ox + b.1.val * S + lp.1.val := rfl

@[simp] theorem gridCoord3D_snd_fst_val {L M S : ℕ} (ox oy oz : ℕ)
    (hbound : ox + M * S ≤ L ∧ oy + M * S ≤ L ∧ oz + M * S ≤ L)
    (b : Coord3D M) (lp : Coord3D S) :
    (gridCoord3D ox oy oz hbound b lp).2.1.val = oy + b.2.1.val * S + lp.2.1.val := rfl

@[simp] theorem gridCoord3D_snd_snd_val {L M S : ℕ} (ox oy oz : ℕ)
    (hbound : ox + M * S ≤ L ∧ oy + M * S ≤ L ∧ oz + M * S ≤ L)
    (b : Coord3D M) (lp : Coord3D S) :
    (gridCoord3D ox oy oz hbound b lp).2.2.val = oz + b.2.2.val * S + lp.2.2.val := rfl

private theorem neighbor3D_gridCoord3D {L M S : ℕ} {ox oy oz : ℕ}
    (hbound : ox + M * S ≤ L ∧ oy + M * S ≤ L ∧ oz + M * S ≤ L)
    (b : Coord3D M) (lp lq : Coord3D S) (d : Dir3D) (h : neighbor3D lp d = some lq) :
    neighbor3D (gridCoord3D ox oy oz hbound b lp) d =
      some (gridCoord3D ox oy oz hbound b lq) := by
  have hle : ∀ i : Fin M, i.val * S + S ≤ M * S := fun i =>
    calc i.val * S + S = (i.val + 1) * S := by ring
      _ ≤ M * S := Nat.mul_le_mul_right S i.isLt
  have hxlt := hle b.1; have hylt := hle b.2.1; have hzlt := hle b.2.2
  clear hle
  cases d <;> simp only [neighbor3D] at h <;> split at h <;>
    simp_all only [Option.some.injEq, reduceCtorEq] <;> subst h <;>
    dsimp only [neighbor3D, gridCoord3D]
  · simp only [show ox + b.1.val * S + lp.1.val + 1 < L by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega
  · simp only [show 0 < ox + b.1.val * S + lp.1.val by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega
  · simp only [show oy + b.2.1.val * S + lp.2.1.val + 1 < L by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega
  · simp only [show 0 < oy + b.2.1.val * S + lp.2.1.val by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega
  · simp only [show oz + b.2.2.val * S + lp.2.2.val + 1 < L by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega
  · simp only [show 0 < oz + b.2.2.val * S + lp.2.2.val by omega, dite_true, Option.some.injEq]
    ext <;> dsimp; omega

/-- Parallel subcube grid execution computes each block `P b` independently in time `T` and leaves
processors outside the grid unchanged. -/
theorem Mesh3D.runSteps_parallelGrid {L M S : ℕ} {State : Type*} (ox oy oz : ℕ)
    (hbound : ox + M * S ≤ L ∧ oy + M * S ≤ L ∧ oz + M * S ≤ L)
    (T : ℕ) (P : Coord3D M → Mesh3D S State) (t : ℕ) (cfg : Coord3D L → State) :
    (∀ (b : Coord3D M) (lp : Coord3D S),
      Mesh3D.runSteps (Mesh3D.parallelGrid ox oy oz T P).trans t cfg
        (gridCoord3D ox oy oz hbound b lp) =
      Mesh3D.runSteps (P b).trans t (fun q => cfg (gridCoord3D ox oy oz hbound b q)) lp) ∧
    (∀ p : Coord3D L,
      ¬ (ox ≤ p.1.val ∧ p.1.val < ox + M * S ∧ oy ≤ p.2.1.val ∧ p.2.1.val < oy + M * S ∧
         oz ≤ p.2.2.val ∧ p.2.2.val < oz + M * S) →
      Mesh3D.runSteps (Mesh3D.parallelGrid ox oy oz T P).trans t cfg p = cfg p) := by
  induction t with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨ihIn, ihOut⟩ := ih
    constructor
    · intro b lp
      have hS : 0 < S := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 lp.1)
      have hlt : ∀ (i : Fin M) (j : Fin S), i.val * S + j.val < M * S := fun i j =>
        calc i.val * S + j.val < i.val * S + S := by omega
          _ = (i.val + 1) * S := by ring
          _ ≤ M * S := Nat.mul_le_mul_right S i.isLt
      have hxlt := hlt b.1 lp.1; have hylt := hlt b.2.1 lp.2.1; have hzlt := hlt b.2.2 lp.2.2
      have hdiv : ∀ (o : ℕ) (i : Fin M) (j : Fin S), (o + i.val * S + j.val - o) / S = i.val :=
        fun o i j => by
          rw [show o + i.val * S + j.val - o = j.val + i.val * S by omega,
            Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : ∀ (o : ℕ) (i : Fin M) (j : Fin S), (o + i.val * S + j.val - o) % S = j.val :=
        fun o i j => by
          rw [show o + i.val * S + j.val - o = j.val + i.val * S by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hx : ox ≤ (gridCoord3D ox oy oz hbound b lp).1.val ∧
          (gridCoord3D ox oy oz hbound b lp).1.val < ox + M * S := by simp; omega
      have hy : oy ≤ (gridCoord3D ox oy oz hbound b lp).2.1.val ∧
          (gridCoord3D ox oy oz hbound b lp).2.1.val < oy + M * S := by simp; omega
      have hz : oz ≤ (gridCoord3D ox oy oz hbound b lp).2.2.val ∧
          (gridCoord3D ox oy oz hbound b lp).2.2.val < oz + M * S := by simp; omega
      have hbeq : (⟨((gridCoord3D ox oy oz hbound b lp).1.val - ox) / S,
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
        ⟨((gridCoord3D ox oy oz hbound b lp).2.1.val - oy) / S,
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
        ⟨((gridCoord3D ox oy oz hbound b lp).2.2.val - oz) / S,
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩) = b :=
        Prod.ext (Fin.ext (hdiv ox b.1 lp.1))
          (Prod.ext (Fin.ext (hdiv oy b.2.1 lp.2.1)) (Fin.ext (hdiv oz b.2.2 lp.2.2)))
      have hlpeq : (⟨((gridCoord3D ox oy oz hbound b lp).1.val - ox) % S, Nat.mod_lt _ hS⟩,
        ⟨((gridCoord3D ox oy oz hbound b lp).2.1.val - oy) % S, Nat.mod_lt _ hS⟩,
        ⟨((gridCoord3D ox oy oz hbound b lp).2.2.val - oz) % S, Nat.mod_lt _ hS⟩) = lp :=
        Prod.ext (Fin.ext (hmod ox b.1 lp.1))
          (Prod.ext (Fin.ext (hmod oy b.2.1 lp.2.1)) (Fin.ext (hmod oz b.2.2 lp.2.2)))
      set prev := Mesh3D.runSteps (Mesh3D.parallelGrid ox oy oz T P).trans t cfg
      change (Mesh3D.parallelGrid ox oy oz T P).trans t (gridCoord3D ox oy oz hbound b lp)
        (prev (gridCoord3D ox oy oz hbound b lp))
        (fun d => (neighbor3D (gridCoord3D ox oy oz hbound b lp) d).map prev) = _
      dsimp only [Mesh3D.parallelGrid]
      split_ifs
      · rw [hbeq, hlpeq, ihIn b lp]
        congr 1
        funext d
        cases hd : neighbor3D lp d with
        | none => rfl
        | some lq =>
          rw [neighbor3D_gridCoord3D hbound b lp lq d hd, Option.map_some, Option.map_some,
            ihIn b lq]
    · intro p hp
      set prev := Mesh3D.runSteps (Mesh3D.parallelGrid ox oy oz T P).trans t cfg
      change (Mesh3D.parallelGrid ox oy oz T P).trans t p (prev p)
        (fun d => (neighbor3D p d).map prev) = _
      dsimp only [Mesh3D.parallelGrid]
      split_ifs with hx hy hz
      · exact False.elim (hp ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩)
      all_goals exact ihOut p hp

/-! ### Polymorphic Black-Box `(⊕, ⊗)` Algebraic Mesh Model -/

/-- A single source for reading a register from a processor or one of its immediate neighbors. -/
inductive SrcLoc (Dir : Type) (R : ℕ) : Type
  | none
  | self (r : Fin R)
  | nbr (d : Dir) (r : Fin R)
  deriving DecidableEq

/-- A local algebraic operation producing one output register value from current register contents
(or neighbor registers read in the communication sub-step): either copy/empty, an `⊕` application,
or an `⊗` application. -/
inductive AlgOp (Dir : Type) (R : ℕ) : Type
  | load (src : SrcLoc Dir R)
  | add (src₁ src₂ : SrcLoc Dir R)
  | mul (src₁ src₂ : SrcLoc Dir R)
  deriving DecidableEq

/-- Evaluate a register read source against local state `s` and neighbor states `nbr`. -/
@[expose] def evalSrc {Dir : Type} {R : ℕ} {α : Type*} (s : Fin R → Option α)
    (nbr : Dir → Option (Fin R → Option α)) : SrcLoc Dir R → Option α
  | .none => Option.none
  | .self r => s r
  | .nbr d r => (nbr d).bind (fun ns => ns r)

@[simp] theorem evalSrc_none {Dir : Type} {R : ℕ} {α : Type*} (s : Fin R → Option α)
    (nbr : Dir → Option (Fin R → Option α)) : evalSrc s nbr .none = none := rfl

@[simp] theorem evalSrc_self {Dir : Type} {R : ℕ} {α : Type*} (s : Fin R → Option α)
    (nbr : Dir → Option (Fin R → Option α)) (r : Fin R) : evalSrc s nbr (.self r) = s r := rfl

@[simp] theorem evalSrc_nbr {Dir : Type} {R : ℕ} {α : Type*} (s : Fin R → Option α)
    (nbr : Dir → Option (Fin R → Option α)) (d : Dir) (r : Fin R) :
    evalSrc s nbr (.nbr d r) = (nbr d).bind (fun ns => ns r) := rfl

/-- Evaluate an `AlgOp` using black-box operations `opAdd` and `opMul`.
For `add`, `none` acts as an adjoined identity (`none ⊕ x = x`, `x ⊕ none = x`);
for `mul`, both operands must be present (`some a ⊗ some b = some (opMul a b)`). -/
@[expose] def evalAlgOp {Dir : Type} {R : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (s : Fin R → Option α) (nbr : Dir → Option (Fin R → Option α)) : AlgOp Dir R → Option α
  | .load src => evalSrc s nbr src
  | .add s₁ s₂ =>
    match evalSrc s nbr s₁, evalSrc s nbr s₂ with
    | Option.none, y => y
    | x, Option.none => x
    | some x, some y => some (opAdd x y)
  | .mul s₁ s₂ =>
    match evalSrc s nbr s₁, evalSrc s nbr s₂ with
    | some x, some y => some (opMul x y)
    | _, _ => Option.none

@[simp] theorem evalAlgOp_load {Dir : Type} {R : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (s : Fin R → Option α) (nbr : Dir → Option (Fin R → Option α)) (src : SrcLoc Dir R) :
    evalAlgOp opAdd opMul s nbr (.load src) = evalSrc s nbr src := rfl

@[simp] theorem evalAlgOp_add {Dir : Type} {R : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (s : Fin R → Option α) (nbr : Dir → Option (Fin R → Option α)) (s₁ s₂ : SrcLoc Dir R) :
    evalAlgOp opAdd opMul s nbr (.add s₁ s₂) =
      match evalSrc s nbr s₁, evalSrc s nbr s₂ with
      | Option.none, y => y
      | x, Option.none => x
      | some x, some y => some (opAdd x y) := rfl

@[simp] theorem evalAlgOp_mul {Dir : Type} {R : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (s : Fin R → Option α) (nbr : Dir → Option (Fin R → Option α)) (s₁ s₂ : SrcLoc Dir R) :
    evalAlgOp opAdd opMul s nbr (.mul s₁ s₂) =
      match evalSrc s nbr s₁, evalSrc s nbr s₂ with
      | some x, some y => some (opMul x y)
      | _, _ => Option.none := rfl

/-- Whether an `AlgOp` performs a `⊗` multiplication. -/
@[expose] def AlgOp.isMul {Dir : Type} {R : ℕ} : AlgOp Dir R → Bool
  | .mul _ _ => true
  | _ => false

@[simp] theorem AlgOp.isMul_load {Dir : Type} {R : ℕ} (src : SrcLoc Dir R) :
    (AlgOp.load src : AlgOp Dir R).isMul = false := rfl

@[simp] theorem AlgOp.isMul_add {Dir : Type} {R : ℕ} (s₁ s₂ : SrcLoc Dir R) :
    (AlgOp.add s₁ s₂ : AlgOp Dir R).isMul = false := rfl

@[simp] theorem AlgOp.isMul_mul {Dir : Type} {R : ℕ} (s₁ s₂ : SrcLoc Dir R) :
    (AlgOp.mul s₁ s₂ : AlgOp Dir R).isMul = true := rfl

/-- Mask a `SrcLoc Dir3D R` to `none` whenever `neighbor3D lp d = none`. -/
@[expose] def maskSrc3D {S R : ℕ} (lp : Coord3D S) : SrcLoc Dir3D R → SrcLoc Dir3D R
  | .none => .none
  | .self r' => .self r'
  | .nbr d r' => match neighbor3D lp d with
    | none => .none
    | some _ => .nbr d r'

private theorem evalSrc_maskSrc3D {S R : ℕ} {α : Type*} (lp : Coord3D S)
    (s : Fin R → Option α) (nbr : Dir3D → Option (Fin R → Option α)) (src : SrcLoc Dir3D R) :
    evalSrc s nbr (maskSrc3D lp src) =
      evalSrc s (fun d => match neighbor3D lp d with | none => none | some _ => nbr d) src := by
  cases src with
  | none => rfl
  | self r' => rfl
  | nbr d r' =>
    cases hd : neighbor3D lp d <;> simp [maskSrc3D, evalSrc, hd]

/-- Mask all neighbor references in an `AlgOp Dir3D R` off the boundary of a subcube `S`. -/
@[expose] def maskAlgOp3D {S R : ℕ} (lp : Coord3D S) : AlgOp Dir3D R → AlgOp Dir3D R
  | .load s => .load (maskSrc3D lp s)
  | .add s₁ s₂ => .add (maskSrc3D lp s₁) (maskSrc3D lp s₂)
  | .mul s₁ s₂ => .mul (maskSrc3D lp s₁) (maskSrc3D lp s₂)

private theorem isMul_maskAlgOp3D {S R : ℕ} (lp : Coord3D S) (op : AlgOp Dir3D R) :
    (maskAlgOp3D lp op).isMul = op.isMul := by
  cases op <;> rfl

private theorem evalAlgOp_maskAlgOp3D {S R : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (lp : Coord3D S) (s : Fin R → Option α) (nbr : Dir3D → Option (Fin R → Option α))
    (op : AlgOp Dir3D R) :
    evalAlgOp opAdd opMul s nbr (maskAlgOp3D lp op) =
      evalAlgOp opAdd opMul s
        (fun d => match neighbor3D lp d with | none => none | some _ => nbr d) op := by
  cases op <;> simp only [maskAlgOp3D, evalAlgOp, evalSrc_maskSrc3D]

/-- A polymorphic 2-D algebraic mesh program with `R` registers per processor and at most
`opBudget` multiplications per processor per step. -/
structure AlgebraicMesh2D (L R opBudget : ℕ) where
  /-- Number of synchronous time steps. -/
  steps : ℕ
  /-- At step `t` and processor `p`, the instruction updating each register `r : Fin R`. -/
  prog : ℕ → Coord2D L → Fin R → AlgOp Dir2D R
  /-- Per-processor multiplication budget per step. -/
  mul_budget : ∀ t p, (Finset.univ.filter fun r : Fin R => (prog t p r).isMul = true).card ≤
    opBudget

/-- A polymorphic 3-D algebraic mesh program with `R` registers per processor and at most
`opBudget` multiplications per processor per step. -/
structure AlgebraicMesh3D (L R opBudget : ℕ) where
  /-- Number of synchronous time steps. -/
  steps : ℕ
  /-- At step `t` and processor `p`, the instruction updating each register `r : Fin R`. -/
  prog : ℕ → Coord3D L → Fin R → AlgOp Dir3D R
  /-- Per-processor multiplication budget per step. -/
  mul_budget : ∀ t p, (Finset.univ.filter fun r : Fin R => (prog t p r).isMul = true).card ≤
    opBudget

/-- Instantiate an `AlgebraicMesh2D` program as a `Mesh2D` over `(α, opAdd, opMul)`. -/
def AlgebraicMesh2D.toMesh2D {L R opBudget : ℕ} (P : AlgebraicMesh2D L R opBudget)
    {α : Type*} (opAdd opMul : α → α → α) : Mesh2D L (Fin R → Option α) where
  steps := P.steps
  trans := fun t p s nbr r => evalAlgOp opAdd opMul s nbr (P.prog t p r)

@[simp] theorem AlgebraicMesh2D.steps_toMesh2D {L R opBudget : ℕ}
    (P : AlgebraicMesh2D L R opBudget) {α : Type*} (opAdd opMul : α → α → α) :
    (P.toMesh2D opAdd opMul).steps = P.steps := by rfl

@[simp] theorem AlgebraicMesh2D.trans_toMesh2D {L R opBudget : ℕ}
    (P : AlgebraicMesh2D L R opBudget) {α : Type*} (opAdd opMul : α → α → α)
    (t : ℕ) (p : Coord2D L) (s : Fin R → Option α)
    (nbr : Dir2D → Option (Fin R → Option α)) (r : Fin R) :
    (P.toMesh2D opAdd opMul).trans t p s nbr r = evalAlgOp opAdd opMul s nbr (P.prog t p r) := by
  rfl

/-- Instantiate an `AlgebraicMesh3D` program as a `Mesh3D` over `(α, opAdd, opMul)`. -/
def AlgebraicMesh3D.toMesh3D {L R opBudget : ℕ} (P : AlgebraicMesh3D L R opBudget)
    {α : Type*} (opAdd opMul : α → α → α) : Mesh3D L (Fin R → Option α) where
  steps := P.steps
  trans := fun t p s nbr r => evalAlgOp opAdd opMul s nbr (P.prog t p r)

@[simp] theorem AlgebraicMesh3D.steps_toMesh3D {L R opBudget : ℕ} (P : AlgebraicMesh3D L R opBudget)
    {α : Type*} (opAdd opMul : α → α → α) : (P.toMesh3D opAdd opMul).steps = P.steps := by rfl

@[simp] theorem AlgebraicMesh3D.trans_toMesh3D {L R opBudget : ℕ}
    (P : AlgebraicMesh3D L R opBudget) {α : Type*} (opAdd opMul : α → α → α)
    (t : ℕ) (p : Coord3D L) (s : Fin R → Option α)
    (nbr : Dir3D → Option (Fin R → Option α)) (r : Fin R) :
    (P.toMesh3D opAdd opMul).trans t p s nbr r = evalAlgOp opAdd opMul s nbr (P.prog t p r) := by
  rfl

/-- No-op 3-D algebraic mesh program. -/
def AlgebraicMesh3D.noop (L R opBudget : ℕ) : AlgebraicMesh3D L R opBudget where
  steps := 0
  prog := fun _ _ r => .load (.self r)
  mul_budget := fun _ _ => by simp [AlgOp.isMul]

@[simp] theorem AlgebraicMesh3D.steps_noop (L R opBudget : ℕ) :
    (AlgebraicMesh3D.noop L R opBudget).steps = 0 := by rfl

@[simp] theorem AlgebraicMesh3D.run_noop {L R opBudget : ℕ} {α : Type*}
    (opAdd opMul : α → α → α) (cfg : Coord3D L → Fin R → Option α) :
    ((AlgebraicMesh3D.noop L R opBudget).toMesh3D opAdd opMul).run cfg = cfg := by rfl

/-- Sequential composition of two 3-D algebraic mesh programs. -/
def AlgebraicMesh3D.seq {L R opBudget : ℕ} (P Q : AlgebraicMesh3D L R opBudget) :
    AlgebraicMesh3D L R opBudget where
  steps := P.steps + Q.steps
  prog := fun t p r => if t < P.steps then P.prog t p r else Q.prog (t - P.steps) p r
  mul_budget := fun t p => by
    by_cases h : t < P.steps
    · simp only [h, ite_true]
      exact P.mul_budget t p
    · simp only [h, ite_false]
      exact Q.mul_budget (t - P.steps) p

@[simp] theorem AlgebraicMesh3D.steps_seq {L R opBudget : ℕ} (P Q : AlgebraicMesh3D L R opBudget) :
    (P.seq Q).steps = P.steps + Q.steps := by rfl

theorem AlgebraicMesh3D.toMesh3D_seq {L R opBudget : ℕ} (P Q : AlgebraicMesh3D L R opBudget)
    {α : Type*} (opAdd opMul : α → α → α) :
    (P.seq Q).toMesh3D opAdd opMul = (P.toMesh3D opAdd opMul).seq (Q.toMesh3D opAdd opMul) := by
  simp only [AlgebraicMesh3D.seq, AlgebraicMesh3D.toMesh3D, Mesh3D.seq]
  congr 1
  funext t p s nbr r
  by_cases h : t < P.steps <;> simp [h]

private def parallelGridProg {L M S R opBudget : ℕ} (ox oy oz : ℕ)
    (P : Coord3D M → AlgebraicMesh3D S R opBudget) (t : ℕ) (p : Coord3D L) (r : Fin R) :
    AlgOp Dir3D R :=
  if hx : ox ≤ p.1.val ∧ p.1.val < ox + M * S then
    if hy : oy ≤ p.2.1.val ∧ p.2.1.val < oy + M * S then
      if hz : oz ≤ p.2.2.val ∧ p.2.2.val < oz + M * S then
        have hS : 0 < S := by
          by_contra h0
          have hS0 : S = 0 := by omega
          subst hS0
          omega
        let b : Coord3D M :=
          (⟨(p.1.val - ox) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
           ⟨(p.2.1.val - oy) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
           ⟨(p.2.2.val - oz) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩)
        let lp : Coord3D S :=
          (⟨(p.1.val - ox) % S, Nat.mod_lt _ hS⟩,
           ⟨(p.2.1.val - oy) % S, Nat.mod_lt _ hS⟩,
           ⟨(p.2.2.val - oz) % S, Nat.mod_lt _ hS⟩)
        maskAlgOp3D lp ((P b).prog t lp r)
      else .load (.self r)
    else .load (.self r)
  else .load (.self r)

/-- Run `M^3` disjoint 3-D algebraic subcube programs in parallel inside a larger mesh. -/
def AlgebraicMesh3D.parallelGrid {L M S R opBudget : ℕ} (ox oy oz : ℕ)
    (T : ℕ) (P : Coord3D M → AlgebraicMesh3D S R opBudget) :
    AlgebraicMesh3D L R opBudget where
  steps := T
  prog := parallelGridProg ox oy oz P
  mul_budget := fun t p => by
    unfold parallelGridProg
    by_cases hx : ox ≤ p.1.val ∧ p.1.val < ox + M * S
    · by_cases hy : oy ≤ p.2.1.val ∧ p.2.1.val < oy + M * S
      · by_cases hz : oz ≤ p.2.2.val ∧ p.2.2.val < oz + M * S
        · have hS : 0 < S := Nat.pos_of_ne_zero (by rintro rfl; omega)
          let b : Coord3D M :=
            (⟨(p.1.val - ox) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
             ⟨(p.2.1.val - oy) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
             ⟨(p.2.2.val - oz) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩)
          let lp : Coord3D S :=
            (⟨(p.1.val - ox) % S, Nat.mod_lt _ hS⟩,
             ⟨(p.2.1.val - oy) % S, Nat.mod_lt _ hS⟩,
             ⟨(p.2.2.val - oz) % S, Nat.mod_lt _ hS⟩)
          refine (Finset.card_le_card (t := Finset.univ.filter fun r : Fin R =>
              ((P b).prog t lp r).isMul = true) ?_).trans ((P b).mul_budget t lp)
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          split_ifs at hr; rwa [isMul_maskAlgOp3D] at hr
        · simp [hx, hy, hz]
      · simp [hx, hy]
    · simp [hx]

@[simp] theorem AlgebraicMesh3D.steps_parallelGrid {L M S R opBudget : ℕ} (ox oy oz T : ℕ)
    (P : Coord3D M → AlgebraicMesh3D S R opBudget) :
    (AlgebraicMesh3D.parallelGrid (L := L) ox oy oz T P).steps = T := by rfl

theorem AlgebraicMesh3D.toMesh3D_parallelGrid {L M S R opBudget : ℕ} (ox oy oz T : ℕ)
    (P : Coord3D M → AlgebraicMesh3D S R opBudget)
    {α : Type*} (opAdd opMul : α → α → α) :
    (AlgebraicMesh3D.parallelGrid (L := L) ox oy oz T P).toMesh3D opAdd opMul =
      Mesh3D.parallelGrid ox oy oz T (fun b => (P b).toMesh3D opAdd opMul) := by
  simp only [AlgebraicMesh3D.parallelGrid, AlgebraicMesh3D.toMesh3D, Mesh3D.parallelGrid,
    parallelGridProg]
  congr 1
  funext t p s nbr r
  split_ifs
  · exact evalAlgOp_maskAlgOp3D opAdd opMul _ s nbr _
  all_goals rfl

/-! ### Polymorphic Ring 3-D Mesh Model -/

/-- A single local ring instruction on `R` registers of an arbitrary ring `α`, using only nearest-
neighbor register loads, integer scalar multiplication (`zsmul`), ring addition, subtraction,
and ring multiplication. -/
inductive RingOp (R : ℕ) : Type
  | zero
  | load (src : SrcLoc Dir3D R)
  | add (s₁ s₂ : SrcLoc Dir3D R)
  | sub (s₁ s₂ : SrcLoc Dir3D R)
  | mul (s₁ s₂ : SrcLoc Dir3D R)
  | addZsmul (s₁ : SrcLoc Dir3D R) (c : ℤ) (s₂ : SrcLoc Dir3D R)
  deriving DecidableEq

/-- Evaluate a register read source on total ring registers (off-boundary returns `0`). -/
@[expose] def evalRingSrc {R : ℕ} {α : Type*} [Zero α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) : SrcLoc Dir3D R → α
  | .none => 0
  | .self r => s r
  | .nbr d r => match nbr d with | Option.none => 0 | some ns => ns r

@[simp] theorem evalRingSrc_none {R : ℕ} {α : Type*} [Zero α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) : evalRingSrc s nbr .none = 0 := rfl

@[simp] theorem evalRingSrc_self {R : ℕ} {α : Type*} [Zero α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) (r : Fin R) : evalRingSrc s nbr (.self r) = s r := rfl

@[simp] theorem evalRingSrc_nbr {R : ℕ} {α : Type*} [Zero α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) (d : Dir3D) (r : Fin R) :
    evalRingSrc s nbr (.nbr d r) = match nbr d with | Option.none => 0 | some ns => ns r := rfl

/-- Evaluate a `RingOp` in any ring `α`. -/
@[expose] def evalRingOp {R : ℕ} {α : Type*} [Ring α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) : RingOp R → α
  | .zero => 0
  | .load src => evalRingSrc s nbr src
  | .add s₁ s₂ => evalRingSrc s nbr s₁ + evalRingSrc s nbr s₂
  | .sub s₁ s₂ => evalRingSrc s nbr s₁ - evalRingSrc s nbr s₂
  | .mul s₁ s₂ => evalRingSrc s nbr s₁ * evalRingSrc s nbr s₂
  | .addZsmul s₁ c s₂ => evalRingSrc s nbr s₁ + c • evalRingSrc s nbr s₂

@[simp] theorem evalRingOp_zero {R : ℕ} {α : Type*} [Ring α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) : evalRingOp s nbr .zero = 0 := rfl

@[simp] theorem evalRingOp_load {R : ℕ} {α : Type*} [Ring α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) (src : SrcLoc Dir3D R) :
    evalRingOp s nbr (.load src) = evalRingSrc s nbr src := rfl

@[simp] theorem evalRingOp_add {R : ℕ} {α : Type*} [Ring α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) (s₁ s₂ : SrcLoc Dir3D R) :
    evalRingOp s nbr (.add s₁ s₂) = evalRingSrc s nbr s₁ + evalRingSrc s nbr s₂ := rfl

@[simp] theorem evalRingOp_sub {R : ℕ} {α : Type*} [Ring α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) (s₁ s₂ : SrcLoc Dir3D R) :
    evalRingOp s nbr (.sub s₁ s₂) = evalRingSrc s nbr s₁ - evalRingSrc s nbr s₂ := rfl

@[simp] theorem evalRingOp_mul {R : ℕ} {α : Type*} [Ring α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) (s₁ s₂ : SrcLoc Dir3D R) :
    evalRingOp s nbr (.mul s₁ s₂) = evalRingSrc s nbr s₁ * evalRingSrc s nbr s₂ := rfl

@[simp] theorem evalRingOp_addZsmul {R : ℕ} {α : Type*} [Ring α] (s : Fin R → α)
    (nbr : Dir3D → Option (Fin R → α)) (s₁ : SrcLoc Dir3D R) (c : ℤ) (s₂ : SrcLoc Dir3D R) :
    evalRingOp s nbr (.addZsmul s₁ c s₂) = evalRingSrc s nbr s₁ + c • evalRingSrc s nbr s₂ := rfl

private theorem evalRingSrc_maskSrc3D {S R : ℕ} {α : Type*} [Zero α] (lp : Coord3D S)
    (s : Fin R → α) (nbr : Dir3D → Option (Fin R → α)) (src : SrcLoc Dir3D R) :
    evalRingSrc s nbr (maskSrc3D lp src) =
      evalRingSrc s (fun d => match neighbor3D lp d with | none => none | some _ => nbr d) src := by
  cases src with
  | none => rfl
  | self r' => rfl
  | nbr d r' =>
    cases hd : neighbor3D lp d <;> simp [maskSrc3D, evalRingSrc, hd]

/-- Mask all neighbor references in a `RingOp R` off the boundary of a subcube `S`. -/
@[expose] def maskRingOp3D {S R : ℕ} (lp : Coord3D S) : RingOp R → RingOp R
  | .zero => .zero
  | .load s => .load (maskSrc3D lp s)
  | .add s₁ s₂ => .add (maskSrc3D lp s₁) (maskSrc3D lp s₂)
  | .sub s₁ s₂ => .sub (maskSrc3D lp s₁) (maskSrc3D lp s₂)
  | .mul s₁ s₂ => .mul (maskSrc3D lp s₁) (maskSrc3D lp s₂)
  | .addZsmul s₁ c s₂ => .addZsmul (maskSrc3D lp s₁) c (maskSrc3D lp s₂)

private theorem evalRingOp_maskRingOp3D {S R : ℕ} {α : Type*} [Ring α] (lp : Coord3D S)
    (s : Fin R → α) (nbr : Dir3D → Option (Fin R → α)) (op : RingOp R) :
    evalRingOp s nbr (maskRingOp3D lp op) =
      evalRingOp s (fun d => match neighbor3D lp d with | none => none | some _ => nbr d) op := by
  cases op <;> simp only [maskRingOp3D, evalRingOp, evalRingSrc_maskSrc3D]

/-- A polymorphic 3-D mesh program over an arbitrary ring with `R` registers per processor. -/
structure RingMesh3D (L R : ℕ) where
  /-- Number of synchronous time steps. -/
  steps : ℕ
  /-- At step `t` and processor `p`, the ring instruction updating register `r`. -/
  prog : ℕ → Coord3D L → Fin R → RingOp R

/-- Instantiate a `RingMesh3D` program as a `Mesh3D` over any `[Ring α]`. -/
def RingMesh3D.toMesh3D {L R : ℕ} (P : RingMesh3D L R) (α : Type*) [Ring α] :
    Mesh3D L (Fin R → α) where
  steps := P.steps
  trans := fun t p s nbr r => evalRingOp s nbr (P.prog t p r)

@[simp] theorem RingMesh3D.steps_toMesh3D {L R : ℕ} (P : RingMesh3D L R) (α : Type*) [Ring α] :
    (P.toMesh3D α).steps = P.steps := by rfl

@[simp] theorem RingMesh3D.trans_toMesh3D {L R : ℕ} (P : RingMesh3D L R) (α : Type*) [Ring α]
    (t : ℕ) (p : Coord3D L) (s : Fin R → α) (nbr : Dir3D → Option (Fin R → α)) (r : Fin R) :
    (P.toMesh3D α).trans t p s nbr r = evalRingOp s nbr (P.prog t p r) := by rfl

/-- No-op ring 3-D mesh program. -/
def RingMesh3D.noop (L R : ℕ) : RingMesh3D L R where
  steps := 0
  prog := fun _ _ r => .load (.self r)

@[simp] theorem RingMesh3D.steps_noop (L R : ℕ) : (RingMesh3D.noop L R).steps = 0 := by rfl

@[simp] theorem RingMesh3D.run_noop {L R : ℕ} (α : Type*) [Ring α] (cfg : Coord3D L → Fin R → α) :
    ((RingMesh3D.noop L R).toMesh3D α).run cfg = cfg := by rfl

/-- Sequential composition of two `RingMesh3D` programs. -/
def RingMesh3D.seq {L R : ℕ} (P Q : RingMesh3D L R) : RingMesh3D L R where
  steps := P.steps + Q.steps
  prog := fun t p r => if t < P.steps then P.prog t p r else Q.prog (t - P.steps) p r

@[simp] theorem RingMesh3D.steps_seq {L R : ℕ} (P Q : RingMesh3D L R) :
    (P.seq Q).steps = P.steps + Q.steps := by rfl

theorem RingMesh3D.toMesh3D_seq {L R : ℕ} (P Q : RingMesh3D L R) (α : Type*) [Ring α] :
    (P.seq Q).toMesh3D α = (P.toMesh3D α).seq (Q.toMesh3D α) := by
  simp only [RingMesh3D.seq, RingMesh3D.toMesh3D, Mesh3D.seq]
  congr 1
  funext t p s nbr r
  by_cases h : t < P.steps <;> simp [h]

/-- Run `M^3` disjoint `RingMesh3D` subcube programs in parallel inside a larger mesh. -/
def RingMesh3D.parallelGrid {L M S R : ℕ} (ox oy oz T : ℕ)
    (P : Coord3D M → RingMesh3D S R) : RingMesh3D L R where
  steps := T
  prog := fun t p r =>
    if hx : ox ≤ p.1.val ∧ p.1.val < ox + M * S then
      if hy : oy ≤ p.2.1.val ∧ p.2.1.val < oy + M * S then
        if hz : oz ≤ p.2.2.val ∧ p.2.2.val < oz + M * S then
          have hS : 0 < S := by
            by_contra h0
            have hS0 : S = 0 := by omega
            subst hS0
            omega
          let b : Coord3D M :=
            (⟨(p.1.val - ox) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
             ⟨(p.2.1.val - oy) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩,
             ⟨(p.2.2.val - oz) / S, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩)
          let lp : Coord3D S :=
            (⟨(p.1.val - ox) % S, Nat.mod_lt _ hS⟩,
             ⟨(p.2.1.val - oy) % S, Nat.mod_lt _ hS⟩,
             ⟨(p.2.2.val - oz) % S, Nat.mod_lt _ hS⟩)
          maskRingOp3D lp ((P b).prog t lp r)
        else .load (.self r)
      else .load (.self r)
    else .load (.self r)

@[simp] theorem RingMesh3D.steps_parallelGrid {L M S R : ℕ} (ox oy oz T : ℕ)
    (P : Coord3D M → RingMesh3D S R) :
    (RingMesh3D.parallelGrid (L := L) ox oy oz T P).steps = T := by rfl

theorem RingMesh3D.toMesh3D_parallelGrid {L M S R : ℕ} (ox oy oz T : ℕ)
    (P : Coord3D M → RingMesh3D S R) (α : Type*) [Ring α] :
    (RingMesh3D.parallelGrid (L := L) ox oy oz T P).toMesh3D α =
      Mesh3D.parallelGrid ox oy oz T (fun b => (P b).toMesh3D α) := by
  simp only [RingMesh3D.parallelGrid, RingMesh3D.toMesh3D, Mesh3D.parallelGrid]
  congr 1
  funext t p s nbr r
  split_ifs
  · exact evalRingOp_maskRingOp3D _ s nbr _
  all_goals rfl

/-! ### General `(⊕, ⊗)` Matrix Multiplication -/

/-- Option-lifted associative binary operation, adjoining `none` as a two-sided identity
(as remarked in Section 3 of `arXiv:2412.14441`). -/
@[expose] def optAdd {α : Type*} (opAdd : α → α → α) : Option α → Option α → Option α
  | none, y => y
  | x, none => x
  | some x, some y => some (opAdd x y)

@[simp] theorem optAdd_none_left {α : Type*} (opAdd : α → α → α) (y : Option α) :
    optAdd opAdd none y = y := rfl

@[simp] theorem optAdd_none_right {α : Type*} (opAdd : α → α → α) (x : Option α) :
    optAdd opAdd x none = x := by
  cases x <;> rfl

@[simp] theorem optAdd_some_some {α : Type*} (opAdd : α → α → α) (x y : α) :
    optAdd opAdd (some x) (some y) = some (opAdd x y) := rfl

theorem optAdd_assoc {α : Type*} {opAdd : α → α → α}
    (hassoc : ∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c)) (x y z : Option α) :
    optAdd opAdd (optAdd opAdd x y) z = optAdd opAdd x (optAdd opAdd y z) := by
  cases x <;> cases y <;> cases z <;> simp [optAdd, hassoc]

/-- Fold a function `f : Fin m → Option α` from `0` to `m - 1` using `optAdd opAdd`. -/
@[expose] def foldOpt {α : Type*} (opAdd : α → α → α) : ∀ {m : ℕ}, (Fin m → Option α) → Option α
  | 0, _ => none
  | m + 1, f => optAdd opAdd (foldOpt opAdd (fun k : Fin m => f k.castSucc)) (f (Fin.last m))

theorem foldOpt_zero {α : Type*} (opAdd : α → α → α) (f : Fin 0 → Option α) :
    foldOpt opAdd f = none := rfl

theorem foldOpt_succ {α : Type*} (opAdd : α → α → α) {m : ℕ} (f : Fin (m + 1) → Option α) :
    foldOpt opAdd f =
      optAdd opAdd (foldOpt opAdd (fun k : Fin m => f k.castSucc)) (f (Fin.last m)) := rfl

theorem foldOpt_one {α : Type*} (opAdd : α → α → α) (f : Fin 1 → Option α) :
    foldOpt opAdd f = f 0 := rfl

theorem foldOpt_eq_some_of_pos {α : Type*} (opAdd : α → α → α) :
    ∀ {m : ℕ}, 0 < m → (f : Fin m → α) →
      (foldOpt opAdd (fun k => some (f k))).isSome = true
  | 0, hm, _ => by omega
  | 1, _, f => by simp [foldOpt, optAdd]
  | m + 2, _, f => by
    rw [foldOpt_succ]
    have ih := foldOpt_eq_some_of_pos opAdd (Nat.succ_pos m) (fun k : Fin (m + 1) => f k.castSucc)
    cases h : foldOpt opAdd (fun k : Fin (m + 1) => some (f k.castSucc)) with
    | none => simp [h] at ih
    | some v => simp [optAdd]

theorem foldOpt_congr {α : Type*} (opAdd : α → α → α) {m : ℕ} {f g : Fin m → Option α}
    (h : ∀ k, f k = g k) : foldOpt opAdd f = foldOpt opAdd g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldOpt_succ, foldOpt_succ, h (Fin.last m)]
    congr 1
    exact ih fun k => h k.castSucc

theorem foldOpt_add {α : Type*} {opAdd : α → α → α}
    (hassoc : ∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c)) :
    ∀ {m n : ℕ} (f : Fin (m + n) → Option α),
      foldOpt opAdd f =
        optAdd opAdd (foldOpt opAdd (fun k : Fin m => f (Fin.castAdd n k)))
          (foldOpt opAdd (fun k : Fin n => f (Fin.natAdd m k)))
  | _, 0, f => by
    rw [foldOpt_zero, optAdd_none_right]
    exact foldOpt_congr opAdd fun k => rfl
  | m, n + 1, f => by
    have hstep : foldOpt opAdd f =
        optAdd opAdd (foldOpt opAdd (fun k : Fin (m + n) => f k.castSucc)) (f (Fin.last (m + n))) :=
      rfl
    rw [hstep, foldOpt_succ opAdd (m := n),
      foldOpt_add hassoc (m := m) (n := n) (fun k : Fin (m + n) => f k.castSucc),
      optAdd_assoc hassoc]
    congr 1

theorem foldOpt_eq_none {α : Type*} (opAdd : α → α → α) {m : ℕ} {f : Fin m → Option α}
    (h : ∀ k, f k = none) : foldOpt opAdd f = none := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [foldOpt_succ, h (Fin.last m), optAdd_none_right]
    exact ih fun k => h k.castSucc

/-- General `(⊕, ⊗)` matrix multiplication for `n × n` matrices (`arXiv:2412.14441`, Section 3):
`C(i, j) = ⨁_{k=0}^{n-1} (A(i, k) ⊗ B(k, j))`, returning `none` when `n = 0` and `some val` when
`n > 0`. -/
@[expose] def generalMatMulOpt {α : Type*} (opAdd opMul : α → α → α) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) (Option α) :=
  fun i j => foldOpt opAdd (fun k => some (opMul (A i k) (B k j)))

theorem generalMatMulOpt_apply {α : Type*} (opAdd opMul : α → α → α) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    generalMatMulOpt opAdd opMul A B i j =
      foldOpt opAdd (fun k => some (opMul (A i k) (B k j))) := rfl

/-- Over any `[Semiring α]`, `generalMatMulOpt (· + ·) (· * ·) A B` agrees with `some ((A * B) i j)`
for all `n > 0` (and `none` for `n = 0`). -/
theorem generalMatMulOpt_eq_matrix_mul {α : Type*} [Semiring α] {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    generalMatMulOpt (· + ·) (· * ·) A B i j = some ((A * B) i j) := by
  have hfold : ∀ {m : ℕ} (_ : 0 < m) (f : Fin m → α),
      foldOpt (· + ·) (fun k => some (f k)) = some (∑ k : Fin m, f k) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ f
      cases m with
      | zero => simp [foldOpt, optAdd]
      | succ m =>
        rw [foldOpt_succ, ih (Nat.succ_pos m) (fun k : Fin (m + 1) => f k.castSucc),
          optAdd, ← Fin.sum_univ_castSucc]
  simpa only [generalMatMulOpt, Matrix.mul_apply] using hfold hn (fun k => A i k * B k j)

/-- General `(⊕, ⊗)` matrix multiplication as a total matrix over `α` for `n > 0` (requiring only
an associative `opAdd` and arbitrary `opMul`, no identity element). -/
@[expose] def generalMatMul {α : Type*} (opAdd opMul : α → α → α) {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  fun i j => (generalMatMulOpt opAdd opMul A B i j).get
    (foldOpt_eq_some_of_pos opAdd hn (fun k => opMul (A i k) (B k j)))

theorem generalMatMulOpt_eq_some_generalMatMul {α : Type*} (opAdd opMul : α → α → α)
    {n : ℕ} (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    generalMatMulOpt opAdd opMul A B i j = some (generalMatMul opAdd opMul hn A B i j) := by
  exact (Option.some_get _).symm

theorem generalMatMul_eq_matrix_mul {α : Type*} [Semiring α] {n : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) α) :
    generalMatMul (· + ·) (· * ·) hn A B = A * B := by
  ext i j
  have h := generalMatMulOpt_eq_matrix_mul hn A B i j
  rw [generalMatMulOpt_eq_some_generalMatMul (hn := hn)] at h
  exact Option.some.inj h

end Papers.arxiv_2412_14441
