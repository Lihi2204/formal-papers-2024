/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Ptackova, Luiz Velho, "A simple and
   complete discrete exterior calculus on general polygonal meshes", arXiv:2401.15436,
   https://arxiv.org/abs/2401.15436, DOI: https://doi.org/10.1016/j.cagd.2021.102002. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Combinatorics.PolygonalComplex.SurfaceModel

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Polygonal Surface Meshes, Cochains, and Discrete Exterior Derivative

Discrete surface meshes built over `TauCeti.SurfaceModel` with three-dimensional vertex
coordinates in `EuclideanSpace ℝ (Fin 3)`, face orientation flags, geometric edge orientations,
real-valued $k$-cochains ($k = 0, 1, 2$), coboundary operators $d_0, d_1$, vector areas, and
vertex dual weights inside `namespace Papers.arxiv_2401_15436`.

## Main declarations

* `PolygonalMesh`: surface model with 3D vertex coordinates, face orientations, and
  geometric edge orientation set.
* `PolygonalMesh.ConsistentOrient`, `PolygonalMesh.HasEdgeOrientation`:
  surface orientation consistency and dart-selection predicates.
* `PolygonalMesh.halfDart`, `PolygonalMesh.edgeDart`,
  `PolygonalMesh.faceIncidence`: oriented boundary halfedges and incidence `[f : e]`.
* `PolygonalMesh.vecAreaNormal`, `PolygonalMesh.faceArea`,
  `PolygonalMesh.vertexWeight`, `PolygonalMesh.halfDartVec`,
  `PolygonalMesh.edgeMidpointRel`: discrete face normals, areas, and edge geometry.
* `Cochain0`, `Cochain1`, `Cochain2`, `d0`, `d1`, `d1_d0`: discrete cochains, coboundary
  operators, and $d_1 \circ d_0 = 0$.

## Source correspondence

* Section 2.1 (Discrete differential forms and exterior derivative) of Ptáčková–Velho,
  *A Simple and Complete Discrete Exterior Calculus on General Polygonal Meshes*,
  `arXiv:2401.15436v1` (`paper26_CAGD_revision3.tex`).
-/

public section

noncomputable section

open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2401_15436

/-! ### Three-dimensional cross product on `EuclideanSpace ℝ (Fin 3)` -/

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Definitional expansion of `cross3`. -/
theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] :=
  (rfl)

@[simp] theorem cross3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := (rfl)

@[simp] theorem cross3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := (rfl)

@[simp] theorem cross3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := (rfl)

@[simp] theorem cross3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : cross3 0 v = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem cross3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : cross3 u 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

@[simp] theorem cross3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  ext i; fin_cases i <;> simp <;> ring

@[simp] theorem cross3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

@[simp] theorem cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by
  ext i; fin_cases i <;> simp <;> ring

@[simp] theorem cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by
  ext i; fin_cases i <;> simp <;> ring

theorem cross3_antisymm (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = -cross3 v u := by
  ext i; fin_cases i <;> simp <;> ring

/-- Canonical isometric embedding of the `xy`-plane into `EuclideanSpace ℝ (Fin 3)`. -/
def planarLift (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, 0]

/-- Definitional expansion of `planarLift`. -/
theorem planarLift_def (p : EuclideanSpace ℝ (Fin 2)) : planarLift p = !₂[p 0, p 1, 0] := (rfl)

@[simp] theorem planarLift_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarLift p 0 = p 0 := (rfl)

@[simp] theorem planarLift_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarLift p 1 = p 1 := (rfl)

@[simp] theorem planarLift_apply_two (p : EuclideanSpace ℝ (Fin 2)) :
    planarLift p 2 = 0 := (rfl)

@[simp] theorem planarLift_zero : planarLift 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp] theorem planarLift_add (p q : EuclideanSpace ℝ (Fin 2)) :
    planarLift (p + q) = planarLift p + planarLift q := by
  ext i; fin_cases i <;> simp [planarLift]

@[simp] theorem planarLift_sub (p q : EuclideanSpace ℝ (Fin 2)) :
    planarLift (p - q) = planarLift p - planarLift q := by
  ext i; fin_cases i <;> simp [planarLift]

@[simp] theorem planarLift_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarLift (c • p) = c • planarLift p := by
  ext i; fin_cases i <;> simp [planarLift]

@[simp] theorem inner_planarLift (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarLift p, planarLift q⟫ = ⟪p, q⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, mul_comm]

/-- Cross product of two planar vectors points purely in the `z`-direction with magnitude
equal to `EuclideanGeometry.stdPlaneOrientation.areaForm`. -/
@[simp] theorem cross3_planarLift (p q : EuclideanSpace ℝ (Fin 2)) :
    cross3 (planarLift p) (planarLift q) =
      !₂[0, 0, EuclideanGeometry.stdPlaneOrientation.areaForm p q] := by
  ext i; fin_cases i <;> simp [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]

/-- Ninety-degree counterclockwise rotation `J u = (-u₁, u₀)` in `EuclideanSpace ℝ (Fin 2)`. -/
def rot90 (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-u 1, u 0]

/-- Definitional expansion of `rot90`. -/
theorem rot90_def (u : EuclideanSpace ℝ (Fin 2)) : rot90 u = !₂[-u 1, u 0] := (rfl)

@[simp] theorem rot90_apply_zero (u : EuclideanSpace ℝ (Fin 2)) : rot90 u 0 = -u 1 := (rfl)

@[simp] theorem rot90_apply_one (u : EuclideanSpace ℝ (Fin 2)) : rot90 u 1 = u 0 := (rfl)

/-- On planar vectors, `e₃ × planarLift u = planarLift (rot90 u)`. -/
theorem cross3_e3_planarLift (u : EuclideanSpace ℝ (Fin 2)) :
    cross3 (!₂[0, 0, 1]) (planarLift u) = planarLift (rot90 u) := by
  ext i; fin_cases i <;> simp [rot90]

/-- Planar BAC-CAB identity: for planar vectors `x, u₁, u₂`,
`⟨x, u₂⟩ (rot90 u₁) - ⟨x, u₁⟩ (rot90 u₂) = areaForm u₁ u₂ • x`. -/
theorem smul_rot90_sub_smul_rot90 (x u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, u₂⟫ • rot90 u₁ - ⟪x, u₁⟫ • rot90 u₂ =
      EuclideanGeometry.stdPlaneOrientation.areaForm u₁ u₂ • x := by
  ext i
  fin_cases i <;>
    simp [PiLp.inner_apply, Fin.sum_univ_two, rot90,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply] <;> ring

/-! ### Polygonal surface mesh carrier -/

/-- A polygonal surface mesh equipped with 3D Euclidean vertex coordinates, face orientation flags,
and a chosen set of positively oriented darts orienting each geometric edge. -/
@[ext]
structure PolygonalMesh where
  /-- Combinatorial polygonal surface complex. -/
  surface : TauCeti.SurfaceModel.{0, 0, 0}
  /-- Three-dimensional Euclidean vertex coordinates. -/
  pos : surface.graph.V → EuclideanSpace ℝ (Fin 3)
  /-- Orientation flag selecting traversal direction around each face. -/
  orient : surface.Face → Bool
  /-- Chosen dart set specifying one positive orientation per geometric edge. -/
  edgeOrient : Set surface.graph.E

namespace PolygonalMesh

variable (M : PolygonalMesh)

/-- Vertices (`0`-cells) of `M`. -/
abbrev V : Type := M.surface.graph.V

/-- Darts (directed halfedges of the 1-skeleton) of `M`. -/
abbrev Dart : Type := M.surface.graph.E

/-- Geometric edges (`1`-cells) of `M`. -/
abbrev E : Type := M.surface.graph.GeomEdge

/-- Faces (`2`-cells) of `M`. -/
abbrev F : Type := M.surface.Face

/-- Corners (face-side occurrences) of `M`. -/
abbrev Corner : Type := M.surface.Corner

instance instFiniteV : Finite M.V := M.surface.instFiniteV

instance instFiniteDart : Finite M.Dart := M.surface.instFiniteE

instance instFiniteF : Finite M.F := M.surface.finite_face

instance instFiniteE : Finite M.E :=
  Finite.of_surjective M.surface.graph.toGeomEdge M.surface.graph.toGeomEdge_surjective

instance instFiniteCorner : Finite M.Corner := inferInstance

/-- Two distinct side occurrences on the same geometric edge traverse it in opposite directions
under `M.orient`. -/
def ConsistentOrient : Prop :=
  ∀ c c' : M.Corner, c ≠ c' →
    M.surface.graph.toGeomEdge (M.surface.outgoing c) =
      M.surface.graph.toGeomEdge (M.surface.outgoing c') →
      M.surface.orientedSide M.orient c' =
        M.surface.graph.rev (M.surface.orientedSide M.orient c)

/-- Definitional characterization of `ConsistentOrient`. -/
theorem consistentOrient_iff :
    M.ConsistentOrient ↔
      ∀ c c' : M.Corner, c ≠ c' →
        M.surface.graph.toGeomEdge (M.surface.outgoing c) =
          M.surface.graph.toGeomEdge (M.surface.outgoing c') →
          M.surface.orientedSide M.orient c' =
            M.surface.graph.rev (M.surface.orientedSide M.orient c) :=
  Iff.rfl

/-- `M.ConsistentOrient` witnesses orientability of the underlying polygonal complex. -/
theorem isOrientable (hM : M.ConsistentOrient) : M.surface.IsOrientable :=
  (M.surface.isOrientable_iff).2 ⟨M.orient, hM⟩

/-- Every geometric edge has a unique positive representative dart in `M.edgeOrient`. -/
def HasEdgeOrientation : Prop := M.surface.graph.IsOrientation M.edgeOrient

/-- Definitional characterization of `HasEdgeOrientation`. -/
theorem hasEdgeOrientation_iff :
    M.HasEdgeOrientation ↔
      ∀ d : M.Dart, d ∈ M.edgeOrient ↔ M.surface.graph.rev d ∉ M.edgeOrient :=
  M.surface.graph.isOrientation_iff M.edgeOrient

end PolygonalMesh

section HasEdgeOrientationAPI

/-- Reversal membership characterization for `HasEdgeOrientation`. -/
theorem PolygonalMesh.HasEdgeOrientation.mem_rev_iff {M : PolygonalMesh}
    (hE : M.HasEdgeOrientation) (d : M.Dart) :
    M.surface.graph.rev d ∈ M.edgeOrient ↔ d ∉ M.edgeOrient :=
  TauCeti.SerreGraph.IsOrientation.mem_rev_iff M.surface.graph hE d

/-- If `d ∈ M.edgeOrient` under `HasEdgeOrientation`, its reverse is not in `M.edgeOrient`. -/
theorem PolygonalMesh.HasEdgeOrientation.rev_notMem_of_mem {M : PolygonalMesh}
    (hE : M.HasEdgeOrientation) (d : M.Dart) (hd : d ∈ M.edgeOrient) :
    M.surface.graph.rev d ∉ M.edgeOrient :=
  TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem M.surface.graph hE d hd

end HasEdgeOrientationAPI

namespace PolygonalMesh

variable (M : PolygonalMesh)

/-- Sign `+1` or `-1` of a dart relative to `M.edgeOrient`. -/
def dartSign (d : M.Dart) : ℝ := by
  classical
  exact if d ∈ M.edgeOrient then 1 else -1

@[simp] theorem dartSign_of_mem {d : M.Dart} (hd : d ∈ M.edgeOrient) : M.dartSign d = 1 := by
  classical
  rw [dartSign]
  simp [hd]

@[simp] theorem dartSign_of_notMem {d : M.Dart} (hd : d ∉ M.edgeOrient) :
    M.dartSign d = -1 := by
  classical
  rw [dartSign]
  simp [hd]

/-- Reversing a dart negates `dartSign` whenever `M.HasEdgeOrientation` holds. -/
@[simp] theorem dartSign_rev (hE : M.HasEdgeOrientation) (d : M.Dart) :
    M.dartSign (M.surface.graph.rev d) = -M.dartSign d := by
  by_cases hd : d ∈ M.edgeOrient
  · simp [hd, hE.rev_notMem_of_mem d hd]
  · simp [hd, (hE.mem_rev_iff d).2 hd]

/-- Positive representative dart of a geometric edge `e : M.E`. -/
def edgeDart (e : M.E) : M.Dart := by
  classical
  let d := Classical.choose (M.surface.graph.toGeomEdge_surjective e)
  exact if d ∈ M.edgeOrient then d else M.surface.graph.rev d

@[simp] theorem toGeomEdge_edgeDart (e : M.E) :
    M.surface.graph.toGeomEdge (M.edgeDart e) = e := by
  classical
  dsimp only [edgeDart]
  split_ifs
  · exact Classical.choose_spec (M.surface.graph.toGeomEdge_surjective e)
  · rw [M.surface.graph.toGeomEdge_rev]
    exact Classical.choose_spec (M.surface.graph.toGeomEdge_surjective e)

/-- Under `HasEdgeOrientation`, `edgeDart e` lies in `M.edgeOrient`. -/
theorem edgeDart_mem (hE : M.HasEdgeOrientation) (e : M.E) :
    M.edgeDart e ∈ M.edgeOrient := by
  classical
  dsimp only [edgeDart]
  split_ifs with hd
  · exact hd
  · exact (hE.mem_rev_iff _).2 hd

/-- Any positively oriented dart covering `e` equals `M.edgeDart e`. -/
theorem eq_edgeDart_of_mem (hE : M.HasEdgeOrientation) {e : M.E} {d : M.Dart}
    (hd : d ∈ M.edgeOrient) (he : M.surface.graph.toGeomEdge d = e) :
    d = M.edgeDart e := by
  have hgeom : M.surface.graph.toGeomEdge (M.edgeDart e) = M.surface.graph.toGeomEdge d := by
    rw [M.toGeomEdge_edgeDart, he]
  rcases M.surface.graph.toGeomEdge_eq_toGeomEdge_iff.1 hgeom with h | h
  · exact h
  · have hmem := M.edgeDart_mem hE e
    have hrev : M.surface.graph.rev d = M.edgeDart e := by
      rw [h, M.surface.graph.rev_rev]
    rw [← hrev] at hmem
    exact False.elim ((hE.rev_notMem_of_mem d hd) hmem)

/-- The `i`-th oriented corner around face `f` matching the chosen orientation `M.orient f`. -/
def orientedCorner (f : M.F) (i : Fin (M.surface.sides f)) : M.Corner :=
  ⟨f, if M.orient f then i else Fin.rev i⟩

theorem orientedCorner_def (f : M.F) (i : Fin (M.surface.sides f)) :
    M.orientedCorner f i = ⟨f, if M.orient f then i else Fin.rev i⟩ := (rfl)

@[simp] theorem orientedCorner_of_true {f : M.F} (h : M.orient f = true)
    (i : Fin (M.surface.sides f)) : M.orientedCorner f i = ⟨f, i⟩ := by
  simp [orientedCorner, h]

@[simp] theorem orientedCorner_of_false {f : M.F} (h : M.orient f = false)
    (i : Fin (M.surface.sides f)) : M.orientedCorner f i = ⟨f, Fin.rev i⟩ := by
  simp [orientedCorner, h]

/-- Reindexing `orientedCorner` preserves cardinality and bijects onto corners of `f`. -/
theorem orientedCorner_injOn (f : M.F) :
    Function.Injective (M.orientedCorner f) := by
  intro i j hij
  simp only [orientedCorner, Sigma.ext_iff, heq_eq_eq, true_and] at hij
  cases hb : M.orient f
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hij
    exact Fin.rev_injective hij
  · simp only [hb, ↓reduceIte] at hij
    exact hij

/-- The `i`-th positively traversed boundary dart around face `f`. -/
def halfDart (f : M.F) (i : Fin (M.surface.sides f)) : M.Dart :=
  M.surface.orientedSide M.orient (M.orientedCorner f i)

theorem halfDart_def (f : M.F) (i : Fin (M.surface.sides f)) :
    M.halfDart f i = M.surface.orientedSide M.orient (M.orientedCorner f i) := (rfl)

@[simp] theorem halfDart_of_true {f : M.F} (h : M.orient f = true)
    (i : Fin (M.surface.sides f)) : M.halfDart f i = M.surface.outgoing ⟨f, i⟩ := by
  simp [halfDart, h]

@[simp] theorem halfDart_of_false {f : M.F} (h : M.orient f = false)
    (i : Fin (M.surface.sides f)) :
    M.halfDart f i = M.surface.graph.rev (M.surface.outgoing ⟨f, Fin.rev i⟩) := by
  simp [halfDart, h]

private theorem fin_rev_eq_finRotate_rev_finRotate {p : ℕ} (hp : 0 < p) (i : Fin p) :
    Fin.rev i = finRotate p (Fin.rev (finRotate p i)) := by
  rcases Nat.exists_eq_succ_of_ne_zero hp.ne' with ⟨n, rfl⟩
  rw [finRotate_apply, finRotate_apply]
  have hrev : ∀ x : Fin (n + 1), Fin.rev x + x = Fin.last n := fun x ↦ by
    ext
    simp only [Fin.val_add, Fin.val_rev, Fin.val_last]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  apply add_right_cancel (b := i + 1)
  calc Fin.rev i + (i + 1)
      = (Fin.rev i + i) + 1 := by abel
    _ = Fin.last n + 1 := by rw [hrev i]
    _ = (Fin.rev (i + 1) + (i + 1)) + 1 := by rw [hrev (i + 1)]
    _ = (Fin.rev (i + 1) + 1) + (i + 1) := by abel

/-- The `i`-th boundary halfdart around `f` ends where the `(i+1)`-st halfdart begins. -/
@[simp] theorem tgt_halfDart (f : M.F) (i : Fin (M.surface.sides f)) :
    M.surface.graph.tgt (M.halfDart f i) =
      M.surface.graph.src (M.halfDart f (finRotate (M.surface.sides f) i)) := by
  have hpos : 0 < M.surface.sides f := M.surface.sides_pos f
  cases hb : M.orient f
  · rw [M.halfDart_of_false hb, M.halfDart_of_false hb, TauCeti.SerreGraph.tgt_rev,
      TauCeti.SerreGraph.src_rev, TauCeti.PolygonalComplex.src_outgoing,
      TauCeti.PolygonalComplex.tgt_outgoing]
    congr 1
    rw [TauCeti.PolygonalComplex.nextCorner_def]
    exact Sigma.ext rfl (heq_of_eq (fin_rev_eq_finRotate_rev_finRotate hpos i))
  · rw [M.halfDart_of_true hb, M.halfDart_of_true hb]
    simpa only [TauCeti.PolygonalComplex.outgoing_def] using M.surface.tgt_side f i

/-- Under `ConsistentOrient`, `halfDart` is injective across all face sides `(f, i)`. -/
theorem halfDart_injective (hM : M.ConsistentOrient) :
    Function.Injective (fun p : Σ f : M.F, Fin (M.surface.sides f) ↦ M.halfDart p.1 p.2) := by
  intro p q hpq
  dsimp only at hpq
  by_cases hc : M.orientedCorner p.1 p.2 = M.orientedCorner q.1 q.2
  · have hf : p.1 = q.1 := (Sigma.ext_iff.1 hc).1
    rcases p with ⟨f, i⟩; rcases q with ⟨g, j⟩
    dsimp only at hf hc hpq
    subst hf
    exact Sigma.ext rfl (heq_of_eq (M.orientedCorner_injOn f hc))
  · exfalso
    have hgeom :
        M.surface.graph.toGeomEdge (M.surface.outgoing (M.orientedCorner p.1 p.2)) =
          M.surface.graph.toGeomEdge (M.surface.outgoing (M.orientedCorner q.1 q.2)) := by
      have h1 : M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) =
          M.surface.graph.toGeomEdge (M.surface.outgoing (M.orientedCorner p.1 p.2)) := by
        cases hb : M.orient p.1
        · rw [halfDart_def, orientedCorner_of_false M hb,
            M.surface.orientedSide_of_eq_false (c := ⟨p.1, p.2.rev⟩) hb,
            M.surface.graph.toGeomEdge_rev]
        · rw [halfDart_def, orientedCorner_of_true M hb,
            M.surface.orientedSide_of_eq_true (c := ⟨p.1, p.2⟩) hb]
      have h2 : M.surface.graph.toGeomEdge (M.halfDart q.1 q.2) =
          M.surface.graph.toGeomEdge (M.surface.outgoing (M.orientedCorner q.1 q.2)) := by
        cases hb : M.orient q.1
        · rw [halfDart_def, orientedCorner_of_false M hb,
            M.surface.orientedSide_of_eq_false (c := ⟨q.1, q.2.rev⟩) hb,
            M.surface.graph.toGeomEdge_rev]
        · rw [halfDart_def, orientedCorner_of_true M hb,
            M.surface.orientedSide_of_eq_true (c := ⟨q.1, q.2⟩) hb]
      rw [← h1, ← h2, hpq]
    have hrev := hM _ _ hc hgeom
    change M.halfDart q.1 q.2 = M.surface.graph.rev (M.halfDart p.1 p.2) at hrev
    rw [← hpq] at hrev
    exact M.surface.graph.rev_ne (M.halfDart p.1 p.2) hrev.symm

/-- Signed edge incidence weight `[f : e]` between face `f` and geometric edge `e`. -/
def faceIncidence (f : M.F) (e : M.E) : ℝ :=
  ∑ i : Fin (M.surface.sides f),
    Set.indicator {i : Fin (M.surface.sides f) | M.surface.graph.toGeomEdge (M.halfDart f i) = e}
      (fun i ↦ M.dartSign (M.halfDart f i)) i

theorem faceIncidence_def (f : M.F) (e : M.E) :
    M.faceIncidence f e =
      ∑ i : Fin (M.surface.sides f),
        Set.indicator
          {i : Fin (M.surface.sides f) | M.surface.graph.toGeomEdge (M.halfDart f i) = e}
          (fun i ↦ M.dartSign (M.halfDart f i)) i :=
  (rfl)

/-- Vertex-averaging incidence entry `fv[f, v]` summing `1 / sides f` over occurrences of `v` as
an oriented halfedge start vertex of `f`. -/
def faceVertexWeight (f : M.F) (v : M.V) : ℝ :=
  ∑ i : Fin (M.surface.sides f),
    Set.indicator {i : Fin (M.surface.sides f) | M.surface.graph.src (M.halfDart f i) = v}
      (fun _ ↦ (M.surface.sides f : ℝ)⁻¹) i

theorem faceVertexWeight_def (f : M.F) (v : M.V) :
    M.faceVertexWeight f v =
      ∑ i : Fin (M.surface.sides f),
        Set.indicator {i : Fin (M.surface.sides f) | M.surface.graph.src (M.halfDart f i) = v}
          (fun _ ↦ (M.surface.sides f : ℝ)⁻¹) i :=
  (rfl)

/-- Weighted sum of vertex values against row `f` of `fv`:
`∑ v, fv[f, v] * α(v) = (1 / p_f) * ∑ i, α(src (halfDart f i))`. -/
theorem finsum_faceVertexWeight_mul (f : M.F) (α : M.V → ℝ) :
    ∑ᶠ v : M.V, M.faceVertexWeight f v * α v =
      (M.surface.sides f : ℝ)⁻¹ *
        ∑ i : Fin (M.surface.sides f), α (M.surface.graph.src (M.halfDart f i)) := by
  classical
  have hf := Fintype.ofFinite M.V
  rw [finsum_eq_sum_of_fintype]
  simp only [faceVertexWeight_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ v : M.V,
      Set.indicator {j | M.surface.graph.src (M.halfDart f j) = v}
        (fun _ ↦ (M.surface.sides f : ℝ)⁻¹) i * α v =
      if v = M.surface.graph.src (M.halfDart f i) then
        (M.surface.sides f : ℝ)⁻¹ * α (M.surface.graph.src (M.halfDart f i))
      else 0 := fun v ↦ by
    by_cases hv : v = M.surface.graph.src (M.halfDart f i)
    · subst hv; simp
    · have hne : M.surface.graph.src (M.halfDart f i) ≠ v := ne_comm.1 hv
      simp [hv, hne]
  simp_rw [hterm]
  simp

@[simp] theorem finsum_faceVertexWeight (f : M.F) :
    ∑ᶠ v : M.V, M.faceVertexWeight f v = 1 := by
  have h := M.finsum_faceVertexWeight_mul f (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (M.surface.sides_pos f).ne')

/-! ### Geometric quantities on faces, edges, and vertices -/

/-- Starting vertex of the `i`-th oriented halfedge of face `f`. -/
def halfDartSrc (f : M.F) (i : Fin (M.surface.sides f)) : M.V :=
  M.surface.graph.src (M.halfDart f i)

theorem halfDartSrc_def (f : M.F) (i : Fin (M.surface.sides f)) :
    M.halfDartSrc f i = M.surface.graph.src (M.halfDart f i) := (rfl)

/-- Terminal vertex of the `i`-th oriented halfedge of face `f`. -/
def halfDartTgt (f : M.F) (i : Fin (M.surface.sides f)) : M.V :=
  M.surface.graph.tgt (M.halfDart f i)

theorem halfDartTgt_def (f : M.F) (i : Fin (M.surface.sides f)) :
    M.halfDartTgt f i = M.surface.graph.tgt (M.halfDart f i) := (rfl)

@[simp] theorem halfDartTgt_eq_halfDartSrc_finRotate (f : M.F) (i : Fin (M.surface.sides f)) :
    M.halfDartTgt f i = M.halfDartSrc f (finRotate (M.surface.sides f) i) :=
  M.tgt_halfDart f i

/-- Three-dimensional Euclidean vector along the `i`-th oriented halfedge of face `f`. -/
def halfDartVec (f : M.F) (i : Fin (M.surface.sides f)) : EuclideanSpace ℝ (Fin 3) :=
  M.pos (M.halfDartTgt f i) - M.pos (M.halfDartSrc f i)

theorem halfDartVec_def (f : M.F) (i : Fin (M.surface.sides f)) :
    M.halfDartVec f i = M.pos (M.halfDartTgt f i) - M.pos (M.halfDartSrc f i) := (rfl)

/-- Every closed face loop satisfies `∑ i, halfDartVec f i = 0`. -/
theorem sum_halfDartVec (f : M.F) : ∑ i : Fin (M.surface.sides f), M.halfDartVec f i = 0 := by
  simp only [halfDartVec, halfDartTgt_eq_halfDartSrc_finRotate]
  rw [Finset.sum_sub_distrib]
  have hrot := Equiv.sum_comp (finRotate (M.surface.sides f))
    (fun j ↦ M.pos (M.halfDartSrc f j))
  exact sub_eq_zero.2 hrot

/-- Geometric vector of an oriented geometric edge `e : M.E`. -/
def edgeVec (e : M.E) : EuclideanSpace ℝ (Fin 3) :=
  M.pos (M.surface.graph.tgt (M.edgeDart e)) - M.pos (M.surface.graph.src (M.edgeDart e))

theorem edgeVec_def (e : M.E) :
    M.edgeVec e =
      M.pos (M.surface.graph.tgt (M.edgeDart e)) - M.pos (M.surface.graph.src (M.edgeDart e)) :=
  (rfl)

/-- Signed relation between a halfedge vector and the geometric edge vector of its edge. -/
theorem halfDartVec_eq_dartSign_smul_edgeVec (hE : M.HasEdgeOrientation)
    (f : M.F) (i : Fin (M.surface.sides f)) :
    M.halfDartVec f i =
      M.dartSign (M.halfDart f i) • M.edgeVec (M.surface.graph.toGeomEdge (M.halfDart f i)) := by
  by_cases hd : M.halfDart f i ∈ M.edgeOrient
  · have hEq : M.halfDart f i = M.edgeDart (M.surface.graph.toGeomEdge (M.halfDart f i)) :=
      M.eq_edgeDart_of_mem hE hd rfl
    rw [M.dartSign_of_mem hd, one_smul, halfDartVec_def, halfDartTgt_def, halfDartSrc_def,
      edgeVec_def, hEq, M.toGeomEdge_edgeDart]
  · have hrev : M.surface.graph.rev (M.halfDart f i) ∈ M.edgeOrient := (hE.mem_rev_iff _).2 hd
    have hEq : M.surface.graph.rev (M.halfDart f i) =
        M.edgeDart (M.surface.graph.toGeomEdge (M.halfDart f i)) :=
      M.eq_edgeDart_of_mem hE hrev (M.surface.graph.toGeomEdge_rev _)
    rw [M.dartSign_of_notMem hd, neg_one_smul, halfDartVec_def, halfDartTgt_def, halfDartSrc_def,
      edgeVec_def, ← hEq, M.surface.graph.tgt_rev, M.surface.graph.src_rev, neg_sub]

/-- Centroid of the vertices around face `f`. -/
def faceCentroid (f : M.F) : EuclideanSpace ℝ (Fin 3) :=
  (M.surface.sides f : ℝ)⁻¹ • ∑ i : Fin (M.surface.sides f), M.pos (M.halfDartSrc f i)

theorem faceCentroid_def (f : M.F) :
    M.faceCentroid f =
      (M.surface.sides f : ℝ)⁻¹ • ∑ i : Fin (M.surface.sides f), M.pos (M.halfDartSrc f i) :=
  (rfl)

/-- Edge midpoint relative to face centroid: row `i` of matrix `B_f`. -/
def edgeMidpointRel (f : M.F) (i : Fin (M.surface.sides f)) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ)⁻¹ • (M.pos (M.halfDartSrc f i) + M.pos (M.halfDartTgt f i)) - M.faceCentroid f

theorem edgeMidpointRel_def (f : M.F) (i : Fin (M.surface.sides f)) :
    M.edgeMidpointRel f i =
      (2 : ℝ)⁻¹ • (M.pos (M.halfDartSrc f i) + M.pos (M.halfDartTgt f i)) - M.faceCentroid f :=
  (rfl)

/-- Vector area normal `n̂_f = (1 / 2) ∑ (v_j × v_{j+1})` of face `f`. -/
def vecAreaNormal (f : M.F) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ)⁻¹ • ∑ i : Fin (M.surface.sides f),
    cross3 (M.pos (M.halfDartSrc f i)) (M.pos (M.halfDartTgt f i))

theorem vecAreaNormal_def (f : M.F) :
    M.vecAreaNormal f =
      (2 : ℝ)⁻¹ • ∑ i : Fin (M.surface.sides f),
        cross3 (M.pos (M.halfDartSrc f i)) (M.pos (M.halfDartTgt f i)) :=
  (rfl)

/-- Scalar area `|f| = ‖n̂_f‖` of face `f`. -/
def faceArea (f : M.F) : ℝ := ‖M.vecAreaNormal f‖

theorem faceArea_def (f : M.F) : M.faceArea f = ‖M.vecAreaNormal f‖ := (rfl)

/-- Every face area is nonnegative. -/
theorem faceArea_nonneg (f : M.F) : 0 ≤ M.faceArea f := norm_nonneg _

/-- Unit normal `n_f = n̂_f / |f|` of face `f` (zero when `|f| = 0`). -/
def unitNormal (f : M.F) : EuclideanSpace ℝ (Fin 3) :=
  (M.faceArea f)⁻¹ • M.vecAreaNormal f

theorem unitNormal_def (f : M.F) : M.unitNormal f = (M.faceArea f)⁻¹ • M.vecAreaNormal f :=
  (rfl)

/-- If `M.faceArea f ≠ 0`, `M.unitNormal f` has norm `1`. -/
theorem norm_unitNormal (f : M.F) (hf : M.faceArea f ≠ 0) :
    ‖M.unitNormal f‖ = 1 := by
  rw [unitNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (M.faceArea_nonneg f)]
  exact inv_mul_cancel₀ hf

/-- Dual vertex weight `W_V[v, v]⁻¹ = ∑_{f ≻ v} |f| / p_f`, summed over face-vertex incidences. -/
def vertexWeight (v : M.V) : ℝ :=
  ∑ᶠ f : M.F, M.faceArea f * M.faceVertexWeight f v

theorem vertexWeight_def (v : M.V) :
    M.vertexWeight v = ∑ᶠ f : M.F, M.faceArea f * M.faceVertexWeight f v := (rfl)

/-- All face areas are strictly positive. -/
def NonzeroFaceAreas : Prop := ∀ f : M.F, 0 < M.faceArea f

theorem nonzeroFaceAreas_iff : M.NonzeroFaceAreas ↔ ∀ f : M.F, 0 < M.faceArea f := Iff.rfl

/-- Strict positivity of a face area from `M.NonzeroFaceAreas`. -/
theorem NonzeroFaceAreas.pos {M : PolygonalMesh} (hA : M.NonzeroFaceAreas) (f : M.F) :
    0 < M.faceArea f :=
  hA f

/-- All dual vertex weights are strictly positive. -/
def NonzeroVertexWeights : Prop := ∀ v : M.V, 0 < M.vertexWeight v

theorem nonzeroVertexWeights_iff :
    M.NonzeroVertexWeights ↔ ∀ v : M.V, 0 < M.vertexWeight v :=
  Iff.rfl

/-- Strict positivity of a vertex dual weight from `M.NonzeroVertexWeights`. -/
theorem NonzeroVertexWeights.pos {M : PolygonalMesh} (hw : M.NonzeroVertexWeights) (v : M.V) :
    0 < M.vertexWeight v :=
  hw v

/-- For a surface mesh, strictly positive face areas imply strictly positive vertex weights. -/
theorem nonzeroVertexWeights_of_nonzeroFaceAreas (hA : M.NonzeroFaceAreas) :
    M.NonzeroVertexWeights := by
  intro v
  classical
  have hfF := Fintype.ofFinite M.F
  -- Every vertex in a `SurfaceModel` has at least one incident corner `(f₀, j₀)`.
  obtain ⟨-, hconn, -⟩ := (M.surface.hasSurfaceLink_iff v).1 (M.surface.hasSurfaceLink v)
  obtain ⟨⟨e₀, he₀⟩, -⟩ := ((M.surface.vertexLink v).connected_iff).1 hconn
  have ⟨c₀, hc₀⟩ : ∃ c : M.Corner, M.surface.outgoing c = e₀ ∨
      M.surface.outgoing c = M.surface.graph.rev e₀ := M.surface.exists_outgoing_eq e₀
  -- Locate an oriented halfedge whose source is `v`.
  obtain ⟨f₀, j₀, hj₀⟩ : ∃ (f : M.F) (j : Fin (M.surface.sides f)), M.halfDartSrc f j = v := by
    rcases hc₀ with hc | hc
    · cases hb : M.orient c₀.1
      · refine ⟨c₀.1, Fin.rev ((finRotate _).symm c₀.2), ?_⟩
        rw [halfDartSrc_def, halfDart_of_false M hb, Fin.rev_rev, TauCeti.SerreGraph.src_rev,
          ← M.surface.prevCorner_def, TauCeti.PolygonalComplex.tgt_outgoing,
          TauCeti.PolygonalComplex.nextCorner_prevCorner, ← TauCeti.PolygonalComplex.src_outgoing,
          hc, he₀]
      · refine ⟨c₀.1, c₀.2, ?_⟩
        rw [halfDartSrc_def, halfDart_of_true M hb]
        change M.surface.graph.src (M.surface.outgoing c₀) = v
        rw [hc, he₀]
    · cases hb : M.orient c₀.1
      · refine ⟨c₀.1, Fin.rev c₀.2, ?_⟩
        rw [halfDartSrc_def, halfDart_of_false M hb, Fin.rev_rev, TauCeti.SerreGraph.src_rev]
        change M.surface.graph.tgt (M.surface.outgoing c₀) = v
        rw [hc, M.surface.graph.tgt_rev, he₀]
      · refine ⟨c₀.1, finRotate (M.surface.sides c₀.1) c₀.2, ?_⟩
        rw [halfDartSrc_def, halfDart_of_true M hb, ← M.surface.nextCorner_def,
          TauCeti.PolygonalComplex.src_outgoing, ← TauCeti.PolygonalComplex.tgt_outgoing, hc,
          M.surface.graph.tgt_rev, he₀]
  have hterm : 0 < M.faceArea f₀ * M.faceVertexWeight f₀ v := by
    refine mul_pos (hA f₀) ?_
    rw [faceVertexWeight_def]
    refine Finset.sum_pos' (fun j _ ↦ by
      rw [Set.indicator_apply]
      split_ifs <;> positivity) ?_
    refine ⟨j₀, Finset.mem_univ _, ?_⟩
    simp only [halfDartSrc] at hj₀
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hj₀, ↓reduceIte, inv_pos, Nat.cast_pos]
    exact M.surface.sides_pos f₀
  rw [vertexWeight, finsum_eq_sum_of_fintype]
  exact Finset.sum_pos' (fun f _ ↦ mul_nonneg (M.faceArea_nonneg f) (by
    rw [faceVertexWeight_def]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [Set.indicator_apply]
      split_ifs <;> positivity)) ⟨f₀, Finset.mem_univ _, hterm⟩

/-! ### Planar polygon bridge -/

/-- Oriented boundary polygon in `EuclideanSpace ℝ (Fin 2)` when vertices are lifted from 2D. -/
def facePolygon2D (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (f : M.F) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (M.surface.sides f) :=
  ⟨fun i ↦ pos2 (M.halfDartSrc f i)⟩

@[simp] theorem facePolygon2D_apply (pos2 : M.V → EuclideanSpace ℝ (Fin 2)) (f : M.F)
    (i : Fin (M.surface.sides f)) :
    M.facePolygon2D pos2 f i = pos2 (M.halfDartSrc f i) := (rfl)

/-- On a planar mesh `pos = planarLift ∘ pos2`, `vecAreaNormal f` equals `(0, 0, signedArea f)`. -/
theorem vecAreaNormal_planar (pos2 : M.V → EuclideanSpace ℝ (Fin 2))
    (hpos : M.pos = fun v ↦ planarLift (pos2 v)) (f : M.F) :
    M.vecAreaNormal f =
      !₂[0, 0, (M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation] := by
  simp only [vecAreaNormal_def, hpos, cross3_planarLift,
    Polygon.signedArea_stdPlaneOrientation_eq_sum_det]
  have hsum : ∀ (k : Fin 3) (g : Fin (M.surface.sides f) → EuclideanSpace ℝ (Fin 3)),
      (∑ i : Fin (M.surface.sides f), g i) k = ∑ i : Fin (M.surface.sides f), g i k :=
    fun k g ↦ by
      induction (Finset.univ : Finset (Fin (M.surface.sides f))) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  ext k
  rw [PiLp.smul_apply, hsum k]
  fin_cases k
  · simp
  · simp
  · simp only [smul_eq_mul, EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
    simp [halfDartTgt_eq_halfDartSrc_finRotate, halfDartSrc_def, facePolygon2D_apply]

/-- For a planar mesh, `faceArea f` equals `|signedArea (facePolygon2D pos2 f)|`. -/
theorem faceArea_planar (pos2 : M.V → EuclideanSpace ℝ (Fin 2))
    (hpos : M.pos = fun v ↦ planarLift (pos2 v)) (f : M.F) :
    M.faceArea f =
      |(M.facePolygon2D pos2 f).signedArea EuclideanGeometry.stdPlaneOrientation| := by
  rw [faceArea_def, M.vecAreaNormal_planar pos2 hpos f, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

@[simp] theorem dartSign_mul_self (d : M.Dart) : M.dartSign d * M.dartSign d = 1 := by
  classical
  by_cases hd : d ∈ M.edgeOrient
  · simp [hd]
  · simp [hd]

@[simp] theorem dartSign_sq (d : M.Dart) : M.dartSign d ^ 2 = 1 := by
  rw [sq, M.dartSign_mul_self d]

end PolygonalMesh

/-! ### Discrete cochains and exterior derivatives -/

section Cochains

variable (M : PolygonalMesh)

/-- Space of discrete `0`-forms (vertex cochains) on `M`. -/
abbrev Cochain0 := M.V → ℝ

/-- Space of discrete `1`-forms (oriented edge cochains) on `M`. -/
abbrev Cochain1 := M.E → ℝ

/-- Space of discrete `2`-forms (face cochains) on `M`. -/
abbrev Cochain2 := M.F → ℝ

/-- Discrete exterior derivative `d₀ : C⁰(M) →ₗ[ℝ] C¹(M)`, sending `α` on edge `e` to
`α(tgt e) - α(src e)`. -/
def d0 : Cochain0 M →ₗ[ℝ] Cochain1 M where
  toFun α e :=
    α (M.surface.graph.tgt (M.edgeDart e)) - α (M.surface.graph.src (M.edgeDart e))
  map_add' α β := by ext e; simp only [Pi.add_apply]; ring
  map_smul' c α := by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem d0_apply (α : Cochain0 M) (e : M.E) :
    d0 M α e =
      α (M.surface.graph.tgt (M.edgeDart e)) - α (M.surface.graph.src (M.edgeDart e)) :=
  (rfl)

/-- Discrete exterior derivative `d₁ : C¹(M) →ₗ[ℝ] C²(M)`, sending `α` on face `f` to
`∑_{e} [f : e] α(e)`. -/
def d1 : Cochain1 M →ₗ[ℝ] Cochain2 M where
  toFun α f := ∑ᶠ e : M.E, M.faceIncidence f e * α e
  map_add' α β := by
    ext f
    classical
    have he := Fintype.ofFinite M.E
    simp only [Pi.add_apply, mul_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' c α := by
    ext f
    classical
    have he := Fintype.ofFinite M.E
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm,
      finsum_eq_sum_of_fintype, ← Finset.mul_sum]

theorem d1_apply (α : Cochain1 M) (f : M.F) :
    d1 M α f = ∑ᶠ e : M.E, M.faceIncidence f e * α e := (rfl)

/-- Expansion of `(d₁ α)(f)` directly along the oriented boundary halfedges of face `f`. -/
theorem d1_apply_eq_sum_halfDart (α : Cochain1 M) (f : M.F) :
    d1 M α f =
      ∑ i : Fin (M.surface.sides f),
        M.dartSign (M.halfDart f i) * α (M.surface.graph.toGeomEdge (M.halfDart f i)) := by
  classical
  have he := Fintype.ofFinite M.E
  rw [d1_apply, finsum_eq_sum_of_fintype]
  simp only [PolygonalMesh.faceIncidence_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ e : M.E,
      Set.indicator {j | M.surface.graph.toGeomEdge (M.halfDart f j) = e}
        (fun j ↦ M.dartSign (M.halfDart f j)) i * α e =
      if e = M.surface.graph.toGeomEdge (M.halfDart f i) then
        M.dartSign (M.halfDart f i) * α (M.surface.graph.toGeomEdge (M.halfDart f i))
      else 0 := fun e ↦ by
    by_cases h : e = M.surface.graph.toGeomEdge (M.halfDart f i)
    · subst h; simp
    · simp [h, ne_comm.1 h]
  simp_rw [hterm]
  simp

/-- Halfedge value extraction of a `1`-form `α` along oriented side `i` of face `f`. -/
def halfEval (α : Cochain1 M) (f : M.F) (i : Fin (M.surface.sides f)) : ℝ :=
  M.dartSign (M.halfDart f i) * α (M.surface.graph.toGeomEdge (M.halfDart f i))

theorem halfEval_def (α : Cochain1 M) (f : M.F) (i : Fin (M.surface.sides f)) :
    halfEval M α f i =
      M.dartSign (M.halfDart f i) * α (M.surface.graph.toGeomEdge (M.halfDart f i)) := (rfl)

/-- On an edge-oriented polygonal mesh, `(d₀ α)` evaluated along boundary halfedge `i` of face `f`
is `α(tgt (halfDart f i)) - α(src (halfDart f i))`. -/
theorem halfEval_d0 (hE : M.HasEdgeOrientation) (α : Cochain0 M) (f : M.F)
    (i : Fin (M.surface.sides f)) :
    halfEval M (d0 M α) f i =
      α (M.surface.graph.tgt (M.halfDart f i)) - α (M.surface.graph.src (M.halfDart f i)) := by
  classical
  rw [halfEval_def, d0_apply]
  by_cases hd : M.halfDart f i ∈ M.edgeOrient
  · have hEq : M.halfDart f i = M.edgeDart (M.surface.graph.toGeomEdge (M.halfDart f i)) :=
      M.eq_edgeDart_of_mem hE hd rfl
    rw [M.dartSign_of_mem hd, one_mul, ← hEq]
  · have hrev : M.surface.graph.rev (M.halfDart f i) ∈ M.edgeOrient := (hE.mem_rev_iff _).2 hd
    have hEq : M.surface.graph.rev (M.halfDart f i) =
        M.edgeDart (M.surface.graph.toGeomEdge (M.halfDart f i)) :=
      M.eq_edgeDart_of_mem hE hrev (M.surface.graph.toGeomEdge_rev _)
    rw [M.dartSign_of_notMem hd, ← hEq, M.surface.graph.tgt_rev, M.surface.graph.src_rev]
    ring

/-- **Discrete Stokes identity (`d₁ ∘ d₀ = 0`)**: the coboundary of an exact `1`-form vanishes on
every face whenever `M.HasEdgeOrientation` holds. -/
theorem d1_d0 (hE : M.HasEdgeOrientation) (α : Cochain0 M) : d1 M (d0 M α) = 0 := by
  ext f
  rw [d1_apply_eq_sum_halfDart]
  simp_rw [← halfEval_def, halfEval_d0 M hE]
  simp only [Pi.zero_apply, PolygonalMesh.tgt_halfDart, Finset.sum_sub_distrib]
  have hrot := Equiv.sum_comp (finRotate (M.surface.sides f))
    (fun j ↦ α (M.surface.graph.src (M.halfDart f j)))
  exact sub_eq_zero.2 hrot

/-- **Closed `0`-forms are locally constant along every edge**. -/
theorem d0_eq_zero_iff (α : Cochain0 M) :
    d0 M α = 0 ↔
      ∀ e : M.E,
        α (M.surface.graph.tgt (M.edgeDart e)) = α (M.surface.graph.src (M.edgeDart e)) := by
  simp only [funext_iff, Pi.zero_apply, d0_apply, sub_eq_zero]

/-- On an edge-oriented surface mesh whose `0`-skeleton is connected, a closed `0`-form is
globally constant. -/
theorem eq_const_of_d0_eq_zero (hE : M.HasEdgeOrientation) {α : Cochain0 M} (hα : d0 M α = 0)
    (v₀ v : M.V) : α v = α v₀ := by
  have hstep : ∀ d : M.Dart, α (M.surface.graph.tgt d) = α (M.surface.graph.src d) := by
    intro d
    set e := M.surface.graph.toGeomEdge d
    have hcon := (d0_eq_zero_iff M α).1 hα e
    by_cases hd : d ∈ M.edgeOrient
    · rwa [M.eq_edgeDart_of_mem hE hd rfl]
    · have hrev :=
        M.eq_edgeDart_of_mem hE ((hE.mem_rev_iff d).2 hd) (M.surface.graph.toGeomEdge_rev d)
      rw [← hrev, M.surface.graph.tgt_rev, M.surface.graph.src_rev] at hcon
      exact hcon.symm
  obtain ⟨-, hpre⟩ := (M.surface.graph.connected_iff).1 M.surface.connected
  obtain ⟨p⟩ := (M.surface.graph.preconnected_iff).1 hpre v₀ v
  induction p with
  | nil => rfl
  | cons _ d ih =>
    have h1 := hstep d.1
    rw [d.2.1, d.2.2] at h1
    exact h1.trans ih

end Cochains

namespace PolygonalMesh

variable (M : PolygonalMesh)

/-- A geometric edge `e` is a boundary edge iff its representative dart belongs to
`boundaryDarts`. -/
def isBoundaryEdge (e : M.E) : Prop := M.edgeDart e ∈ M.surface.boundaryDarts

theorem isBoundaryEdge_iff (e : M.E) :
    M.isBoundaryEdge e ↔ M.edgeDart e ∈ M.surface.boundaryDarts :=
  Iff.rfl

/-- Number of face side occurrences (`1` on boundary, `2` in interior) incident to edge `e`. -/
def edgeSideCount (e : M.E) : ℝ := by
  classical
  exact if M.isBoundaryEdge e then 1 else 2

theorem edgeSideCount_of_isBoundaryEdge {e : M.E} (he : M.isBoundaryEdge e) :
    M.edgeSideCount e = 1 := by
  classical
  rw [edgeSideCount]
  simp [he]

theorem edgeSideCount_of_not_isBoundaryEdge {e : M.E} (he : ¬M.isBoundaryEdge e) :
    M.edgeSideCount e = 2 := by
  classical
  rw [edgeSideCount]
  simp [he]

/-- Every boundary edge has `edgeSideCount = 1` and every interior edge has `edgeSideCount = 2`. -/
theorem edgeSideCount_pos (e : M.E) : 0 < M.edgeSideCount e := by
  by_cases he : M.isBoundaryEdge e
  · rw [M.edgeSideCount_of_isBoundaryEdge he]; norm_num
  · rw [M.edgeSideCount_of_not_isBoundaryEdge he]; norm_num

/-- Bijection between oriented halfedges `(f, i)` and corners `c : M.Corner`. -/
def halfIndexEquivCorner : (Σ f : M.F, Fin (M.surface.sides f)) ≃ M.Corner where
  toFun p := M.orientedCorner p.1 p.2
  invFun c := ⟨c.1, if M.orient c.1 then c.2 else Fin.rev c.2⟩
  left_inv p := by
    rcases p with ⟨f, i⟩
    dsimp only
    cases hb : M.orient f
    · rw [orientedCorner_of_false M hb]; simp [hb]
    · rw [orientedCorner_of_true M hb]; simp [hb]
  right_inv c := by
    rcases c with ⟨f, i⟩
    dsimp only
    cases hb : M.orient f
    · rw [orientedCorner_of_false M hb]; simp
    · rw [orientedCorner_of_true M hb]; simp

private theorem card_halfIndex_toGeomEdge_aux (e : M.E) :
    Nat.card {p : Σ f : M.F, Fin (M.surface.sides f) //
      M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e} =
      M.surface.sideCount (M.surface.graph.rev (M.edgeDart e)) +
        M.surface.sideCount (M.edgeDart e) := by
  classical
  have hgeom : ∀ c : M.Corner,
      M.surface.graph.toGeomEdge (M.surface.orientedSide M.orient c) =
        M.surface.graph.toGeomEdge (M.surface.outgoing c) := fun c ↦ by
    cases hb : M.orient c.1
    · rw [M.surface.orientedSide_of_eq_false hb, M.surface.graph.toGeomEdge_rev]
    · rw [M.surface.orientedSide_of_eq_true hb]
  have e1 : {p : Σ f : M.F, Fin (M.surface.sides f) //
      M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e} ≃
      {c : M.Corner // M.surface.graph.toGeomEdge (M.surface.outgoing c) = e} :=
    Equiv.subtypeEquiv M.halfIndexEquivCorner fun p ↦ by
      change M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e ↔
        M.surface.graph.toGeomEdge (M.surface.outgoing (M.orientedCorner p.1 p.2)) = e
      rw [halfDart_def, hgeom]
  have he : M.surface.graph.toGeomEdge (M.edgeDart e) = e := M.toGeomEdge_edgeDart e
  have e2 : {c : M.Corner // M.surface.graph.toGeomEdge (M.surface.outgoing c) = e} ≃
      {c : M.Corner // M.surface.outgoing c = M.edgeDart e} ⊕
        {c : M.Corner // M.surface.outgoing c = M.surface.graph.rev (M.edgeDart e)} :=
    { toFun c := by
        have hc : M.surface.outgoing c.1 = M.edgeDart e ∨
            M.surface.outgoing c.1 = M.surface.graph.rev (M.edgeDart e) :=
          M.surface.graph.toGeomEdge_eq_toGeomEdge_iff.1 (he.trans c.2.symm)
        exact if h : M.surface.outgoing c.1 = M.edgeDart e then .inl ⟨c.1, h⟩
          else .inr ⟨c.1, hc.resolve_left h⟩
      invFun s := match s with
        | .inl c => ⟨c.1, by rw [c.2, he]⟩
        | .inr c => ⟨c.1, by rw [c.2, M.surface.graph.toGeomEdge_rev, he]⟩
      left_inv c := by dsimp only; split_ifs <;> rfl
      right_inv s := by
        rcases s with c | c
        · simp [c.2]
        · have hne : M.surface.outgoing c.1 ≠ M.edgeDart e := by
            rw [c.2]; exact M.surface.graph.rev_ne _
          simp [hne] }
  rw [Nat.card_congr (e1.trans e2), Nat.card_sum, ← M.surface.sideCount_def,
    ← M.surface.sideCount_def, add_comm]

/-- Exact fiber cardinality on a boundary edge: `1` halfedge side lies on `e`. -/
theorem card_halfIndex_toGeomEdge_of_isBoundaryEdge {e : M.E} (hb : M.isBoundaryEdge e) :
    Nat.card {p : Σ f : M.F, Fin (M.surface.sides f) //
      M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e} = 1 := by
  rw [M.card_halfIndex_toGeomEdge_aux e]
  exact M.surface.mem_boundaryDarts_iff.1 hb

/-- Exact fiber cardinality on an interior edge: `2` halfedge sides lie on `e`. -/
theorem card_halfIndex_toGeomEdge_of_not_isBoundaryEdge {e : M.E} (hb : ¬M.isBoundaryEdge e) :
    Nat.card {p : Σ f : M.F, Fin (M.surface.sides f) //
      M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e} = 2 := by
  rw [M.card_halfIndex_toGeomEdge_aux e]
  exact M.surface.notMem_boundaryDarts_iff.1 hb

/-- Total incidence multiplicity of oriented face halfedges on geometric edge `e` equals
`edgeSideCount e`. -/
theorem sum_halfIndex_toGeomEdge_eq_edgeSideCount (e : M.E) :
    (∑ᶠ p : Σ f : M.F, Fin (M.surface.sides f),
      Set.indicator {p | M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e}
        (fun _ ↦ (1 : ℝ)) p) = M.edgeSideCount e := by
  classical
  have hf := Fintype.ofFinite (Σ f : M.F, Fin (M.surface.sides f))
  rw [finsum_eq_sum_of_fintype]
  have hind : (∑ p : Σ f : M.F, Fin (M.surface.sides f),
      Set.indicator {p | M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e}
        (fun _ ↦ (1 : ℝ)) p) =
      (({p : Σ f : M.F, Fin (M.surface.sides f) |
        M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e} : Finset _).card : ℝ) := by
    simp [Set.indicator_apply]
  have hcard : ({p : Σ f : M.F, Fin (M.surface.sides f) |
      M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e} : Finset _).card =
      Nat.card {p : Σ f : M.F, Fin (M.surface.sides f) //
        M.surface.graph.toGeomEdge (M.halfDart p.1 p.2) = e} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hind, hcard]
  by_cases hb : M.isBoundaryEdge e
  · rw [M.card_halfIndex_toGeomEdge_of_isBoundaryEdge hb, M.edgeSideCount_of_isBoundaryEdge hb]
    norm_num
  · rw [M.card_halfIndex_toGeomEdge_of_not_isBoundaryEdge hb,
      M.edgeSideCount_of_not_isBoundaryEdge hb]
    norm_num

end PolygonalMesh

end Papers.arxiv_2401_15436
