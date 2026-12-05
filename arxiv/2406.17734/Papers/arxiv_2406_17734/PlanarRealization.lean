module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Slipantschuk, Oscar F. Bandtlow,
   Wolfram Just, "Non-periodic not everywhere dense trajectories in triangular billiards",
   arXiv:2406.17734 (ms_arxiv.tex), https://arxiv.org/abs/2406.17734v1, DOI:
   https://doi.org/10.1090/tran/9239 (Transactions of the American Mathematical Society, 2024).
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Geometry.Polygon.Basic
public import Papers.arxiv_2406_17734.BilliardMap

/-!
# Planar Euclidean Realization, Elastic Reflection, and Tip-Avoidance Non-Density

This module embeds the normalized isosceles triangular billiard table of base angle
$\alpha \in (0, \pi / 2)$ as a canonical `Polygon (EuclideanSpace ℝ (Fin 2)) 3` in the Euclidean
plane, verifies that every transition of `Papers.arxiv_2406_17734.BilliardStep` traces a
straight ballistic chord in the outgoing ray direction and obeys the Euclidean law of specular
(elastic) reflection at each bounce, proves that injective regular phase-space orbits correspond
to injective sequences of directed planar bounce chords, and establishes open-ball tip avoidance
and topological non-density in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2406_17734.planarPt`, `Papers.arxiv_2406_17734.unitDirVec`,
  `Papers.arxiv_2406_17734.isoscelesTrianglePolygon`,
  `Papers.arxiv_2406_17734.isoscelesTableSet`,
  `Papers.arxiv_2406_17734.isoscelesInteriorSet`: Euclidean planar vertices, `Polygon` carrier,
  closed convex table, and open table interior.
- `Papers.arxiv_2406_17734.isoscelesSideStart`, `Papers.arxiv_2406_17734.isoscelesSideAngle`,
  `Papers.arxiv_2406_17734.isoscelesSideUnitVec`,
  `Papers.arxiv_2406_17734.isoscelesSideInwardNormal`,
  `Papers.arxiv_2406_17734.billiardRayDir`,
  `Papers.arxiv_2406_17734.billiardBoundaryPoint`: oriented side tangents, inward unit normals,
  outgoing unit ray directions, and arc-length boundary points.
- `Papers.arxiv_2406_17734.billiardBoundaryPoint_sub_eq_dist_smul_billiardRayDir`,
  `Papers.arxiv_2406_17734.billiardStep_inner_sideUnitVec_eq`,
  `Papers.arxiv_2406_17734.billiardStep_inner_sideInwardNormal_eq_neg`,
  `Papers.arxiv_2406_17734.injective_planarBounceChord_iff`: ballistic straight-line flight,
  Euclidean specular reflection (tangential velocity conservation and normal velocity reversal),
  and equivalence between phase-space orbit injectivity and directed planar chord injectivity.
- `Papers.arxiv_2406_17734.billiardTrajectorySet`,
  `Papers.arxiv_2406_17734.billiardTrajectorySet_subset_isoscelesTableSet`,
  `Papers.arxiv_2406_17734.billiardTrajectorySet_closure_coord_one_le_of_tip_avoidance`,
  `Papers.arxiv_2406_17734.exists_openBall_isoscelesInteriorSet_disjoint_billiardTrajectorySet`,
  `Papers.arxiv_2406_17734.not_isoscelesInteriorSet_subset_closure_billiardTrajectorySet`,
  `Papers.arxiv_2406_17734.not_isoscelesTableSet_subset_closure_billiardTrajectorySet`: planar
  trajectory curve and non-density of tip-avoiding regular orbits.

## Source correspondence

- Section 2 (`\label{sec2}`, `ms_arxiv.tex`, lines 223–265): planar triangular table, positively
  oriented sides of lengths `s_1 = 1` and `s_2 = s_3 = 1 / (2 cos α)`, ballistic straight-line
  motion with elastic boundary bounces, and orbit-trajectory correspondence.
- Section 1, Corollary 1 (`\label{coro1}`, `ms_arxiv.tex`, lines 139–144) and Section 3.5
  (`ms_arxiv.tex`, lines 852–857): exclusion of a symmetric open region near the top vertex for
  tip-avoiding trajectories, implying non-density in the triangle.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_17734

open Set Real

private lemma zmod3_cases (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  match k with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-! ### Planar polygon, boundary parameterization, and unit side/ray frames -/

section PlanarGeometry

/-- Planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

theorem planarPt_def (x y : ℝ) : planarPt x y = WithLp.toLp 2 ![x, y] := rfl

@[simp, grind =] theorem planarPt_apply_zero (x y : ℝ) : (planarPt x y) 0 = x := rfl
@[simp, grind =] theorem planarPt_apply_one (x y : ℝ) : (planarPt x y) 1 = y := rfl

/-- Unit vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)` at polar angle `θ`. -/
noncomputable def unitDirVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPt (cos θ) (sin θ)

theorem unitDirVec_def (θ : ℝ) : unitDirVec θ = planarPt (cos θ) (sin θ) := rfl

@[simp, grind =] theorem unitDirVec_apply_zero (θ : ℝ) : (unitDirVec θ) 0 = cos θ := rfl
@[simp, grind =] theorem unitDirVec_apply_one (θ : ℝ) : (unitDirVec θ) 1 = sin θ := rfl

/-- `unitDirVec θ` has Euclidean norm `1`. -/
@[simp]
theorem norm_unitDirVec (θ : ℝ) : ‖unitDirVec θ‖ = 1 := by
  have hsq : ‖unitDirVec θ‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Euclidean inner product of two unit direction vectors equals `cos (θ₁ - θ₂)`. -/
theorem inner_unitDirVec (θ₁ θ₂ : ℝ) :
    inner ℝ (unitDirVec θ₁) (unitDirVec θ₂) = cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [unitDirVec_apply_zero, unitDirVec_apply_one, RCLike.inner_apply, conj_trivial]
  rw [cos_sub]
  ring

/-- Periodicity of `unitDirVec` under `2π` shifts. -/
theorem unitDirVec_add_two_pi (θ : ℝ) : unitDirVec (θ + 2 * π) = unitDirVec θ := by
  ext i; fin_cases i <;> simp [cos_add_two_pi, sin_add_two_pi]

/-- Shifting polar angle by `π` negates `unitDirVec`. -/
theorem unitDirVec_add_pi (θ : ℝ) : unitDirVec (θ + π) = -unitDirVec θ := by
  ext i; fin_cases i <;> simp [cos_add_pi, sin_add_pi]

/-- Isosceles billiard triangle in `EuclideanSpace ℝ (Fin 2)` with vertices `(0, 0)`, `(1, 0)`,
and `(1 / 2, tan α / 2)`. -/
noncomputable def isoscelesTrianglePolygon (α : ℝ) : Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![planarPt 0 0, planarPt 1 0, planarPt (1 / 2) (tan α / 2)]⟩

theorem isoscelesTrianglePolygon_def (α : ℝ) :
    isoscelesTrianglePolygon α =
      ⟨![planarPt 0 0, planarPt 1 0, planarPt (1 / 2) (tan α / 2)]⟩ := rfl

@[simp, grind =] theorem isoscelesTrianglePolygon_zero (α : ℝ) :
    isoscelesTrianglePolygon α 0 = planarPt 0 0 := rfl

@[simp, grind =] theorem isoscelesTrianglePolygon_one (α : ℝ) :
    isoscelesTrianglePolygon α 1 = planarPt 1 0 := rfl

@[simp, grind =] theorem isoscelesTrianglePolygon_two (α : ℝ) :
    isoscelesTrianglePolygon α 2 = planarPt (1 / 2) (tan α / 2) := rfl

/-- Edge `0` (base) of `isoscelesTrianglePolygon α` has Euclidean length
`(isoscelesBilliardGeom α).sideLen 1 = 1`. -/
theorem isoscelesTrianglePolygon_edgeLength_zero (α : ℝ) :
    (isoscelesTrianglePolygon α).edgeLength 0 = (isoscelesBilliardGeom α).sideLen 1 := by
  have hsq : (isoscelesTrianglePolygon α).edgeLength 0 ^ 2 = 1 ^ 2 := by
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [finRotate_apply]
  rw [isoscelesBilliardGeom_sideLen_one]
  exact (sq_eq_sq₀ ((isoscelesTrianglePolygon α).edgeLength_nonneg 0) zero_le_one).mp hsq

/-- Edge `1` (right leg) of `isoscelesTrianglePolygon α` has Euclidean length
`(isoscelesBilliardGeom α).sideLen 2` for `α ∈ (0, π / 2)`. -/
theorem isoscelesTrianglePolygon_edgeLength_one {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2) :
    (isoscelesTrianglePolygon α).edgeLength 1 = (isoscelesBilliardGeom α).sideLen 2 := by
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  have hsq : (isoscelesTrianglePolygon α).edgeLength 1 ^ 2 =
      ((isoscelesBilliardGeom α).sideLen 2) ^ 2 := by
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, finRotate_apply, Fin.reduceAdd, isoscelesTrianglePolygon_one,
      isoscelesTrianglePolygon_two, PiLp.sub_apply, planarPt_apply_zero, planarPt_apply_one,
      isoscelesBilliardGeom_sideLen_two, tan_eq_sin_div_cos]
    have hs := sin_sq_add_cos_sq α
    field_simp [hcos.ne']; nlinarith
  exact (sq_eq_sq₀ ((isoscelesTrianglePolygon α).edgeLength_nonneg 1)
    (isoscelesSideLen_pos hα0 hα 2).le).mp hsq

/-- Edge `2` (left leg) of `isoscelesTrianglePolygon α` has Euclidean length
`(isoscelesBilliardGeom α).sideLen 3` for `α ∈ (0, π / 2)`. -/
theorem isoscelesTrianglePolygon_edgeLength_two {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2) :
    (isoscelesTrianglePolygon α).edgeLength 2 = (isoscelesBilliardGeom α).sideLen 3 := by
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  have hsq : (isoscelesTrianglePolygon α).edgeLength 2 ^ 2 =
      ((isoscelesBilliardGeom α).sideLen 3) ^ 2 := by
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, finRotate_apply, Fin.reduceAdd, isoscelesTrianglePolygon_two,
      isoscelesTrianglePolygon_zero, PiLp.sub_apply, planarPt_apply_zero, planarPt_apply_one,
      isoscelesBilliardGeom_sideLen_three, tan_eq_sin_div_cos]
    have hs := sin_sq_add_cos_sq α
    field_simp [hcos.ne']; nlinarith
  exact (sq_eq_sq₀ ((isoscelesTrianglePolygon α).edgeLength_nonneg 2)
    (isoscelesSideLen_pos hα0 hα 3).le).mp hsq

/-- Closed planar billiard table (convex hull of `isoscelesTrianglePolygon α`). -/
noncomputable def isoscelesTableSet (α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (isoscelesTrianglePolygon α).hull ℝ

theorem isoscelesTableSet_def (α : ℝ) :
    isoscelesTableSet α = (isoscelesTrianglePolygon α).hull ℝ := rfl

/-- Open interior of the planar isosceles billiard table. -/
noncomputable def isoscelesInteriorSet (α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  interior (isoscelesTableSet α)

theorem isoscelesInteriorSet_def (α : ℝ) :
    isoscelesInteriorSet α = interior (isoscelesTableSet α) := rfl

/-- Initial vertex of positively oriented side `k : ZMod 3` of `isoscelesTrianglePolygon α`. -/
noncomputable def isoscelesSideStart (α : ℝ) (k : ZMod 3) : EuclideanSpace ℝ (Fin 2) :=
  if k = 1 then planarPt 0 0
  else if k = 2 then planarPt 1 0
  else planarPt (1 / 2) (tan α / 2)

theorem isoscelesSideStart_def (α : ℝ) (k : ZMod 3) :
    isoscelesSideStart α k =
      if k = 1 then planarPt 0 0
      else if k = 2 then planarPt 1 0
      else planarPt (1 / 2) (tan α / 2) := rfl

@[simp, grind =]
theorem isoscelesSideStart_zero (α : ℝ) :
    isoscelesSideStart α 0 = planarPt (1 / 2) (tan α / 2) := by
  rw [isoscelesSideStart_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (0 : ZMod 3) ≠ 1)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (0 : ZMod 3) ≠ 2))]

@[simp, grind =]
theorem isoscelesSideStart_one (α : ℝ) : isoscelesSideStart α 1 = planarPt 0 0 := rfl

@[simp, grind =]
theorem isoscelesSideStart_two (α : ℝ) : isoscelesSideStart α 2 = planarPt 1 0 := by
  rw [isoscelesSideStart_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (2 : ZMod 3) ≠ 1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Polar angle of positively oriented side `k : ZMod 3`: `0` on the base (`k = 1`), `π - α` on
the right leg (`k = 2`), and `π + α` on the left leg (`k = 3 = 0`). -/
noncomputable def isoscelesSideAngle (α : ℝ) (k : ZMod 3) : ℝ :=
  if k = 1 then 0 else if k = 2 then π - α else π + α

theorem isoscelesSideAngle_def (α : ℝ) (k : ZMod 3) :
    isoscelesSideAngle α k = if k = 1 then 0 else if k = 2 then π - α else π + α := rfl

@[simp, grind =]
theorem isoscelesSideAngle_zero (α : ℝ) : isoscelesSideAngle α 0 = π + α := by
  rw [isoscelesSideAngle_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (0 : ZMod 3) ≠ 1)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (0 : ZMod 3) ≠ 2))]

@[simp, grind =]
theorem isoscelesSideAngle_one (α : ℝ) : isoscelesSideAngle α 1 = 0 := rfl

@[simp, grind =]
theorem isoscelesSideAngle_two (α : ℝ) : isoscelesSideAngle α 2 = π - α := by
  rw [isoscelesSideAngle_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (2 : ZMod 3) ≠ 1)),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Positively oriented unit tangent vector along side `k` of `isoscelesTrianglePolygon α`. -/
noncomputable def isoscelesSideUnitVec (α : ℝ) (k : ZMod 3) : EuclideanSpace ℝ (Fin 2) :=
  unitDirVec (isoscelesSideAngle α k)

theorem isoscelesSideUnitVec_def (α : ℝ) (k : ZMod 3) :
    isoscelesSideUnitVec α k = unitDirVec (isoscelesSideAngle α k) := rfl

@[simp]
theorem norm_isoscelesSideUnitVec (α : ℝ) (k : ZMod 3) : ‖isoscelesSideUnitVec α k‖ = 1 :=
  norm_unitDirVec _

/-- Unit inward normal vector to side `k` of `isoscelesTrianglePolygon α` (`π / 2`
counter-clockwise from `isoscelesSideUnitVec α k`). -/
noncomputable def isoscelesSideInwardNormal (α : ℝ) (k : ZMod 3) : EuclideanSpace ℝ (Fin 2) :=
  unitDirVec (isoscelesSideAngle α k + π / 2)

theorem isoscelesSideInwardNormal_def (α : ℝ) (k : ZMod 3) :
    isoscelesSideInwardNormal α k = unitDirVec (isoscelesSideAngle α k + π / 2) := rfl

@[simp]
theorem norm_isoscelesSideInwardNormal (α : ℝ) (k : ZMod 3) :
    ‖isoscelesSideInwardNormal α k‖ = 1 :=
  norm_unitDirVec _

/-- Outgoing unit velocity vector in `EuclideanSpace ℝ (Fin 2)` for phase-space point `p`, making
angle `p.angle` with `isoscelesSideUnitVec α p.side`. -/
noncomputable def billiardRayDir (α : ℝ) (p : BilliardPoint) : EuclideanSpace ℝ (Fin 2) :=
  unitDirVec (isoscelesSideAngle α p.side + p.angle)

theorem billiardRayDir_def (α : ℝ) (p : BilliardPoint) :
    billiardRayDir α p = unitDirVec (isoscelesSideAngle α p.side + p.angle) := rfl

@[simp]
theorem norm_billiardRayDir (α : ℝ) (p : BilliardPoint) : ‖billiardRayDir α p‖ = 1 :=
  norm_unitDirVec _

/-- Tangential projection of `billiardRayDir α p` onto `isoscelesSideUnitVec α p.side` equals
`cos p.angle`. -/
theorem inner_isoscelesSideUnitVec_billiardRayDir (α : ℝ) (p : BilliardPoint) :
    inner ℝ (isoscelesSideUnitVec α p.side) (billiardRayDir α p) = cos p.angle := by
  rw [isoscelesSideUnitVec_def, billiardRayDir_def, inner_unitDirVec,
    show isoscelesSideAngle α p.side - (isoscelesSideAngle α p.side + p.angle) = -p.angle by ring,
    cos_neg]

/-- Inward normal projection of `billiardRayDir α p` onto `isoscelesSideInwardNormal α p.side`
equals `sin p.angle`. -/
theorem inner_isoscelesSideInwardNormal_billiardRayDir (α : ℝ) (p : BilliardPoint) :
    inner ℝ (isoscelesSideInwardNormal α p.side) (billiardRayDir α p) = sin p.angle := by
  rw [isoscelesSideInwardNormal_def, billiardRayDir_def, inner_unitDirVec,
    show isoscelesSideAngle α p.side + π / 2 - (isoscelesSideAngle α p.side + p.angle) =
      π / 2 - p.angle by ring,
    cos_pi_div_two_sub]

/-- Boundary point of `isoscelesTrianglePolygon α` corresponding to phase-space point `p`. -/
noncomputable def billiardBoundaryPoint (α : ℝ) (p : BilliardPoint) :
    EuclideanSpace ℝ (Fin 2) :=
  if p.side = 1 then
    AffineMap.lineMap (planarPt 0 0) (planarPt 1 0) p.pos
  else if p.side = 2 then
    AffineMap.lineMap (planarPt 1 0) (planarPt (1 / 2) (tan α / 2))
      (p.pos / (isoscelesBilliardGeom α).sideLen 2)
  else
    AffineMap.lineMap (planarPt (1 / 2) (tan α / 2)) (planarPt 0 0)
      (p.pos / (isoscelesBilliardGeom α).sideLen 3)

theorem billiardBoundaryPoint_def (α : ℝ) (p : BilliardPoint) :
    billiardBoundaryPoint α p =
      if p.side = 1 then
        AffineMap.lineMap (planarPt 0 0) (planarPt 1 0) p.pos
      else if p.side = 2 then
        AffineMap.lineMap (planarPt 1 0) (planarPt (1 / 2) (tan α / 2))
          (p.pos / (isoscelesBilliardGeom α).sideLen 2)
      else
        AffineMap.lineMap (planarPt (1 / 2) (tan α / 2)) (planarPt 0 0)
          (p.pos / (isoscelesBilliardGeom α).sideLen 3) := rfl

@[simp, grind =]
theorem billiardBoundaryPoint_one (α : ℝ) {p : BilliardPoint} (hp : p.side = 1) :
    billiardBoundaryPoint α p = AffineMap.lineMap (planarPt 0 0) (planarPt 1 0) p.pos := by
  rw [billiardBoundaryPoint_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

@[simp, grind =]
theorem billiardBoundaryPoint_two (α : ℝ) {p : BilliardPoint} (hp : p.side = 2) :
    billiardBoundaryPoint α p =
      AffineMap.lineMap (planarPt 1 0) (planarPt (1 / 2) (tan α / 2))
        (p.pos / (isoscelesBilliardGeom α).sideLen 2) := by
  have hne : p.side ≠ 1 := by rw [hp]; decide
  rw [billiardBoundaryPoint_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_left_iff.mpr fun h ↦ absurd hp h]

@[simp, grind =]
theorem billiardBoundaryPoint_zero (α : ℝ) {p : BilliardPoint} (hp : p.side = 0) :
    billiardBoundaryPoint α p =
      AffineMap.lineMap (planarPt (1 / 2) (tan α / 2)) (planarPt 0 0)
        (p.pos / (isoscelesBilliardGeom α).sideLen 3) := by
  have hne1 : p.side ≠ 1 := by rw [hp]; decide
  have hne2 : p.side ≠ 2 := by rw [hp]; decide
  rw [billiardBoundaryPoint_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne2]

/-- Boundary realization of a point on side `3` (`3 = 0` in `ZMod 3`). -/
theorem billiardBoundaryPoint_three (α : ℝ) {p : BilliardPoint} (hp : p.side = 3) :
    billiardBoundaryPoint α p =
      AffineMap.lineMap (planarPt (1 / 2) (tan α / 2)) (planarPt 0 0)
        (p.pos / (isoscelesBilliardGeom α).sideLen 3) :=
  billiardBoundaryPoint_zero α hp

/-- Arc-length parameterization formula for `billiardBoundaryPoint α p` from `isoscelesSideStart`
along `isoscelesSideUnitVec` for `α ∈ (0, π / 2)`. -/
theorem billiardBoundaryPoint_eq_sideStart_add {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    (p : BilliardPoint) :
    billiardBoundaryPoint α p =
      isoscelesSideStart α p.side + p.pos • isoscelesSideUnitVec α p.side := by
  have hcos : cos α ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hα⟩).ne'
  rcases zmod3_cases p.side with hk | hk | hk
  · rw [billiardBoundaryPoint_zero α hk, hk, isoscelesSideStart_zero, isoscelesSideUnitVec_def,
      isoscelesSideAngle_zero]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, planarPt_apply_zero, unitDirVec_apply_zero,
        isoscelesBilliardGeom_sideLen_three, show π + α = α + π by ring, cos_add_pi]
      field_simp [hcos]; ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, planarPt_apply_one, unitDirVec_apply_one,
        isoscelesBilliardGeom_sideLen_three, tan_eq_sin_div_cos,
        show π + α = α + π by ring, sin_add_pi]
      field_simp [hcos]; ring
  · rw [billiardBoundaryPoint_one α hk, hk, isoscelesSideStart_one, isoscelesSideUnitVec_def,
      isoscelesSideAngle_one]
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module]
  · rw [billiardBoundaryPoint_two α hk, hk, isoscelesSideStart_two, isoscelesSideUnitVec_def,
      isoscelesSideAngle_two]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, planarPt_apply_zero, unitDirVec_apply_zero,
        isoscelesBilliardGeom_sideLen_two, cos_pi_sub]
      field_simp [hcos]; ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, planarPt_apply_one, unitDirVec_apply_one,
        isoscelesBilliardGeom_sideLen_two, tan_eq_sin_div_cos, sin_pi_sub]
      field_simp [hcos]; ring

private lemma isoscelesSideStart_add_one {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2) (k : ZMod 3) :
    isoscelesSideStart α (k + 1) =
      isoscelesSideStart α k +
        (isoscelesBilliardGeom α).sideLen k • isoscelesSideUnitVec α k := by
  have hcos : cos α ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hα⟩).ne'
  rcases zmod3_cases k with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) + 1 = 1 from rfl, isoscelesSideStart_one, isoscelesSideStart_zero,
      isoscelesSideUnitVec_def, isoscelesSideAngle_zero]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarPt_apply_zero, unitDirVec_apply_zero, isoscelesBilliardGeom_sideLen_zero,
        show π + α = α + π by ring, cos_add_pi]
      field_simp [hcos]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarPt_apply_one, unitDirVec_apply_one, isoscelesBilliardGeom_sideLen_zero,
        tan_eq_sin_div_cos, show π + α = α + π by ring, sin_add_pi]
      field_simp [hcos]; ring
  · rw [show (1 : ZMod 3) + 1 = 2 from rfl, isoscelesSideStart_two, isoscelesSideStart_one,
      isoscelesSideUnitVec_def, isoscelesSideAngle_one]
    ext i
    fin_cases i <;> simp
  · rw [show (2 : ZMod 3) + 1 = 0 from rfl, isoscelesSideStart_zero, isoscelesSideStart_two,
      isoscelesSideUnitVec_def, isoscelesSideAngle_two]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarPt_apply_zero, unitDirVec_apply_zero, isoscelesBilliardGeom_sideLen_two, cos_pi_sub]
      field_simp [hcos]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planarPt_apply_one, unitDirVec_apply_one, isoscelesBilliardGeom_sideLen_two,
        tan_eq_sin_div_cos, sin_pi_sub]
      field_simp [hcos]; ring

private lemma isoscelesSideUnitVec_add_one (α : ℝ) (k : ZMod 3) :
    isoscelesSideUnitVec α (k + 1) =
      unitDirVec (isoscelesSideAngle α k + π - (isoscelesBilliardGeom α).innerAngle (k - 1)) := by
  rcases zmod3_cases k with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) + 1 = 1 from rfl, show (0 : ZMod 3) - 1 = 2 from rfl,
      isoscelesSideUnitVec_def, isoscelesSideAngle_one, isoscelesSideAngle_zero,
      isoscelesBilliardGeom_innerAngle_two,
      show π + α + π - α = 0 + 2 * π by ring, unitDirVec_add_two_pi]
  · rw [show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) - 1 = 0 from rfl,
      isoscelesSideUnitVec_def, isoscelesSideAngle_two, isoscelesSideAngle_one,
      isoscelesBilliardGeom_innerAngle_zero, zero_add]
  · rw [show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) - 1 = 1 from rfl,
      isoscelesSideUnitVec_def, isoscelesSideAngle_zero, isoscelesSideAngle_two,
      isoscelesBilliardGeom_innerAngle_one,
      show π - α + π - (π - 2 * α) = π + α by ring]

private lemma isoscelesSideUnitVec_sub_one (α : ℝ) (k : ZMod 3) :
    isoscelesSideUnitVec α (k - 1) =
      unitDirVec (isoscelesSideAngle α k - π + (isoscelesBilliardGeom α).innerAngle (k + 1)) := by
  rcases zmod3_cases k with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) - 1 = 2 from rfl, show (0 : ZMod 3) + 1 = 1 from rfl,
      isoscelesSideUnitVec_def, isoscelesSideAngle_two, isoscelesSideAngle_zero,
      isoscelesBilliardGeom_innerAngle_one,
      show π + α - π + (π - 2 * α) = π - α by ring]
  · rw [show (1 : ZMod 3) - 1 = 0 from rfl, show (1 : ZMod 3) + 1 = 2 from rfl,
      isoscelesSideUnitVec_def, isoscelesSideAngle_zero, isoscelesSideAngle_one,
      isoscelesBilliardGeom_innerAngle_two,
      ← unitDirVec_add_two_pi (0 - π + α), show 0 - π + α + 2 * π = π + α by ring]
  · rw [show (2 : ZMod 3) - 1 = 1 from rfl, show (2 : ZMod 3) + 1 = 0 from rfl,
      isoscelesSideUnitVec_def, isoscelesSideAngle_one, isoscelesSideAngle_two,
      isoscelesBilliardGeom_innerAngle_zero,
      show π - α - π + α = 0 by ring]

private lemma isoscelesSideInwardNormal_add_one (α : ℝ) (k : ZMod 3) :
    isoscelesSideInwardNormal α (k + 1) =
      unitDirVec (isoscelesSideAngle α k + π -
        (isoscelesBilliardGeom α).innerAngle (k - 1) + π / 2) := by
  rw [isoscelesSideInwardNormal_def]
  rcases zmod3_cases k with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) + 1 = 1 from rfl, show (0 : ZMod 3) - 1 = 2 from rfl,
      isoscelesSideAngle_one, isoscelesSideAngle_zero, isoscelesBilliardGeom_innerAngle_two,
      show π + α + π - α + π / 2 = (0 + π / 2) + 2 * π by ring, unitDirVec_add_two_pi]
  · rw [show (1 : ZMod 3) + 1 = 2 from rfl, show (1 : ZMod 3) - 1 = 0 from rfl,
      isoscelesSideAngle_two, isoscelesSideAngle_one, isoscelesBilliardGeom_innerAngle_zero,
      zero_add]
  · rw [show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) - 1 = 1 from rfl,
      isoscelesSideAngle_zero, isoscelesSideAngle_two, isoscelesBilliardGeom_innerAngle_one,
      show π - α + π - (π - 2 * α) + π / 2 = π + α + π / 2 by ring]

private lemma isoscelesSideInwardNormal_sub_one (α : ℝ) (k : ZMod 3) :
    isoscelesSideInwardNormal α (k - 1) =
      unitDirVec (isoscelesSideAngle α k - π +
        (isoscelesBilliardGeom α).innerAngle (k + 1) + π / 2) := by
  rw [isoscelesSideInwardNormal_def]
  rcases zmod3_cases k with rfl | rfl | rfl
  · rw [show (0 : ZMod 3) - 1 = 2 from rfl, show (0 : ZMod 3) + 1 = 1 from rfl,
      isoscelesSideAngle_two, isoscelesSideAngle_zero, isoscelesBilliardGeom_innerAngle_one,
      show π + α - π + (π - 2 * α) + π / 2 = π - α + π / 2 by ring]
  · rw [show (1 : ZMod 3) - 1 = 0 from rfl, show (1 : ZMod 3) + 1 = 2 from rfl,
      isoscelesSideAngle_zero, isoscelesSideAngle_one, isoscelesBilliardGeom_innerAngle_two,
      ← unitDirVec_add_two_pi (0 - π + α + π / 2),
      show 0 - π + α + π / 2 + 2 * π = π + α + π / 2 by ring]
  · rw [show (2 : ZMod 3) - 1 = 1 from rfl, show (2 : ZMod 3) + 1 = 0 from rfl,
      isoscelesSideAngle_one, isoscelesSideAngle_two, isoscelesBilliardGeom_innerAngle_zero,
      show π - α - π + α + π / 2 = 0 + π / 2 by ring]

/-- Every `BilliardStep` preserves the tangential component of the unit ray velocity along the
receiving side (tangential half of the Euclidean specular reflection law). -/
theorem billiardStep_inner_sideUnitVec_eq {α : ℝ} {p q : BilliardPoint}
    (hstep : BilliardStep (isoscelesBilliardGeom α) p q) :
    inner ℝ (billiardRayDir α q) (isoscelesSideUnitVec α q.side) =
      inner ℝ (billiardRayDir α p) (isoscelesSideUnitVec α q.side) := by
  rw [real_inner_comm (isoscelesSideUnitVec α q.side) (billiardRayDir α q),
    inner_isoscelesSideUnitVec_billiardRayDir]
  rcases hstep with ⟨hs, ha, -⟩ | ⟨hs, ha, -⟩
  · rw [hs, isoscelesSideUnitVec_add_one α p.side, billiardRayDir_def, inner_unitDirVec,
      show isoscelesSideAngle α p.side + p.angle -
          (isoscelesSideAngle α p.side + π -
            (isoscelesBilliardGeom α).innerAngle (p.side - 1)) = -q.angle by linarith,
      cos_neg]
  · rw [hs, isoscelesSideUnitVec_sub_one α p.side, billiardRayDir_def, inner_unitDirVec,
      show isoscelesSideAngle α p.side + p.angle -
          (isoscelesSideAngle α p.side - π +
            (isoscelesBilliardGeom α).innerAngle (p.side + 1)) = -q.angle + 2 * π by linarith,
      cos_add_two_pi, cos_neg]

/-- Every `BilliardStep` negates the inward normal component of the unit ray velocity at the
receiving side (normal half of the Euclidean specular reflection law). -/
theorem billiardStep_inner_sideInwardNormal_eq_neg {α : ℝ} {p q : BilliardPoint}
    (hstep : BilliardStep (isoscelesBilliardGeom α) p q) :
    inner ℝ (billiardRayDir α q) (isoscelesSideInwardNormal α q.side) =
      -inner ℝ (billiardRayDir α p) (isoscelesSideInwardNormal α q.side) := by
  rw [real_inner_comm (isoscelesSideInwardNormal α q.side) (billiardRayDir α q),
    inner_isoscelesSideInwardNormal_billiardRayDir]
  rcases hstep with ⟨hs, ha, -⟩ | ⟨hs, ha, -⟩
  · rw [hs, isoscelesSideInwardNormal_add_one α p.side, billiardRayDir_def, inner_unitDirVec,
      show isoscelesSideAngle α p.side + p.angle -
          (isoscelesSideAngle α p.side + π -
            (isoscelesBilliardGeom α).innerAngle (p.side - 1) + π / 2) =
        -(π / 2 + q.angle) by linarith,
      cos_neg, add_comm, cos_add_pi_div_two, neg_neg]
  · rw [hs, isoscelesSideInwardNormal_sub_one α p.side, billiardRayDir_def, inner_unitDirVec,
      show isoscelesSideAngle α p.side + p.angle -
          (isoscelesSideAngle α p.side - π +
            (isoscelesBilliardGeom α).innerAngle (p.side + 1) + π / 2) =
        3 * (π / 2) - q.angle by linarith,
      show 3 * (π / 2) - q.angle = (π / 2 - q.angle) + π by ring,
      cos_add_pi, cos_pi_div_two_sub, neg_neg]

private lemma exists_pos_flight_smul_billiardRayDir {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    {p q : BilliardPoint} (hp : p.IsRegular (isoscelesBilliardGeom α))
    (hq : q.InPhaseClosure (isoscelesBilliardGeom α))
    (hstep : BilliardStep (isoscelesBilliardGeom α) p q) :
    ∃ τ : ℝ, 0 < τ ∧
      billiardBoundaryPoint α q - billiardBoundaryPoint α p = τ • billiardRayDir α p := by
  have hG := isEuclideanTriBilliard_isoscelesBilliardGeom hα0 hα
  have hsinq : 0 < sin q.angle := hq.sin_angle_pos
  rcases hstep with ⟨hs, ha, hpos⟩ | ⟨hs, ha, hpos⟩
  · let γ := (isoscelesBilliardGeom α).innerAngle (p.side - 1)
    have hsinγ : 0 < sin γ := hG.sin_innerAngle_pos (p.side - 1)
    let τ := ((isoscelesBilliardGeom α).sideLen p.side - p.pos) * sin γ / sin q.angle
    have hτ : 0 < τ := div_pos (mul_pos (sub_pos.mpr hp.2.2.2) hsinγ) hsinq
    refine ⟨τ, hτ, ?_⟩
    rw [billiardBoundaryPoint_eq_sideStart_add hα0 hα p,
      billiardBoundaryPoint_eq_sideStart_add hα0 hα q, hs,
      isoscelesSideStart_add_one hα0 hα p.side, isoscelesSideUnitVec_add_one α p.side,
      isoscelesSideUnitVec_def, billiardRayDir_def]
    have hsinq_eq : sin q.angle = sin (p.angle + γ) := by
      rw [ha, show π - p.angle - γ = π - (p.angle + γ) by ring, sin_pi_sub]
    have hsq : sin (p.angle + γ) ≠ 0 := hsinq_eq ▸ hsinq.ne'
    ext i
    fin_cases i
    · dsimp only [τ]
      simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, unitDirVec_apply_zero, hpos]
      rw [show isoscelesSideAngle α p.side + π - γ = (isoscelesSideAngle α p.side - γ) + π by ring,
        cos_add_pi, hsinq_eq]
      field_simp [hsq]
      rw [sin_add, cos_sub, cos_add]
      ring
    · dsimp only [τ]
      simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, unitDirVec_apply_one, hpos]
      rw [show isoscelesSideAngle α p.side + π - γ = (isoscelesSideAngle α p.side - γ) + π by ring,
        sin_add_pi, hsinq_eq]
      field_simp [hsq]
      rw [sin_add, sin_sub, sin_add]
      ring
  · let γ := (isoscelesBilliardGeom α).innerAngle (p.side + 1)
    have hsinγ : 0 < sin γ := hG.sin_innerAngle_pos (p.side + 1)
    let τ := p.pos * sin γ / sin q.angle
    have hτ : 0 < τ := div_pos (mul_pos hp.2.2.1 hsinγ) hsinq
    refine ⟨τ, hτ, ?_⟩
    have hstart : isoscelesSideStart α p.side =
        isoscelesSideStart α (p.side - 1) +
          (isoscelesBilliardGeom α).sideLen (p.side - 1) •
            isoscelesSideUnitVec α (p.side - 1) := by
      simpa using isoscelesSideStart_add_one hα0 hα (p.side - 1)
    rw [billiardBoundaryPoint_eq_sideStart_add hα0 hα p,
      billiardBoundaryPoint_eq_sideStart_add hα0 hα q, hs, hstart,
      isoscelesSideUnitVec_sub_one α p.side, isoscelesSideUnitVec_def, billiardRayDir_def]
    have hsinq_eq : sin q.angle = sin (p.angle - γ) := by
      rw [ha, show π - p.angle + γ = π - (p.angle - γ) by ring, sin_pi_sub]
    have hsq : sin (p.angle - γ) ≠ 0 := hsinq_eq ▸ hsinq.ne'
    ext i
    fin_cases i
    · dsimp only [τ]
      simp only [Fin.zero_eta, Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, unitDirVec_apply_zero, hpos, hs]
      rw [show isoscelesSideAngle α p.side - π + γ =
          (isoscelesSideAngle α p.side + γ) - π by ring,
        cos_sub_pi, hsinq_eq]
      field_simp [hsq]
      rw [sin_sub, cos_add, cos_add]
      ring
    · dsimp only [τ]
      simp only [Fin.mk_one, Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, unitDirVec_apply_one, hpos, hs]
      rw [show isoscelesSideAngle α p.side - π + γ =
          (isoscelesSideAngle α p.side + γ) - π by ring,
        sin_sub_pi, hsinq_eq]
      field_simp [hsq]
      rw [sin_sub, sin_add, sin_add]
      ring

/-- Positive Euclidean flight distance between consecutive bounces from any regular point. -/
theorem dist_billiardBoundaryPoint_pos {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    {p q : BilliardPoint} (hp : p.IsRegular (isoscelesBilliardGeom α))
    (hq : q.InPhaseClosure (isoscelesBilliardGeom α))
    (hstep : BilliardStep (isoscelesBilliardGeom α) p q) :
    0 < dist (billiardBoundaryPoint α p) (billiardBoundaryPoint α q) := by
  obtain ⟨τ, hτ, hsub⟩ := exists_pos_flight_smul_billiardRayDir hα0 hα hp hq hstep
  rw [dist_comm, dist_eq_norm, hsub, norm_smul, norm_billiardRayDir, Real.norm_of_nonneg hτ.le,
    mul_one]
  exact hτ

/-- Ballistic straight-line chord equation: for every `BilliardStep` from a regular point `p` to a
point `q` in the phase closure, the Euclidean displacement `P(q) - P(p)` points strictly along
`billiardRayDir α p` with length `dist P(p) P(q) > 0`. -/
theorem billiardBoundaryPoint_sub_eq_dist_smul_billiardRayDir {α : ℝ} (hα0 : 0 < α)
    (hα : α < π / 2) {p q : BilliardPoint} (hp : p.IsRegular (isoscelesBilliardGeom α))
    (hq : q.InPhaseClosure (isoscelesBilliardGeom α))
    (hstep : BilliardStep (isoscelesBilliardGeom α) p q) :
    billiardBoundaryPoint α q - billiardBoundaryPoint α p =
      dist (billiardBoundaryPoint α p) (billiardBoundaryPoint α q) • billiardRayDir α p := by
  obtain ⟨τ, hτ, hsub⟩ := exists_pos_flight_smul_billiardRayDir hα0 hα hp hq hstep
  have hd : dist (billiardBoundaryPoint α p) (billiardBoundaryPoint α q) = τ := by
    rw [dist_comm, dist_eq_norm, hsub, norm_smul, norm_billiardRayDir, Real.norm_of_nonneg hτ.le,
      mul_one]
  rw [hd, hsub]

private lemma billiardBoundaryPoint_coord_zero {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    (p : BilliardPoint) :
    (billiardBoundaryPoint α p) 0 =
      if p.side = 1 then p.pos
      else if p.side = 2 then 1 - p.pos * cos α
      else 1 / 2 - p.pos * cos α := by
  rw [billiardBoundaryPoint_eq_sideStart_add hα0 hα p]
  rcases zmod3_cases p.side with hk | hk | hk
  · rw [hk, isoscelesSideStart_zero, isoscelesSideUnitVec_def, isoscelesSideAngle_zero]
    simp [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      show π + α = α + π by ring, cos_add_pi]
    ring
  · rw [hk, isoscelesSideStart_one, isoscelesSideUnitVec_def, isoscelesSideAngle_one]
    simp
  · rw [hk, isoscelesSideStart_two, isoscelesSideUnitVec_def, isoscelesSideAngle_two]
    simp [show (2 : ZMod 3) ≠ 1 by decide, cos_pi_sub]
    ring

private lemma billiardBoundaryPoint_coord_one {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    (p : BilliardPoint) :
    (billiardBoundaryPoint α p) 1 =
      if p.side = 1 then 0
      else if p.side = 2 then p.pos * sin α
      else ((isoscelesBilliardGeom α).sideLen 3 - p.pos) * sin α := by
  have hcos : cos α ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hα⟩).ne'
  rcases zmod3_cases p.side with hk | hk | hk
  · rw [billiardBoundaryPoint_zero α hk, hk,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (0 : ZMod 3) ≠ 1)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (0 : ZMod 3) ≠ 2))]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarPt_apply_one, mul_zero, add_zero, isoscelesBilliardGeom_sideLen_three,
      tan_eq_sin_div_cos]
    field_simp [hcos]
  · rw [billiardBoundaryPoint_one α hk, hk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp [AffineMap.lineMap_apply_module]
  · rw [billiardBoundaryPoint_two α hk, hk,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (2 : ZMod 3) ≠ 1)),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarPt_apply_one, mul_zero, zero_add, isoscelesBilliardGeom_sideLen_two,
      tan_eq_sin_div_cos]
    field_simp [hcos]

private lemma side_and_pos_eq_of_billiardBoundaryPoint_eq {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    {p p' : BilliardPoint} (hp : p.IsRegular (isoscelesBilliardGeom α))
    (hp' : p'.IsRegular (isoscelesBilliardGeom α))
    (heq : billiardBoundaryPoint α p = billiardBoundaryPoint α p') :
    p.side = p'.side ∧ p.pos = p'.pos := by
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  have hsin : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hx0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have hy1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  rw [billiardBoundaryPoint_coord_zero hα0 hα p,
    billiardBoundaryPoint_coord_zero hα0 hα p'] at hx0
  rw [billiardBoundaryPoint_coord_one hα0 hα p,
    billiardBoundaryPoint_coord_one hα0 hα p'] at hy1
  have hy_pos_of_ne_one : ∀ q : BilliardPoint, q.IsRegular (isoscelesBilliardGeom α) →
      q.side ≠ 1 → 0 < (if q.side = 1 then 0
        else if q.side = 2 then q.pos * sin α
        else ((isoscelesBilliardGeom α).sideLen 3 - q.pos) * sin α) := by
    intro q hq hne1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
    split_ifs with hs2
    · exact mul_pos hq.2.2.1 hsin
    · have hs3 : q.side = 3 := by
        rcases zmod3_cases q.side with h0 | h1 | h2' <;> first | exact h0 | contradiction
      have hlt : q.pos < (isoscelesBilliardGeom α).sideLen 3 := by simpa [hs3] using hq.2.2.2
      exact mul_pos (sub_pos.mpr hlt) hsin
  have hside : p.side = p'.side := by
    rcases zmod3_cases p.side with hk | hk | hk <;>
      rcases zmod3_cases p'.side with hk' | hk' | hk'
    · exact hk.trans hk'.symm
    · have hpos := hy_pos_of_ne_one p hp (by rw [hk]; decide)
      simp only [hk', ite_true] at hy1
      linarith
    · simp only [hk, hk', show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (2 : ZMod 3) ≠ 1 by decide, ite_false, ite_true] at hx0
      have hp'_lt : p'.pos * cos α < 1 / 2 := by
        have hlt2 := hp'.2.2.2
        rw [hk', isoscelesBilliardGeom_sideLen_two] at hlt2
        have hm := mul_lt_mul_of_pos_right hlt2 hcos
        field_simp [hcos.ne'] at hm
        linarith
      have hp_pos : 0 < p.pos * cos α := mul_pos hp.2.2.1 hcos
      linarith
    · have hpos := hy_pos_of_ne_one p' hp' (by rw [hk']; decide)
      simp only [hk, ite_true] at hy1
      linarith
    · exact hk.trans hk'.symm
    · have hpos := hy_pos_of_ne_one p' hp' (by rw [hk']; decide)
      simp only [hk, ite_true] at hy1
      linarith
    · simp only [hk, hk', show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (2 : ZMod 3) ≠ 1 by decide, ite_false, ite_true] at hx0
      have hp_lt : p.pos * cos α < 1 / 2 := by
        have hlt2 := hp.2.2.2
        rw [hk, isoscelesBilliardGeom_sideLen_two] at hlt2
        have hm := mul_lt_mul_of_pos_right hlt2 hcos
        field_simp [hcos.ne'] at hm
        linarith
      have hp'_pos : 0 < p'.pos * cos α := mul_pos hp'.2.2.1 hcos
      linarith
    · have hpos := hy_pos_of_ne_one p hp (by rw [hk]; decide)
      simp only [hk', ite_true] at hy1
      linarith
    · exact hk.trans hk'.symm
  refine ⟨hside, ?_⟩
  rw [← hside] at hx0
  rcases zmod3_cases p.side with hk | hk | hk
  · simp only [hk, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
      ite_false] at hx0
    exact mul_right_cancel₀ hcos.ne' (by linarith)
  · simpa [hk] using hx0
  · simp only [hk, show (2 : ZMod 3) ≠ 1 by decide, ite_false, ite_true] at hx0
    exact mul_right_cancel₀ hcos.ne' (by linarith)

/-- Along any infinite regular orbit in `isoscelesBilliardGeom α` (`α ∈ (0, π / 2)`), injectivity
of the discrete phase-space orbit is equivalent to injectivity of the sequence of directed planar
bounce chords `(P(orb t), P(orb (t + 1)))` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem injective_planarBounceChord_iff {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    {orb : ℕ → BilliardPoint} (horb : IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb) :
    Function.Injective
        (fun t : ℕ ↦ (billiardBoundaryPoint α (orb t), billiardBoundaryPoint α (orb (t + 1)))) ↔
      Function.Injective orb := by
  refine ⟨?_, fun hinj t₁ t₂ hpair ↦ ?_⟩
  · intro hinj_chord t₁ t₂ horb_eq
    apply hinj_chord
    have hG := isEuclideanTriBilliard_isoscelesBilliardGeom hα0 hα
    have h1 : BilliardStep (isoscelesBilliardGeom α) (orb t₁) (orb (t₁ + 1)) := horb.2 t₁
    rw [horb_eq] at h1
    have hnext : orb (t₁ + 1) = orb (t₂ + 1) :=
      billiardStep_unique_of_isRegular hG h1 (horb.2 t₂) (horb.1 (t₁ + 1)) (horb.1 (t₂ + 1))
    exact Prod.ext (congr_arg (billiardBoundaryPoint α) horb_eq)
      (congr_arg (billiardBoundaryPoint α) hnext)
  · apply hinj
    have hp0 : billiardBoundaryPoint α (orb t₁) = billiardBoundaryPoint α (orb t₂) :=
      congr_arg Prod.fst hpair
    have hp1 : billiardBoundaryPoint α (orb (t₁ + 1)) = billiardBoundaryPoint α (orb (t₂ + 1)) :=
      congr_arg Prod.snd hpair
    obtain ⟨hside, hpos⟩ :=
      side_and_pos_eq_of_billiardBoundaryPoint_eq hα0 hα (horb.1 t₁) (horb.1 t₂) hp0
    have hd1 := dist_billiardBoundaryPoint_pos hα0 hα (horb.1 t₁) (horb.1 (t₁ + 1)).inPhaseClosure
      (horb.2 t₁)
    have hsub1 := billiardBoundaryPoint_sub_eq_dist_smul_billiardRayDir hα0 hα (horb.1 t₁)
      (horb.1 (t₁ + 1)).inPhaseClosure (horb.2 t₁)
    have hsub2 := billiardBoundaryPoint_sub_eq_dist_smul_billiardRayDir hα0 hα (horb.1 t₂)
      (horb.1 (t₂ + 1)).inPhaseClosure (horb.2 t₂)
    rw [← hp0, ← hp1, hsub1] at hsub2
    have hray : billiardRayDir α (orb t₁) = billiardRayDir α (orb t₂) :=
      smul_right_injective _ hd1.ne' hsub2
    have hcos_eq : cos (orb t₁).angle = cos (orb t₂).angle := by
      rw [← inner_isoscelesSideUnitVec_billiardRayDir α (orb t₁),
        ← inner_isoscelesSideUnitVec_billiardRayDir α (orb t₂), hside, hray]
    have hang : (orb t₁).angle = (orb t₂).angle :=
      Real.injOn_cos ⟨(horb.1 t₁).1.le, (horb.1 t₁).2.1.le⟩
        ⟨(horb.1 t₂).1.le, (horb.1 t₂).2.1.le⟩ hcos_eq
    ext <;> assumption

end PlanarGeometry

/-! ### Planar trajectory set and tip-avoidance non-density -/

section TipAvoidanceNonDensity

/-- Planar trajectory traced by an infinite billiard orbit `orb`: union of straight line segments
joining consecutive boundary bounce points. -/
noncomputable def billiardTrajectorySet (α : ℝ) (orb : ℕ → BilliardPoint) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ t : ℕ, segment ℝ (billiardBoundaryPoint α (orb t)) (billiardBoundaryPoint α (orb (t + 1)))

theorem billiardTrajectorySet_def (α : ℝ) (orb : ℕ → BilliardPoint) :
    billiardTrajectorySet α orb = ⋃ t : ℕ,
      segment ℝ (billiardBoundaryPoint α (orb t)) (billiardBoundaryPoint α (orb (t + 1))) :=
  rfl

@[simp, grind =]
theorem mem_billiardTrajectorySet_iff {α : ℝ} {orb : ℕ → BilliardPoint}
    {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ billiardTrajectorySet α orb ↔ ∃ t : ℕ,
      q ∈ segment ℝ (billiardBoundaryPoint α (orb t)) (billiardBoundaryPoint α (orb (t + 1))) :=
  mem_iUnion

/-- Every point in the phase-space closure maps into `isoscelesTableSet α`. -/
theorem billiardBoundaryPoint_mem_isoscelesTableSet {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    {p : BilliardPoint} (hp : p.InPhaseClosure (isoscelesBilliardGeom α)) :
    billiardBoundaryPoint α p ∈ isoscelesTableSet α := by
  rw [isoscelesTableSet_def]
  apply Polygon.boundary_subset_hull
  rw [Polygon.mem_boundary_iff]
  have hs := hp.2.2.1
  have hu := hp.2.2.2
  rcases zmod3_cases p.side with hk | hk | hk
  · have hlen := isoscelesSideLen_pos hα0 hα 3
    refine ⟨2, p.pos / (isoscelesBilliardGeom α).sideLen 3, ⟨div_nonneg hs hlen.le, ?_⟩, ?_⟩
    · refine (div_le_one hlen).mpr ?_
      simpa [hk, isoscelesBilliardGeom_sideLen_three] using hu
    · rw [Polygon.edgePath, finRotate_apply, billiardBoundaryPoint_zero α hk]; rfl
  · refine ⟨0, p.pos, ⟨hs, by simpa [hk] using hu⟩, ?_⟩
    rw [Polygon.edgePath, finRotate_apply, billiardBoundaryPoint_one α hk]; rfl
  · have hlen := isoscelesSideLen_pos hα0 hα 2
    refine ⟨1, p.pos / (isoscelesBilliardGeom α).sideLen 2, ⟨div_nonneg hs hlen.le, ?_⟩, ?_⟩
    · refine (div_le_one hlen).mpr ?_
      simpa [hk] using hu
    · rw [Polygon.edgePath, finRotate_apply, billiardBoundaryPoint_two α hk]; rfl

/-- Every infinite billiard orbit in `isoscelesBilliardGeom α` traces a planar trajectory inside
`isoscelesTableSet α`. -/
theorem billiardTrajectorySet_subset_isoscelesTableSet {α : ℝ} (hα0 : 0 < α) (hα : α < π / 2)
    {orb : ℕ → BilliardPoint} (horb : IsInfiniteBilliardOrbit (isoscelesBilliardGeom α) orb) :
    billiardTrajectorySet α orb ⊆ isoscelesTableSet α := by
  refine iUnion_subset fun t ↦ ?_
  exact (Polygon.convex_hull ℝ (isoscelesTrianglePolygon α)).segment_subset
    (billiardBoundaryPoint_mem_isoscelesTableSet hα0 hα (horb.1 t))
    (billiardBoundaryPoint_mem_isoscelesTableSet hα0 hα (horb.1 (t + 1)))

private lemma eps_lt_sideLen_of_tip_avoidance {α ε : ℝ}
    {orb : ℕ → BilliardPoint} (horb : IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb)
    (h2 : ∀ t, (orb t).side = 2 → (orb t).pos ≤ (isoscelesBilliardGeom α).sideLen 2 - ε)
    (h3 : ∀ t, (orb t).side = 3 → ε ≤ (orb t).pos) :
    ε < (isoscelesBilliardGeom α).sideLen 2 := by
  have hbound : ∀ t, (orb t).side = 2 ∨ (orb t).side = 3 →
      ε < (isoscelesBilliardGeom α).sideLen 2 := by
    intro t ht
    have hr := horb.1 t
    rcases ht with hs2 | hs3
    · linarith [hr.2.2.1, h2 t hs2]
    · have hlt : (orb t).pos < (isoscelesBilliardGeom α).sideLen 3 := by
        simpa [hs3] using hr.2.2.2
      have hlen : (isoscelesBilliardGeom α).sideLen 3 = (isoscelesBilliardGeom α).sideLen 2 := by
        simp [isoscelesBilliardGeom_sideLen_three]
      linarith [h3 t hs3]
  rcases zmod3_cases (orb 0).side with h0 | h1 | h2'
  · exact hbound 0 (Or.inr h0)
  · rcases horb.2 0 with hccw | hcw
    · exact hbound 1 (Or.inl (by rw [hccw.1, h1]; decide))
    · exact hbound 1 (Or.inr (by rw [hcw.1, h1]; decide))
  · exact hbound 0 (Or.inl h2')

/-- If an infinite regular orbit stays at least `ε` away from the top vertex along legs `2` and
`3`, then every point in `closure (billiardTrajectorySet α orb)` has vertical coordinate at most
`tan α / 2 - ε * sin α`. -/
theorem billiardTrajectorySet_closure_coord_one_le_of_tip_avoidance {α ε : ℝ} (hα0 : 0 < α)
    (hα : α < π / 2) {orb : ℕ → BilliardPoint}
    (horb : IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb)
    (h2 : ∀ t, (orb t).side = 2 → (orb t).pos ≤ (isoscelesBilliardGeom α).sideLen 2 - ε)
    (h3 : ∀ t, (orb t).side = 3 → ε ≤ (orb t).pos) :
    ∀ q ∈ closure (billiardTrajectorySet α orb), q 1 ≤ tan α / 2 - ε * sin α := by
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  have hsin : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have heps := eps_lt_sideLen_of_tip_avoidance horb h2 h3
  have htop_eq : (isoscelesBilliardGeom α).sideLen 2 * sin α = tan α / 2 := by
    rw [isoscelesBilliardGeom_sideLen_two, tan_eq_sin_div_cos]; field_simp [hcos.ne']
  have htop_pos : 0 ≤ tan α / 2 - ε * sin α := by rw [← htop_eq]; nlinarith
  have hpt : ∀ t, (billiardBoundaryPoint α (orb t)) 1 ≤ tan α / 2 - ε * sin α := by
    intro t
    rw [billiardBoundaryPoint_coord_one hα0 hα]
    split_ifs with hs1 hs2
    · exact htop_pos
    · rw [← htop_eq]; nlinarith [h2 t hs2]
    · have hs3 : (orb t).side = 3 := by
        rcases zmod3_cases (orb t).side with h0 | h1 | h2' <;> first | exact h0 | contradiction
      have hlen3 : (isoscelesBilliardGeom α).sideLen 3 = (isoscelesBilliardGeom α).sideLen 2 := by
        simp [isoscelesBilliardGeom_sideLen_three]
      rw [hlen3, ← htop_eq]; nlinarith [h3 t hs3]
  have hsub : billiardTrajectorySet α orb ⊆
      {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ tan α / 2 - ε * sin α} := by
    rintro q hq
    rw [mem_billiardTrajectorySet_iff] at hq
    rcases hq with ⟨t, a, b, ha, hb, hab, rfl⟩
    have hq1 : (a • billiardBoundaryPoint α (orb t) +
        b • billiardBoundaryPoint α (orb (t + 1))) 1 =
        a * (billiardBoundaryPoint α (orb t)) 1 +
          b * (billiardBoundaryPoint α (orb (t + 1))) 1 := by simp
    rw [Set.mem_ofPred_eq, hq1]
    nlinarith [hpt t, hpt (t + 1)]
  have hclosed : IsClosed {q : EuclideanSpace ℝ (Fin 2) | q 1 ≤ tan α / 2 - ε * sin α} :=
    isClosed_Iic.preimage (PiLp.continuous_apply 2 _ 1)
  exact fun q hq ↦ hclosed.closure_subset_iff.mpr hsub hq

private lemma convex_three_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {v₀ v₁ v₂ : E}
    (hv₀ : v₀ ∈ s) (hv₁ : v₁ ∈ s) (hv₂ : v₂ ∈ s)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    w₀ • v₀ + w₁ • v₁ + w₂ • v₂ ∈ s := by
  by_cases h12 : w₀ + w₁ = 0
  · have hw0 : w₀ = 0 := by linarith
    have hw1 : w₁ = 0 := by linarith
    have hw2 : w₂ = 1 := by linarith
    simpa [hw0, hw1, hw2] using hv₂
  · have hpos : 0 < w₀ + w₁ := lt_of_le_of_ne (add_nonneg hw₀ hw₁) (Ne.symm h12)
    have hu := hs hv₀ hv₁ (div_nonneg hw₀ hpos.le) (div_nonneg hw₁ hpos.le) (by field_simp [h12])
    have heq : (w₀ + w₁) • ((w₀ / (w₀ + w₁)) • v₀ + (w₁ / (w₀ + w₁)) • v₁) + w₂ • v₂ =
        w₀ • v₀ + w₁ • v₁ + w₂ • v₂ := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]
    rw [← heq]
    exact hs hu hv₂ hpos.le hw₂ hsum

/-- If an infinite regular orbit stays at least `ε > 0` away from the top vertex along legs `2`
and `3`, then there exists an open ball inside `isoscelesInteriorSet α` disjoint from
`billiardTrajectorySet α orb`. -/
theorem exists_openBall_isoscelesInteriorSet_disjoint_billiardTrajectorySet {α ε : ℝ}
    (hα0 : 0 < α) (hα : α < π / 2) (hε : 0 < ε) {orb : ℕ → BilliardPoint}
    (horb : IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb)
    (h2 : ∀ t, (orb t).side = 2 → (orb t).pos ≤ (isoscelesBilliardGeom α).sideLen 2 - ε)
    (h3 : ∀ t, (orb t).side = 3 → ε ≤ (orb t).pos) :
    ∃ q₀ ∈ isoscelesInteriorSet α, ∃ r > 0,
      Metric.ball q₀ r ⊆ isoscelesInteriorSet α ∧
      Disjoint (Metric.ball q₀ r) (billiardTrajectorySet α orb) := by
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  have hsin : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have htan : 0 < tan α := by rw [tan_eq_sin_div_cos]; exact div_pos hsin hcos
  let H : ℝ := tan α / 2
  have hH : 0 < H := by positivity
  let c : ℝ := min (1 / 2) (ε * sin α / (2 * tan α))
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hc_half : c ≤ 1 / 2 := min_le_left _ _
  have hc_eps : c ≤ ε * sin α / (2 * tan α) := min_le_right _ _
  let r0 : ℝ := 1 - c
  have hr0_pos : 0 < r0 := by linarith
  have hr0_lt : r0 < 1 := by linarith
  let q₀ : EuclideanSpace ℝ (Fin 2) := planarPt (1 / 2) (r0 * H)
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | 0 < q 1 / H ∧ 0 < q 0 - q 1 / (2 * H) ∧ 0 < 1 - q 0 - q 1 / (2 * H) ∧
      tan α / 2 - ε * sin α < q 1}
  have hU_open : IsOpen U := by
    have hc0' : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
      PiLp.continuous_apply 2 _ 0
    have hc1' : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
      PiLp.continuous_apply 2 _ 1
    exact (isOpen_Ioi.preimage (hc1'.div_const H)).inter
      ((isOpen_Ioi.preimage (hc0'.sub (hc1'.div_const (2 * H)))).inter
      ((isOpen_Ioi.preimage ((continuous_const.sub hc0').sub (hc1'.div_const (2 * H)))).inter
      (isOpen_Ioi.preimage hc1')))
  have hq₀U : q₀ ∈ U := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [q₀, planarPt_apply_one, mul_div_cancel_right₀ _ hH.ne']; exact hr0_pos
    · simp only [q₀, planarPt_apply_zero, planarPt_apply_one]
      rw [show 1 / 2 - r0 * H / (2 * H) = (1 - r0) / 2 by field_simp [hH.ne']]; linarith
    · simp only [q₀, planarPt_apply_zero, planarPt_apply_one]
      rw [show 1 - 1 / 2 - r0 * H / (2 * H) = (1 - r0) / 2 by field_simp [hH.ne']; ring]; linarith
    · simp only [q₀, planarPt_apply_one]
      have hce : c * H ≤ ε * sin α / 4 := by
        have h1 : c * (2 * tan α) ≤ ε * sin α := (le_div_iff₀ (by positivity)).mp hc_eps
        change c * (tan α / 2) ≤ ε * sin α / 4; linarith
      change tan α / 2 - ε * sin α < (1 - c) * H
      have hH_eq : H = tan α / 2 := rfl
      linarith [mul_pos hε hsin]
  have hU_table : U ⊆ isoscelesTableSet α := by
    rintro q ⟨hw2, hw1, hw0, -⟩
    have hv0 := (isoscelesTrianglePolygon α).apply_mem_hull ℝ 0
    have hv1 := (isoscelesTrianglePolygon α).apply_mem_hull ℝ 1
    have hv2 := (isoscelesTrianglePolygon α).apply_mem_hull ℝ 2
    have hq_eq : q = (1 - q 0 - q 1 / (2 * H)) • planarPt 0 0 +
        (q 0 - q 1 / (2 * H)) • planarPt 1 0 + (q 1 / H) • planarPt (1 / 2) H := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          planarPt_apply_zero, smul_eq_mul]
        field_simp [hH.ne']; ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          planarPt_apply_one, smul_eq_mul]
        field_simp [hH.ne']; ring
    rw [hq_eq]
    exact convex_three_smul_mem (Polygon.convex_hull ℝ _) hv0 hv1 hv2 hw0.le hw1.le hw2.le (by ring)
  have hU_int : U ⊆ isoscelesInteriorSet α := interior_maximal hU_table hU_open
  have hU_disj : Disjoint U (billiardTrajectorySet α orb) := by
    rw [Set.disjoint_left]
    intro q hqU hqTr
    have hle := billiardTrajectorySet_closure_coord_one_le_of_tip_avoidance hα0 hα horb h2 h3 q
      (subset_closure hqTr)
    linarith [hqU.2.2.2]
  obtain ⟨rad, hrad_pos, hball⟩ := Metric.isOpen_iff.mp hU_open q₀ hq₀U
  exact ⟨q₀, hU_int hq₀U, rad, hrad_pos, hball.trans hU_int, hU_disj.mono_left hball⟩

/-- The interior of the isosceles billiard table is not contained in the closure of any
tip-avoiding infinite regular trajectory. -/
theorem not_isoscelesInteriorSet_subset_closure_billiardTrajectorySet {α ε : ℝ} (hα0 : 0 < α)
    (hα : α < π / 2) (hε : 0 < ε) {orb : ℕ → BilliardPoint}
    (horb : IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb)
    (h2 : ∀ t, (orb t).side = 2 → (orb t).pos ≤ (isoscelesBilliardGeom α).sideLen 2 - ε)
    (h3 : ∀ t, (orb t).side = 3 → ε ≤ (orb t).pos) :
    ¬ (isoscelesInteriorSet α ⊆ closure (billiardTrajectorySet α orb)) := by
  obtain ⟨q₀, hq₀, rad, hrad, _, hdisj⟩ :=
    exists_openBall_isoscelesInteriorSet_disjoint_billiardTrajectorySet hα0 hα hε horb h2 h3
  intro hsub
  obtain ⟨p, hp_traj, hp_ball⟩ := Metric.mem_closure_iff.mp (hsub hq₀) rad hrad
  exact Set.disjoint_left.mp hdisj (Metric.mem_ball_comm.mp hp_ball) hp_traj

/-- The closed isosceles billiard table is not contained in the closure of any tip-avoiding
infinite regular trajectory. -/
theorem not_isoscelesTableSet_subset_closure_billiardTrajectorySet {α ε : ℝ} (hα0 : 0 < α)
    (hα : α < π / 2) (hε : 0 < ε) {orb : ℕ → BilliardPoint}
    (horb : IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb)
    (h2 : ∀ t, (orb t).side = 2 → (orb t).pos ≤ (isoscelesBilliardGeom α).sideLen 2 - ε)
    (h3 : ∀ t, (orb t).side = 3 → ε ≤ (orb t).pos) :
    ¬ (isoscelesTableSet α ⊆ closure (billiardTrajectorySet α orb)) := fun hsub ↦
  not_isoscelesInteriorSet_subset_closure_billiardTrajectorySet hα0 hα hε horb h2 h3
    (interior_subset.trans hsub)

end TipAvoidanceNonDensity

end Papers.arxiv_2406_17734

end
