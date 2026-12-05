module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marietta Galea, John Baptist Gauci, "The
   minimum orientable genus of the repeated Cartesian product of graphs", arXiv:2405.05368,
   https://arxiv.org/abs/2405.05368v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.SurfaceGenus
public import PaperLib.Topology.Surface.Basic
public import PaperLib.Topology.Surface.PolygonalModel

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Topological Surfaces, Disks, and Connected Sums

Introductory topological surface definitions and foundational properties from Section 1 of Marietta
Galea and John Baptist Gauci, *"The minimum orientable genus of the repeated Cartesian product of
graphs"* (`arXiv:2405.05368v1`), formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_05368.openUnitDisk`, `IsOpenDisk`, `openUnitDiskHomeomorphPlane`,
  `unitHalfDisk`, `IsHalfDisk`, `unitHalfDiskHomeomorphUpperHalfPlane`, `closedUnitDisk`,
  `IsClosedDisk`, `isCompact_closedUnitDisk`, `interior_closedUnitDisk`
* `Papers.arxiv_2405_05368.IsTwoManifold`, `IsTopologicalSurface.isTwoManifold`,
  `isTwoManifold_unitHalfDisk`, `not_isTopologicalSurface_unitHalfDisk`, `IsCompactSurface`,
  `isCompactSurface_iff_boundaryless_twoManifold`
* `Papers.arxiv_2405_05368.sphereSurface`, `torusSurface`, `projectivePlaneSurface`,
  `isCompactSurface_connectedSum`, `exists_openDiskEmbedding_of_isCompactSurface`, `addHandle`,
  `addCrosscap`, `orientableSurfaceModel`, `nonorientableSurfaceModel`

## Source correspondence (`arXiv:2405.05368v1`, `GaleaGauci-final-arxiv.tex`)

* Section 1, first `definition` environment (L123–131): `openUnitDisk`, `IsOpenDisk`,
  `openUnitDiskHomeomorphPlane` (Item 1, L125); `unitHalfDisk`, `IsHalfDisk`,
  `unitHalfDiskHomeomorphUpperHalfPlane` (Item 2, L126); `closedUnitDisk`, `IsClosedDisk`,
  `isCompact_closedUnitDisk`, `interior_closedUnitDisk` (Item 3, L127); `IsTwoManifold`,
  `IsTopologicalSurface.isTwoManifold`, `isTwoManifold_unitHalfDisk`,
  `not_isTopologicalSurface_unitHalfDisk` (Item 4, L128); `IsCompactSurface`,
  `isCompactSurface_iff_boundaryless_twoManifold` (Item 5, L129).
* Section 1, standard surfaces prose (L133): `sphereSurface`, `torusSurface`,
  `projectivePlaneSurface`, `isCompactSurface_sphereSurface`, `isCompactSurface_torusSurface`,
  `isCompactSurface_projectivePlaneSurface`.
* Section 1, second `definition` environment (L135–142): `isCompactSurface_connectedSum`,
  `exists_openDiskEmbedding_of_isCompactSurface` (Item 1, L137); `addHandle`, `addCrosscap`,
  `isCompactSurface_addHandle`, `isCompactSurface_addCrosscap` (Item 2, L138);
  `orientableSurfaceModel`, `orientableSurfaceModel_zero`, `isClosed_orientableSurfaceModel`,
  `isOrientable_orientableSurfaceModel`, `eulerChar_orientableSurfaceModel`,
  `genus_orientableSurfaceModel` (Item 3, L139); `nonorientableSurfaceModel`,
  `isClosed_nonorientableSurfaceModel`, `not_isOrientable_nonorientableSurfaceModel`,
  `eulerChar_nonorientableSurfaceModel`, `genus_nonorientableSurfaceModel` (Item 4, L140).

## Formalization Notes

None. Standard point-set manifold conventions (`T2Space` and `SecondCountableTopology`, matching
`IsTopologicalSurface`) and positivity of the crosscap count ($1 \le k$ for nonorientable surfaces
$N_k$) are made explicit.
-/

public section

namespace Papers.arxiv_2405_05368

open Function Metric Set Topology TopologicalSpace

/-! ### 1. Planar Disks, Half-Disks, and Closed Disks -/

section PlanarDisks

/-- The open unit disk `{(x, y) ∈ ℝ × ℝ | x² + y² < 1}` in the Cartesian plane. -/
def openUnitDisk : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}
/-- Explicit set-builder formula for `openUnitDisk`. -/
theorem openUnitDisk_def : openUnitDisk = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := by rfl
/-- Membership in `openUnitDisk` holds if and only if `p.1 ^ 2 + p.2 ^ 2 < 1`. -/
@[simp, grind =]
theorem mem_openUnitDisk {p : ℝ × ℝ} : p ∈ openUnitDisk ↔ p.1 ^ 2 + p.2 ^ 2 < 1 := Iff.rfl
/-- The open unit disk is an open subset of `ℝ × ℝ`. -/
theorem isOpen_openUnitDisk : IsOpen openUnitDisk := isOpen_lt (by fun_prop) continuous_const
/-- A topological space `X` is an open disk if it is homeomorphic to `openUnitDisk`. -/
def IsOpenDisk (X : Type*) [TopologicalSpace X] : Prop := Nonempty (X ≃ₜ openUnitDisk)
/-- Explicit definition of `IsOpenDisk`. -/
theorem isOpenDisk_def (X : Type*) [TopologicalSpace X] :
    IsOpenDisk X = Nonempty (X ≃ₜ openUnitDisk) := by rfl
/-- `IsOpenDisk X` holds if and only if `X` is homeomorphic to `openUnitDisk`. -/
@[simp, grind =]
theorem isOpenDisk_iff (X : Type*) [TopologicalSpace X] :
    IsOpenDisk X ↔ Nonempty (X ≃ₜ openUnitDisk) := Iff.rfl

private noncomputable def euclideanTwoEquivProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
private theorem euclideanTwoEquivProd_apply (v : EuclideanSpace ℝ (Fin 2)) :
    euclideanTwoEquivProd v = (v 0, v 1) := rfl
private theorem euclideanTwoEquivProd_symm_fst (p : ℝ × ℝ) :
    (euclideanTwoEquivProd.symm p) 0 = p.1 :=
  congrArg Prod.fst (euclideanTwoEquivProd.apply_symm_apply p)
private theorem norm_sq_euclideanTwo (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private theorem mem_unitBall_euclideanTwo_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ euclideanTwoEquivProd v ∈ openUnitDisk := by
  rw [mem_ball_zero_iff, mem_openUnitDisk, euclideanTwoEquivProd_apply, ← norm_sq_euclideanTwo]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg v], fun h ↦ by nlinarith [norm_nonneg v]⟩

private noncomputable def unitBallHomeomorphOpenUnitDisk :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ openUnitDisk where
  toFun x := ⟨euclideanTwoEquivProd x.1, (mem_unitBall_euclideanTwo_iff x.1).mp x.2⟩
  invFun y := ⟨euclideanTwoEquivProd.symm y.1,
    (mem_unitBall_euclideanTwo_iff (euclideanTwoEquivProd.symm y.1)).mpr (by simp)⟩
  left_inv x := Subtype.ext (euclideanTwoEquivProd.symm_apply_apply x.1)
  right_inv y := Subtype.ext (euclideanTwoEquivProd.apply_symm_apply y.1)
  continuous_toFun := (euclideanTwoEquivProd.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (euclideanTwoEquivProd.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Homeomorphism from the open unit disk `openUnitDisk` onto the Cartesian plane `ℝ × ℝ`. -/
noncomputable def openUnitDiskHomeomorphPlane : openUnitDisk ≃ₜ ℝ × ℝ :=
  unitBallHomeomorphOpenUnitDisk.symm.trans
    (Homeomorph.unitBall.symm.trans euclideanTwoEquivProd.toHomeomorph)

private theorem openUnitDiskHomeomorphPlane_fst_nonneg_iff (z : openUnitDisk) :
    0 ≤ (openUnitDiskHomeomorphPlane z).1 ↔ 0 ≤ z.1.1 := by
  let w : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := unitBallHomeomorphOpenUnitDisk.symm z
  have happ : openUnitDiskHomeomorphPlane z =
      euclideanTwoEquivProd (Homeomorph.unitBall.symm w) := rfl
  have hsymm : Homeomorph.unitBall.symm w =
      OpenPartialHomeomorph.univUnitBall.symm (w : EuclideanSpace ℝ (Fin 2)) := rfl
  have hw0 : (w : EuclideanSpace ℝ (Fin 2)) 0 = z.1.1 := euclideanTwoEquivProd_symm_fst z.1
  have hlt : ‖(w : EuclideanSpace ℝ (Fin 2))‖ < 1 := mem_ball_zero_iff.mp w.2
  have hnorm : 0 < 1 - ‖(w : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
    nlinarith [norm_nonneg (w : EuclideanSpace ℝ (Fin 2))]
  have hpos : 0 < (Real.sqrt (1 - ‖(w : EuclideanSpace ℝ (Fin 2))‖ ^ 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr hnorm)
  rw [happ, hsymm, OpenPartialHomeomorph.univUnitBall_symm_apply, euclideanTwoEquivProd_apply,
    PiLp.smul_apply, smul_eq_mul, hw0]
  exact mul_nonneg_iff_of_pos_left hpos

/-- `openUnitDisk` is an open disk. -/
theorem isOpenDisk_openUnitDisk : IsOpenDisk openUnitDisk := ⟨Homeomorph.refl openUnitDisk⟩
/-- The Cartesian plane `ℝ × ℝ` is homeomorphic to `openUnitDisk`, hence is an open disk. -/
theorem isOpenDisk_prodReal : IsOpenDisk (ℝ × ℝ) := ⟨openUnitDiskHomeomorphPlane.symm⟩
/-- Being an open disk is invariant under homeomorphisms. -/
theorem Homeomorph.isOpenDisk_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsOpenDisk X ↔ IsOpenDisk Y :=
  ⟨fun ⟨h⟩ ↦ ⟨e.symm.trans h⟩, fun ⟨h⟩ ↦ ⟨e.trans h⟩⟩

/-- The unit half-disk `{(x, y) ∈ ℝ × ℝ | 0 ≤ x ∧ x² + y² < 1}` in the Cartesian plane. -/
def unitHalfDisk : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
/-- Explicit set-builder formula for `unitHalfDisk`. -/
theorem unitHalfDisk_def : unitHalfDisk = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1} := by rfl
/-- Membership in `unitHalfDisk` holds if and only if `0 ≤ p.1` and `p.1 ^ 2 + p.2 ^ 2 < 1`. -/
@[simp, grind =]
theorem mem_unitHalfDisk {p : ℝ × ℝ} :
    p ∈ unitHalfDisk ↔ 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 := Iff.rfl
/-- A topological space `X` is a half-disk if it is homeomorphic to `unitHalfDisk`. -/
def IsHalfDisk (X : Type*) [TopologicalSpace X] : Prop := Nonempty (X ≃ₜ unitHalfDisk)
/-- Explicit definition of `IsHalfDisk`. -/
theorem isHalfDisk_def (X : Type*) [TopologicalSpace X] :
    IsHalfDisk X = Nonempty (X ≃ₜ unitHalfDisk) := by rfl
/-- `IsHalfDisk X` holds if and only if `X` is homeomorphic to `unitHalfDisk`. -/
@[simp, grind =]
theorem isHalfDisk_iff (X : Type*) [TopologicalSpace X] :
    IsHalfDisk X ↔ Nonempty (X ≃ₜ unitHalfDisk) := Iff.rfl
/-- `unitHalfDisk` is a half-disk. -/
theorem isHalfDisk_unitHalfDisk : IsHalfDisk unitHalfDisk := ⟨Homeomorph.refl unitHalfDisk⟩

/-- Homeomorphism from `unitHalfDisk` onto the closed upper half-plane `ℝ × Set.Ici (0 : ℝ)`,
obtained by restricting `openUnitDiskHomeomorphPlane` to `0 ≤ x` and swapping coordinates. -/
noncomputable def unitHalfDiskHomeomorphUpperHalfPlane :
    unitHalfDisk ≃ₜ ℝ × Set.Ici (0 : ℝ) where
  toFun x :=
    let z : openUnitDisk := ⟨x.1, x.2.2⟩
    ((openUnitDiskHomeomorphPlane z).2, ⟨(openUnitDiskHomeomorphPlane z).1,
      (openUnitDiskHomeomorphPlane_fst_nonneg_iff z).mpr x.2.1⟩)
  invFun y :=
    let z : openUnitDisk := openUnitDiskHomeomorphPlane.symm (y.2.1, y.1)
    ⟨z.1, ⟨(openUnitDiskHomeomorphPlane_fst_nonneg_iff z).mp
      (by rw [openUnitDiskHomeomorphPlane.apply_symm_apply]; exact y.2.2), z.2⟩⟩
  left_inv x := by
    apply Subtype.ext; dsimp only; rw [Prod.mk.eta, openUnitDiskHomeomorphPlane.symm_apply_apply]
  right_inv y := by
    have h := openUnitDiskHomeomorphPlane.apply_symm_apply (y.2.1, y.1)
    ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
  continuous_toFun := by
    have hz : Continuous (fun x : unitHalfDisk ↦ (⟨x.1, x.2.2⟩ : openUnitDisk)) :=
      continuous_subtype_val.subtype_mk _
    have he := openUnitDiskHomeomorphPlane.continuous.comp hz
    exact (continuous_snd.comp he).prodMk ((continuous_fst.comp he).subtype_mk _)
  continuous_invFun := by
    have hp : Continuous (fun y : ℝ × Set.Ici (0 : ℝ) ↦ (y.2.1, y.1)) :=
      (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
    exact (continuous_subtype_val.comp (openUnitDiskHomeomorphPlane.symm.continuous.comp hp)
      ).subtype_mk _
/-- The closed unit disk `{(x, y) ∈ ℝ × ℝ | x² + y² ≤ 1}` in the Cartesian plane. -/
def closedUnitDisk : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
/-- Explicit set-builder formula for `closedUnitDisk`. -/
theorem closedUnitDisk_def : closedUnitDisk = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by rfl
/-- Membership in `closedUnitDisk` holds if and only if `p.1 ^ 2 + p.2 ^ 2 ≤ 1`. -/
@[simp, grind =]
theorem mem_closedUnitDisk {p : ℝ × ℝ} : p ∈ closedUnitDisk ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1 := Iff.rfl
/-- The closed unit disk is a closed subset of `ℝ × ℝ`. -/
theorem isClosed_closedUnitDisk : IsClosed closedUnitDisk :=
  isClosed_le (by fun_prop) continuous_const
/-- The closed unit disk `closedUnitDisk` is compact. -/
theorem isCompact_closedUnitDisk : IsCompact closedUnitDisk := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℝ × ℝ) 1)
    isClosed_closedUnitDisk fun p hp ↦ ?_
  rw [mem_closedUnitDisk] at hp; rw [mem_closedBall, Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_le_iff]
  exact ⟨by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg p.2],
    by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg p.1]⟩
/-- The topological interior of `closedUnitDisk` is `openUnitDisk`. -/
theorem interior_closedUnitDisk : interior closedUnitDisk = openUnitDisk := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    rw [mem_openUnitDisk]; by_contra! hge
    have hp_ne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by by_contra! h0; simp [h0.1, h0.2] at hge; linarith
    have hnorm_pos : 0 < max |p.1| |p.2| :=
      hp_ne.elim (fun h1 ↦ lt_max_of_lt_left (abs_pos.mpr h1))
        (fun h2 ↦ lt_max_of_lt_right (abs_pos.mpr h2))
    let δ : ℝ := ε / (2 * max |p.1| |p.2|)
    have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hnorm_pos)
    let q : ℝ × ℝ := ((1 + δ) * p.1, (1 + δ) * p.2)
    have hq_mem : q ∈ Metric.ball p ε := by
      have hd (t : ℝ) : dist ((1 + δ) * t) t = δ * |t| := by
        rw [Real.dist_eq, show (1 + δ) * t - t = δ * t by ring, abs_mul, abs_of_pos hδ]
      rw [mem_ball, Prod.dist_eq, hd, hd, ← mul_max_of_nonneg _ _ hδ.le]
      have hcalc : δ * max |p.1| |p.2| = ε / 2 := by dsimp [δ]; field_simp [hnorm_pos.ne']
      linarith
    have hq_disk := mem_closedUnitDisk.mp (hball hq_mem)
    have hsq : q.1 ^ 2 + q.2 ^ 2 = (1 + δ) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) := by dsimp [q]; ring
    nlinarith [show 1 < (1 + δ) ^ 2 by nlinarith]
  · exact interior_maximal
      (fun _ hp ↦ mem_closedUnitDisk.mpr (le_of_lt (mem_openUnitDisk.mp hp))) isOpen_openUnitDisk

/-- A topological space `X` is a closed disk if it is homeomorphic to `closedUnitDisk`. -/
def IsClosedDisk (X : Type*) [TopologicalSpace X] : Prop := Nonempty (X ≃ₜ closedUnitDisk)
/-- Explicit definition of `IsClosedDisk`. -/
theorem isClosedDisk_def (X : Type*) [TopologicalSpace X] :
    IsClosedDisk X = Nonempty (X ≃ₜ closedUnitDisk) := by rfl
/-- `IsClosedDisk X` holds if and only if `X` is homeomorphic to `closedUnitDisk`. -/
@[simp, grind =]
theorem isClosedDisk_iff (X : Type*) [TopologicalSpace X] :
    IsClosedDisk X ↔ Nonempty (X ≃ₜ closedUnitDisk) := Iff.rfl
/-- `closedUnitDisk` is a closed disk. -/
theorem isClosedDisk_closedUnitDisk : IsClosedDisk closedUnitDisk := ⟨Homeomorph.refl _⟩
/-- Every closed disk is a compact topological space. -/
theorem IsClosedDisk.compactSpace {X : Type*} [TopologicalSpace X] (hX : IsClosedDisk X) :
    CompactSpace X := by
  obtain ⟨e⟩ := hX
  have : CompactSpace closedUnitDisk := isCompact_iff_compactSpace.mp isCompact_closedUnitDisk
  exact e.symm.compactSpace

end PlanarDisks

/-! ### 2. Topological Two-Manifolds and Compact Surfaces -/

section TwoManifoldsAndSurfaces

/-- A topological space `X` is a two-manifold (possibly with boundary) if it is Hausdorff,
second-countable, and every point has an open neighborhood homeomorphic either to `openUnitDisk`
or to `unitHalfDisk`. -/
def IsTwoManifold (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧
    ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (IsOpenDisk U ∨ IsHalfDisk U)
/-- Explicit definition of `IsTwoManifold`. -/
theorem isTwoManifold_def (X : Type*) [TopologicalSpace X] :
    IsTwoManifold X = (T2Space X ∧ SecondCountableTopology X ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (IsOpenDisk U ∨ IsHalfDisk U)) := by rfl
/-- Unfolded characterization of `IsTwoManifold`. -/
@[simp, grind =]
theorem isTwoManifold_iff (X : Type*) [TopologicalSpace X] :
    IsTwoManifold X ↔ T2Space X ∧ SecondCountableTopology X ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (IsOpenDisk U ∨ IsHalfDisk U) := Iff.rfl

/-- Every point of a topological surface `X` admits an open neighborhood that is an open disk. -/
theorem IsTopologicalSurface.exists_isOpen_isOpenDisk (X : Type*) [TopologicalSpace X]
    [IsTopologicalSurface X] (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsOpenDisk U := by
  obtain ⟨_, _, hChart⟩ := (isTopologicalSurface_iff_euclideanSpace X).mp inferInstance
  obtain ⟨φ, hx⟩ := hChart x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ x) (φ.map_source hx)
  let ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) X :=
    (OpenPartialHomeomorph.univBall (φ x) r).trans φ.symm
  have hψ_src : ψ.source = Set.univ := by
    ext v; simp only [ψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source,
      mem_univ, iff_true, OpenPartialHomeomorph.symm_source]
    refine ⟨trivial, hball ?_⟩; rw [← OpenPartialHomeomorph.univBall_target (φ x) hr]
    exact (OpenPartialHomeomorph.univBall (φ x) r).map_source
      ((OpenPartialHomeomorph.univBall_source (φ x) r).symm ▸ mem_univ v)
  have hψ_emb : IsOpenEmbedding ψ := by
    let eUniv : EuclideanSpace ℝ (Fin 2) ≃ₜ ψ.source :=
      (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 2))).symm.trans (Homeomorph.setCongr hψ_src.symm)
    have hcomp : (ψ : EuclideanSpace ℝ (Fin 2) → X) = ψ.source.domRestrict ψ ∘ eUniv := by
      ext v; rfl
    rw [hcomp]; exact ψ.isOpenEmbedding_restrict.comp eUniv.isOpenEmbedding
  refine ⟨Set.range ψ, hψ_emb.isOpen_range, ⟨0, ?_⟩, ?_⟩
  · simp [ψ, OpenPartialHomeomorph.univBall_apply_zero, φ.left_inv hx]
  · exact ⟨hψ_emb.toHomeomorph.symm.trans
      (euclideanTwoEquivProd.toHomeomorph.trans openUnitDiskHomeomorphPlane.symm)⟩

/-- Every topological surface without boundary is a two-manifold. -/
theorem IsTopologicalSurface.isTwoManifold (X : Type*) [TopologicalSpace X]
    [IsTopologicalSurface X] : IsTwoManifold X :=
  ⟨inferInstance, inferInstance, fun x ↦
    let ⟨U, hUo, hxU, hDisk⟩ := IsTopologicalSurface.exists_isOpen_isOpenDisk X x
    ⟨U, hUo, hxU, Or.inl hDisk⟩⟩

/-- The unit half-disk `unitHalfDisk` is a two-manifold with boundary. -/
theorem isTwoManifold_unitHalfDisk : IsTwoManifold unitHalfDisk :=
  ⟨inferInstance, inferInstance, fun x ↦
    ⟨Set.univ, isOpen_univ, mem_univ x, Or.inr ⟨Homeomorph.Set.univ unitHalfDisk⟩⟩⟩
/-- The unit half-disk `unitHalfDisk` is not a topological surface without boundary. -/
theorem not_isTopologicalSurface_unitHalfDisk : ¬ IsTopologicalSurface unitHalfDisk :=
  fun _ ↦ not_isTopologicalSurface_upperHalfPlane
    unitHalfDiskHomeomorphUpperHalfPlane.isTopologicalSurface

/-- No half-disk is homeomorphic to an open disk. -/
theorem IsHalfDisk.not_isOpenDisk {X : Type*} [TopologicalSpace X] (hH : IsHalfDisk X) :
    ¬ IsOpenDisk X := by
  rintro ⟨eOpen⟩; obtain ⟨eHalf⟩ := hH
  have : IsTopologicalSurface openUnitDisk := isOpen_openUnitDisk.isTopologicalSurface
  exact not_isTopologicalSurface_unitHalfDisk (eOpen.symm.trans eHalf).isTopologicalSurface

/-- A topological space `X` is a compact surface (a compact two-manifold without boundary) if it is
compact and a topological surface without boundary. -/
def IsCompactSurface (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ IsTopologicalSurface X
/-- Explicit definition of `IsCompactSurface`. -/
theorem isCompactSurface_def (X : Type*) [TopologicalSpace X] :
    IsCompactSurface X = (CompactSpace X ∧ IsTopologicalSurface X) := by rfl
/-- Unfolded characterization of `IsCompactSurface`. -/
@[simp, grind =]
theorem isCompactSurface_iff (X : Type*) [TopologicalSpace X] :
    IsCompactSurface X ↔ CompactSpace X ∧ IsTopologicalSurface X := Iff.rfl
/-- Every compact surface is a two-manifold. -/
theorem IsCompactSurface.isTwoManifold {X : Type*} [TopologicalSpace X]
    (hX : IsCompactSurface X) : IsTwoManifold X :=
  have : IsTopologicalSurface X := hX.2; IsTopologicalSurface.isTwoManifold X

/-- Characterization of compact surfaces as compact, Hausdorff, second-countable spaces in which
every point has an open neighborhood homeomorphic to `openUnitDisk`. -/
theorem isCompactSurface_iff_boundaryless_twoManifold (X : Type*) [TopologicalSpace X] :
    IsCompactSurface X ↔ CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsOpenDisk U := by
  refine ⟨fun ⟨hComp, hSurf⟩ ↦ ⟨hComp, hSurf.toT2Space, hSurf.toSecondCountableTopology,
    IsTopologicalSurface.exists_isOpen_isOpenDisk X⟩, fun ⟨hComp, hT2, hSC, hDisk⟩ ↦ ?_⟩
  refine ⟨hComp, (isTopologicalSurface_iff X).mpr ⟨hT2, hSC, fun x ↦ ?_⟩⟩
  obtain ⟨U, hUo, hxU, ⟨eDisk⟩⟩ := hDisk x
  let ePlane : U ≃ₜ ℝ × ℝ := eDisk.trans openUnitDiskHomeomorphPlane
  have hf : IsOpenEmbedding (Subtype.val ∘ ePlane.symm : ℝ × ℝ → X) :=
    hUo.isOpenEmbedding_subtypeVal.comp ePlane.symm.isOpenEmbedding
  refine ⟨hf.toOpenPartialHomeomorph.symm, ?_⟩
  rw [OpenPartialHomeomorph.symm_source, hf.toOpenPartialHomeomorph_target]
  exact ⟨ePlane ⟨x, hxU⟩, by simp⟩

end TwoManifoldsAndSurfaces

/-! ### 3. Standard Compact Surfaces and Connected Sums -/

section StandardSurfacesAndConnectedSums

/-- The standard unit two-sphere in three-dimensional Euclidean space. -/
abbrev sphereSurface : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- The standard two-torus `Circle × Circle`. -/
abbrev torusSurface : Type := Circle × Circle
/-- The real projective plane `TauCeti.RealProjectiveSpace 2`. -/
abbrev projectivePlaneSurface : Type := TauCeti.RealProjectiveSpace 2
/-- The standard two-sphere `sphereSurface` is a compact surface. -/
theorem isCompactSurface_sphereSurface : IsCompactSurface sphereSurface :=
  ⟨inferInstance, inferInstance⟩
/-- The standard two-torus `torusSurface` is a compact surface. -/
theorem isCompactSurface_torusSurface : IsCompactSurface torusSurface :=
  ⟨inferInstance, inferInstance⟩
/-- The real projective plane `projectivePlaneSurface` is a compact surface. -/
theorem isCompactSurface_projectivePlaneSurface : IsCompactSurface projectivePlaneSurface :=
  ⟨inferInstance, inferInstance⟩
/-- The standard two-sphere `sphereSurface` is nonempty. -/
theorem nonempty_sphereSurface : Nonempty sphereSurface :=
  TauCeti.RealProjectiveSpace.instNonemptySphere (n := 2)
/-- The standard two-torus `torusSurface` is nonempty. -/
theorem nonempty_torusSurface : Nonempty torusSurface := inferInstance
/-- The real projective plane `projectivePlaneSurface` is nonempty. -/
theorem nonempty_projectivePlaneSurface : Nonempty projectivePlaneSurface := inferInstance

/-- Every nonempty compact surface admits an open coordinate disk embedding from
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_openDiskEmbedding_of_isCompactSurface (S : Type*) [TopologicalSpace S]
    [Nonempty S] (hS : IsCompactSurface S) :
    ∃ e : EuclideanSpace ℝ (Fin 2) → S, IsOpenEmbedding e := by
  have : IsTopologicalSurface S := hS.2
  obtain ⟨U, hUo, _, ⟨eDisk⟩⟩ :=
    IsTopologicalSurface.exists_isOpen_isOpenDisk S (Classical.arbitrary S)
  let eEuc : EuclideanSpace ℝ (Fin 2) ≃ₜ U :=
    euclideanTwoEquivProd.toHomeomorph.trans (openUnitDiskHomeomorphPlane.symm.trans eDisk.symm)
  exact ⟨Subtype.val ∘ eEuc, hUo.isOpenEmbedding_subtypeVal.comp eEuc.isOpenEmbedding⟩

/-- The connected sum `TauCeti.ConnectedSum e₁ e₂` of two compact surfaces along open coordinate
disk embeddings `e₁ : EuclideanSpace ℝ (Fin 2) → S` and `e₂ : EuclideanSpace ℝ (Fin 2) → S'` is a
compact surface. -/
theorem isCompactSurface_connectedSum {S S' : Type*} [TopologicalSpace S] [T1Space S]
    [TopologicalSpace S'] [T1Space S'] (hS : IsCompactSurface S) (hS' : IsCompactSurface S')
    {e₁ : EuclideanSpace ℝ (Fin 2) → S} {e₂ : EuclideanSpace ℝ (Fin 2) → S'}
    (he₁ : IsOpenEmbedding e₁) (he₂ : IsOpenEmbedding e₂) :
    IsCompactSurface (TauCeti.ConnectedSum e₁ e₂) := by
  have : CompactSpace S := hS.1; have : IsTopologicalSurface S := hS.2
  have : CompactSpace S' := hS'.1; have : IsTopologicalSurface S' := hS'.2
  exact ⟨TauCeti.ConnectedSum.compactSpace_of_isTopologicalSurface he₁ he₂,
    TauCeti.ConnectedSum.isTopologicalSurface he₁ he₂⟩

/-- Attaching a handle to a surface `S` by forming the connected sum `S # torusSurface` along open
coordinate disk embeddings. -/
abbrev addHandle {S : Type*} [TopologicalSpace S] [T1Space S]
    (eS : EuclideanSpace ℝ (Fin 2) → S) (eT : EuclideanSpace ℝ (Fin 2) → torusSurface) : Type _ :=
  TauCeti.ConnectedSum eS eT
/-- Attaching a handle `addHandle eS eT` to a compact surface `S` produces a compact surface. -/
theorem isCompactSurface_addHandle {S : Type*} [TopologicalSpace S] [T1Space S]
    (hS : IsCompactSurface S)
    {eS : EuclideanSpace ℝ (Fin 2) → S} {eT : EuclideanSpace ℝ (Fin 2) → torusSurface}
    (heS : IsOpenEmbedding eS) (heT : IsOpenEmbedding eT) :
    IsCompactSurface (addHandle eS eT) :=
  isCompactSurface_connectedSum hS isCompactSurface_torusSurface heS heT

/-- Attaching a crosscap to `S` via connected sum `S # projectivePlaneSurface`. -/
abbrev addCrosscap {S : Type*} [TopologicalSpace S] [T1Space S]
    (eS : EuclideanSpace ℝ (Fin 2) → S) (eP : EuclideanSpace ℝ (Fin 2) → projectivePlaneSurface) :
    Type _ := TauCeti.ConnectedSum eS eP
/-- Attaching a crosscap `addCrosscap eS eP` to a compact surface `S` produces a compact surface. -/
theorem isCompactSurface_addCrosscap {S : Type*} [TopologicalSpace S] [T1Space S]
    (hS : IsCompactSurface S) {eS : EuclideanSpace ℝ (Fin 2) → S}
    {eP : EuclideanSpace ℝ (Fin 2) → projectivePlaneSurface}
    (heS : IsOpenEmbedding eS) (heP : IsOpenEmbedding eP) :
    IsCompactSurface (addCrosscap eS eP) :=
  isCompactSurface_connectedSum hS isCompactSurface_projectivePlaneSurface heS heP
end StandardSurfacesAndConnectedSums

/-! ### 4. Closed Orientable and Nonorientable Genus Models -/

section GenusModels
/-- Canonical closed polygonal surface model of the orientable surface with `g` handles. -/
abbrev orientableSurfaceModel (g : ℕ) : TauCeti.SurfaceModel.{0, 0, 0} :=
  TauCeti.SurfaceModel.orientableGenus g
/-- At `g = 0` handles, `orientableSurfaceModel 0` is the polygonal two-sphere model. -/
theorem orientableSurfaceModel_zero : orientableSurfaceModel 0 = TauCeti.SurfaceModel.sphere :=
  TauCeti.SurfaceModel.orientableGenus_zero
/-- For every `g : ℕ`, `orientableSurfaceModel g` is a closed surface model without boundary. -/
theorem isClosed_orientableSurfaceModel (g : ℕ) : (orientableSurfaceModel g).IsClosed :=
  TauCeti.SurfaceModel.isClosed_orientableGenus g
/-- For every `g : ℕ`, `orientableSurfaceModel g` is orientable. -/
theorem isOrientable_orientableSurfaceModel (g : ℕ) : (orientableSurfaceModel g).IsOrientable :=
  TauCeti.SurfaceModel.isOrientable_orientableGenus g
/-- The Euler characteristic of `orientableSurfaceModel g` is `2 - 2 * g`. -/
theorem eulerChar_orientableSurfaceModel (g : ℕ) :
    (orientableSurfaceModel g).eulerChar = 2 - 2 * (g : ℤ) :=
  TauCeti.SurfaceModel.eulerChar_orientableGenus g
/-- The orientable genus of `orientableSurfaceModel g` equals the number `g` of handles. -/
@[scoped simp]
theorem genus_orientableSurfaceModel (g : ℕ) : (orientableSurfaceModel g).genus = g := by
  have h2 := TauCeti.SurfaceModel.two_mul_genus_of_isOrientable
    (isClosed_orientableSurfaceModel g) (isOrientable_orientableSurfaceModel g)
  rw [eulerChar_orientableSurfaceModel] at h2; omega

/-- Canonical closed polygonal surface model of the nonorientable surface with `k ≥ 1` crosscaps. -/
abbrev nonorientableSurfaceModel (k : ℕ) (hk : 1 ≤ k) : TauCeti.SurfaceModel.{0, 0, 0} :=
  TauCeti.SurfaceModel.nonorientableCrosscap k hk
/-- For every `k ≥ 1`, `nonorientableSurfaceModel k hk` is a closed surface model. -/
theorem isClosed_nonorientableSurfaceModel (k : ℕ) (hk : 1 ≤ k) :
    (nonorientableSurfaceModel k hk).IsClosed :=
  TauCeti.SurfaceModel.isClosed_nonorientableCrosscap k hk
/-- For every `k ≥ 1`, `nonorientableSurfaceModel k hk` is nonorientable. -/
theorem not_isOrientable_nonorientableSurfaceModel (k : ℕ) (hk : 1 ≤ k) :
    ¬ (nonorientableSurfaceModel k hk).IsOrientable :=
  TauCeti.SurfaceModel.not_isOrientable_nonorientableCrosscap k hk
/-- The Euler characteristic of `nonorientableSurfaceModel k hk` is `2 - k`. -/
theorem eulerChar_nonorientableSurfaceModel (k : ℕ) (hk : 1 ≤ k) :
    (nonorientableSurfaceModel k hk).eulerChar = 2 - (k : ℤ) :=
  TauCeti.SurfaceModel.eulerChar_nonorientableCrosscap k hk
/-- The nonorientable genus of `nonorientableSurfaceModel k hk` equals the number `k` of
crosscaps. -/
@[scoped simp]
theorem genus_nonorientableSurfaceModel (k : ℕ) (hk : 1 ≤ k) :
    (nonorientableSurfaceModel k hk).genus = k := by
  have h := TauCeti.SurfaceModel.genus_of_not_isOrientable
    (isClosed_nonorientableSurfaceModel k hk) (not_isOrientable_nonorientableSurfaceModel k hk)
  rw [eulerChar_nonorientableSurfaceModel] at h; omega
end GenusModels

end Papers.arxiv_2405_05368
