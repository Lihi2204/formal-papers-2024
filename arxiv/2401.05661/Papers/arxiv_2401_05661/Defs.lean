module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús F. Espinoza, Cynthia G. Esquer-Pérez,
   "Intersection properties of finite disk collections", arXiv:2401.05661,
   https://arxiv.org/abs/2401.05661. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Card

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Finite Disk Collections

Core data structures, definitions, and semantic API for the formalization of
"Intersection properties of finite disk collections" (`arXiv:2401.05661`), covering
Sections 2, 3, and 4 of `main.tex`:

- `DiskSystem` (Section 2, `main.tex:98-106`): finite collections of closed Euclidean disks in
  `ℝ^d` with positive radii, their boundary spheres, intersections, subsystems, and rescalings.
- `InGeneralPosition` (`main.tex:116`) and `IsISphere` (Definition 1, `main.tex:109-111`).
- `IsNorthPole`, `IsSouthPole`, `IsPole` (Definition 3, `main.tex:127-131`).
- `IsVietorisRipsSystem`, `IsCechSystem`, `ripsScale`, `cechScale` (Definition 7 and Section 3,
  `main.tex:436-453`).
- `IsAABB`, `boxOfBounds`, and `DiskSystem.aabb` (Definition 12, `main.tex:603-609`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_05661

/-- Canonical `d`-dimensional Euclidean space `ℝ^d`. -/
public abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The `q`-th standard basis vector `e_q` in `ℝ^d`. -/
public noncomputable def stdBasis (d : ℕ) (q : Fin d) : Euc d :=
  EuclideanSpace.single q (1 : ℝ)

/-- Coordinate evaluation of the `q`-th standard basis vector. -/
@[simp]
theorem stdBasis_apply {d : ℕ} (q i : Fin d) :
    stdBasis d q i = if i = q then 1 else 0 := by
  simp [stdBasis, EuclideanSpace.single]

/-- Every standard basis vector has unit Euclidean norm. -/
@[simp]
theorem norm_stdBasis {d : ℕ} (q : Fin d) : ‖stdBasis d q‖ = 1 := by
  simp [stdBasis]

/-- Inner product on the right with `e_q` extracts the `q`-th coordinate. -/
theorem inner_stdBasis_right {d : ℕ} (x : Euc d) (q : Fin d) :
    @inner ℝ _ _ x (stdBasis d q) = x q := by
  simp [stdBasis, EuclideanSpace.inner_single_right]

/-- Inner product on the left with `e_q` extracts the `q`-th coordinate. -/
theorem inner_stdBasis_left {d : ℕ} (q : Fin d) (x : Euc d) :
    @inner ℝ _ _ (stdBasis d q) x = x q := by
  simp [stdBasis, EuclideanSpace.inner_single_left]

/-- A finite `d`-disk system of `m` closed Euclidean disks in `ℝ^d` with positive radii
(Section 2, `main.tex:98-100`). -/
@[ext]
public structure DiskSystem (d m : ℕ) where
  /-- Centers of the `m` disks in `ℝ^d`. -/
  center : Fin m → Euc d
  /-- Radii of the `m` disks. -/
  radius : Fin m → ℝ
  /-- Every disk has strictly positive radius. -/
  radius_pos : ∀ i : Fin m, 0 < radius i

namespace DiskSystem

variable {d m : ℕ}

/-- The `i`-th closed disk `D_i(c_i; r_i) = Metric.closedBall (c i) (r i)`. -/
public noncomputable def disk (M : DiskSystem d m) (i : Fin m) : Set (Euc d) :=
  Metric.closedBall (M.center i) (M.radius i)

/-- The `i`-th boundary sphere `∂D_i = frontier (D_i)` (`main.tex:104-106`). -/
public noncomputable def sphere (M : DiskSystem d m) (i : Fin m) : Set (Euc d) :=
  frontier (M.disk i)

/-- The intersection `D = ⋂ i, D_i` of all disks in `M`. -/
public noncomputable def intersection (M : DiskSystem d m) : Set (Euc d) :=
  ⋂ i : Fin m, M.disk i

/-- The intersection `⋂ i, ∂D_i` of all boundary spheres in `∂M`. -/
public noncomputable def sphereIntersection (M : DiskSystem d m) : Set (Euc d) :=
  ⋂ i : Fin m, M.sphere i

/-- The intersection `⋂ i ∈ J, D_i` over a subset of disk indices `J`. -/
public noncomputable def subIntersection (M : DiskSystem d m) (J : Finset (Fin m)) : Set (Euc d) :=
  ⋂ i ∈ J, M.disk i

/-- The intersection `⋂ i ∈ J, ∂D_i` over a subset of sphere indices `J`. -/
public noncomputable def subSphereIntersection (M : DiskSystem d m) (J : Finset (Fin m)) :
    Set (Euc d) :=
  ⋂ i ∈ J, M.sphere i

/-- The `i`-th disk rescaled by a factor `t : ℝ`, i.e., `D_i(c_i; t * r_i)` (`main.tex:440`). -/
public noncomputable def scaledDisk (M : DiskSystem d m) (t : ℝ) (i : Fin m) : Set (Euc d) :=
  Metric.closedBall (M.center i) (t * M.radius i)

/-- The intersection of all disks in `M` rescaled by `t : ℝ` (`main.tex:440`). -/
public noncomputable def scaledIntersection (M : DiskSystem d m) (t : ℝ) : Set (Euc d) :=
  ⋂ i : Fin m, M.scaledDisk t i

/-- The rescaled `d`-disk system `M_t` for a strictly positive scale factor `t > 0`
(`main.tex:440`). -/
public def rescale (M : DiskSystem d m) (t : ℝ) (ht : 0 < t) : DiskSystem d m where
  center := M.center
  radius := fun i ↦ t * M.radius i
  radius_pos := fun i ↦ mul_pos ht (M.radius_pos i)

/-- The subsystem `M(j) = M \ {D_j}` obtained by deleting the `j`-th disk (`main.tex:715, 721`). -/
public def omitDisk (M : DiskSystem d (m + 1)) (j : Fin (m + 1)) : DiskSystem d m where
  center := fun k ↦ M.center (j.succAbove k)
  radius := fun k ↦ M.radius (j.succAbove k)
  radius_pos := fun k ↦ M.radius_pos (j.succAbove k)

/-- The 2-disk subsystem `{D_i, D_j}` extracted from `M`. -/
public def pairSystem (M : DiskSystem d m) (i j : Fin m) : DiskSystem d 2 where
  center := ![M.center i, M.center j]
  radius := ![M.radius i, M.radius j]
  radius_pos := fun k ↦ by fin_cases k <;> exact M.radius_pos _

/-- Construct a 2-disk system directly from two centers and positive radii. -/
public def ofTwo (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) : DiskSystem d 2 where
  center := ![c₁, c₂]
  radius := ![r₁, r₂]
  radius_pos := fun k ↦ by fin_cases k <;> assumption

/-- Centers of a rescaled disk system agree with the original centers. -/
@[simp]
theorem rescale_center (M : DiskSystem d m) {t : ℝ} (ht : 0 < t) (i : Fin m) :
    (M.rescale t ht).center i = M.center i := by
  simp [rescale]

/-- Radii of a rescaled disk system are scaled by `t`. -/
@[simp]
theorem rescale_radius (M : DiskSystem d m) {t : ℝ} (ht : 0 < t) (i : Fin m) :
    (M.rescale t ht).radius i = t * M.radius i := by
  simp [rescale]

/-- Centers of `M.omitDisk j`. -/
@[simp]
theorem omitDisk_center (M : DiskSystem d (m + 1)) (j : Fin (m + 1)) (k : Fin m) :
    (M.omitDisk j).center k = M.center (j.succAbove k) := by
  simp [omitDisk]

/-- Radii of `M.omitDisk j`. -/
@[simp]
theorem omitDisk_radius (M : DiskSystem d (m + 1)) (j : Fin (m + 1)) (k : Fin m) :
    (M.omitDisk j).radius k = M.radius (j.succAbove k) := by
  simp [omitDisk]

/-- First center of `ofTwo`. -/
@[simp]
theorem ofTwo_center_zero (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (ofTwo c₁ c₂ r₁ r₂ hr₁ hr₂).center 0 = c₁ := by
  simp [ofTwo]

/-- Second center of `ofTwo`. -/
@[simp]
theorem ofTwo_center_one (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (ofTwo c₁ c₂ r₁ r₂ hr₁ hr₂).center 1 = c₂ := by
  simp [ofTwo]

/-- First radius of `ofTwo`. -/
@[simp]
theorem ofTwo_radius_zero (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (ofTwo c₁ c₂ r₁ r₂ hr₁ hr₂).radius 0 = r₁ := by
  simp [ofTwo]

/-- Second radius of `ofTwo`. -/
@[simp]
theorem ofTwo_radius_one (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (ofTwo c₁ c₂ r₁ r₂ hr₁ hr₂).radius 1 = r₂ := by
  simp [ofTwo]

/-- Membership in the `i`-th closed disk. -/
theorem mem_disk_iff (M : DiskSystem d m) (i : Fin m) (x : Euc d) :
    x ∈ M.disk i ↔ dist x (M.center i) ≤ M.radius i :=
  Metric.mem_closedBall

/-- Membership in the `i`-th scaled disk. -/
theorem mem_scaledDisk_iff (M : DiskSystem d m) (t : ℝ) (i : Fin m) (x : Euc d) :
    x ∈ M.scaledDisk t i ↔ dist x (M.center i) ≤ t * M.radius i :=
  Metric.mem_closedBall

/-- Membership in the full disk intersection `⋂ i, D_i`. -/
theorem mem_intersection_iff (M : DiskSystem d m) (x : Euc d) :
    x ∈ M.intersection ↔ ∀ i : Fin m, dist x (M.center i) ≤ M.radius i := by
  simp [intersection, mem_disk_iff]

/-- Membership in a sub-intersection `⋂ i ∈ J, D_i`. -/
theorem mem_subIntersection_iff (M : DiskSystem d m) (J : Finset (Fin m)) (x : Euc d) :
    x ∈ M.subIntersection J ↔ ∀ i ∈ J, x ∈ M.disk i := by
  simp [subIntersection]

/-- Membership in the scaled disk intersection. -/
theorem mem_scaledIntersection_iff (M : DiskSystem d m) (t : ℝ) (x : Euc d) :
    x ∈ M.scaledIntersection t ↔ ∀ i : Fin m, dist x (M.center i) ≤ t * M.radius i := by
  simp [scaledIntersection, mem_scaledDisk_iff]

/-- Rescaling a single disk by `1` leaves it unchanged. -/
@[simp]
theorem scaledDisk_one (M : DiskSystem d m) (i : Fin m) :
    M.scaledDisk 1 i = M.disk i := by
  simp [scaledDisk, disk]

/-- Rescaling the intersection by `1` leaves it unchanged. -/
@[simp]
theorem scaledIntersection_one (M : DiskSystem d m) :
    M.scaledIntersection 1 = M.intersection := by
  simp [scaledIntersection, intersection]

/-- Disks of `M.rescale t ht` agree with `M.scaledDisk t`. -/
theorem rescale_disk (M : DiskSystem d m) {t : ℝ} (ht : 0 < t) (i : Fin m) :
    (M.rescale t ht).disk i = M.scaledDisk t i := by
  simp [rescale, disk, scaledDisk]

/-- Intersection of `M.rescale t ht` agrees with `M.scaledIntersection t`. -/
theorem rescale_intersection (M : DiskSystem d m) {t : ℝ} (ht : 0 < t) :
    (M.rescale t ht).intersection = M.scaledIntersection t := by
  simp [intersection, scaledIntersection, rescale_disk]

/-- For every disk in a `d`-disk system (with positive radius), its topological boundary equals the
metric sphere `Metric.sphere (M.center i) (M.radius i)`. -/
theorem sphere_eq_metricSphere (M : DiskSystem d m) (i : Fin m) :
    M.sphere i = Metric.sphere (M.center i) (M.radius i) := by
  by_cases hd : d = 0
  · subst hd
    ext x
    have hball : M.disk i = Set.univ := by
      ext y
      simp only [disk, Metric.mem_closedBall, Set.mem_univ, iff_true]
      have hy : y = M.center i := Subsingleton.elim y (M.center i)
      rw [hy, dist_self]
      exact (M.radius_pos i).le
    have hsp : x ∉ Metric.sphere (M.center i) (M.radius i) := by
      simp only [Metric.mem_sphere]
      have hx : x = M.center i := Subsingleton.elim x (M.center i)
      rw [hx, dist_self]
      exact (M.radius_pos i).ne
    simp only [sphere, hball, frontier_univ, Set.mem_empty_iff_false, false_iff]
    exact hsp
  · have : Nontrivial (Euc d) := by
      refine ⟨⟨0, stdBasis d ⟨0, Nat.pos_of_ne_zero hd⟩, ?_⟩⟩
      intro h
      have h1 : (0 : Euc d) ⟨0, Nat.pos_of_ne_zero hd⟩ =
          stdBasis d ⟨0, Nat.pos_of_ne_zero hd⟩ ⟨0, Nat.pos_of_ne_zero hd⟩ :=
        congrArg (fun v : Euc d ↦ v ⟨0, Nat.pos_of_ne_zero hd⟩) h
      simp at h1
    simpa [sphere, disk] using frontier_closedBall (M.center i) (M.radius_pos i).ne'

/-- Membership in the `i`-th boundary sphere. -/
theorem mem_sphere_iff (M : DiskSystem d m) (i : Fin m) (x : Euc d) :
    x ∈ M.sphere i ↔ dist x (M.center i) = M.radius i := by
  rw [sphere_eq_metricSphere, Metric.mem_sphere]

/-- Membership in the full boundary sphere intersection. -/
theorem mem_sphereIntersection_iff (M : DiskSystem d m) (x : Euc d) :
    x ∈ M.sphereIntersection ↔ ∀ i : Fin m, x ∈ M.sphere i := by
  simp [sphereIntersection]

/-- Membership in a sub-sphere intersection `⋂ i ∈ J, ∂D_i`. -/
theorem mem_subSphereIntersection_iff (M : DiskSystem d m) (J : Finset (Fin m)) (x : Euc d) :
    x ∈ M.subSphereIntersection J ↔ ∀ i ∈ J, x ∈ M.sphere i := by
  simp [subSphereIntersection]

/-- Every boundary sphere is contained in its closed disk. -/
theorem sphere_subset_disk (M : DiskSystem d m) (i : Fin m) :
    M.sphere i ⊆ M.disk i := by
  intro x hx
  rw [mem_sphere_iff] at hx
  rw [mem_disk_iff]
  exact hx.le

/-- Every sub-sphere intersection is contained in the corresponding sub-disk intersection. -/
theorem subSphereIntersection_subset_subIntersection (M : DiskSystem d m) (J : Finset (Fin m)) :
    M.subSphereIntersection J ⊆ M.subIntersection J := by
  intro x hx
  rw [mem_subSphereIntersection_iff] at hx
  rw [mem_subIntersection_iff]
  intro i hi
  exact M.sphere_subset_disk i (hx i hi)

/-- Every disk in `M` is convex. -/
theorem convex_disk (M : DiskSystem d m) (i : Fin m) :
    Convex ℝ (M.disk i) :=
  convex_closedBall (M.center i) (M.radius i)

/-- Every scaled disk of `M` is convex. -/
theorem convex_scaledDisk (M : DiskSystem d m) (t : ℝ) (i : Fin m) :
    Convex ℝ (M.scaledDisk t i) :=
  convex_closedBall (M.center i) (t * M.radius i)

/-- The intersection of all disks in `M` is convex. -/
theorem convex_intersection (M : DiskSystem d m) :
    Convex ℝ M.intersection :=
  convex_iInter fun i ↦ M.convex_disk i

/-- The scaled intersection of `M` is convex. -/
theorem convex_scaledIntersection (M : DiskSystem d m) (t : ℝ) :
    Convex ℝ (M.scaledIntersection t) :=
  convex_iInter fun i ↦ M.convex_scaledDisk t i

/-- Every sub-intersection of `M` is convex. -/
theorem convex_subIntersection (M : DiskSystem d m) (J : Finset (Fin m)) :
    Convex ℝ (M.subIntersection J) :=
  convex_iInter fun i ↦ convex_iInter fun _ ↦ M.convex_disk i

/-- Every disk in `M` is closed. -/
theorem isClosed_disk (M : DiskSystem d m) (i : Fin m) :
    IsClosed (M.disk i) :=
  Metric.isClosed_closedBall

/-- The intersection of all disks in `M` is closed. -/
theorem isClosed_intersection (M : DiskSystem d m) :
    IsClosed M.intersection :=
  isClosed_iInter fun i ↦ M.isClosed_disk i

/-- Every disk in `M` is compact. -/
theorem isCompact_disk (M : DiskSystem d m) (i : Fin m) :
    IsCompact (M.disk i) :=
  isCompact_closedBall (M.center i) (M.radius i)

/-- The intersection of a nonempty disk system (`0 < m`) is compact. -/
theorem isCompact_intersection (M : DiskSystem d m) (hm : 0 < m) :
    IsCompact M.intersection := by
  let i₀ : Fin m := ⟨0, hm⟩
  exact (M.isCompact_disk i₀).of_isClosed_subset M.isClosed_intersection (Set.iInter_subset _ i₀)

/-- The scaled intersection of a nonempty disk system (`0 < m`) is compact. -/
theorem isCompact_scaledIntersection (M : DiskSystem d m) (hm : 0 < m) (t : ℝ) :
    IsCompact (M.scaledIntersection t) := by
  let i₀ : Fin m := ⟨0, hm⟩
  refine (isCompact_closedBall (M.center i₀) (t * M.radius i₀)).of_isClosed_subset
    (isClosed_iInter fun _ ↦ Metric.isClosed_closedBall) (Set.iInter_subset _ i₀)

/-- Intersection of `M.omitDisk j` equals `⋂ i ≠ j, D_i`. -/
theorem omitDisk_intersection (M : DiskSystem d (m + 1)) (j : Fin (m + 1)) :
    (M.omitDisk j).intersection = ⋂ i ∈ (Finset.univ.erase j), M.disk i := by
  ext x
  simp only [intersection, omitDisk, disk, Set.mem_iInter, Finset.mem_erase, Finset.mem_univ,
    and_true]
  constructor
  · intro hx i hij
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    exact hx k
  · intro hx k
    exact hx (j.succAbove k) (j.succAbove_ne k)

/-- The full intersection is contained in every omitted-disk subsystem intersection. -/
theorem intersection_subset_omitDisk (M : DiskSystem d (m + 1)) (j : Fin (m + 1)) :
    M.intersection ⊆ (M.omitDisk j).intersection := by
  intro x hx
  rw [omitDisk_intersection]
  simp only [Set.mem_iInter]
  intro i _
  exact Set.mem_iInter.mp hx i

/-- Intersection of a 2-disk subsystem `pairSystem M i j` equals `D_i ∩ D_j`. -/
theorem pairSystem_intersection (M : DiskSystem d m) (i j : Fin m) :
    (M.pairSystem i j).intersection = M.disk i ∩ M.disk j := by
  ext x
  simp only [intersection, pairSystem, disk, Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨hi, hj⟩ k
    fin_cases k
    · exact hi
    · exact hj

/-- Intersection of `ofTwo c₁ c₂ r₁ r₂` equals `closedBall c₁ r₁ ∩ closedBall c₂ r₂`. -/
theorem ofTwo_intersection (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (ofTwo c₁ c₂ r₁ r₂ hr₁ hr₂).intersection =
      Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂ := by
  ext x
  simp only [intersection, ofTwo, disk, Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h1, h2⟩ k
    fin_cases k
    · exact h1
    · exact h2

/-- Sphere intersection of `ofTwo c₁ c₂ r₁ r₂` equals `sphere c₁ r₁ ∩ sphere c₂ r₂`. -/
theorem ofTwo_sphereIntersection (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (ofTwo c₁ c₂ r₁ r₂ hr₁ hr₂).sphereIntersection =
      Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ := by
  ext x
  simp only [mem_sphereIntersection_iff, mem_sphere_iff, Set.mem_inter_iff, Metric.mem_sphere]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h1, h2⟩ k
    fin_cases k
    · simpa using h1
    · simpa using h2

/-- Two closed balls in `ℝ^d` with nonnegative radii intersect iff the distance between their
centers is at most the sum of their radii. -/
theorem closedBall_inter_nonempty_iff {c₁ c₂ : Euc d} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔ dist c₁ c₂ ≤ r₁ + r₂ := by
  constructor
  · rintro ⟨x, hx₁, hx₂⟩
    exact (dist_triangle_left c₁ c₂ x).trans (add_le_add hx₁ hx₂)
  · intro hdist
    by_cases hsum : r₁ + r₂ = 0
    · have h1 : r₁ = 0 := by linarith
      have h2 : r₂ = 0 := by linarith
      have hc : c₁ = c₂ := dist_le_zero.mp (by linarith)
      refine ⟨c₁, by simp [h1], by simp [hc, h2]⟩
    · have hsum_pos : 0 < r₁ + r₂ := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
      let t : ℝ := r₁ / (r₁ + r₂)
      let x : Euc d := (1 - t) • c₁ + t • c₂
      refine ⟨x, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hx : x - c₁ = t • (c₂ - c₁) := by
          dsimp [x]
          module
        rw [hx, norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hsum_pos.le), ← dist_eq_norm,
          dist_comm]
        calc
          r₁ / (r₁ + r₂) * dist c₁ c₂ ≤ r₁ / (r₁ + r₂) * (r₁ + r₂) := by
            gcongr
          _ = r₁ := div_mul_cancel₀ r₁ hsum_pos.ne'
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hx : x - c₂ = (1 - t) • (c₁ - c₂) := by
          dsimp [x]
          module
        have h1mt : 1 - t = r₂ / (r₁ + r₂) := by
          dsimp [t]
          field_simp [hsum_pos.ne']
          ring
        rw [hx, h1mt, norm_smul, Real.norm_of_nonneg (div_nonneg hr₂ hsum_pos.le), ← dist_eq_norm]
        calc
          r₂ / (r₁ + r₂) * dist c₁ c₂ ≤ r₂ / (r₁ + r₂) * (r₁ + r₂) := by
            gcongr
          _ = r₂ := div_mul_cancel₀ r₂ hsum_pos.ne'

/-- Two disks in a `d`-disk system intersect iff `‖c_i - c_j‖ ≤ r_i + r_j`. -/
theorem disk_inter_nonempty_iff (M : DiskSystem d m) (i j : Fin m) :
    (M.disk i ∩ M.disk j).Nonempty ↔ dist (M.center i) (M.center j) ≤ M.radius i + M.radius j :=
  closedBall_inter_nonempty_iff (M.radius_pos i).le (M.radius_pos j).le

end DiskSystem

/-- A family of `m` points in `ℝ^d` is in general position if every subset of at most `d + 1`
points is affinely independent (`main.tex:116`). -/
public def InGeneralPosition {d m : ℕ} (c : Fin m → Euc d) : Prop :=
  ∀ s : Finset (Fin m), s.card ≤ d + 1 → AffineIndependent ℝ (fun i : s ↦ c i.1)

/-- Characterization of `InGeneralPosition`. -/
theorem inGeneralPosition_iff {d m : ℕ} (c : Fin m → Euc d) :
    InGeneralPosition c ↔
      ∀ s : Finset (Fin m), s.card ≤ d + 1 → AffineIndependent ℝ (fun i : s ↦ c i.1) :=
  Iff.rfl

/-- Definition 1 (`main.tex:109-111`): an `i`-sphere in `ℝ^d` is the intersection of a Euclidean
sphere (of positive radius) with an affine subspace of dimension `i`. -/
public def IsISphere {d : ℕ} (i : ℕ) (S : Set (Euc d)) : Prop :=
  ∃ (c : Euc d) (r : ℝ) (L : AffineSubspace ℝ (Euc d)),
    0 < r ∧ (L : Set (Euc d)).Nonempty ∧ Module.finrank ℝ L.direction = i ∧
    S = Metric.sphere c r ∩ (L : Set (Euc d))

/-- Characterization of `IsISphere`. -/
theorem isISphere_iff {d : ℕ} (i : ℕ) (S : Set (Euc d)) :
    IsISphere i S ↔
      ∃ (c : Euc d) (r : ℝ) (L : AffineSubspace ℝ (Euc d)),
        0 < r ∧ (L : Set (Euc d)).Nonempty ∧ Module.finrank ℝ L.direction = i ∧
        S = Metric.sphere c r ∩ (L : Set (Euc d)) :=
  Iff.rfl

/-- Definition 3 (`main.tex:127-131`): `x` is an `e_q`-north pole of `S` if `x ∈ S` and
`π_q(y) ≤ π_q(x)` for all `y ∈ S`. -/
public def IsNorthPole {d : ℕ} (q : Fin d) (S : Set (Euc d)) (x : Euc d) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, y q ≤ x q

/-- Characterization of `IsNorthPole`. -/
theorem isNorthPole_iff {d : ℕ} (q : Fin d) (S : Set (Euc d)) (x : Euc d) :
    IsNorthPole q S x ↔ x ∈ S ∧ ∀ y ∈ S, y q ≤ x q :=
  Iff.rfl

/-- Definition 3 (`main.tex:127-131`): `x` is an `e_q`-south pole of `S` if `x ∈ S` and
`π_q(x) ≤ π_q(y)` for all `y ∈ S`. -/
public def IsSouthPole {d : ℕ} (q : Fin d) (S : Set (Euc d)) (x : Euc d) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, x q ≤ y q

/-- Characterization of `IsSouthPole`. -/
theorem isSouthPole_iff {d : ℕ} (q : Fin d) (S : Set (Euc d)) (x : Euc d) :
    IsSouthPole q S x ↔ x ∈ S ∧ ∀ y ∈ S, x q ≤ y q :=
  Iff.rfl

/-- `x` is an `e_q`-pole (either north or south) of `S`. -/
public def IsPole {d : ℕ} (q : Fin d) (S : Set (Euc d)) (x : Euc d) : Prop :=
  IsNorthPole q S x ∨ IsSouthPole q S x

/-- Characterization of `IsPole`. -/
theorem isPole_iff {d : ℕ} (q : Fin d) (S : Set (Euc d)) (x : Euc d) :
    IsPole q S x ↔ IsNorthPole q S x ∨ IsSouthPole q S x :=
  Iff.rfl

/-- Equivalence with the `y ∈ S \ {x}` phrasing in Definition 3 (`main.tex:128`). -/
theorem isNorthPole_iff_sdiff {d : ℕ} (q : Fin d) (S : Set (Euc d)) (x : Euc d) :
    IsNorthPole q S x ↔ x ∈ S ∧ ∀ y ∈ S \ {x}, y q ≤ x q := by
  constructor
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy ↦ hmax y hy.1⟩
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    by_cases hyx : y = x
    · simp [hyx]
    · exact hmax y ⟨hy, hyx⟩

/-- Equivalence with the `y ∈ S \ {x}` phrasing for `e_q`-south poles (`main.tex:128`). -/
theorem isSouthPole_iff_sdiff {d : ℕ} (q : Fin d) (S : Set (Euc d)) (x : Euc d) :
    IsSouthPole q S x ↔ x ∈ S ∧ ∀ y ∈ S \ {x}, x q ≤ y q := by
  constructor
  · rintro ⟨hx, hmin⟩
    exact ⟨hx, fun y hy ↦ hmin y hy.1⟩
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    by_cases hyx : y = x
    · simp [hyx]
    · exact hmin y ⟨hy, hyx⟩

namespace DiskSystem

variable {d m : ℕ}

/-- Definition 7 (`main.tex:436-438`): `M` is a Vietoris-Rips system if every pair of disks in `M`
has nonempty intersection. -/
public def IsVietorisRipsSystem (M : DiskSystem d m) : Prop :=
  ∀ i j : Fin m, (M.disk i ∩ M.disk j).Nonempty

/-- Characterization of `IsVietorisRipsSystem`. -/
theorem isVietorisRipsSystem_iff (M : DiskSystem d m) :
    M.IsVietorisRipsSystem ↔ ∀ i j : Fin m, (M.disk i ∩ M.disk j).Nonempty :=
  Iff.rfl

/-- Definition 7 (`main.tex:436-438`): `M` is a Čech system if the intersection of all disks in `M`
is nonempty. -/
public def IsCechSystem (M : DiskSystem d m) : Prop :=
  M.intersection.Nonempty

/-- Characterization of `IsCechSystem`. -/
theorem isCechSystem_iff (M : DiskSystem d m) :
    M.IsCechSystem ↔ M.intersection.Nonempty :=
  Iff.rfl

/-- The rescaled system `M_t` (`t ≥ 0`) is a Vietoris-Rips system (`main.tex:440-444`). -/
public def IsScaledVietorisRips (M : DiskSystem d m) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ i j : Fin m, (M.scaledDisk t i ∩ M.scaledDisk t j).Nonempty

/-- The rescaled system `M_t` (`t ≥ 0`) is a Čech system (`main.tex:440-445`). -/
public def IsScaledCech (M : DiskSystem d m) (t : ℝ) : Prop :=
  0 ≤ t ∧ (M.scaledIntersection t).Nonempty

/-- Characterization of `IsScaledCech`. -/
theorem isScaledCech_iff (M : DiskSystem d m) (t : ℝ) :
    M.IsScaledCech t ↔ 0 ≤ t ∧ (M.scaledIntersection t).Nonempty :=
  Iff.rfl

/-- The Vietoris-Rips scale `ν_M = inf {t ∈ ℝ | M_t is a Vietoris-Rips system}`
(`main.tex:444`). -/
public noncomputable def ripsScale (M : DiskSystem d m) : ℝ :=
  sInf {t : ℝ | M.IsScaledVietorisRips t}

/-- Characterization of `ripsScale`. -/
theorem ripsScale_eq_sInf (M : DiskSystem d m) :
    M.ripsScale = sInf {t : ℝ | M.IsScaledVietorisRips t} := by
  rfl

/-- The Čech scale `μ_M = inf {t ∈ ℝ | M_t is a Čech system}` (`main.tex:445`). -/
public noncomputable def cechScale (M : DiskSystem d m) : ℝ :=
  sInf {t : ℝ | M.IsScaledCech t}

/-- Characterization of `cechScale`. -/
theorem cechScale_eq_sInf (M : DiskSystem d m) :
    M.cechScale = sInf {t : ℝ | M.IsScaledCech t} := by
  rfl

/-- Every Čech system is a Vietoris-Rips system (`main.tex:452`). -/
theorem isCechSystem_imp_isVietorisRipsSystem {M : DiskSystem d m} (h : M.IsCechSystem) :
    M.IsVietorisRipsSystem := by
  obtain ⟨x, hx⟩ := h
  intro i j
  exact ⟨x, Set.mem_iInter.mp hx i, Set.mem_iInter.mp hx j⟩

/-- Every rescaled Čech system is a rescaled Vietoris-Rips system. -/
theorem isScaledCech_imp_isScaledVietorisRips {M : DiskSystem d m} {t : ℝ}
    (h : M.IsScaledCech t) : M.IsScaledVietorisRips t := by
  obtain ⟨ht, x, hx⟩ := h
  refine ⟨ht, fun i j ↦ ⟨x, Set.mem_iInter.mp hx i, Set.mem_iInter.mp hx j⟩⟩

/-- Scaling by `1` recovers `IsVietorisRipsSystem`. -/
theorem isScaledVietorisRips_one_iff (M : DiskSystem d m) :
    M.IsScaledVietorisRips 1 ↔ M.IsVietorisRipsSystem := by
  simp [IsScaledVietorisRips, IsVietorisRipsSystem]

/-- Scaling by `1` recovers `IsCechSystem`. -/
theorem isScaledCech_one_iff (M : DiskSystem d m) :
    M.IsScaledCech 1 ↔ M.IsCechSystem := by
  simp [IsScaledCech, IsCechSystem]

/-- Pairwise distance characterization of rescaled Vietoris-Rips systems. -/
theorem isScaledVietorisRips_iff (M : DiskSystem d m) (t : ℝ) :
    M.IsScaledVietorisRips t ↔
      0 ≤ t ∧ ∀ i j : Fin m, dist (M.center i) (M.center j) ≤ t * (M.radius i + M.radius j) := by
  constructor
  · rintro ⟨ht, hpair⟩
    refine ⟨ht, fun i j ↦ ?_⟩
    have h := (closedBall_inter_nonempty_iff (mul_nonneg ht (M.radius_pos i).le)
      (mul_nonneg ht (M.radius_pos j).le)).mp (hpair i j)
    linarith
  · rintro ⟨ht, hdist⟩
    refine ⟨ht, fun i j ↦ ?_⟩
    exact (closedBall_inter_nonempty_iff (mul_nonneg ht (M.radius_pos i).le)
      (mul_nonneg ht (M.radius_pos j).le)).mpr (by linarith [hdist i j])

/-- Monotonicity of the Vietoris-Rips property in the scale parameter. -/
theorem isScaledVietorisRips_mono {M : DiskSystem d m} {t₁ t₂ : ℝ}
    (h : M.IsScaledVietorisRips t₁) (hle : t₁ ≤ t₂) : M.IsScaledVietorisRips t₂ := by
  rw [isScaledVietorisRips_iff] at h ⊢
  refine ⟨h.1.trans hle, fun i j ↦ ?_⟩
  have hrad : 0 ≤ M.radius i + M.radius j := by linarith [M.radius_pos i, M.radius_pos j]
  exact (h.2 i j).trans (mul_le_mul_of_nonneg_right hle hrad)

/-- Monotonicity of the Čech property in the scale parameter. -/
theorem isScaledCech_mono {M : DiskSystem d m} {t₁ t₂ : ℝ}
    (h : M.IsScaledCech t₁) (hle : t₁ ≤ t₂) : M.IsScaledCech t₂ := by
  obtain ⟨ht₁, x, hx⟩ := h
  refine ⟨ht₁.trans hle, x, ?_⟩
  rw [mem_scaledIntersection_iff] at hx ⊢
  intro i
  exact (hx i).trans (mul_le_mul_of_nonneg_right hle (M.radius_pos i).le)

end DiskSystem

/-- An axis-aligned bounding box (AABB) in `ℝ^d` is a Cartesian product of closed coordinate
intervals `∏ k, [a k, b k]` (`main.tex:603-613`). -/
public def IsAABB {d : ℕ} (B : Set (Euc d)) : Prop :=
  ∃ a b : Fin d → ℝ, B = {x : Euc d | ∀ k : Fin d, a k ≤ x k ∧ x k ≤ b k}

/-- Characterization of `IsAABB`. -/
theorem isAABB_iff {d : ℕ} (B : Set (Euc d)) :
    IsAABB B ↔ ∃ a b : Fin d → ℝ, B = {x : Euc d | ∀ k : Fin d, a k ≤ x k ∧ x k ≤ b k} :=
  Iff.rfl

/-- The axis-aligned box `∏ k, [a k, b k]` determined by lower and upper coordinate bounds. -/
public def boxOfBounds {d : ℕ} (a b : Fin d → ℝ) : Set (Euc d) :=
  {x : Euc d | ∀ k : Fin d, a k ≤ x k ∧ x k ≤ b k}

/-- Membership in `boxOfBounds a b`. -/
theorem mem_boxOfBounds_iff {d : ℕ} (a b : Fin d → ℝ) (x : Euc d) :
    x ∈ boxOfBounds a b ↔ ∀ k : Fin d, a k ≤ x k ∧ x k ≤ b k :=
  Iff.rfl

/-- Every `boxOfBounds a b` is an axis-aligned bounding box. -/
theorem isAABB_boxOfBounds {d : ℕ} (a b : Fin d → ℝ) : IsAABB (boxOfBounds a b) :=
  ⟨a, b, rfl⟩

/-- Definition 12 (`main.tex:603-609`): the minimal axis-aligned bounding box `AABB(M)` is the
intersection of all axis-aligned bounding boxes containing `D = ⋂ D_i`. -/
public def DiskSystem.aabb {d m : ℕ} (M : DiskSystem d m) : Set (Euc d) :=
  ⋂ (B : Set (Euc d)) (_ : IsAABB B) (_ : M.intersection ⊆ B), B

/-- Membership in `AABB(M)`: `x ∈ AABB(M)` iff `x` belongs to every AABB enclosing
`M.intersection`. -/
theorem DiskSystem.mem_aabb_iff {d m : ℕ} (M : DiskSystem d m) (x : Euc d) :
    x ∈ M.aabb ↔ ∀ B : Set (Euc d), IsAABB B → M.intersection ⊆ B → x ∈ B := by
  simp [aabb]

/-- The disk intersection is always contained in its minimal AABB. -/
theorem DiskSystem.intersection_subset_aabb {d m : ℕ} (M : DiskSystem d m) :
    M.intersection ⊆ M.aabb := by
  intro x hx
  simp only [aabb, Set.mem_iInter]
  intro B _ hsub
  exact hsub hx

/-- `AABB(M)` is contained in every axis-aligned bounding box enclosing `M.intersection`. -/
theorem DiskSystem.aabb_subset_of_isAABB {d m : ℕ} {M : DiskSystem d m} {B : Set (Euc d)}
    (hB : IsAABB B) (hsub : M.intersection ⊆ B) : M.aabb ⊆ B := by
  intro x hx
  simp only [aabb, Set.mem_iInter] at hx
  exact hx B hB hsub

/-- Monotonicity of `AABB` with respect to inclusion of disk intersections. -/
theorem DiskSystem.aabb_mono {d m₁ m₂ : ℕ} {M₁ : DiskSystem d m₁} {M₂ : DiskSystem d m₂}
    (hsub : M₁.intersection ⊆ M₂.intersection) : M₁.aabb ⊆ M₂.aabb := by
  intro x hx
  simp only [aabb, Set.mem_iInter] at hx ⊢
  intro B hB hsub₂
  exact hx B hB (hsub.trans hsub₂)

end Papers.arxiv_2401_05661
