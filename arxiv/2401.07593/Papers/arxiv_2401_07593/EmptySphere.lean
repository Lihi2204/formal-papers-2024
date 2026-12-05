module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "The Largest Empty Sphere
   Problem in 3D Hollowed Point Clouds", arXiv:2401.07593, https://arxiv.org/abs/2401.07593.
   Original paper copyright (c) 2024 Netzer Moriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements, models, and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.DiskUnionEuler
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Largest Empty Sphere Formulation, Contact-Hull Optimality, and Cavity Constraints

Formalization of the Largest Empty Sphere Problem (LESP) in hollowed point clouds from Section 3
and Section 3.1 of Netzer Moriya, *The Largest Empty Sphere Problem in 3D Hollowed Point Clouds*
(`arXiv:2401.07593`), covering:

- **Clearance radius and auxiliary function $\phi$**: for a nonempty finite site cloud
  $P \subset X$ in a pseudometric space, `clearanceRadius P hP c` measures $\min_{p \in P} d(c, p)$
  and `auxPhi P hP c r = clearanceRadius P hP c - r` measures the signed sphere-to-cloud clearance
  margin, bridging empty-circle geometry (`EuclideanGeometry.IsEmptyCircle`,
  `EuclideanGeometry.contactSites`), nearest-point projections (`Metric.metricProjSet`), Voronoi
  cells (`Metric.voronoiCell`), Delaunay site pairs (`Metric.IsDelaunayPair`), and the medial
  axis core (`Metric.medialAxisCore`).
- **Feasible and largest empty spheres**: `IsFeasibleEmptySphere P Ω s` and
  `IsLargestEmptySphere P Ω s` over `EuclideanGeometry.Sphere X` inside a cavity domain
  $\Omega \subseteq X$, together with attainment of `clearanceRadius` and nonemptiness of contact
  sites.
- **Existence and contact-hull / Voronoi / Delaunay / medial-axis optimality**: existence of a
  largest empty sphere on any nonempty compact domain (`exists_isLargestEmptySphere_of_isCompact`)
  and on `convexHull ℝ (P : Set E)` (`exists_isLargestEmptySphere_convexHull`,
  `exists_isLargestEmptySphere_convexHull_finThree`), together with Hahn--Banach gradient ascent
  showing that any interior optimum lies in the interior of the convex hull of its contact sites
  (`center_mem_interior_convexHull_contactSites_of_isLargestEmptySphere`,
  `center_mem_convexHull_contactSites_of_isLargestEmptySphere`), has at least two distinct contact
  sites when $r > 0$ (`two_le_card_contactSites_of_isLargestEmptySphere_of_pos`), and yields a
  Delaunay pair whose Voronoi boundary and medial axis core contain the center
  (`exists_isDelaunayPair_of_isLargestEmptySphere`,
  `exists_isDelaunayPair_of_isLargestEmptySphere_finThree`).
- **Necessity of the cavity constraint and Section 3.1 objective analysis**: proof that without the
  cavity constraint $c \in \Omega$ empty-sphere radii are unbounded above
  (`not_bddAbove_radius_unconstrained`), and formal disproof of the Section 3.1 objective equation
  showing that maximizing $\phi(c, r)$ over $(c, r)$ never occurs at any positive-radius sphere
  (`not_isMaxOn_auxPhi_of_radius_pos`) and is unbounded above when $r$ is unconstrained below
  (`not_bddAbove_auxPhi_of_unconstrained_radius`).

## Main declarations

* `LargestEmptySphere.clearanceRadius`, `clearanceRadius_def`, `clearanceRadius_eq_infDist`,
  `clearanceRadius_nonneg`, `lipschitzWith_clearanceRadius`, `continuous_clearanceRadius`,
  `isEmptyCircle_clearanceRadius`, `isEmptyCircle_iff_le_clearanceRadius`,
  `contactSites_clearanceRadius_nonempty`, `mem_contactSites_clearanceRadius_iff_metricProjSet`,
  `mem_voronoiCell_of_mem_contactSites_clearanceRadius`,
  `isDelaunayPair_of_mem_contactSites_clearanceRadius`, `mem_medialAxisCore_of_two_contactSites`
* `LargestEmptySphere.auxPhi`, `auxPhi_def`, `auxPhi_nonneg_iff_isEmptyCircle`,
  `auxPhi_nonneg_iff_norm`, `auxPhi_nonneg_iff_disjoint_ball`, `auxPhi_eq_zero_iff`,
  `contactSites_nonempty_of_auxPhi_eq_zero`
* `LargestEmptySphere.IsFeasibleEmptySphere`, `isFeasibleEmptySphere_def`,
  `isFeasibleEmptySphere_iff`, `isFeasibleEmptySphere_iff_auxPhi`,
  `LargestEmptySphere.IsLargestEmptySphere`, `isLargestEmptySphere_def`,
  `isLargestEmptySphere_iff`, `IsLargestEmptySphere.radius_eq_clearanceRadius`,
  `IsLargestEmptySphere.contactSites_nonempty`, `IsLargestEmptySphere.disjoint_ball`
* `LargestEmptySphere.exists_isLargestEmptySphere_of_isCompact`,
  `LargestEmptySphere.exists_isLargestEmptySphere_convexHull`,
  `LargestEmptySphere.exists_isLargestEmptySphere_convexHull_finThree`,
  `LargestEmptySphere.center_mem_convexHull_contactSites_of_isLargestEmptySphere`,
  `LargestEmptySphere.two_le_card_contactSites_of_isLargestEmptySphere_of_pos`,
  `LargestEmptySphere.exists_isDelaunayPair_of_isLargestEmptySphere`,
  `LargestEmptySphere.exists_isDelaunayPair_of_isLargestEmptySphere_finThree`
* `LargestEmptySphere.not_bddAbove_radius_unconstrained`,
  `LargestEmptySphere.not_isMaxOn_auxPhi_of_radius_pos`,
  `LargestEmptySphere.not_bddAbove_auxPhi_of_unconstrained_radius`

## Source correspondence

* `Largest_Empty_Sphere_Problem_4.tex`:
  - Section 3 (`Problem Statement`, lines 128--135) and Section 3.1 (`Mathematical Formulation`,
    lines 136--156): `clearanceRadius`, `auxPhi`, `IsFeasibleEmptySphere`,
    `IsLargestEmptySphere`, `exists_isLargestEmptySphere_of_isCompact`,
    `exists_isLargestEmptySphere_convexHull`, `exists_isLargestEmptySphere_convexHull_finThree`,
    `center_mem_convexHull_contactSites_of_isLargestEmptySphere`,
    `two_le_card_contactSites_of_isLargestEmptySphere_of_pos`,
    `exists_isDelaunayPair_of_isLargestEmptySphere`,
    `not_bddAbove_radius_unconstrained`.
  - Section 3.1 (line 153) versus Section 4.1.1 (lines 217--225):
    `not_isMaxOn_auxPhi_of_radius_pos`, `not_bddAbove_auxPhi_of_unconstrained_radius`.
-/

@[expose] public section

namespace Papers.arxiv_2401_07593

namespace LargestEmptySphere

open Filter Set
open scoped Topology

/-! ### Section 1: Clearance Radius and Auxiliary Function -/

section ClearanceAndPhi

variable {X : Type*} [PseudoMetricSpace X]

/-- The clearance radius $\min_{p \in P} d(c, p)$ from a point $c$ to a nonempty finite point
cloud $P$. -/
noncomputable def clearanceRadius (P : Finset X) (hP : P.Nonempty) (c : X) : ℝ :=
  P.inf' hP (fun p ↦ dist c p)

/-- Definitional equality for `clearanceRadius`. -/
lemma clearanceRadius_def (P : Finset X) (hP : P.Nonempty) (c : X) :
    clearanceRadius P hP c = P.inf' hP (fun p ↦ dist c p) :=
  rfl

/-- Lower-bound characterization of `clearanceRadius`. -/
@[simp, grind =]
lemma le_clearanceRadius_iff {P : Finset X} (hP : P.Nonempty) {c : X} {r : ℝ} :
    r ≤ clearanceRadius P hP c ↔ ∀ p ∈ P, r ≤ dist c p :=
  Finset.le_inf'_iff hP (fun p ↦ dist c p)

/-- Strict upper-bound characterization of `clearanceRadius`. -/
lemma clearanceRadius_lt_iff {P : Finset X} (hP : P.Nonempty) {c : X} {r : ℝ} :
    clearanceRadius P hP c < r ↔ ∃ p ∈ P, dist c p < r :=
  Finset.inf'_lt_iff hP

/-- For a nonempty finite point cloud `P`, `clearanceRadius P hP c` equals `Metric.infDist c P`. -/
theorem clearanceRadius_eq_infDist (P : Finset X) (hP : P.Nonempty) (c : X) :
    clearanceRadius P hP c = Metric.infDist c (P : Set X) := by
  refine le_antisymm ((Metric.le_infDist hP).mpr fun p hp ↦ ?_) ?_
  · exact Finset.inf'_le (fun q ↦ dist c q) (Finset.mem_coe.mp hp)
  · exact (Finset.le_inf'_iff hP (fun q ↦ dist c q)).mpr fun p hp ↦
      Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr hp)

/-- The clearance radius is always nonnegative. -/
theorem clearanceRadius_nonneg (P : Finset X) (hP : P.Nonempty) (c : X) :
    0 ≤ clearanceRadius P hP c :=
  (le_clearanceRadius_iff hP).mpr fun _ _ ↦ dist_nonneg

/-- The clearance radius function is `1`-Lipschitz. -/
theorem lipschitzWith_clearanceRadius (P : Finset X) (hP : P.Nonempty) :
    LipschitzWith 1 (clearanceRadius P hP) := by
  have heq : clearanceRadius P hP = fun x ↦ Metric.infDist x (P : Set X) :=
    funext (clearanceRadius_eq_infDist P hP)
  rw [heq]
  exact Metric.lipschitz_infDist_pt (P : Set X)

/-- The clearance radius function is continuous. -/
theorem continuous_clearanceRadius (P : Finset X) (hP : P.Nonempty) :
    Continuous (clearanceRadius P hP) :=
  (lipschitzWith_clearanceRadius P hP).continuous

/-- The ball centered at `c` of radius `clearanceRadius P hP c` is empty of sites in `P`. -/
theorem isEmptyCircle_clearanceRadius (P : Finset X) (hP : P.Nonempty) (c : X) :
    EuclideanGeometry.IsEmptyCircle P c (clearanceRadius P hP c) :=
  EuclideanGeometry.isEmptyCircle_iff.mpr fun _ hp ↦ Finset.inf'_le (fun q ↦ dist c q) hp

/-- A sphere centered at `c` of radius `r` is empty of sites in `P` if and only if
`r ≤ clearanceRadius P hP c`. -/
theorem isEmptyCircle_iff_le_clearanceRadius (P : Finset X) (hP : P.Nonempty) (c : X) (r : ℝ) :
    EuclideanGeometry.IsEmptyCircle P c r ↔ r ≤ clearanceRadius P hP c := by
  rw [EuclideanGeometry.isEmptyCircle_iff, le_clearanceRadius_iff hP]

/-- Every center `c` admits at least one contact site in `P` at distance
`clearanceRadius P hP c`. -/
theorem contactSites_clearanceRadius_nonempty (P : Finset X) (hP : P.Nonempty) (c : X) :
    (EuclideanGeometry.contactSites P c (clearanceRadius P hP c)).Nonempty := by
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hP (fun q ↦ dist c q)
  exact ⟨p, EuclideanGeometry.mem_contactSites.mpr ⟨hp, hpeq.symm⟩⟩

/-- The contact sites at `clearanceRadius P hP c` coincide with `Metric.metricProjSet P c`. -/
theorem mem_contactSites_clearanceRadius_iff_metricProjSet (P : Finset X) (hP : P.Nonempty)
    (c p : X) :
    p ∈ EuclideanGeometry.contactSites P c (clearanceRadius P hP c) ↔
      p ∈ Metric.metricProjSet (P : Set X) c := by
  rw [EuclideanGeometry.mem_contactSites, Metric.mem_metricProjSet_iff_dist_eq_infDist,
    Finset.mem_coe, clearanceRadius_eq_infDist]

/-- Any contact site of an empty sphere belongs to `Metric.metricProjSet P c` and puts `c` in its
closed Voronoi cell. -/
theorem mem_voronoiCell_of_mem_contactSites {P : Finset X} {c p : X} {r : ℝ}
    (hEmpty : EuclideanGeometry.IsEmptyCircle P c r)
    (hp : p ∈ EuclideanGeometry.contactSites P c r) :
    c ∈ Metric.voronoiCell (P : Set X) p := by
  rw [EuclideanGeometry.mem_contactSites] at hp
  rw [Metric.mem_voronoiCell_iff]
  intro q hq
  rw [hp.2]
  exact EuclideanGeometry.isEmptyCircle_iff.mp hEmpty q (Finset.mem_coe.mp hq)

/-- Any contact site at `clearanceRadius P hP c` has `c` in its closed Voronoi cell. -/
theorem mem_voronoiCell_of_mem_contactSites_clearanceRadius {P : Finset X} (hP : P.Nonempty)
    {c p : X} (hp : p ∈ EuclideanGeometry.contactSites P c (clearanceRadius P hP c)) :
    c ∈ Metric.voronoiCell (P : Set X) p :=
  mem_voronoiCell_of_mem_contactSites (isEmptyCircle_clearanceRadius P hP c) hp

/-- Two distinct contact sites at `clearanceRadius P hP c` form a Delaunay pair of `P`. -/
theorem isDelaunayPair_of_mem_contactSites_clearanceRadius {P : Finset X} (hP : P.Nonempty)
    {c p₁ p₂ : X}
    (hp₁ : p₁ ∈ EuclideanGeometry.contactSites P c (clearanceRadius P hP c))
    (hp₂ : p₂ ∈ EuclideanGeometry.contactSites P c (clearanceRadius P hP c))
    (hne : p₁ ≠ p₂) :
    Metric.IsDelaunayPair (P : Set X) p₁ p₂ :=
  Metric.isDelaunayPair_iff.mpr
    ⟨Finset.mem_coe.mpr (EuclideanGeometry.contactSites_subset P _ _ hp₁),
      Finset.mem_coe.mpr (EuclideanGeometry.contactSites_subset P _ _ hp₂),
      hne,
      ⟨c, mem_voronoiCell_of_mem_contactSites_clearanceRadius hP hp₁,
        mem_voronoiCell_of_mem_contactSites_clearanceRadius hP hp₂⟩⟩

/-- If an empty sphere centered at `c` of radius `r` touches at least two distinct sites of `P`,
then `c` belongs to the medial axis core `Metric.medialAxisCore P`. -/
theorem mem_medialAxisCore_of_two_contactSites {P : Finset X} {c : X} {r : ℝ}
    (hEmpty : EuclideanGeometry.IsEmptyCircle P c r) {p₁ p₂ : X}
    (hp₁ : p₁ ∈ EuclideanGeometry.contactSites P c r)
    (hp₂ : p₂ ∈ EuclideanGeometry.contactSites P c r) (hne : p₁ ≠ p₂) :
    c ∈ Metric.medialAxisCore (P : Set X) := by
  have hmem : ∀ p ∈ EuclideanGeometry.contactSites P c r,
      p ∈ Metric.metricProjSet (P : Set X) c := by
    intro p hp
    rw [EuclideanGeometry.mem_contactSites] at hp
    exact Metric.mem_metricProjSet_iff.mpr
      ⟨Finset.mem_coe.mpr hp.1, fun q hq ↦ by
        rw [hp.2]; exact EuclideanGeometry.isEmptyCircle_iff.mp hEmpty q (Finset.mem_coe.mp hq)⟩
  exact Metric.mem_medialAxisCore_iff.mpr ⟨p₁, hmem p₁ hp₁, p₂, hmem p₂ hp₂, hne⟩

/-- Two distinct contact sites at `clearanceRadius P hP c` place `c` in
`Metric.medialAxisCore P`. -/
theorem mem_medialAxisCore_of_two_contactSites_clearanceRadius {P : Finset X} (hP : P.Nonempty)
    {c p₁ p₂ : X}
    (hp₁ : p₁ ∈ EuclideanGeometry.contactSites P c (clearanceRadius P hP c))
    (hp₂ : p₂ ∈ EuclideanGeometry.contactSites P c (clearanceRadius P hP c))
    (hne : p₁ ≠ p₂) :
    c ∈ Metric.medialAxisCore (P : Set X) :=
  mem_medialAxisCore_of_two_contactSites (isEmptyCircle_clearanceRadius P hP c) hp₁ hp₂ hne

/-- The auxiliary clearance-margin function
$\phi(c, r) = \min_{p \in P} d(c, p) - r = \mathrm{clearanceRadius}(P, c) - r$. -/
noncomputable def auxPhi (P : Finset X) (hP : P.Nonempty) (c : X) (r : ℝ) : ℝ :=
  clearanceRadius P hP c - r

/-- Definitional equality for `auxPhi`. -/
lemma auxPhi_def (P : Finset X) (hP : P.Nonempty) (c : X) (r : ℝ) :
    auxPhi P hP c r = clearanceRadius P hP c - r :=
  rfl

/-- At radius `0`, `auxPhi P hP c 0` equals `clearanceRadius P hP c`. -/
@[simp, grind =]
lemma auxPhi_zero (P : Finset X) (hP : P.Nonempty) (c : X) :
    auxPhi P hP c 0 = clearanceRadius P hP c :=
  sub_zero _

/-- Nonnegativity of `auxPhi P hP c r` expressed as a universal distance lower bound. -/
@[simp, grind =]
lemma auxPhi_nonneg_iff {P : Finset X} (hP : P.Nonempty) {c : X} {r : ℝ} :
    0 ≤ auxPhi P hP c r ↔ ∀ p ∈ P, r ≤ dist c p := by
  rw [auxPhi_def, sub_nonneg, le_clearanceRadius_iff hP]

/-- Nonnegativity of `auxPhi P hP c r` is equivalent to `EuclideanGeometry.IsEmptyCircle P c r`. -/
theorem auxPhi_nonneg_iff_isEmptyCircle (P : Finset X) (hP : P.Nonempty) (c : X) (r : ℝ) :
    0 ≤ auxPhi P hP c r ↔ EuclideanGeometry.IsEmptyCircle P c r := by
  rw [auxPhi_nonneg_iff hP, EuclideanGeometry.isEmptyCircle_iff]

/-- Nonnegativity of `auxPhi P hP c r` is equivalent to disjointness of the open ball
`Metric.ball c r` from `P`. -/
theorem auxPhi_nonneg_iff_disjoint_ball (P : Finset X) (hP : P.Nonempty) (c : X) (r : ℝ) :
    0 ≤ auxPhi P hP c r ↔ Disjoint (Metric.ball c r) (P : Set X) := by
  rw [auxPhi_nonneg_iff hP, Set.disjoint_left]
  refine ⟨fun h p hp hpP ↦ ?_, fun h p hpP ↦ ?_⟩
  · rw [Metric.mem_ball, dist_comm] at hp
    exact not_le_of_gt hp (h p (Finset.mem_coe.mp hpP))
  · by_contra! hlt
    exact h (by rwa [Metric.mem_ball, dist_comm]) (Finset.mem_coe.mpr hpP)

/-- Vanishing of `auxPhi P hP c r` holds if and only if `r = clearanceRadius P hP c`. -/
@[simp, grind =]
theorem auxPhi_eq_zero_iff (P : Finset X) (hP : P.Nonempty) (c : X) (r : ℝ) :
    auxPhi P hP c r = 0 ↔ r = clearanceRadius P hP c := by
  rw [auxPhi_def, sub_eq_zero, eq_comm]

/-- Whenever `auxPhi P hP c r = 0`, the sphere centered at `c` of radius `r` touches at least one
site in `P`. -/
theorem contactSites_nonempty_of_auxPhi_eq_zero {P : Finset X} (hP : P.Nonempty) {c : X} {r : ℝ}
    (hphi : auxPhi P hP c r = 0) :
    (EuclideanGeometry.contactSites P c r).Nonempty := by
  rw [(auxPhi_eq_zero_iff P hP c r).mp hphi]
  exact contactSites_clearanceRadius_nonempty P hP c

end ClearanceAndPhi

section NormedPhi

/-- In a real seminormed additive commutative group, `0 ≤ auxPhi P hP c r` holds if and only if
`r ≤ ‖c - p‖` for every `p ∈ P`. -/
theorem auxPhi_nonneg_iff_norm {E : Type*} [SeminormedAddCommGroup E] (P : Finset E)
    (hP : P.Nonempty) (c : E) (r : ℝ) :
    0 ≤ auxPhi P hP c r ↔ ∀ p ∈ P, r ≤ ‖c - p‖ := by
  simp only [auxPhi_nonneg_iff hP, dist_eq_norm]

end NormedPhi

/-! ### Section 2: Feasible and Largest Empty Spheres -/

section FeasibleAndLargest

variable {X : Type*} [MetricSpace X]

/-- A sphere `s` is feasible for the Largest Empty Sphere Problem on domain `Ω` and site cloud `P`
when `s.center ∈ Ω`, `0 ≤ s.radius`, and no site of `P` lies strictly inside `s`. -/
def IsFeasibleEmptySphere (P : Finset X) (Ω : Set X) (s : EuclideanGeometry.Sphere X) : Prop :=
  s.center ∈ Ω ∧ 0 ≤ s.radius ∧ EuclideanGeometry.IsEmptyCircle P s.center s.radius

/-- Definitional equality for `IsFeasibleEmptySphere`. -/
lemma isFeasibleEmptySphere_def (P : Finset X) (Ω : Set X) (s : EuclideanGeometry.Sphere X) :
    IsFeasibleEmptySphere P Ω s =
      (s.center ∈ Ω ∧ 0 ≤ s.radius ∧ EuclideanGeometry.IsEmptyCircle P s.center s.radius) :=
  rfl

/-- Unfolding equivalence for `IsFeasibleEmptySphere`. -/
@[simp, grind =]
lemma isFeasibleEmptySphere_iff {P : Finset X} {Ω : Set X} {s : EuclideanGeometry.Sphere X} :
    IsFeasibleEmptySphere P Ω s ↔
      s.center ∈ Ω ∧ 0 ≤ s.radius ∧ EuclideanGeometry.IsEmptyCircle P s.center s.radius :=
  Iff.rfl

/-- Characterization of `IsFeasibleEmptySphere` via nonnegativity of `auxPhi`. -/
theorem isFeasibleEmptySphere_iff_auxPhi {P : Finset X} (hP : P.Nonempty) (Ω : Set X)
    (s : EuclideanGeometry.Sphere X) :
    IsFeasibleEmptySphere P Ω s ↔
      s.center ∈ Ω ∧ 0 ≤ s.radius ∧ 0 ≤ auxPhi P hP s.center s.radius := by
  rw [isFeasibleEmptySphere_iff, auxPhi_nonneg_iff_isEmptyCircle]

/-- A sphere `s` is a largest empty sphere for `P` within `Ω` if it is feasible and has maximum
radius among all feasible empty spheres. -/
def IsLargestEmptySphere (P : Finset X) (Ω : Set X) (s : EuclideanGeometry.Sphere X) : Prop :=
  IsFeasibleEmptySphere P Ω s ∧
    ∀ s' : EuclideanGeometry.Sphere X, IsFeasibleEmptySphere P Ω s' → s'.radius ≤ s.radius

/-- Definitional equality for `IsLargestEmptySphere`. -/
lemma isLargestEmptySphere_def (P : Finset X) (Ω : Set X) (s : EuclideanGeometry.Sphere X) :
    IsLargestEmptySphere P Ω s =
      (IsFeasibleEmptySphere P Ω s ∧
        ∀ s' : EuclideanGeometry.Sphere X, IsFeasibleEmptySphere P Ω s' → s'.radius ≤ s.radius) :=
  rfl

/-- Unfolding equivalence for `IsLargestEmptySphere`. -/
@[simp, grind =]
lemma isLargestEmptySphere_iff {P : Finset X} {Ω : Set X} {s : EuclideanGeometry.Sphere X} :
    IsLargestEmptySphere P Ω s ↔
      IsFeasibleEmptySphere P Ω s ∧
        ∀ s' : EuclideanGeometry.Sphere X, IsFeasibleEmptySphere P Ω s' → s'.radius ≤ s.radius :=
  Iff.rfl

/-- A largest empty sphere cannot exist for an empty site cloud `P`. -/
lemma IsLargestEmptySphere.nonempty_sites {P : Finset X} {Ω : Set X}
    {s : EuclideanGeometry.Sphere X} (hs : IsLargestEmptySphere P Ω s) : P.Nonempty := by
  by_contra hP
  rw [Finset.not_nonempty_iff_eq_empty] at hP
  subst hP
  let s' : EuclideanGeometry.Sphere X := ⟨s.center, s.radius + 1⟩
  have hs' : IsFeasibleEmptySphere ∅ Ω s' :=
    ⟨hs.1.1, by linarith [hs.1.2.1], EuclideanGeometry.isEmptyCircle_empty _ _⟩
  linarith [hs.2 s' hs']

/-- Every largest empty sphere attains the clearance radius at its center. -/
theorem IsLargestEmptySphere.radius_eq_clearanceRadius {P : Finset X} (hP : P.Nonempty)
    {Ω : Set X} {s : EuclideanGeometry.Sphere X} (hs : IsLargestEmptySphere P Ω s) :
    s.radius = clearanceRadius P hP s.center := by
  refine le_antisymm ((isEmptyCircle_iff_le_clearanceRadius P hP _ _).mp hs.1.2.2) ?_
  let s' : EuclideanGeometry.Sphere X := ⟨s.center, clearanceRadius P hP s.center⟩
  have hs' : IsFeasibleEmptySphere P Ω s' :=
    ⟨hs.1.1, clearanceRadius_nonneg P hP s.center, isEmptyCircle_clearanceRadius P hP s.center⟩
  exact hs.2 s' hs'

/-- Every largest empty sphere satisfies `auxPhi P hP s.center s.radius = 0`. -/
theorem IsLargestEmptySphere.auxPhi_eq_zero {P : Finset X} (hP : P.Nonempty)
    {Ω : Set X} {s : EuclideanGeometry.Sphere X} (hs : IsLargestEmptySphere P Ω s) :
    auxPhi P hP s.center s.radius = 0 :=
  (auxPhi_eq_zero_iff P hP s.center s.radius).mpr (hs.radius_eq_clearanceRadius hP)

/-- Every largest empty sphere touches at least one site of `P`. -/
theorem IsLargestEmptySphere.contactSites_nonempty {P : Finset X} (hP : P.Nonempty)
    {Ω : Set X} {s : EuclideanGeometry.Sphere X} (hs : IsLargestEmptySphere P Ω s) :
    (EuclideanGeometry.contactSites P s.center s.radius).Nonempty := by
  rw [hs.radius_eq_clearanceRadius hP]
  exact contactSites_clearanceRadius_nonempty P hP s.center

/-- The open ball bounded by a largest empty sphere is disjoint from `P`. -/
theorem IsLargestEmptySphere.disjoint_ball {P : Finset X} {Ω : Set X}
    {s : EuclideanGeometry.Sphere X} (hs : IsLargestEmptySphere P Ω s) :
    Disjoint (Metric.ball s.center s.radius) (P : Set X) := by
  have hP := hs.nonempty_sites
  exact (auxPhi_nonneg_iff_disjoint_ball P hP s.center s.radius).mp
    ((auxPhi_nonneg_iff_isEmptyCircle P hP s.center s.radius).mpr hs.1.2.2)

end FeasibleAndLargest

/-! ### Section 3: Existence and Contact-Hull / Voronoi / Delaunay / Medial-Axis Optimality -/

section ExistenceAndOptimality

/-- On any nonempty compact domain `Ω` and nonempty finite cloud `P`, a largest empty sphere
exists. -/
theorem exists_isLargestEmptySphere_of_isCompact {X : Type*} [MetricSpace X]
    (P : Finset X) (hP : P.Nonempty) (Ω : Set X) (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ s : EuclideanGeometry.Sphere X, IsLargestEmptySphere P Ω s := by
  obtain ⟨c, hcΩ, hc_max⟩ :=
    hΩ_comp.exists_isMaxOn hΩ_ne (continuous_clearanceRadius P hP).continuousOn
  refine ⟨⟨c, clearanceRadius P hP c⟩,
    ⟨hcΩ, clearanceRadius_nonneg P hP c, isEmptyCircle_clearanceRadius P hP c⟩,
    fun s' hs' ↦ ?_⟩
  exact ((isEmptyCircle_iff_le_clearanceRadius P hP s'.center s'.radius).mp hs'.2.2).trans
    (hc_max hs'.1)

/-- In any real normed space, a largest empty sphere exists inside the convex hull of a nonempty
finite point cloud `P`. -/
theorem exists_isLargestEmptySphere_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Finset E) (hP : P.Nonempty) :
    ∃ s : EuclideanGeometry.Sphere E, IsLargestEmptySphere P (convexHull ℝ (P : Set E)) s :=
  exists_isLargestEmptySphere_of_isCompact P hP (convexHull ℝ (P : Set E))
    (P.finite_toSet.isCompact_convexHull ℝ) (hP.to_set.mono (subset_convexHull ℝ (P : Set E)))

/-- In `ℝ³`, a largest empty sphere exists inside the convex hull of any nonempty finite point
cloud `P`. -/
theorem exists_isLargestEmptySphere_convexHull_finThree
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 3)),
      IsLargestEmptySphere P (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) s :=
  exists_isLargestEmptySphere_convexHull P hP

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : 0 < ‖x‖) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne']

private lemma exists_supporting_unit_vector_of_not_mem_interior {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E} (hSne : S.Nonempty) {z : E}
    (hz : z ∉ interior (convexHull ℝ (S : Set E))) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ x ∈ S, inner ℝ (x - z) u ≤ 0 := by
  let K : Set E := convexHull ℝ (S : Set E)
  have hy_ex : ∀ n : ℕ, ∃ y : E, dist y z < 1 / ((n : ℝ) + 1) ∧ y ∉ K := fun n ↦ by
    by_contra hall
    push Not at hall
    exact hz (interior_maximal (fun p hp ↦ hall p (Metric.mem_ball.mp hp))
      Metric.isOpen_ball (Metric.mem_ball_self (by positivity)))
  choose y hy_dist hy_notK using hy_ex
  have hsep : ∀ n : ℕ, ∃ u : E, ‖u‖ = 1 ∧ ∀ x ∈ K, inner ℝ x u < inner ℝ (y n) u := fun n ↦ by
    obtain ⟨f, c, hfK, hfy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (S.finite_toSet.isClosed_convexHull ℝ) (hy_notK n)
    let w : E := (InnerProductSpace.toDual ℝ E).symm f
    have hfw : ∀ p : E, inner ℝ p w = f p := fun p ↦ by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by
      obtain ⟨x₀, hx₀⟩ := hSne
      have h1 := hfK x₀ (subset_convexHull ℝ _ hx₀)
      rw [← hfw x₀, h0, inner_zero_right] at h1
      rw [← hfw (y n), h0, inner_zero_right] at hfy
      linarith
    refine ⟨‖w‖⁻¹ • w, norm_inv_smul_eq_one hw_pos, fun x hx ↦ ?_⟩
    rw [inner_smul_right, inner_smul_right]
    exact mul_lt_mul_of_pos_left (by rw [hfw x, hfw (y n)]; exact (hfK x hx).trans hfy)
      (inv_pos.mpr hw_pos)
  choose u hu_norm hu_lt using hsep
  obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (fun n ↦ by rw [Metric.mem_sphere, dist_zero_right]; exact hu_norm n)
  have hy_lim : Filter.Tendsto y Filter.atTop (nhds z) := Metric.tendsto_atTop.mpr fun ε hε ↦
    let ⟨N, hN⟩ := exists_nat_one_div_lt hε
    ⟨N, fun n hn ↦ (hy_dist n).trans_le ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)⟩
  refine ⟨u₀, by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem, fun x hx ↦ ?_⟩
  have hle : inner ℝ x u₀ ≤ inner ℝ z u₀ :=
    le_of_tendsto_of_tendsto (Filter.Tendsto.inner tendsto_const_nhds hφ_lim)
      (Filter.Tendsto.inner (hy_lim.comp hφ_mono.tendsto_atTop) hφ_lim)
      (Filter.Eventually.of_forall fun n ↦ (hu_lt (φ n) x (subset_convexHull ℝ _ hx)).le)
  rw [inner_sub_left]
  linarith

/-- If a largest empty sphere `s` has center in `interior Ω`, then `s.center` lies in the
interior of the convex hull of its contact sites. -/
theorem center_mem_interior_convexHull_contactSites_of_isLargestEmptySphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Finset E} {Ω : Set E} {s : EuclideanGeometry.Sphere E}
    (hs : IsLargestEmptySphere P Ω s) (hs_int : s.center ∈ interior Ω) :
    s.center ∈
      interior (convexHull ℝ (EuclideanGeometry.contactSites P s.center s.radius : Set E)) := by
  classical
  have hP := hs.nonempty_sites
  have hS_ne := hs.contactSites_nonempty hP
  by_contra hnot_int
  obtain ⟨u, hu_norm, hu_le⟩ := exists_supporting_unit_vector_of_not_mem_interior hS_ne hnot_int
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp isOpen_interior s.center hs_int
  let S : Finset E := EuclideanGeometry.contactSites P s.center s.radius
  let rest : Finset E := P \ S
  have hδ₁_ex : ∃ δ₁ > 0, ∀ x ∈ rest, s.radius + δ₁ ≤ dist s.center x := by
    by_cases hrest : rest.Nonempty
    · refine ⟨rest.inf' hrest (fun x ↦ dist s.center x - s.radius),
        (Finset.lt_inf'_iff _).mpr fun x hx ↦ ?_,
        fun x hx ↦ by linarith [Finset.inf'_le (fun y ↦ dist s.center y - s.radius) hx]⟩
      obtain ⟨hxP, hxnot⟩ := Finset.mem_sdiff.mp hx
      exact sub_pos.mpr (lt_of_le_of_ne (EuclideanGeometry.isEmptyCircle_iff.mp hs.1.2.2 x hxP)
        fun heq ↦ hxnot (EuclideanGeometry.mem_contactSites.mpr ⟨hxP, heq.symm⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest
      exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (Finset.notMem_empty _ (hrest ▸ hx))⟩
  obtain ⟨δ₁, hδ₁, hrest_gap⟩ := hδ₁_ex
  let t : ℝ := min δ₁ δ₂ / 2
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hzt_Ω : s.center + t • u ∈ Ω := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg ht_pos.le]
    dsimp only [t]
    linarith [min_le_right δ₁ δ₂]
  have hR_lt : s.radius < clearanceRadius P hP (s.center + t • u) :=
    (Finset.lt_inf'_iff hP).mpr fun x hx ↦ by
      by_cases hxc : x ∈ S
      · have hdist_sq :
            dist (s.center + t • u) x ^ 2 =
              s.radius ^ 2 - 2 * t * inner ℝ (x - s.center) u + t ^ 2 := by
          rw [dist_eq_norm, show s.center + t • u - x = (s.center - x) + t • u by abel,
            norm_add_sq_real, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg ht_pos.le,
            show ‖s.center - x‖ = s.radius by
              rw [← dist_eq_norm, (EuclideanGeometry.mem_contactSites.mp hxc).2],
            inner_smul_right, show s.center - x = -(x - s.center) by abel, inner_neg_left]
          ring
        have hsq_lt : s.radius ^ 2 < dist (s.center + t • u) x ^ 2 := by
          nlinarith [hu_le x hxc, sq_pos_of_pos ht_pos]
        nlinarith [dist_nonneg (x := s.center + t • u) (y := x), hs.1.2.1]
      · have hgap := hrest_gap x (Finset.mem_sdiff.mpr ⟨hx, hxc⟩)
        have hmove : dist s.center (s.center + t • u) = t := by
          rw [dist_eq_norm, show s.center - (s.center + t • u) = -(t • u) by abel, norm_neg,
            norm_smul, hu_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
        dsimp only [t] at hmove
        linarith [dist_triangle s.center (s.center + t • u) x, min_le_left δ₁ δ₂]
  let s' : EuclideanGeometry.Sphere E := ⟨s.center + t • u, clearanceRadius P hP (s.center + t • u)⟩
  have hs' : IsFeasibleEmptySphere P Ω s' :=
    ⟨hzt_Ω, clearanceRadius_nonneg P hP _, isEmptyCircle_clearanceRadius P hP _⟩
  linarith [hs.2 s' hs']

/-- If a largest empty sphere `s` has center in `interior Ω`, then `s.center` lies in the convex
hull of its contact sites. -/
theorem center_mem_convexHull_contactSites_of_isLargestEmptySphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Finset E} {Ω : Set E} {s : EuclideanGeometry.Sphere E}
    (hs : IsLargestEmptySphere P Ω s) (hs_int : s.center ∈ interior Ω) :
    s.center ∈ convexHull ℝ (EuclideanGeometry.contactSites P s.center s.radius : Set E) :=
  interior_subset (center_mem_interior_convexHull_contactSites_of_isLargestEmptySphere hs hs_int)

/-- Three-dimensional specialization of
`center_mem_convexHull_contactSites_of_isLargestEmptySphere` in `ℝ³`. -/
theorem center_mem_convexHull_contactSites_finThree
    {P : Finset (EuclideanSpace ℝ (Fin 3))} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 3))}
    (hs : IsLargestEmptySphere P Ω s) (hs_int : s.center ∈ interior Ω) :
    s.center ∈ convexHull ℝ (EuclideanGeometry.contactSites P s.center s.radius :
      Set (EuclideanSpace ℝ (Fin 3))) :=
  center_mem_convexHull_contactSites_of_isLargestEmptySphere hs hs_int

/-- Any positive-radius largest empty sphere centered in `interior Ω` touches at least two
distinct sites of `P`. -/
theorem two_le_card_contactSites_of_isLargestEmptySphere_of_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Finset E} {Ω : Set E} {s : EuclideanGeometry.Sphere E}
    (hs : IsLargestEmptySphere P Ω s) (hs_int : s.center ∈ interior Ω)
    (hr_pos : 0 < s.radius) :
    2 ≤ (EuclideanGeometry.contactSites P s.center s.radius).card := by
  have hP := hs.nonempty_sites
  have hne := hs.contactSites_nonempty hP
  have hpos : 0 < (EuclideanGeometry.contactSites P s.center s.radius).card :=
    Finset.card_pos.mpr hne
  by_contra! hlt
  have hcard1 : (EuclideanGeometry.contactSites P s.center s.radius).card = 1 := by omega
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hmem := center_mem_convexHull_contactSites_of_isLargestEmptySphere hs hs_int
  rw [hp_eq, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hmem
  have hp_mem : p ∈ EuclideanGeometry.contactSites P s.center s.radius := by
    rw [hp_eq]; exact Finset.mem_singleton_self p
  have hdist := (EuclideanGeometry.mem_contactSites.mp hp_mem).2
  rw [hmem, dist_self] at hdist
  linarith

/-- Any positive-radius largest empty sphere centered in `interior Ω` yields two distinct
contact sites forming a Delaunay pair whose shared Voronoi boundary and medial axis core contain
`s.center`. -/
theorem exists_isDelaunayPair_of_isLargestEmptySphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Finset E} {Ω : Set E} {s : EuclideanGeometry.Sphere E}
    (hs : IsLargestEmptySphere P Ω s) (hs_int : s.center ∈ interior Ω)
    (hr_pos : 0 < s.radius) :
    ∃ p₁ ∈ EuclideanGeometry.contactSites P s.center s.radius,
      ∃ p₂ ∈ EuclideanGeometry.contactSites P s.center s.radius,
        p₁ ≠ p₂ ∧
        s.center ∈ Metric.voronoiCell (P : Set E) p₁ ∩ Metric.voronoiCell (P : Set E) p₂ ∧
        Metric.IsDelaunayPair (P : Set E) p₁ p₂ ∧
        s.center ∈ Metric.medialAxisCore (P : Set E) := by
  have hcard := two_le_card_contactSites_of_isLargestEmptySphere_of_pos hs hs_int hr_pos
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega :
    1 < (EuclideanGeometry.contactSites P s.center s.radius).card)
  have hP := hs.nonempty_sites
  have hr_eq := hs.radius_eq_clearanceRadius hP
  have hp₁' : p₁ ∈ EuclideanGeometry.contactSites P s.center (clearanceRadius P hP s.center) :=
    hr_eq ▸ hp₁
  have hp₂' : p₂ ∈ EuclideanGeometry.contactSites P s.center (clearanceRadius P hP s.center) :=
    hr_eq ▸ hp₂
  exact ⟨p₁, hp₁, p₂, hp₂, hne,
    ⟨mem_voronoiCell_of_mem_contactSites_clearanceRadius hP hp₁',
      mem_voronoiCell_of_mem_contactSites_clearanceRadius hP hp₂'⟩,
    isDelaunayPair_of_mem_contactSites_clearanceRadius hP hp₁' hp₂' hne,
    mem_medialAxisCore_of_two_contactSites hs.1.2.2 hp₁ hp₂ hne⟩

/-- Three-dimensional specialization of `exists_isDelaunayPair_of_isLargestEmptySphere` in
`ℝ³`. -/
theorem exists_isDelaunayPair_of_isLargestEmptySphere_finThree
    {P : Finset (EuclideanSpace ℝ (Fin 3))} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 3))}
    (hs : IsLargestEmptySphere P Ω s) (hs_int : s.center ∈ interior Ω)
    (hr_pos : 0 < s.radius) :
    ∃ p₁ ∈ EuclideanGeometry.contactSites P s.center s.radius,
      ∃ p₂ ∈ EuclideanGeometry.contactSites P s.center s.radius,
        p₁ ≠ p₂ ∧
        s.center ∈ Metric.voronoiCell (P : Set (EuclideanSpace ℝ (Fin 3))) p₁ ∩
          Metric.voronoiCell (P : Set (EuclideanSpace ℝ (Fin 3))) p₂ ∧
        Metric.IsDelaunayPair (P : Set (EuclideanSpace ℝ (Fin 3))) p₁ p₂ ∧
        s.center ∈ Metric.medialAxisCore (P : Set (EuclideanSpace ℝ (Fin 3))) :=
  exists_isDelaunayPair_of_isLargestEmptySphere hs hs_int hr_pos

end ExistenceAndOptimality

/-! ### Section 4: Necessity of Cavity Constraint and Section 3.1 Objective Analysis -/

section NecessityAndObjectiveAnalysis

/-- Without a bounded domain constraint on the sphere center, empty spheres in any nontrivial real
normed space have arbitrarily large radii. -/
theorem not_bddAbove_radius_unconstrained {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (P : Finset E) (R : ℝ) :
    ∃ s : EuclideanGeometry.Sphere E,
      0 ≤ s.radius ∧ EuclideanGeometry.IsEmptyCircle P s.center s.radius ∧ R < s.radius := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let M : ℝ := ∑ p ∈ P, ‖p‖
  let r : ℝ := max R 0 + 1
  have hr_pos : 0 < r := by dsimp only [r]; linarith [le_max_right R 0]
  let c : E := ((M + r) / ‖v‖) • v
  refine ⟨⟨c, r⟩, hr_pos.le, EuclideanGeometry.isEmptyCircle_iff.mpr fun p hp ↦ ?_,
    by dsimp only [r]; linarith [le_max_left R 0]⟩
  have hc_norm : ‖c‖ = M + r := by
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  have hp_le : ‖p‖ ≤ M :=
    Finset.single_le_sum (f := fun q ↦ ‖q‖) (fun _ _ ↦ norm_nonneg _) hp
  have htri : ‖c‖ - ‖p‖ ≤ dist c p := by
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le c p]
  linarith

/-- Maximizing `auxPhi P hP c r` over `(c, r)` with `c ∈ Ω`, `0 ≤ r`, and `0 ≤ auxPhi P hP c r`
never attains its maximum at a positive-radius sphere `s` (contradicting the Section 3.1 line 153
objective expression when `r > 0`). -/
theorem not_isMaxOn_auxPhi_of_radius_pos {X : Type*} [MetricSpace X]
    {P : Finset X} (hP : P.Nonempty) {Ω : Set X} {s : EuclideanGeometry.Sphere X}
    (hs : IsFeasibleEmptySphere P Ω s) (hr : 0 < s.radius) :
    ¬ IsMaxOn (fun cr : X × ℝ ↦ auxPhi P hP cr.1 cr.2)
      {cr : X × ℝ | cr.1 ∈ Ω ∧ 0 ≤ cr.2 ∧ 0 ≤ auxPhi P hP cr.1 cr.2}
      (s.center, s.radius) := by
  intro hmax
  have hzero_mem : (s.center, (0 : ℝ)) ∈
      {cr : X × ℝ | cr.1 ∈ Ω ∧ 0 ≤ cr.2 ∧ 0 ≤ auxPhi P hP cr.1 cr.2} := by
    refine ⟨hs.1, le_rfl, ?_⟩
    rw [auxPhi_zero]
    exact clearanceRadius_nonneg P hP s.center
  have hle := hmax hzero_mem
  change auxPhi P hP s.center 0 ≤ auxPhi P hP s.center s.radius at hle
  rw [auxPhi_zero, auxPhi_def] at hle
  linarith

/-- If `r` is not constrained below by `0 ≤ r`, then `auxPhi P hP c r` subject only to
`0 ≤ auxPhi P hP c r` is not bounded above as `r → -∞`. -/
theorem not_bddAbove_auxPhi_of_unconstrained_radius {X : Type*} [PseudoMetricSpace X]
    (P : Finset X) (hP : P.Nonempty) (c : X) :
    ¬ BddAbove (auxPhi P hP c '' {r : ℝ | 0 ≤ auxPhi P hP c r}) := by
  rintro ⟨M, hM⟩
  let r : ℝ := clearanceRadius P hP c - (max M 0 + 1)
  have hphi_eq : auxPhi P hP c r = max M 0 + 1 := by
    rw [auxPhi_def]
    dsimp only [r]
    ring
  have hr_mem : r ∈ {r : ℝ | 0 ≤ auxPhi P hP c r} := by
    change 0 ≤ auxPhi P hP c r
    rw [hphi_eq]
    linarith [le_max_right M 0]
  have hle : auxPhi P hP c r ≤ M := hM ⟨r, hr_mem, rfl⟩
  rw [hphi_eq] at hle
  linarith [le_max_left M 0]

end NecessityAndObjectiveAnalysis

end LargestEmptySphere

end Papers.arxiv_2401_07593
