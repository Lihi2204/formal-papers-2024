module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agissilaos Athanassoulis, Theodoros
   Katsaounis, Irene Kyza, "Efficient numerical approximations for a non-conservative Nonlinear
   Schrodinger equation appearing in wind-forced ocean waves", arXiv:2401.16835,
   https://arxiv.org/abs/2401.16835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Conforming Cube Meshes, Coordinate-Degree `ℚ^ℓ` Elements, and Unified Partitions

This module extends the finite-element spatial discretization (`main.tex`, Notation, lines 177–192)
from conforming simplicial meshes (`FiniteElement.IsConformingMesh` with total-degree
`ℙ^ℓ` elements) to also support conforming, shape-regular, quasi-uniform $d$-dimensional cube
meshes (`IsConformingCubeMesh` with coordinate-degree `ℚ^ℓ` elements):

1. **Cube geometry (`CubeCell`, `IsConformingCubeMesh`)**: axis-aligned $d$-dimensional closed and
   open cubes `K.closedSet`, `K.openSet`, polyhedral facets `K.face s` (`s : Fin d ⊕ Fin d`),
   volume sum over `mesh`, unique opposite-normal interior-facet involution, and singleton cube
   mesh `isConformingCubeMesh_singleton`.
2. **Coordinate-degree `ℚ^ℓ` polynomial space (`coordPolySubmodule`)**: finite-dimensionality,
   smoothness, and vanishing-on-open-cube rigidity (`eq_zero_of_eq_zero_on_cubeOpenSet`), giving
   `lagrangeCubeSubmodule`, `localCubePolyRep`, `piecewiseCubeGrad`, and `ConformingCubeScalarFE`.
3. **Sobolev embedding (`hasWeakFDerivOn_cubeLagrange`, `cubeScalarFEToW1p`)**: weak Fréchet
   differentiability via polyhedral Gauss–Green integration by parts and interior-facet
   cancellation, plus `H^1_0(Ω)` membership when vanishing on `frontier Ω`.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16835

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Axis-Aligned $d$-Dimensional Cube Cells and Facets -/

section CubeGeometry

/-- Outward unit normals of an axis-aligned $d$-dimensional cube (`Sum.inl i` for the upper
face `x_i = origin_i + side` and `Sum.inr i` for the lower face `x_i = origin_i`). -/
@[expose]
def cubeNormal (d : ℕ) : Fin d ⊕ Fin d → Euc[d]
  | Sum.inl i => EuclideanSpace.single i 1
  | Sum.inr i => -EuclideanSpace.single i 1

@[simp]
theorem cubeNormal_inl {d : ℕ} (i : Fin d) :
    cubeNormal d (Sum.inl i) = EuclideanSpace.single i 1 := rfl

@[simp]
theorem cubeNormal_inr {d : ℕ} (i : Fin d) :
    cubeNormal d (Sum.inr i) = -EuclideanSpace.single i 1 := rfl

theorem norm_cubeNormal (d : ℕ) (s : Fin d ⊕ Fin d) : ‖cubeNormal d s‖ = 1 := by
  cases s with
  | inl i => simp
  | inr i => simp

theorem cubeNormal_injective (d : ℕ) : Function.Injective (cubeNormal d) := by
  intro s₁ s₂ h
  cases s₁ with
  | inl i₁ =>
    cases s₂ with
    | inl i₂ =>
      have hi : (EuclideanSpace.single i₁ (1 : ℝ) : Euc[d]) i₁ =
          (EuclideanSpace.single i₂ (1 : ℝ) : Euc[d]) i₁ := by
        simpa [cubeNormal] using congrArg (fun v : Euc[d] ↦ v i₁) h
      by_cases hij : i₁ = i₂
      · exact congrArg Sum.inl hij
      · simp [hij] at hi
    | inr i₂ =>
      have hi : (EuclideanSpace.single i₁ (1 : ℝ) : Euc[d]) i₁ =
          (-EuclideanSpace.single i₂ (1 : ℝ) : Euc[d]) i₁ := by
        simpa [cubeNormal] using congrArg (fun v : Euc[d] ↦ v i₁) h
      by_cases hij : i₁ = i₂
      · subst hij; simp at hi; linarith
      · simp [hij] at hi
  | inr i₁ =>
    cases s₂ with
    | inl i₂ =>
      have hi : (-EuclideanSpace.single i₁ (1 : ℝ) : Euc[d]) i₁ =
          (EuclideanSpace.single i₂ (1 : ℝ) : Euc[d]) i₁ := by
        simpa [cubeNormal] using congrArg (fun v : Euc[d] ↦ v i₁) h
      by_cases hij : i₁ = i₂
      · subst hij; simp at hi; linarith
      · simp [hij] at hi
    | inr i₂ =>
      have hi : (-EuclideanSpace.single i₁ (1 : ℝ) : Euc[d]) i₁ =
          (-EuclideanSpace.single i₂ (1 : ℝ) : Euc[d]) i₁ := by
        simpa [cubeNormal] using congrArg (fun v : Euc[d] ↦ v i₁) h
      by_cases hij : i₁ = i₂
      · exact congrArg Sum.inr hij
      · simp [hij] at hi

theorem pairwise_ne_cubeNormal (d : ℕ) : Pairwise fun s₁ s₂ ↦ cubeNormal d s₁ ≠ cubeNormal d s₂ :=
  fun _ _ hne heq ↦ hne (cubeNormal_injective d heq)

/-- Axis-aligned $d$-dimensional cube `∏ i, [origin i, origin i + side]` with `0 < side`. -/
@[ext]
structure CubeCell (d : ℕ) where
  /-- Lower-left corner coordinates. -/
  origin : Fin d → ℝ
  /-- Side length of the cube. -/
  side : ℝ
  /-- Strict positivity of the side length. -/
  side_pos : 0 < side

namespace CubeCell

variable {d : ℕ} (K : CubeCell d)

/-- Closed $d$-dimensional cube `∏ i, [origin i, origin i + side]` in `Euc[d]`. -/
@[expose]
def closedSet : Set Euc[d] :=
  {x | ∀ i, K.origin i ≤ x i ∧ x i ≤ K.origin i + K.side}

/-- Open $d$-dimensional cube `∏ i, (origin i, origin i + side)` in `Euc[d]`. -/
@[expose]
def openSet : Set Euc[d] :=
  {x | ∀ i, K.origin i < x i ∧ x i < K.origin i + K.side}

@[simp, grind =]
theorem mem_closedSet_iff {x : Euc[d]} :
    x ∈ K.closedSet ↔ ∀ i, K.origin i ≤ x i ∧ x i ≤ K.origin i + K.side := Iff.rfl

@[simp, grind =]
theorem mem_openSet_iff {x : Euc[d]} :
    x ∈ K.openSet ↔ ∀ i, K.origin i < x i ∧ x i < K.origin i + K.side := Iff.rfl

/-- Polyhedral half-space thresholds representing `K`. -/
@[expose]
def threshold : Fin d ⊕ Fin d → ℝ
  | Sum.inl i => K.origin i + K.side
  | Sum.inr i => -K.origin i

@[simp]
theorem threshold_inl (i : Fin d) : K.threshold (Sum.inl i) = K.origin i + K.side := rfl

@[simp]
theorem threshold_inr (i : Fin d) : K.threshold (Sum.inr i) = -K.origin i := rfl

theorem openSet_eq_openPolyhedron :
    K.openSet = TauCeti.openPolyhedron (cubeNormal d) K.threshold := by
  ext x
  rw [TauCeti.mem_openPolyhedron_iff, Sum.forall]
  simp only [cubeNormal_inl, cubeNormal_inr, threshold_inl, threshold_inr,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    inner_neg_right, neg_lt_neg_iff, mem_openSet_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩,
    fun ⟨hhi, hlo⟩ i ↦ ⟨hlo i, hhi i⟩⟩

theorem closedSet_eq_closedPolyhedron :
    K.closedSet = TauCeti.closedPolyhedron (cubeNormal d) K.threshold := by
  ext x
  rw [TauCeti.mem_closedPolyhedron_iff, Sum.forall]
  simp only [cubeNormal_inl, cubeNormal_inr, threshold_inl, threshold_inr,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    inner_neg_right, neg_le_neg_iff, mem_closedSet_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩,
    fun ⟨hhi, hlo⟩ i ↦ ⟨hlo i, hhi i⟩⟩

theorem isOpen_openSet : IsOpen K.openSet := by
  rw [K.openSet_eq_openPolyhedron]
  exact TauCeti.isOpen_openPolyhedron _ _

theorem isClosed_closedSet : IsClosed K.closedSet := by
  rw [K.closedSet_eq_closedPolyhedron]
  exact TauCeti.isClosed_closedPolyhedron _ _

theorem openSet_subset_closedSet : K.openSet ⊆ K.closedSet :=
  fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

theorem nonempty_openSet : K.openSet.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i ↦ K.origin i + K.side / 2), fun i ↦ ?_⟩
  change K.origin i < K.origin i + K.side / 2 ∧
    K.origin i + K.side / 2 < K.origin i + K.side
  constructor <;> linarith [K.side_pos]

theorem closure_openSet_eq_closedSet : closure K.openSet = K.closedSet := by
  rw [K.openSet_eq_openPolyhedron, K.closedSet_eq_closedPolyhedron]
  exact TauCeti.closure_openPolyhedron_eq_closedPolyhedron
    (K.openSet_eq_openPolyhedron ▸ K.nonempty_openSet)

theorem isBounded_closedSet : Bornology.IsBounded K.closedSet := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Euc[d])]
  let B : ℝ := ∑ i : Fin d, (|K.origin i| + K.side) ^ 2
  refine ⟨Real.sqrt B, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi := hx i
  have habs : |x i| ≤ |K.origin i| + K.side := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (K.origin i), K.side_pos]
    · linarith [le_abs_self (K.origin i)]
  rw [Real.norm_eq_abs, sq_abs]
  exact sq_le_sq.mpr (habs.trans (le_abs_self _))

theorem isBounded_openSet : Bornology.IsBounded K.openSet :=
  K.isBounded_closedSet.subset K.openSet_subset_closedSet

theorem isCompact_closedSet : IsCompact K.closedSet :=
  Metric.isCompact_of_isClosed_isBounded K.isClosed_closedSet K.isBounded_closedSet

theorem interior_closedSet_eq_openSet : interior K.closedSet = K.openSet := by
  refine subset_antisymm (fun x hx ↦ ?_)
    (interior_maximal K.openSet_subset_closedSet K.isOpen_openSet)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  obtain ⟨r, hr_pos, hr_sub⟩ := hx
  intro i
  have h1 : x - (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (half_pos hr_pos),
      show EuclideanSpace.single i (1 : ℝ) = cubeNormal d (Sum.inl i) from rfl,
      norm_cubeNormal, mul_one]
    linarith
  have h2 : x + (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (half_pos hr_pos),
      show EuclideanSpace.single i (1 : ℝ) = cubeNormal d (Sum.inl i) from rfl,
      norm_cubeNormal, mul_one]
    linarith
  have hm1 := (hr_sub h1 i).1
  have hm2 := (hr_sub h2 i).2
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, ↓reduceIte, mul_one] at hm1 hm2
  constructor <;> linarith

theorem frontier_openSet_eq : frontier K.openSet = K.closedSet \ K.openSet := by
  rw [frontier, K.closure_openSet_eq_closedSet, K.isOpen_openSet.interior_eq]

/-- Codimension-one facet `K.face s` (`s : Fin d ⊕ Fin d`). -/
@[expose]
def face (s : Fin d ⊕ Fin d) : Set Euc[d] :=
  TauCeti.polyhedronFacet (cubeNormal d) K.threshold s

theorem measurableSet_face (s : Fin d ⊕ Fin d) : MeasurableSet (K.face s) :=
  TauCeti.measurableSet_polyhedronFacet _ _ _

theorem mem_face_inl_iff {i : Fin d} {x : Euc[d]} :
    x ∈ K.face (Sum.inl i) ↔ x ∈ K.closedSet ∧ x i = K.origin i + K.side := by
  rw [face, TauCeti.mem_polyhedronFacet_iff, ← K.openSet_eq_openPolyhedron,
    K.frontier_openSet_eq]
  simp only [cubeNormal_inl, threshold_inl, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial, Set.mem_sdiff]
  refine ⟨fun ⟨⟨hx, _⟩, hxi⟩ ↦ ⟨hx, hxi⟩, fun ⟨hx, hxi⟩ ↦ ⟨⟨hx, fun hopen ↦ ?_⟩, hxi⟩⟩
  linarith [(hopen i).2]

theorem mem_face_inr_iff {i : Fin d} {x : Euc[d]} :
    x ∈ K.face (Sum.inr i) ↔ x ∈ K.closedSet ∧ x i = K.origin i := by
  rw [face, TauCeti.mem_polyhedronFacet_iff, ← K.openSet_eq_openPolyhedron,
    K.frontier_openSet_eq]
  simp only [cubeNormal_inr, threshold_inr, inner_neg_right,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    neg_inj, Set.mem_sdiff]
  refine ⟨fun ⟨⟨hx, _⟩, hxi⟩ ↦ ⟨hx, hxi⟩, fun ⟨hx, hxi⟩ ↦ ⟨⟨hx, fun hopen ↦ ?_⟩, hxi⟩⟩
  linarith [(hopen i).1]

theorem face_subset_closedSet (s : Fin d ⊕ Fin d) : K.face s ⊆ K.closedSet := by
  cases s with
  | inl i => exact fun _ hx ↦ (K.mem_face_inl_iff.mp hx).1
  | inr i => exact fun _ hx ↦ (K.mem_face_inr_iff.mp hx).1

theorem face_subset_frontier_openSet (s : Fin d ⊕ Fin d) : K.face s ⊆ frontier K.openSet := by
  intro x hx
  rw [face, TauCeti.mem_polyhedronFacet_iff, ← K.openSet_eq_openPolyhedron] at hx
  exact hx.1

theorem frontier_openSet_eq_iUnion_face :
    frontier K.openSet = ⋃ s : Fin d ⊕ Fin d, K.face s := by
  refine subset_antisymm (fun x hx ↦ ?_) (iUnion_subset K.face_subset_frontier_openSet)
  rw [K.frontier_openSet_eq] at hx
  rcases hx with ⟨hx_cl, hx_nopen⟩
  simp only [mem_openSet_iff, not_forall, not_and, not_lt] at hx_nopen
  obtain ⟨i, hi⟩ := hx_nopen
  by_cases hlo : x i ≤ K.origin i
  · exact mem_iUnion.mpr ⟨Sum.inr i, K.mem_face_inr_iff.mpr
      ⟨hx_cl, le_antisymm hlo (hx_cl i).1⟩⟩
  · have hlt : K.origin i < x i := lt_of_not_ge hlo
    exact mem_iUnion.mpr ⟨Sum.inl i, K.mem_face_inl_iff.mpr
      ⟨hx_cl, le_antisymm (hx_cl i).2 (hi hlt)⟩⟩

private lemma volume_coord_eq_const (i : Fin d) (c : ℝ) :
    volume {x : Euc[d] | x i = c} = 0 := by
  let eTo : (Fin d → ℝ) ≃ᵐ Euc[d] := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmpTo : MeasurePreserving eTo volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hpre : eTo ⁻¹' {x : Euc[d] | x i = c} =
      Set.univ.pi fun j : Fin d ↦ if j = i then {c} else Set.univ := by
    ext z
    simp only [eTo, mem_preimage, mem_ofPred_eq, MeasurableEquiv.toLp_apply, Set.mem_univ_pi]
    exact ⟨fun h j ↦ by split_ifs with hji <;> simp [hji, h], fun h ↦ by simpa using h i⟩
  have hmeas : MeasurableSet {x : Euc[d] | x i = c} :=
    (isClosed_eq (EuclideanSpace.proj i).continuous continuous_const).measurableSet
  rw [← hmpTo.measure_preimage hmeas.nullMeasurableSet, hpre, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem volume_closedSet_sdiff_openSet :
    volume (K.closedSet \ K.openSet) = 0 := by
  have hsub : K.closedSet \ K.openSet ⊆
      ⋃ i : Fin d, ({x : Euc[d] | x i = K.origin i} ∪
        {x : Euc[d] | x i = K.origin i + K.side}) := by
    intro x hx
    rw [← K.frontier_openSet_eq, K.frontier_openSet_eq_iUnion_face, mem_iUnion] at hx
    obtain ⟨s, hs⟩ := hx
    cases s with
    | inl i => exact mem_iUnion.mpr ⟨i, Or.inr (K.mem_face_inl_iff.mp hs).2⟩
    | inr i => exact mem_iUnion.mpr ⟨i, Or.inl (K.mem_face_inr_iff.mp hs).2⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  exact measure_union_null (volume_coord_eq_const i (K.origin i))
    (volume_coord_eq_const i (K.origin i + K.side))

theorem ae_eq_volume_openSet_closedSet :
    (K.openSet : Set Euc[d]) =ᵐ[volume] K.closedSet := by
  refine MeasureTheory.ae_eq_set.mpr ?_
  rw [Set.sdiff_eq_empty.mpr K.openSet_subset_closedSet, measure_empty, eq_comm,
    K.volume_closedSet_sdiff_openSet]
  exact ⟨rfl, rfl⟩

end CubeCell

end CubeGeometry

/-! ### 2. Conforming Cube Meshes and Volume / Surface Decompositions -/

section ConformingCubeMesh

variable {d : ℕ}

/-- Maximum side length `max_{K ∈ mesh} K.side` of a cube mesh (defaulting to `0` on `∅`). -/
@[expose]
def cubeMeshSide (mesh : Finset (CubeCell d)) : ℝ :=
  if h : mesh.Nonempty then mesh.sup' h (fun K ↦ K.side) else 0

/-- Conforming, shape-regular, quasi-uniform $d$-dimensional cube mesh predicate on `Ω ⊆ ℝ^d`. -/
structure IsConformingCubeMesh (Ω : Set Euc[d]) (mesh : Finset (CubeCell d)) (Q : ℝ) : Prop where
  /-- `Ω` is open. -/
  isOpen : IsOpen Ω
  /-- `mesh` is nonempty. -/
  nonempty : mesh.Nonempty
  /-- Quasi-uniformity constant satisfies `1 ≤ Q`. -/
  one_le_Q : 1 ≤ Q
  /-- Closed cubes cover `closure Ω`. -/
  iUnion_closedSet : (⋃ K ∈ mesh, K.closedSet) = closure Ω
  /-- Open cube interiors lie inside `Ω`. -/
  openSet_subset : ∀ {K}, K ∈ mesh → K.openSet ⊆ Ω
  /-- `Ω` is regular open (`interior (closure Ω) = Ω`). -/
  interior_closure : interior (closure Ω) = Ω
  /-- Distinct mesh cubes have disjoint open interiors. -/
  disjoint_openSet : ∀ {K₁}, K₁ ∈ mesh → ∀ {K₂}, K₂ ∈ mesh → K₁ ≠ K₂ →
    Disjoint K₁.openSet K₂.openSet
  /-- Global quasi-uniformity `max_{K ∈ mesh} side(K) ≤ Q * side(K)`. -/
  cubeMeshSide_le_mul_side : ∀ {K}, K ∈ mesh → cubeMeshSide mesh ≤ Q * K.side
  /-- `frontier Ω` is covered by the boundary facets of `mesh`. -/
  frontier_eq : frontier Ω =
    ⋃ K ∈ mesh, ⋃ (s : Fin d ⊕ Fin d) (_ : K.face s ⊆ frontier Ω), K.face s
  /-- Conforming facet dichotomy: boundary facet in `frontier Ω` or shared interior facet in `Ω`
  with an adjacent cube having opposite outward normal. -/
  facet_dichotomy : ∀ {K}, K ∈ mesh → ∀ s : Fin d ⊕ Fin d, K.face s ⊆ frontier Ω ∨
    (∃ K' ∈ mesh, ∃ s' : Fin d ⊕ Fin d,
      K.face s = K'.face s' ∧ cubeNormal d s' = -cubeNormal d s)

/-- Every $d$-dimensional cube `K` forms a `1`-quasi-uniform conforming singleton cube mesh
`{K}` on its open interior `K.openSet`. -/
theorem isConformingCubeMesh_singleton (K : CubeCell d) :
    IsConformingCubeMesh K.openSet {K} 1 where
  isOpen := K.isOpen_openSet
  nonempty := Finset.singleton_nonempty K
  one_le_Q := le_rfl
  iUnion_closedSet := by simp [K.closure_openSet_eq_closedSet]
  openSet_subset := fun {L} hL ↦ by
    simp only [Finset.mem_singleton] at hL; subst hL; exact Subset.rfl
  interior_closure := by rw [K.closure_openSet_eq_closedSet, K.interior_closedSet_eq_openSet]
  disjoint_openSet := fun {K₁} h₁ {K₂} h₂ hne ↦ by
    simp only [Finset.mem_singleton] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hne
  cubeMeshSide_le_mul_side := fun {L} hL ↦ by
    simp only [Finset.mem_singleton] at hL; subst hL
    simp [cubeMeshSide]
  frontier_eq := by
    conv_lhs => rw [K.frontier_openSet_eq_iUnion_face]
    ext x
    simp only [mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, K.face_subset_frontier_openSet s, hs⟩, fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩⟩
  facet_dichotomy := fun {L} hL s ↦ by
    simp only [Finset.mem_singleton] at hL; subst hL
    exact Or.inl (L.face_subset_frontier_openSet s)

namespace IsConformingCubeMesh

variable {Ω : Set Euc[d]} {mesh : Finset (CubeCell d)} {Q : ℝ}

theorem closedSet_subset_closure (h : IsConformingCubeMesh Ω mesh Q) {K : CubeCell d}
    (hK : K ∈ mesh) : K.closedSet ⊆ closure Ω :=
  h.iUnion_closedSet ▸ subset_biUnion_of_mem hK

theorem isCompact_closure (h : IsConformingCubeMesh Ω mesh Q) : IsCompact (closure Ω) := by
  rw [← h.iUnion_closedSet]
  exact mesh.isCompact_biUnion fun K _ ↦ K.isCompact_closedSet

theorem isBounded (h : IsConformingCubeMesh Ω mesh Q) : Bornology.IsBounded Ω :=
  h.isCompact_closure.isBounded.subset subset_closure

theorem volume_frontier_eq_zero (h : IsConformingCubeMesh Ω mesh Q) :
    volume (frontier Ω) = 0 := by
  have hsub : frontier Ω ⊆ ⋃ K ∈ mesh, K.closedSet \ K.openSet := by
    intro x hx
    rw [h.frontier_eq] at hx
    simp only [mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨K, hK, s, _, hs⟩ := hx
    refine ⟨K, hK, K.face_subset_closedSet s hs, fun hopen ↦ ?_⟩
    have hnot : x ∉ interior K.openSet := (K.face_subset_frontier_openSet s hs).2
    rw [K.isOpen_openSet.interior_eq] at hnot
    exact hnot hopen
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff mesh.countable_toSet).mpr fun K _ ↦ ?_
  exact K.volume_closedSet_sdiff_openSet

theorem ae_eq_volume_iUnion_openSet (h : IsConformingCubeMesh Ω mesh Q) :
    Ω =ᵐ[volume] ⋃ K ∈ mesh, K.openSet := by
  refine MeasureTheory.ae_eq_set.mpr ?_
  have h1 : (⋃ K ∈ mesh, K.openSet) \ Ω = ∅ := by
    rw [Set.sdiff_eq_empty]
    exact iUnion₂_subset fun _ hK ↦ h.openSet_subset hK
  have h2 : Ω \ ⋃ K ∈ mesh, K.openSet ⊆ ⋃ K ∈ mesh, K.closedSet \ K.openSet := by
    intro x ⟨hxΩ, hx_not⟩
    have hxcl : x ∈ closure Ω := subset_closure hxΩ
    rw [← h.iUnion_closedSet, mem_iUnion₂] at hxcl
    obtain ⟨K, hK, hxK⟩ := hxcl
    exact mem_iUnion₂.mpr ⟨K, hK, hxK, fun hopen ↦ hx_not (mem_iUnion₂.mpr ⟨K, hK, hopen⟩)⟩
  rw [h1, measure_empty]
  refine ⟨(measure_mono_null h2 ((measure_biUnion_null_iff mesh.countable_toSet).mpr
    fun K _ ↦ K.volume_closedSet_sdiff_openSet)), rfl⟩

theorem setIntegral_eq_sum_openSet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsConformingCubeMesh Ω mesh Q) {g : Euc[d] → F} (hg : IntegrableOn g Ω volume) :
    ∫ x in Ω, g x = ∑ K ∈ mesh, ∫ x in K.openSet, g x := by
  rw [setIntegral_congr_set h.ae_eq_volume_iUnion_openSet]
  have hgU : IntegrableOn g (⋃ K ∈ mesh, K.openSet) volume :=
    hg.congr_set_ae h.ae_eq_volume_iUnion_openSet.symm
  have hdisj : (mesh : Set (CubeCell d)).Pairwise (Function.onFun Disjoint CubeCell.openSet) :=
    fun _ h₁ _ h₂ hne ↦ h.disjoint_openSet h₁ h₂ hne
  exact integral_biUnion_finset mesh (fun K _ ↦ K.isOpen_openSet.measurableSet) hdisj
    fun K hK ↦ hgU.mono_set (subset_biUnion_of_mem hK)

/-- Boundary cube facet index set `{(K, s) ∈ mesh × univ | K.face s ⊆ frontier Ω}`. -/
def boundaryCubeFacets (Ω : Set Euc[d]) (mesh : Finset (CubeCell d)) :
    Finset (CubeCell d × (Fin d ⊕ Fin d)) :=
  @Finset.filter _ (fun p ↦ p.1.face p.2 ⊆ frontier Ω) (Classical.decPred _)
    (mesh ×ˢ Finset.univ)

/-- Interior cube facet index set `{(K, s) ∈ mesh × univ | ¬ K.face s ⊆ frontier Ω}`. -/
def interiorCubeFacets (Ω : Set Euc[d]) (mesh : Finset (CubeCell d)) :
    Finset (CubeCell d × (Fin d ⊕ Fin d)) :=
  @Finset.filter _ (fun p ↦ ¬ p.1.face p.2 ⊆ frontier Ω) (Classical.decPred _)
    (mesh ×ˢ Finset.univ)

@[simp]
theorem mem_boundaryCubeFacets_iff {p : CubeCell d × (Fin d ⊕ Fin d)} :
    p ∈ boundaryCubeFacets Ω mesh ↔ p.1 ∈ mesh ∧ p.1.face p.2 ⊆ frontier Ω := by
  simp [boundaryCubeFacets]

@[simp]
theorem mem_interiorCubeFacets_iff {p : CubeCell d × (Fin d ⊕ Fin d)} :
    p ∈ interiorCubeFacets Ω mesh ↔ p.1 ∈ mesh ∧ ¬ p.1.face p.2 ⊆ frontier Ω := by
  simp [interiorCubeFacets]

theorem sum_cube_facets_eq_boundary_add_interior {M : Type*} [AddCommMonoid M]
    (Ω : Set Euc[d]) (mesh : Finset (CubeCell d))
    (f : CubeCell d × (Fin d ⊕ Fin d) → M) :
    (∑ K ∈ mesh, ∑ s : Fin d ⊕ Fin d, f (K, s)) =
      (∑ p ∈ boundaryCubeFacets Ω mesh, f p) +
        ∑ p ∈ interiorCubeFacets Ω mesh, f p := by
  classical
  have hdisj : Disjoint (boundaryCubeFacets Ω mesh) (interiorCubeFacets Ω mesh) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (mem_interiorCubeFacets_iff.mp hp2).2 (mem_boundaryCubeFacets_iff.mp hp1).2
  have hunion : (boundaryCubeFacets Ω mesh).disjUnion (interiorCubeFacets Ω mesh) hdisj =
      mesh ×ˢ Finset.univ := by
    ext p
    simp only [Finset.mem_disjUnion, mem_boundaryCubeFacets_iff, mem_interiorCubeFacets_iff,
      Finset.mem_product, Finset.mem_univ, and_true]
    tauto
  rw [← Finset.sum_disjUnion hdisj, hunion, Finset.sum_product]

private lemma eq_of_face_eq_and_normal_eq (h : IsConformingCubeMesh Ω mesh Q)
    {K₁ K₂ : CubeCell d} (h₁ : K₁ ∈ mesh) (h₂ : K₂ ∈ mesh) {s : Fin d ⊕ Fin d}
    (hface : K₁.face s = K₂.face s) : K₁ = K₂ := by
  by_contra hne
  have hdisj := h.disjoint_openSet h₁ h₂ hne
  let ε : ℝ := min K₁.side K₂.side / 2
  have hε_pos : 0 < ε := half_pos (lt_min K₁.side_pos K₂.side_pos)
  have hε1 : ε < K₁.side :=
    lt_of_lt_of_le (half_lt_self (lt_min K₁.side_pos K₂.side_pos)) (min_le_left _ _)
  have hε2 : ε < K₂.side :=
    lt_of_lt_of_le (half_lt_self (lt_min K₁.side_pos K₂.side_pos)) (min_le_right _ _)
  cases s with
  | inl i =>
    let x₀ : Euc[d] := WithLp.toLp 2 (fun m ↦
      if m = i then K₁.origin i + K₁.side else K₁.origin m + K₁.side / 2)
    have hx₀1 : x₀ ∈ K₁.face (Sum.inl i) := K₁.mem_face_inl_iff.mpr ⟨fun m ↦ by
      by_cases hmi : m = i
      · subst hmi; simp only [x₀, ↓reduceIte]; constructor <;> linarith [K₁.side_pos]
      · simp only [x₀, hmi, ↓reduceIte]; constructor <;> linarith [K₁.side_pos], by simp [x₀]⟩
    have hx₀2 : x₀ ∈ K₂.face (Sum.inl i) := hface ▸ hx₀1
    have hx₀2_eq := (K₂.mem_face_inl_iff.mp hx₀2).2
    have hm_open2 : ∀ m ≠ i, K₂.origin m < x₀ m ∧ x₀ m < K₂.origin m + K₂.side := by
      intro m hmi
      let y_lo : Euc[d] := WithLp.toLp 2 (fun k ↦
        if k = i then K₁.origin i + K₁.side
        else if k = m then K₁.origin m else K₁.origin k + K₁.side / 2)
      let y_hi : Euc[d] := WithLp.toLp 2 (fun k ↦
        if k = i then K₁.origin i + K₁.side
        else if k = m then K₁.origin m + K₁.side else K₁.origin k + K₁.side / 2)
      have hy_lo2 : y_lo ∈ K₂.face (Sum.inl i) := hface ▸ K₁.mem_face_inl_iff.mpr ⟨fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp only [y_lo, ↓reduceIte]; constructor <;> linarith [K₁.side_pos]
        · by_cases hkm : k = m
          · subst hkm; simp only [y_lo, hki, ↓reduceIte]; constructor <;> linarith [K₁.side_pos]
          · simp only [y_lo, hki, hkm, ↓reduceIte]; constructor <;> linarith [K₁.side_pos],
        by simp [y_lo]⟩
      have hy_hi2 : y_hi ∈ K₂.face (Sum.inl i) := hface ▸ K₁.mem_face_inl_iff.mpr ⟨fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp only [y_hi, ↓reduceIte]; constructor <;> linarith [K₁.side_pos]
        · by_cases hkm : k = m
          · subst hkm; simp only [y_hi, hki, ↓reduceIte]; constructor <;> linarith [K₁.side_pos]
          · simp only [y_hi, hki, hkm, ↓reduceIte]; constructor <;> linarith [K₁.side_pos],
        by simp [y_hi]⟩
      have hlo := (K₂.mem_face_inl_iff.mp hy_lo2).1 m
      have hhi := (K₂.mem_face_inl_iff.mp hy_hi2).1 m
      have hlo' : K₂.origin m ≤ K₁.origin m := by simpa [y_lo, hmi] using hlo.1
      have hhi' : K₁.origin m + K₁.side ≤ K₂.origin m + K₂.side := by
        simpa [y_hi, hmi] using hhi.2
      have hx₀m : x₀ m = K₁.origin m + K₁.side / 2 := by simp [x₀, hmi]
      rw [hx₀m]
      constructor <;> linarith [K₁.side_pos, hlo', hhi']
    let p : Euc[d] := x₀ - ε • EuclideanSpace.single i 1
    have hp1 : p ∈ K₁.openSet := fun m ↦ by
      by_cases hmi : m = i
      · subst hmi
        have hpm : p m = K₁.origin m + K₁.side - ε := by simp [p, x₀]
        rw [hpm]
        constructor <;> linarith
      · have hpm : p m = K₁.origin m + K₁.side / 2 := by simp [p, x₀, hmi]
        rw [hpm]
        constructor <;> linarith [K₁.side_pos]
    have hp2 : p ∈ K₂.openSet := fun m ↦ by
      by_cases hmi : m = i
      · subst hmi
        have hpm : p m = K₂.origin m + K₂.side - ε := by
          simp only [p, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply, ↓reduceIte, mul_one, hx₀2_eq]
        rw [hpm]
        constructor <;> linarith
      · have hpm : p m = x₀ m := by simp [p, hmi]
        rw [hpm]
        exact hm_open2 m hmi
    exact (Set.disjoint_left.mp hdisj) hp1 hp2
  | inr i =>
    let x₀ : Euc[d] := WithLp.toLp 2 (fun m ↦
      if m = i then K₁.origin i else K₁.origin m + K₁.side / 2)
    have hx₀1 : x₀ ∈ K₁.face (Sum.inr i) := K₁.mem_face_inr_iff.mpr ⟨fun m ↦ by
      by_cases hmi : m = i
      · subst hmi; simp only [x₀, ↓reduceIte]; constructor <;> linarith [K₁.side_pos]
      · simp only [x₀, hmi, ↓reduceIte]; constructor <;> linarith [K₁.side_pos], by simp [x₀]⟩
    have hx₀2 : x₀ ∈ K₂.face (Sum.inr i) := hface ▸ hx₀1
    have hx₀2_eq := (K₂.mem_face_inr_iff.mp hx₀2).2
    have hm_open2 : ∀ m ≠ i, K₂.origin m < x₀ m ∧ x₀ m < K₂.origin m + K₂.side := by
      intro m hmi
      let y_lo : Euc[d] := WithLp.toLp 2 (fun k ↦
        if k = i then K₁.origin i
        else if k = m then K₁.origin m else K₁.origin k + K₁.side / 2)
      let y_hi : Euc[d] := WithLp.toLp 2 (fun k ↦
        if k = i then K₁.origin i
        else if k = m then K₁.origin m + K₁.side else K₁.origin k + K₁.side / 2)
      have hy_lo2 : y_lo ∈ K₂.face (Sum.inr i) := hface ▸ K₁.mem_face_inr_iff.mpr ⟨fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp only [y_lo, ↓reduceIte]; constructor <;> linarith [K₁.side_pos]
        · by_cases hkm : k = m
          · subst hkm; simp only [y_lo, hki, ↓reduceIte]; constructor <;> linarith [K₁.side_pos]
          · simp only [y_lo, hki, hkm, ↓reduceIte]; constructor <;> linarith [K₁.side_pos],
        by simp [y_lo]⟩
      have hy_hi2 : y_hi ∈ K₂.face (Sum.inr i) := hface ▸ K₁.mem_face_inr_iff.mpr ⟨fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp only [y_hi, ↓reduceIte]; constructor <;> linarith [K₁.side_pos]
        · by_cases hkm : k = m
          · subst hkm; simp only [y_hi, hki, ↓reduceIte]; constructor <;> linarith [K₁.side_pos]
          · simp only [y_hi, hki, hkm, ↓reduceIte]; constructor <;> linarith [K₁.side_pos],
        by simp [y_hi]⟩
      have hlo := (K₂.mem_face_inr_iff.mp hy_lo2).1 m
      have hhi := (K₂.mem_face_inr_iff.mp hy_hi2).1 m
      have hlo' : K₂.origin m ≤ K₁.origin m := by simpa [y_lo, hmi] using hlo.1
      have hhi' : K₁.origin m + K₁.side ≤ K₂.origin m + K₂.side := by
        simpa [y_hi, hmi] using hhi.2
      have hx₀m : x₀ m = K₁.origin m + K₁.side / 2 := by simp [x₀, hmi]
      rw [hx₀m]
      constructor <;> linarith [K₁.side_pos, hlo', hhi']
    let p : Euc[d] := x₀ + ε • EuclideanSpace.single i 1
    have hp1 : p ∈ K₁.openSet := fun m ↦ by
      by_cases hmi : m = i
      · subst hmi
        have hpm : p m = K₁.origin m + ε := by simp [p, x₀]
        rw [hpm]
        constructor <;> linarith
      · have hpm : p m = K₁.origin m + K₁.side / 2 := by simp [p, x₀, hmi]
        rw [hpm]
        constructor <;> linarith [K₁.side_pos]
    have hp2 : p ∈ K₂.openSet := fun m ↦ by
      by_cases hmi : m = i
      · subst hmi
        have hpm : p m = K₂.origin m + ε := by
          simp only [p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply, ↓reduceIte, mul_one, hx₀2_eq]
        rw [hpm]
        constructor <;> linarith
      · have hpm : p m = x₀ m := by simp [p, hmi]
        rw [hpm]
        exact hm_open2 m hmi
    exact (Set.disjoint_left.mp hdisj) hp1 hp2

theorem existsUnique_interiorPartner (h : IsConformingCubeMesh Ω mesh Q)
    {p : CubeCell d × (Fin d ⊕ Fin d)} (hp : p ∈ interiorCubeFacets Ω mesh) :
    ∃! q : CubeCell d × (Fin d ⊕ Fin d), q ∈ interiorCubeFacets Ω mesh ∧ q ≠ p ∧
      p.1.face p.2 = q.1.face q.2 ∧ cubeNormal d q.2 = -cubeNormal d p.2 := by
  obtain ⟨hK, hnot⟩ := mem_interiorCubeFacets_iff.mp hp
  rcases h.facet_dichotomy hK p.2 with hbd | ⟨K', hK', s', hface, hnorm⟩
  · exact absurd hbd hnot
  · have hq_mem : (K', s') ∈ interiorCubeFacets Ω mesh :=
      mem_interiorCubeFacets_iff.mpr ⟨hK', fun hsub ↦ hnot (hface ▸ hsub)⟩
    have hq_ne : (K', s') ≠ p := by
      intro heq
      have hs : s' = p.2 := congrArg Prod.snd heq
      have hn : cubeNormal d p.2 = 0 := by
        have h1 : cubeNormal d p.2 = -cubeNormal d p.2 := hs ▸ hnorm
        have h2 : (2 : ℝ) • cubeNormal d p.2 = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hnorm1 := norm_cubeNormal d p.2
      rw [hn, norm_zero] at hnorm1
      norm_num at hnorm1
    refine ⟨(K', s'), ⟨hq_mem, hq_ne, hface, hnorm⟩, ?_⟩
    rintro ⟨K₂, s₂⟩ ⟨h2_mem, _, hface2, hnorm2⟩
    have hs2 : s₂ = s' := cubeNormal_injective d (hnorm2.trans hnorm.symm)
    subst hs2
    have hK2 : K₂ = K' := eq_of_face_eq_and_normal_eq h (mem_interiorCubeFacets_iff.mp h2_mem).1 hK'
      (hface2.symm.trans hface)
    subst hK2
    rfl

theorem sum_interiorCubeFacets_inner_normal_eq_zero
    (h : IsConformingCubeMesh Ω mesh Q) {f : Euc[d] → Euc[d]}
    (_ : ContinuousOn f (closure Ω)) :
    ∑ p ∈ interiorCubeFacets Ω mesh,
      ∫ x in p.1.face p.2, ⟪f x, cubeNormal d p.2⟫ ∂μHE[d - 1] = 0 := by
  classical
  let partner : ∀ p ∈ interiorCubeFacets Ω mesh, CubeCell d × (Fin d ⊕ Fin d) :=
    fun p hp ↦ (h.existsUnique_interiorPartner hp).choose
  refine Finset.sum_involution partner ?_ ?_ ?_ ?_
  · intro p hp
    have hspec := (h.existsUnique_interiorPartner hp).choose_spec.1
    have hface : p.1.face p.2 = (partner p hp).1.face (partner p hp).2 := hspec.2.2.1
    have hnorm : cubeNormal d (partner p hp).2 = -cubeNormal d p.2 := hspec.2.2.2
    rw [← hface, hnorm]
    simp_rw [inner_neg_right, integral_neg]
    ring
  · intro p hp _
    exact (h.existsUnique_interiorPartner hp).choose_spec.1.2.1
  · intro p hp
    exact (h.existsUnique_interiorPartner hp).choose_spec.1.1
  · intro p hp
    have hp1 := (h.existsUnique_interiorPartner hp).choose_spec.1
    have hp2 := (h.existsUnique_interiorPartner hp1.1).choose_spec.1
    have huniq := (h.existsUnique_interiorPartner hp1.1).choose_spec.2
    exact (huniq p ⟨hp, hp1.2.1.symm, hp1.2.2.1.symm, by rw [hp1.2.2.2, neg_neg]⟩).symm

end IsConformingCubeMesh

end ConformingCubeMesh

/-! ### 3. Coordinate-Degree `ℚ^ℓ` Spaces on Cube Meshes and Sobolev Embeddings -/

section CubeLagrangeSpaces

variable {d : ℕ}

/-- Multivariate coordinate monomial `x ↦ ∏ i, (x i) ^ (α i)` on `Euc[d]`. -/
@[expose]
def coordMonomialFun (α : Fin d → ℕ) (x : Euc[d]) : ℝ :=
  ∏ i : Fin d, (x i) ^ (α i)

theorem coordMonomialFun_apply (α : Fin d → ℕ) (x : Euc[d]) :
    coordMonomialFun α x = ∏ i : Fin d, (x i) ^ (α i) := rfl

theorem contDiff_coordMonomialFun (α : Fin d → ℕ) : ContDiff ℝ (⊤ : ℕ∞) (coordMonomialFun α) := by
  have hprod : ∀ s : Finset (Fin d),
      ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc[d] ↦ ∏ i ∈ s, (x i) ^ (α i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [contDiff_const]
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (((EuclideanSpace.proj a).contDiff).pow (α a)).mul ih
  exact hprod Finset.univ

/-- Subspace `ℚ^ℓ` of multivariate polynomials on `Euc[d]` of degree at most `ℓ` in each
coordinate variable. -/
@[expose]
def coordPolySubmodule (d ℓ : ℕ) : Submodule ℝ (Euc[d] → ℝ) :=
  Submodule.span ℝ {f | ∃ α : Fin d → ℕ, (∀ i, α i ≤ ℓ) ∧ f = coordMonomialFun α}

theorem coordMonomialFun_mem_coordPolySubmodule {ℓ : ℕ} {α : Fin d → ℕ}
    (hα : ∀ i, α i ≤ ℓ) : coordMonomialFun α ∈ coordPolySubmodule d ℓ :=
  Submodule.subset_span ⟨α, hα, rfl⟩

instance finiteDimensional_coordPolySubmodule (d ℓ : ℕ) :
    FiniteDimensional ℝ (coordPolySubmodule d ℓ) := by
  let S : Set (Fin d → ℕ) := {α | ∀ i, α i ≤ ℓ}
  have hSfin : S.Finite :=
    (Set.Finite.pi fun _ ↦ Set.finite_Iic ℓ).subset fun _ hα i _ ↦ hα i
  have hgen : {f : Euc[d] → ℝ | ∃ α : Fin d → ℕ, (∀ i, α i ≤ ℓ) ∧ f = coordMonomialFun α} =
      coordMonomialFun '' S := by
    ext f; simp [S, eq_comm]
  rw [coordPolySubmodule, hgen]
  exact FiniteDimensional.span_of_finite ℝ (hSfin.image coordMonomialFun)

theorem contDiff_of_mem_coordPolySubmodule {ℓ : ℕ} {q : Euc[d] → ℝ}
    (hq : q ∈ coordPolySubmodule d ℓ) : ContDiff ℝ (⊤ : ℕ∞) q := by
  refine Submodule.span_induction (p := fun f _ ↦ ContDiff ℝ (⊤ : ℕ∞) f) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨α, _, rfl⟩; exact contDiff_coordMonomialFun α
  · exact contDiff_const
  · intro _ _ _ _ hf hg; exact hf.add hg
  · intro c _ _ hf; exact contDiff_const.smul hf

private def coordPolyBoxSubmodule {n : ℕ} (p : Fin n → ℕ) : Submodule ℝ (Euc[n] → ℝ) :=
  Submodule.span ℝ {f | ∃ α : Fin n → ℕ, (∀ i, α i ≤ p i) ∧ f = coordMonomialFun α}

private lemma eq_zero_of_eq_zero_on_openBox_aux :
    ∀ {n : ℕ} {a b : Fin n → ℝ}, (∀ i, a i < b i) → ∀ {p : Fin n → ℕ}
      {q : Euc[n] → ℝ}, q ∈ coordPolyBoxSubmodule p →
      (∀ x : Euc[n], (∀ i, a i < x i ∧ x i < b i) → q x = 0) → q = 0
  | 0, _, _, _, _, q, _, hq0 => by
    ext x; exact hq0 x fun i ↦ Fin.elim0 i
  | n + 1, a, b, hab, p, q, hq, hq0 => by
    let tail : Euc[n + 1] → Euc[n] := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ x i.succ)
    have hdecomp : ∀ {f : Euc[n + 1] → ℝ}, f ∈ coordPolyBoxSubmodule p →
        ∃ c : Fin (p 0 + 1) → (Euc[n] → ℝ),
          (∀ j, c j ∈ coordPolyBoxSubmodule (fun i : Fin n ↦ p i.succ)) ∧
          ∀ x, f x = ∑ j : Fin (p 0 + 1), c j (tail x) * (x 0) ^ j.1 := by
      intro f hf
      refine Submodule.span_induction (p := fun g _ ↦ ∃ c : Fin (p 0 + 1) → (Euc[n] → ℝ),
          (∀ j, c j ∈ coordPolyBoxSubmodule (fun i : Fin n ↦ p i.succ)) ∧
          ∀ x, g x = ∑ j : Fin (p 0 + 1), c j (tail x) * (x 0) ^ j.1) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨α, hα, rfl⟩
        let j0 : Fin (p 0 + 1) := ⟨α 0, Nat.lt_succ_of_le (hα 0)⟩
        refine ⟨fun j ↦ if j = j0 then coordMonomialFun (fun i : Fin n ↦ α i.succ) else 0,
          fun j ↦ by
            dsimp only
            by_cases hj : j = j0
            · simp only [hj, ↓reduceIte]
              exact Submodule.subset_span ⟨fun i : Fin n ↦ α i.succ, fun i ↦ hα i.succ, rfl⟩
            · simp [hj],
          fun x ↦ ?_⟩
        rw [Finset.sum_eq_single j0]
        · simp only [↓reduceIte, coordMonomialFun, Fin.prod_univ_succ, tail, mul_comm, j0]
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · exact ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, fun x ↦ by simp⟩
      · rintro _ _ _ _ ⟨c₁, hc₁, hf₁⟩ ⟨c₂, hc₂, hf₂⟩
        refine ⟨fun j ↦ c₁ j + c₂ j, fun j ↦ Submodule.add_mem _ (hc₁ j) (hc₂ j), fun x ↦ ?_⟩
        simp only [Pi.add_apply, hf₁ x, hf₂ x, add_mul, Finset.sum_add_distrib]
      · rintro r _ _ ⟨c, hc, hf⟩
        refine ⟨fun j ↦ r • c j, fun j ↦ Submodule.smul_mem _ r (hc j), fun x ↦ ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, hf x, Finset.mul_sum, mul_assoc]
    obtain ⟨c, hc, hq_eq⟩ := hdecomp hq
    have hc_zero : ∀ j : Fin (p 0 + 1), c j = 0 := by
      have hcy : ∀ y : Euc[n], (∀ i, a i.succ < y i ∧ y i < b i.succ) →
          ∀ j : Fin (p 0 + 1), c j y = 0 := by
        intro y hy
        let P : Polynomial ℝ :=
          ∑ j : Fin (p 0 + 1), Polynomial.C (c j y) * Polynomial.X ^ j.1
        have hP_zero : ∀ t ∈ Ioo (a 0) (b 0), Polynomial.eval t P = 0 := by
          intro t ht
          let x : Euc[n + 1] := WithLp.toLp 2 (Fin.cons t (fun i : Fin n ↦ y i))
          have hx : ∀ i, a i < x i ∧ x i < b i := fun i ↦
            Fin.cases (by simpa [x] using ht) (fun k ↦ by simpa [x] using hy k) i
          have htail : tail x = y := by ext k; simp [tail, x]
          have hx0 : x 0 = t := by simp [x]
          have hval : Polynomial.eval t P = q x := by
            rw [hq_eq x, htail, hx0]
            simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
          rw [hval]; exact hq0 x hx
        have hP : P = 0 := by
          by_contra hne
          have hsub : Ioo (a 0) (b 0) ⊆ (P.roots.toFinset : Set ℝ) := fun t ht ↦ by
            simp [Polynomial.mem_roots hne, hP_zero t ht]
          exact (Set.Ioo_infinite (hab 0)) ((P.roots.toFinset.finite_toSet).subset hsub)
        intro j
        have hcoeff : P.coeff j.1 = 0 := by rw [hP]; simp
        have hcalc : P.coeff j.1 = c j y := by
          have hl : P.coeff j.1 = ∑ k : Fin (p 0 + 1),
              (Polynomial.C (c k y) * Polynomial.X ^ k.1).coeff j.1 := by
            simpa only [P, Polynomial.lcoeff_apply] using
              map_sum (Polynomial.lcoeff ℝ j.1)
                (fun k : Fin (p 0 + 1) ↦ Polynomial.C (c k y) * Polynomial.X ^ k.1) Finset.univ
          rw [hl, Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
            intro h; exact absurd (Fin.ext h.symm) hkj
          · intro h; exact absurd (Finset.mem_univ j) h
        linarith
      intro j
      exact eq_zero_of_eq_zero_on_openBox_aux (fun i ↦ hab i.succ) (hc j)
        (fun y hy ↦ hcy y hy j)
    ext x; rw [hq_eq x]; simp [hc_zero]

theorem eq_zero_of_eqOn_cubeClosedSet {ℓ : ℕ} (K : CubeCell d) {q : Euc[d] → ℝ}
    (hq : q ∈ coordPolySubmodule d ℓ) (hq0 : EqOn q 0 K.closedSet) : q = 0 := by
  have hq' : q ∈ coordPolyBoxSubmodule (fun _ : Fin d ↦ ℓ) := hq
  refine eq_zero_of_eq_zero_on_openBox_aux (a := K.origin) (b := fun i ↦ K.origin i + K.side)
    (fun i ↦ lt_add_of_pos_right _ K.side_pos) hq' fun x hx ↦ ?_
  exact hq0 (K.openSet_subset_closedSet hx)

/-- Conforming scalar coordinate-degree `ℚ^ℓ` Lagrange submodule on a cube mesh `(Ω, mesh)`. -/
@[expose]
def lagrangeCubeSubmodule (Ω : Set Euc[d]) (mesh : Finset (CubeCell d)) (ℓ : ℕ) :
    Submodule ℝ (Euc[d] → ℝ) where
  carrier := {q | ContinuousOn q (closure Ω) ∧
    ∀ K ∈ mesh, ∃ p ∈ coordPolySubmodule d ℓ, EqOn q p K.closedSet}
  zero_mem' := ⟨continuousOn_const, fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, fun K hK ↦
    let ⟨p₁, hp₁, e₁⟩ := h₁.2 K hK
    let ⟨p₂, hp₂, e₂⟩ := h₂.2 K hK
    ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, fun _ hx ↦ by simp [e₁ hx, e₂ hx]⟩⟩
  smul_mem' c _ h := ⟨continuousOn_const.smul h.1, fun K hK ↦
    let ⟨p, hp, e⟩ := h.2 K hK
    ⟨c • p, Submodule.smul_mem _ c hp, fun _ hx ↦ by simp [e hx]⟩⟩

section LocalCubePolyAndGrad

variable {Ω : Set Euc[d]} {mesh : Finset (CubeCell d)} {ℓ : ℕ}

theorem existsUnique_localCubePolyRep {K : CubeCell d} (hK : K ∈ mesh)
    (q : lagrangeCubeSubmodule Ω mesh ℓ) :
    ∃! p : coordPolySubmodule d ℓ, EqOn (q : Euc[d] → ℝ) (p : Euc[d] → ℝ) K.closedSet := by
  obtain ⟨p, hp, heq⟩ := q.2.2 K hK
  refine ⟨⟨p, hp⟩, heq, fun p' hp' ↦ Subtype.ext ?_⟩
  have hsub : ((p' : Euc[d] → ℝ) - p) ∈ coordPolySubmodule d ℓ :=
    Submodule.sub_mem _ p'.2 hp
  have hz : EqOn ((p' : Euc[d] → ℝ) - p) 0 K.closedSet := fun x hx ↦ by
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    exact (hp' hx).symm.trans (heq hx)
  exact sub_eq_zero.mp (eq_zero_of_eqOn_cubeClosedSet K hsub hz)

/-- Bundled linear map extracting the unique `ℚ^ℓ` polynomial representative on `K ∈ mesh`. -/
def localCubePolyRep {K : CubeCell d} (hK : K ∈ mesh) :
    lagrangeCubeSubmodule Ω mesh ℓ →ₗ[ℝ] coordPolySubmodule d ℓ where
  toFun q := (existsUnique_localCubePolyRep hK q).choose
  map_add' q₁ q₂ := ((existsUnique_localCubePolyRep hK (q₁ + q₂)).choose_spec.2 _ fun x hx ↦ by
    simp [(existsUnique_localCubePolyRep hK q₁).choose_spec.1 hx,
      (existsUnique_localCubePolyRep hK q₂).choose_spec.1 hx]).symm
  map_smul' c q := ((existsUnique_localCubePolyRep hK (c • q)).choose_spec.2 _ fun x hx ↦ by
    simp [(existsUnique_localCubePolyRep hK q).choose_spec.1 hx]).symm

theorem eqOn_localCubePolyRep {K : CubeCell d} (hK : K ∈ mesh)
    (q : lagrangeCubeSubmodule Ω mesh ℓ) :
    EqOn (q : Euc[d] → ℝ) (localCubePolyRep hK q : Euc[d] → ℝ) K.closedSet :=
  (existsUnique_localCubePolyRep hK q).choose_spec.1

private lemma gradient_coordPoly_add {p₁ p₂ : coordPolySubmodule d ℓ} (x : Euc[d]) :
    gradient (((p₁ + p₂ : coordPolySubmodule d ℓ) : Euc[d] → ℝ)) x =
      gradient (p₁ : Euc[d] → ℝ) x + gradient (p₂ : Euc[d] → ℝ) x := by
  have hd₁ : DifferentiableAt ℝ (p₁ : Euc[d] → ℝ) x :=
    (contDiff_of_mem_coordPolySubmodule p₁.2).differentiable (by simp) x
  have hd₂ : DifferentiableAt ℝ (p₂ : Euc[d] → ℝ) x :=
    (contDiff_of_mem_coordPolySubmodule p₂.2).differentiable (by simp) x
  rw [gradient, gradient, gradient,
    show ((p₁ + p₂ : coordPolySubmodule d ℓ) : Euc[d] → ℝ) =
      (p₁ : Euc[d] → ℝ) + (p₂ : Euc[d] → ℝ) from rfl, fderiv_add hd₁ hd₂, map_add]

private lemma gradient_coordPoly_smul (r : ℝ) (p : coordPolySubmodule d ℓ) (x : Euc[d]) :
    gradient (((r • p : coordPolySubmodule d ℓ) : Euc[d] → ℝ)) x =
      r • gradient (p : Euc[d] → ℝ) x := by
  have hd : DifferentiableAt ℝ (p : Euc[d] → ℝ) x :=
    (contDiff_of_mem_coordPolySubmodule p.2).differentiable (by simp) x
  change gradient (fun y ↦ r • (p : Euc[d] → ℝ) y) x = r • gradient (p : Euc[d] → ℝ) x
  rw [gradient, gradient,
    show (fun y ↦ r • (p : Euc[d] → ℝ) y) = r • (p : Euc[d] → ℝ) from rfl,
    fderiv_const_smul hd, map_smul]

/-- Bundled linear piecewise Euclidean gradient `∇_h` on open cube interiors (`0` elsewhere). -/
def piecewiseCubeGrad : lagrangeCubeSubmodule Ω mesh ℓ →ₗ[ℝ] (Euc[d] → Euc[d]) where
  toFun q x := ∑ K ∈ mesh.attach,
    K.1.openSet.indicator (gradient (localCubePolyRep K.2 q : Euc[d] → ℝ)) x
  map_add' q₁ q₂ := by
    ext x c
    simp only [Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hx : x ∈ K.1.openSet
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        map_add, gradient_coordPoly_add, WithLp.ofLp_add, Pi.add_apply]
    · simp [hx]
  map_smul' r q := by
    ext x c
    simp only [Pi.smul_apply, RingHom.id_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hx : x ∈ K.1.openSet
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, map_smul, gradient_coordPoly_smul,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    · simp [hx]

theorem piecewiseCubeGrad_eq_of_mem_openSet {Q : ℝ} (hmesh : IsConformingCubeMesh Ω mesh Q)
    {K : CubeCell d} (hK : K ∈ mesh) (q : lagrangeCubeSubmodule Ω mesh ℓ)
    {x : Euc[d]} (hx : x ∈ K.openSet) :
    piecewiseCubeGrad q x = gradient (localCubePolyRep hK q : Euc[d] → ℝ) x := by
  classical
  change (∑ L ∈ mesh.attach,
    L.1.openSet.indicator (gradient (localCubePolyRep L.2 q : Euc[d] → ℝ)) x) = _
  rw [Finset.sum_eq_single ⟨K, hK⟩]
  · rw [Set.indicator_of_mem hx]
  · intro L _ hLK
    have hne : L.1 ≠ K := fun heq ↦ hLK (Subtype.ext heq)
    have hnot : x ∉ L.1.openSet := (Set.disjoint_right.mp (hmesh.disjoint_openSet L.2 hK hne)) hx
    rw [Set.indicator_of_notMem hnot]
  · intro hmem; exact absurd (Finset.mem_attach mesh ⟨K, hK⟩) hmem

end LocalCubePolyAndGrad

/-- `L^2(Ω)` Hilbert space carrier of conforming coordinate-degree `ℚ^ℓ` scalar functions on a
conforming cube mesh, vanishing identically outside `closure Ω`. -/
@[ext]
structure ConformingCubeScalarFE {Ω : Set Euc[d]} {mesh : Finset (CubeCell d)} {Q : ℝ}
    (_hmesh : IsConformingCubeMesh Ω mesh Q) (ℓ : ℕ) where
  /-- Underlying function `ℝ^d → ℝ`. -/
  toFun : Euc[d] → ℝ
  /-- Membership in `lagrangeCubeSubmodule Ω mesh ℓ`. -/
  mem_submodule' : toFun ∈ lagrangeCubeSubmodule Ω mesh ℓ
  /-- Identical vanishing outside `closure Ω`. -/
  eq_zero_of_notMem' : ∀ x ∉ closure Ω, toFun x = 0

namespace ConformingCubeScalarFE

section Algebraic

variable {Ω : Set Euc[d]} {mesh : Finset (CubeCell d)} {Q : ℝ}
  {hmesh : IsConformingCubeMesh Ω mesh Q} {ℓ : ℕ}

instance instFunLike : FunLike (ConformingCubeScalarFE hmesh ℓ) Euc[d] ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem toFun_eq_coe (f : ConformingCubeScalarFE hmesh ℓ) : f.toFun = ⇑f := rfl
theorem mem_submodule (f : ConformingCubeScalarFE hmesh ℓ) :
    (f : Euc[d] → ℝ) ∈ lagrangeCubeSubmodule Ω mesh ℓ := f.mem_submodule'
theorem continuousOn_closure (f : ConformingCubeScalarFE hmesh ℓ) :
    ContinuousOn (f : Euc[d] → ℝ) (closure Ω) := f.mem_submodule'.1
theorem apply_eq_zero_of_notMem_closure (f : ConformingCubeScalarFE hmesh ℓ) {x : Euc[d]}
    (hx : x ∉ closure Ω) : f x = 0 := f.eq_zero_of_notMem' x hx

instance instZero : Zero (ConformingCubeScalarFE hmesh ℓ) :=
  ⟨⟨0, (lagrangeCubeSubmodule Ω mesh ℓ).zero_mem, fun _ _ ↦ rfl⟩⟩
instance instAdd : Add (ConformingCubeScalarFE hmesh ℓ) :=
  ⟨fun f g ↦ ⟨f + g, (lagrangeCubeSubmodule Ω mesh ℓ).add_mem f.2 g.2,
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx,
      g.apply_eq_zero_of_notMem_closure hx]⟩⟩
instance instNeg : Neg (ConformingCubeScalarFE hmesh ℓ) :=
  ⟨fun f ↦ ⟨-f, (lagrangeCubeSubmodule Ω mesh ℓ).neg_mem f.2,
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩
instance instSub : Sub (ConformingCubeScalarFE hmesh ℓ) :=
  ⟨fun f g ↦ ⟨f - g, (lagrangeCubeSubmodule Ω mesh ℓ).sub_mem f.2 g.2,
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx,
      g.apply_eq_zero_of_notMem_closure hx]⟩⟩
instance instSMulNat : SMul ℕ (ConformingCubeScalarFE hmesh ℓ) :=
  ⟨fun n f ↦ ⟨n • f, AddSubmonoid.nsmul_mem (lagrangeCubeSubmodule Ω mesh ℓ).toAddSubmonoid f.2 n,
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩
instance instSMulInt : SMul ℤ (ConformingCubeScalarFE hmesh ℓ) :=
  ⟨fun n f ↦ ⟨n • f, AddSubgroup.zsmul_mem (lagrangeCubeSubmodule Ω mesh ℓ).toAddSubgroup f.2 n,
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩
instance instSMulReal : SMul ℝ (ConformingCubeScalarFE hmesh ℓ) :=
  ⟨fun c f ↦ ⟨c • f, (lagrangeCubeSubmodule Ω mesh ℓ).smul_mem c f.2,
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instAddCommGroup : AddCommGroup (ConformingCubeScalarFE hmesh ℓ) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (ConformingCubeScalarFE hmesh ℓ) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

@[simp, grind =] theorem coe_zero : ⇑(0 : ConformingCubeScalarFE hmesh ℓ) = 0 := rfl
@[simp, grind =] theorem coe_add (f g : ConformingCubeScalarFE hmesh ℓ) :
    ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp, grind =] theorem coe_neg (f : ConformingCubeScalarFE hmesh ℓ) : ⇑(-f) = -⇑f := rfl
@[simp, grind =] theorem coe_sub (f g : ConformingCubeScalarFE hmesh ℓ) :
    ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp, grind =] theorem coe_smul (c : ℝ) (f : ConformingCubeScalarFE hmesh ℓ) :
    ⇑(c • f) = c • ⇑f := rfl

/-- Forgetful linear map `ConformingCubeScalarFE hmesh ℓ →ₗ[ℝ] lagrangeCubeSubmodule Ω mesh ℓ`. -/
def toSubmoduleLM : ConformingCubeScalarFE hmesh ℓ →ₗ[ℝ] lagrangeCubeSubmodule Ω mesh ℓ :=
  { toFun := fun f ↦ ⟨f, f.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem ext_iff_eqOn_closure {f g : ConformingCubeScalarFE hmesh ℓ} :
    f = g ↔ EqOn (f : Euc[d] → ℝ) g (closure Ω) := by
  refine ⟨fun h ↦ h ▸ eqOn_refl _ _, fun h ↦ DFunLike.coe_injective (funext fun x ↦ ?_)⟩
  by_cases hx : x ∈ closure Ω
  · exact h hx
  · rw [f.apply_eq_zero_of_notMem_closure hx, g.apply_eq_zero_of_notMem_closure hx]

theorem ext_iff_eqOn_domain {f g : ConformingCubeScalarFE hmesh ℓ} :
    f = g ↔ EqOn (f : Euc[d] → ℝ) g Ω := by
  refine ⟨fun h ↦ h ▸ eqOn_refl _ _, fun h ↦ ext_iff_eqOn_closure.mpr fun x hx ↦ ?_⟩
  have : (nhdsWithin x Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique
    ((f.continuousOn_closure x hx).mono_left (nhdsWithin_mono x subset_closure))
    (((g.continuousOn_closure x hx).mono_left (nhdsWithin_mono x subset_closure)).congr'
      (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun _ hy ↦ (h hy).symm)))

/-- `InnerProductSpace.Core` on `ConformingCubeScalarFE hmesh ℓ` with `L^2(Ω)` inner product. -/
@[instance_reducible]
def innerProductCore : InnerProductSpace.Core ℝ (ConformingCubeScalarFE hmesh ℓ) where
  inner f g := ∫ x in Ω, f x * g x
  conj_inner_symm f g := by
    simp only [conj_trivial]
    exact setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ mul_comm (g x) (f x)
  re_inner_nonneg _ := integral_nonneg fun _ ↦ mul_self_nonneg _
  add_left f₁ f₂ g := by
    have h₁ : IntegrableOn (fun x ↦ f₁ x * g x) Ω volume :=
      ((f₁.continuousOn_closure.mul g.continuousOn_closure).integrableOn_compact
        hmesh.isCompact_closure).mono_set subset_closure
    have h₂ : IntegrableOn (fun x ↦ f₂ x * g x) Ω volume :=
      ((f₂.continuousOn_closure.mul g.continuousOn_closure).integrableOn_compact
        hmesh.isCompact_closure).mono_set subset_closure
    simp_rw [coe_add, Pi.add_apply, add_mul]; exact integral_add h₁ h₂
  smul_left f g r := by
    simp_rw [coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, conj_trivial]
    exact integral_const_mul r _
  definite f hf := ext_iff_eqOn_domain.mpr fun x hx ↦ by
    have hint : IntegrableOn (fun y ↦ f y * f y) Ω volume :=
      ((f.continuousOn_closure.mul f.continuousOn_closure).integrableOn_compact
        hmesh.isCompact_closure).mono_set subset_closure
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_self_nonneg _) hint).mp hf
    have hmul : f x * f x = 0 := Measure.eqOn_open_of_ae_eq hae hmesh.isOpen
      ((f.continuousOn_closure.mul f.continuousOn_closure).mono subset_closure)
      continuousOn_const hx
    exact mul_self_eq_zero.mp hmul

instance instNormedAddCommGroup : NormedAddCommGroup (ConformingCubeScalarFE hmesh ℓ) :=
  innerProductCore.toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℝ (ConformingCubeScalarFE hmesh ℓ) :=
  InnerProductSpace.ofCore innerProductCore.toCore

instance instFiniteDimensional : FiniteDimensional ℝ (ConformingCubeScalarFE hmesh ℓ) := by
  refine FiniteDimensional.of_injective
    (LinearMap.pi fun K : mesh ↦ (localCubePolyRep K.2).comp toSubmoduleLM) <|
    LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun q hq ↦
      ext_iff_eqOn_closure.mpr fun x hx ↦ ?_
  obtain ⟨K, hK, hxK⟩ := mem_iUnion₂.mp (hmesh.iUnion_closedSet.symm ▸ hx)
  have hK0 : localCubePolyRep hK (toSubmoduleLM q) = 0 :=
    congrFun (LinearMap.mem_ker.mp hq) ⟨K, hK⟩
  exact (eqOn_localCubePolyRep hK (toSubmoduleLM q) hxK).trans (by simp [hK0])

instance instCompleteSpace : CompleteSpace (ConformingCubeScalarFE hmesh ℓ) :=
  FiniteDimensional.completeSpace ℝ (ConformingCubeScalarFE hmesh ℓ)

end Algebraic

end ConformingCubeScalarFE

/-- Restriction linear map `lagrangeCubeSubmodule Ω mesh ℓ →ₗ[ℝ] ConformingCubeScalarFE hmesh ℓ`.
-/
def toConformingCubeScalarFE {Ω : Set Euc[d]} {mesh : Finset (CubeCell d)} {Q : ℝ}
    (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ} :
    lagrangeCubeSubmodule Ω mesh ℓ →ₗ[ℝ] ConformingCubeScalarFE hmesh ℓ where
  toFun q := ⟨(closure Ω).indicator q.1,
    ⟨q.2.1.congr fun _ hx ↦ Set.indicator_of_mem hx q.1, fun K hK ↦
      let ⟨p, hp, heq⟩ := q.2.2 K hK
      ⟨p, hp, fun _ hx ↦ (Set.indicator_of_mem (hmesh.closedSet_subset_closure hK hx)
        q.1).trans (heq hx)⟩⟩,
    fun _ hx ↦ Set.indicator_of_notMem hx q.1⟩
  map_add' q₁ q₂ := ConformingCubeScalarFE.ext (Set.indicator_add' (closure Ω) q₁.1 q₂.1)
  map_smul' c q := ConformingCubeScalarFE.ext (Set.indicator_const_smul (closure Ω) c q.1)

@[simp]
theorem toConformingCubeScalarFE_apply_of_mem_closure {Ω : Set Euc[d]} {mesh : Finset (CubeCell d)}
    {Q : ℝ} (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ}
    (q : lagrangeCubeSubmodule Ω mesh ℓ) {x : Euc[d]} (hx : x ∈ closure Ω) :
    toConformingCubeScalarFE hmesh q x = q.1 x := by
  change (toConformingCubeScalarFE hmesh q).toFun x = q.1 x
  exact Set.indicator_of_mem hx q.1

@[simp]
theorem toConformingCubeScalarFE_apply_of_notMem_closure {Ω : Set Euc[d]}
    {mesh : Finset (CubeCell d)} {Q : ℝ} (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ}
    (q : lagrangeCubeSubmodule Ω mesh ℓ) {x : Euc[d]} (hx : x ∉ closure Ω) :
    toConformingCubeScalarFE hmesh q x = 0 := by
  change (toConformingCubeScalarFE hmesh q).toFun x = 0
  exact Set.indicator_of_notMem hx q.1

section CubeSobolevEmbeddings

variable {Ω : Set Euc[d]} {mesh : Finset (CubeCell d)} {Q : ℝ}

theorem memLp_cubeLagrange_value (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ}
    (q : lagrangeCubeSubmodule Ω mesh ℓ) :
    MemLp (q : Euc[d] → ℝ) 2 (volume.restrict (⟨Ω, hmesh.isOpen⟩ : Opens Euc[d])) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
    hmesh.isBounded q.2.1).mono_exponent le_top

theorem memLp_piecewiseCubeGrad (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ}
    (q : lagrangeCubeSubmodule Ω mesh ℓ) :
    MemLp (piecewiseCubeGrad q) 2 (volume.restrict (⟨Ω, hmesh.isOpen⟩ : Opens Euc[d])) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  refine memLp_finsetSum mesh.attach fun K _ ↦ ?_
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) (localCubePolyRep K.2 q : Euc[d] → ℝ) :=
    contDiff_of_mem_coordPolySubmodule (localCubePolyRep K.2 q).2
  have hcont : Continuous (gradient (localCubePolyRep K.2 q : Euc[d] → ℝ)) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (hp_cd.continuous_fderiv (by simp))
  obtain ⟨C, hC⟩ := K.1.isCompact_closedSet.exists_bound_of_continuousOn hcont.continuousOn
  refine (memLp_top_of_bound (hcont.aestronglyMeasurable.indicator K.1.isOpen_openSet.measurableSet)
    (max C 0) (.of_forall fun x ↦ ?_)).mono_exponent le_top
  by_cases hx : x ∈ K.1.openSet
  · rw [Set.indicator_of_mem hx]
    exact (hC x (K.1.openSet_subset_closedSet hx)).trans (le_max_left C 0)
  · simp [hx]

theorem hasWeakFDerivOn_cubeLagrange (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ}
    (q : lagrangeCubeSubmodule Ω mesh ℓ) :
    TauCeti.HasWeakFDerivOn volume ⟨Ω, hmesh.isOpen⟩ (q : Euc[d] → ℝ)
      (fun x ↦ innerSL ℝ (piecewiseCubeGrad q x)) := by
  let Ωo : Opens Euc[d] := ⟨Ω, hmesh.isOpen⟩
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  have hu_int : IntegrableOn (q : Euc[d] → ℝ) Ω volume :=
    (memLp_cubeLagrange_value hmesh q).integrable one_le_two
  have hdu_int : IntegrableOn (fun x ↦ innerSL ℝ (piecewiseCubeGrad q x) v) Ω volume :=
    (((memLp_piecewiseCubeGrad hmesh q).const_inner v).integrable one_le_two).congr
      (.of_forall fun x ↦ by simp [innerSL_apply_apply, real_inner_comm])
  refine ⟨inferInstance, hu_int.locallyIntegrableOn, hdu_int.locallyIntegrableOn, fun φ ↦ ?_⟩
  rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    ← TauCeti.setIntegral_smul_eq_integral_smul]
  have hφ_c1 : ContDiff ℝ 1 (φ : Euc[d] → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_int : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : Euc[d] → ℝ) x v • (q : Euc[d] → ℝ) x)
      Ω volume := by
    have hc : Continuous (fun x ↦ lineDeriv ℝ (φ : Euc[d] → ℝ) x v) := by
      convert (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        (hφ_c1.continuous_fderiv one_ne_zero) using 1
      ext x; exact (hφ_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    exact ((hc.continuousOn.smul q.2.1).integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hφ_grad_int : IntegrableOn
      (fun x ↦ (φ : Euc[d] → ℝ) x • innerSL ℝ (piecewiseCubeGrad q x) v) Ω volume :=
    ((TauCeti.memLp_testFunction (mu := volume) (Omega := Ωo) 2 φ).integrable_mul
      ((memLp_piecewiseCubeGrad hmesh q).const_inner v)).congr
      (.of_forall fun x ↦ by simp [innerSL_apply_apply, real_inner_comm])
  have hcomb : IntegrableOn (fun x ↦ lineDeriv ℝ (φ : Euc[d] → ℝ) x v • (q : Euc[d] → ℝ) x +
      (φ : Euc[d] → ℝ) x • innerSL ℝ (piecewiseCubeGrad q x) v) Ω volume :=
    hφ_int.add hφ_grad_int
  suffices hsum0 : ∫ x in Ω, (lineDeriv ℝ (φ : Euc[d] → ℝ) x v • (q : Euc[d] → ℝ) x +
      (φ : Euc[d] → ℝ) x • innerSL ℝ (piecewiseCubeGrad q x) v) = 0 by
    rw [integral_add hφ_int hφ_grad_int] at hsum0
    exact eq_neg_of_add_eq_zero_left hsum0
  rw [hmesh.setIntegral_eq_sum_openSet hcomb, ← Finset.sum_attach]
  have hcell : ∀ K : {L // L ∈ mesh},
      ∫ x in K.1.openSet, (lineDeriv ℝ (φ : Euc[d] → ℝ) x v • (q : Euc[d] → ℝ) x +
          (φ : Euc[d] → ℝ) x • innerSL ℝ (piecewiseCubeGrad q x) v) =
        ∑ s : Fin d ⊕ Fin d, ∫ x in K.1.face s,
          ⟪((q : Euc[d] → ℝ) x * (φ : Euc[d] → ℝ) x) • v, cubeNormal d s⟫ ∂μHE[d - 1] := by
    intro ⟨K, hK⟩
    let p : Euc[d] → ℝ := localCubePolyRep hK q
    have hp_c1 : ContDiff ℝ 1 p :=
      (contDiff_of_mem_coordPolySubmodule (localCubePolyRep hK q).2).of_le (by simp)
    have hae : (fun x ↦ lineDeriv ℝ (φ : Euc[d] → ℝ) x v • (q : Euc[d] → ℝ) x +
          (φ : Euc[d] → ℝ) x • innerSL ℝ (piecewiseCubeGrad q x) v) =ᵐ[volume.restrict K.openSet]
        fun x ↦ fderiv ℝ (fun y ↦ p y * (φ : Euc[d] → ℝ) y) x v := by
      refine (ae_restrict_iff' K.isOpen_openSet.measurableSet).mpr (.of_forall fun x hx ↦ ?_)
      dsimp only
      rw [(((hp_c1.differentiable one_ne_zero x).hasFDerivAt.fun_mul
          (hφ_c1.differentiable one_ne_zero x).hasFDerivAt).fderiv),
        add_apply, smul_apply, smul_apply,
        (hφ_c1.differentiable one_ne_zero x).lineDeriv_eq_fderiv,
        eqOn_localCubePolyRep hK q (K.openSet_subset_closedSet hx),
        piecewiseCubeGrad_eq_of_mem_openSet hmesh hK q hx,
        innerSL_apply_apply, inner_gradient_left]
      simp only [smul_eq_mul, p]; ring
    rw [integral_congr_ae hae, K.openSet_eq_openPolyhedron]
    have hbdd : Bornology.IsBounded (TauCeti.openPolyhedron (cubeNormal d) K.threshold) :=
      K.openSet_eq_openPolyhedron ▸ K.isBounded_openSet
    rw [TauCeti.setIntegral_openPolyhedron_fderiv_apply (norm_cubeNormal d)
      (pairwise_ne_cubeNormal d) K.threshold hbdd (hp_c1.mul hφ_c1) v]
    have hdim : Module.finrank ℝ Euc[d] - 1 = d - 1 := by rw [finrank_euclideanSpace_fin]
    rw [hdim]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← integral_const_mul]
    change _ = ∫ x in K.face s, _ ∂μHE[d - 1]
    refine setIntegral_congr_fun (K.measurableSet_face s) fun x hx ↦ ?_
    rw [eqOn_localCubePolyRep hK q (K.face_subset_closedSet s hx), real_inner_smul_left]
    simp only [p]
    ring
  simp_rw [hcell]
  have hF_cont : ContinuousOn (fun x ↦ ((q : Euc[d] → ℝ) x * (φ : Euc[d] → ℝ) x) • v)
      (closure Ω) :=
    (q.2.1.mul φ.contDiff.continuous.continuousOn).smul continuousOn_const
  rw [Finset.sum_attach mesh fun K ↦ ∑ s : Fin d ⊕ Fin d, ∫ x in K.face s,
      ⟪((q : Euc[d] → ℝ) x * (φ : Euc[d] → ℝ) x) • v, cubeNormal d s⟫ ∂μHE[d - 1],
    IsConformingCubeMesh.sum_cube_facets_eq_boundary_add_interior Ω mesh
      (fun p ↦ ∫ x in p.1.face p.2,
        ⟪((q : Euc[d] → ℝ) x * (φ : Euc[d] → ℝ) x) • v, cubeNormal d p.2⟫ ∂μHE[d - 1]),
    hmesh.sum_interiorCubeFacets_inner_normal_eq_zero hF_cont, add_zero]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [setIntegral_congr_fun (p.1.measurableSet_face p.2) (g := 0) fun x hx ↦ ?_]
  · simp
  have hx_not_Ω : x ∉ Ω :=
    (hmesh.isOpen.frontier_eq ▸
      (IsConformingCubeMesh.mem_boundaryCubeFacets_iff.mp hp).2 hx).2
  have hφ0 := image_eq_zero_of_notMem_tsupport (f := (φ : Euc[d] → ℝ))
    fun hs ↦ hx_not_Ω (φ.tsupport_subset hs)
  simp [hφ0]

/-- Canonical linear Sobolev embedding `lagrangeCubeSubmodule Ω mesh ℓ →ₗ[ℝ] W^{1,2}(Ω)`. -/
def cubeLagrangeToW1p (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ} :
    lagrangeCubeSubmodule Ω mesh ℓ →ₗ[ℝ] TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 where
  toFun q := TauCeti.W1p.mk ((memLp_cubeLagrange_value hmesh q).toLp q)
    ((memLp_piecewiseCubeGrad hmesh q).toLp (piecewiseCubeGrad q)) <| by
      refine ((hasWeakFDerivOn_cubeLagrange hmesh q).congr_ae
        (memLp_cubeLagrange_value hmesh q).coeFn_toLp.symm).congr_ae_deriv ?_
      filter_upwards [(memLp_piecewiseCubeGrad hmesh q).coeFn_toLp] with x hx; rw [hx]
  map_add' q₁ q₂ := TauCeti.W1p.ext
    (Lp.ext <| by
      filter_upwards [TauCeti.W1p.value_add_ae
          (TauCeti.W1p.mk ((memLp_cubeLagrange_value hmesh q₁).toLp q₁)
            ((memLp_piecewiseCubeGrad hmesh q₁).toLp (piecewiseCubeGrad q₁)) _)
          (TauCeti.W1p.mk ((memLp_cubeLagrange_value hmesh q₂).toLp q₂)
            ((memLp_piecewiseCubeGrad hmesh q₂).toLp (piecewiseCubeGrad q₂)) _),
        (memLp_cubeLagrange_value hmesh (q₁ + q₂)).coeFn_toLp,
        (memLp_cubeLagrange_value hmesh q₁).coeFn_toLp,
        (memLp_cubeLagrange_value hmesh q₂).coeFn_toLp] with x hadd h12 h1 h2
      rw [TauCeti.W1p.value_mk, h12, hadd, Pi.add_apply, TauCeti.W1p.value_mk,
        TauCeti.W1p.value_mk, h1, h2]; rfl)
    (by
      simp only [TauCeti.W1p.gradient_add, TauCeti.W1p.gradient_mk,
        ← (memLp_piecewiseCubeGrad hmesh q₁).toLp_add (memLp_piecewiseCubeGrad hmesh q₂),
        MemLp.toLp_eq_toLp_iff]
      exact .of_forall (congrFun (piecewiseCubeGrad.map_add q₁ q₂)))
  map_smul' c q := TauCeti.W1p.ext
    (Lp.ext <| by
      rw [RingHom.id_apply]
      filter_upwards [TauCeti.W1p.value_smul_ae c
          (TauCeti.W1p.mk ((memLp_cubeLagrange_value hmesh q).toLp q)
            ((memLp_piecewiseCubeGrad hmesh q).toLp (piecewiseCubeGrad q)) _),
        (memLp_cubeLagrange_value hmesh (c • q)).coeFn_toLp,
        (memLp_cubeLagrange_value hmesh q).coeFn_toLp] with x hsmul hcq hq
      rw [TauCeti.W1p.value_mk, hcq, hsmul, Pi.smul_apply, TauCeti.W1p.value_mk, hq]; rfl)
    (by
      have hsm : TauCeti.W1p.gradient
          (c • TauCeti.W1p.mk ((memLp_cubeLagrange_value hmesh q).toLp q)
            ((memLp_piecewiseCubeGrad hmesh q).toLp (piecewiseCubeGrad q)) (by
              refine ((hasWeakFDerivOn_cubeLagrange hmesh q).congr_ae
                (memLp_cubeLagrange_value hmesh q).coeFn_toLp.symm).congr_ae_deriv ?_
              filter_upwards [(memLp_piecewiseCubeGrad hmesh q).coeFn_toLp] with x hx; rw [hx])) =
          c • (memLp_piecewiseCubeGrad hmesh q).toLp (piecewiseCubeGrad q) := by
        rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
          TauCeti.W1p.gradient_mk]
      rw [RingHom.id_apply, TauCeti.W1p.gradient_mk, hsm,
        ← (memLp_piecewiseCubeGrad hmesh q).toLp_const_smul c, MemLp.toLp_eq_toLp_iff]
      exact .of_forall (congrFun (piecewiseCubeGrad.map_smul c q)))

theorem cubeLagrangeToW1p_def (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ}
    (q : lagrangeCubeSubmodule Ω mesh ℓ) :
    TauCeti.W1p.value (cubeLagrangeToW1p hmesh q) = (memLp_cubeLagrange_value hmesh q).toLp q ∧
      TauCeti.W1p.gradient (cubeLagrangeToW1p hmesh q) =
        (memLp_piecewiseCubeGrad hmesh q).toLp (piecewiseCubeGrad q) :=
  ⟨TauCeti.W1p.value_mk _ _ _, TauCeti.W1p.gradient_mk _ _ _⟩

theorem value_cubeLagrangeToW1p_ae (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ}
    (q : lagrangeCubeSubmodule Ω mesh ℓ) :
    (TauCeti.W1p.value (cubeLagrangeToW1p hmesh q) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      (q : Euc[d] → ℝ) :=
  (cubeLagrangeToW1p_def hmesh q).1 ▸ (memLp_cubeLagrange_value hmesh q).coeFn_toLp

theorem gradient_cubeLagrangeToW1p_ae (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ}
    (q : lagrangeCubeSubmodule Ω mesh ℓ) :
    (TauCeti.W1p.gradient (cubeLagrangeToW1p hmesh q) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
      piecewiseCubeGrad q :=
  (cubeLagrangeToW1p_def hmesh q).2 ▸ (memLp_piecewiseCubeGrad hmesh q).coeFn_toLp

/-- Canonical linear embedding `ConformingCubeScalarFE hmesh ℓ →ₗ[ℝ] W^{1,2}(Ω)`. -/
def cubeScalarFEToW1p (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ} :
    ConformingCubeScalarFE hmesh ℓ →ₗ[ℝ] TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 :=
  (cubeLagrangeToW1p hmesh).comp ConformingCubeScalarFE.toSubmoduleLM

theorem value_cubeScalarFEToW1p_ae (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ}
    (q : ConformingCubeScalarFE hmesh ℓ) :
    (TauCeti.W1p.value (cubeScalarFEToW1p hmesh q) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω]
      (q : Euc[d] → ℝ) :=
  value_cubeLagrangeToW1p_ae hmesh (ConformingCubeScalarFE.toSubmoduleLM q)

theorem gradient_cubeScalarFEToW1p_ae (hmesh : IsConformingCubeMesh Ω mesh Q) {ℓ : ℕ}
    (q : ConformingCubeScalarFE hmesh ℓ) :
    (TauCeti.W1p.gradient (cubeScalarFEToW1p hmesh q) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω]
      piecewiseCubeGrad (ConformingCubeScalarFE.toSubmoduleLM q) :=
  gradient_cubeLagrangeToW1p_ae hmesh (ConformingCubeScalarFE.toSubmoduleLM q)

theorem cubeScalarFEToW1p_mem_w1p0Submodule (hmesh : IsConformingCubeMesh Ω mesh Q)
    {ℓ : ℕ} {q : ConformingCubeScalarFE hmesh ℓ} (hq0 : ∀ x ∈ frontier Ω, q x = 0) :
    cubeScalarFEToW1p hmesh q ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2 :=
  TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hmesh.isBounded
    q.continuousOn_closure hq0 (value_cubeScalarFEToW1p_ae hmesh q)

end CubeSobolevEmbeddings

end CubeLagrangeSpaces

end Papers.arxiv_2401_16835

end
