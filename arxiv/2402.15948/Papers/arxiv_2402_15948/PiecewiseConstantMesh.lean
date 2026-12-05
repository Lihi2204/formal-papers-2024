module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danlin Li, Johannes Milz, "Criticality
   measure-based error estimates for infinite dimensional optimization", arXiv:2402.15948,
   https://arxiv.org/abs/2402.15948, DOI: https://doi.org/10.1137/24M1647023. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Danlin Li and Johannes Milz,
"Criticality measure-based error estimates for infinite dimensional optimization",
arXiv:2402.15948 (v1, February 23, 2024), https://arxiv.org/abs/2402.15948
(published in SIAM Journal on Numerical Analysis, https://doi.org/10.1137/24m1647023).
Original paper copyright (c) 2024 Danlin Li and Johannes Milz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See Papers/arxiv-2402.15948/README.md for full attribution details.
-/

public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.MeasureTheory.Function.Lp.Const
public import TauCeti.MeasureTheory.Function.Lp.Order

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Piecewise Constant Finite Element Spaces and Cellwise-Average Projections

This module formalizes the geometric mesh conditions, the piecewise constant ($P_0$) finite
element space $U_h \subset L^2(D)$, the cellwise-average $L^2$-orthogonal projection $\Pi_h$,
its order, lattice, constant-preservation, and $L^1$-stability properties, and the $P_0$
Poincaré--Wirtinger projection error estimates on shape-regular convex-cell meshes and
one-dimensional interval meshes (including the equidistant unit-interval mesh).

## Main declarations

* `IsConvexCellMeshWith`: shape-regular, quasi-uniform convex-cell mesh predicate on
  a nonempty bounded convex open domain `Omega : Opens E`.
* `cellIndicatorL2`: the $L^2(\Omega)$ class of the indicator function of a cell
  interior $\mathring{K}$.
* `p0Submodule`: the finite-dimensional piecewise constant finite element subspace
  $U_h \subset L^2(\Omega)$ spanned by `{cellIndicatorL2 Omega hBounded K | K ∈ cells}`.
* `mem_p0Submodule_iff`, `memLp_top_of_mem_p0Submodule`: equivalence of
  membership in `p0Submodule` with cellwise almost-everywhere constancy and $L^\infty(\Omega)$
  boundedness.
* `starProjection_p0Submodule_eq_sum`,
  `starProjection_p0Submodule_ae_eq_setAverage`: the $L^2(\Omega)$-orthogonal
  projection onto `p0Submodule` evaluates on each cell interior $\mathring{K}$ to the cell average
  $\fint_{\mathring{K}} v$.
* `starProjection_p0Submodule_mono`,
  `starProjection_p0Submodule_mem_inter_Icc`,
  `const_mem_p0Submodule`, `starProjection_p0Submodule_const`,
  `sup_mem_p0Submodule`, `inf_mem_p0Submodule`,
  `setIntegral_abs_starProjection_p0Submodule_le`: order monotonicity, box
  invariance, constant preservation, lattice stability, and $L^1(\Omega)$ contractivity of the
  cellwise-average projection.
* `HasP0PoincareBound`, `hasP0PoincareBound_of_cellwise`,
  `hasP0PoincareBound_of_isConvexCellMeshWith`,
  `hasP0PoincareBound_one_div_pi`: cellwise and global $H^1$-to-$L^2$ projection
  error bounds for general shape-regular convex-cell meshes and sharp $1/\pi$ Wirtinger constant
  in one dimension.
* `equidistantUnitMesh`,
  `isConvexCellMeshWith_equidistantUnitMesh`,
  `hasP0PoincareBound_equidistantUnitMesh`: the $n$-cell equidistant partition of
  $(0, 1)$ with mesh width $h = 1/n$ and sharp Poincaré constant $c_\Pi = 1/\pi$.

## Source correspondence

* `ErrorEstimates4PDE-arXiv.tex` (`arXiv:2402.15948v1`),
  `\label{subsect:sparsity}` (lines 1387--1485):
  * `\label{eq:shape-regular-quasi-uniform}` (lines 1412--1444):
    `IsConvexCellMeshWith`,
    `IsConvexCellMeshWith.volume_real_interior_pos`,
    `IsConvexCellMeshWith.diam_interior_eq`.
  * Piecewise constant space $U_h$ and cellwise average $\Pi_h$ (lines 1446--1462):
    `cellIndicatorL2`, `p0Submodule`,
    `mem_p0Submodule_iff`, `memLp_top_of_mem_p0Submodule`,
    `starProjection_p0Submodule_eq_sum`,
    `starProjection_p0Submodule_ae_eq_setAverage`.
  * `\label{eq:projectionP0}` (lines 1463--1484):
    `HasP0PoincareBound`, `hasP0PoincareBound_of_cellwise`,
    `hasP0PoincareBound_of_isConvexCellMeshWith`,
    `hasP0PoincareBound_one_div_pi`.
  * `\label{lem:canonicalpsih}` parts (c), (e), (f) prerequisites (lines 1517--1518, 1522--1529):
    `starProjection_p0Submodule_mono`,
    `starProjection_p0Submodule_mem_inter_Icc`,
    `const_mem_p0Submodule`, `starProjection_p0Submodule_const`,
    `sup_mem_p0Submodule`, `inf_mem_p0Submodule`,
    `setIntegral_abs_starProjection_p0Submodule_le`.
  * `\label{example:normbased}` & `\label{subsec:linearproblem}` equidistant mesh on $(0, 1)$
    (lines 972--985, 1634--1650):
    `equidistantUnitMesh`,
    `isConvexCellMeshWith_equidistantUnitMesh`,
    `hasP0PoincareBound_equidistantUnitMesh`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_15948

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Shape-Regular Quasi-Uniform Convex-Cell Meshes -/

section ConvexCellMesh

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- A shape-regular, quasi-uniform convex-cell mesh of a nonempty bounded convex open domain
`Omega : Opens E` with mesh width `h`, shape-regularity parameter `υ`, and quasi-uniformity
parameter `σ`: each cell `K ∈ cells` is compact and convex with nonempty interior inside `Omega`,
cell interiors are pairwise disjoint and cover `Omega` up to Lebesgue measure zero, `h` is the
maximum cell diameter, every cell has diameter at least `σ * h`, and every cell contains a closed
Euclidean ball of diameter `ρ_K > 0` satisfying `Metric.diam K ≤ υ * ρ_K`. -/
def IsConvexCellMeshWith (Omega : Opens E) (cells : Finset (Set E)) (h υ σ : ℝ) : Prop :=
  ((Omega : Set E).Nonempty ∧ Bornology.IsBounded (Omega : Set E) ∧ Convex ℝ (Omega : Set E)) ∧
    (cells.Nonempty ∧ 0 < h ∧ 0 < υ ∧ 0 < σ) ∧
    (∀ K ∈ cells, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      interior K ⊆ (Omega : Set E)) ∧
    (cells : Set (Set E)).PairwiseDisjoint interior ∧
    volume ((Omega : Set E) \ ⋃ K ∈ cells, interior K) = 0 ∧
    (∀ K ∈ cells, Metric.diam K ≤ h) ∧ (∃ K ∈ cells, Metric.diam K = h) ∧
    ∀ K ∈ cells, σ * h ≤ Metric.diam K ∧
      ∃ x₀ : E, ∃ ρ_K > 0, Metric.closedBall x₀ (ρ_K / 2) ⊆ K ∧ Metric.diam K ≤ υ * ρ_K

theorem isConvexCellMeshWith_def (Omega : Opens E) (cells : Finset (Set E)) (h υ σ : ℝ) :
    IsConvexCellMeshWith Omega cells h υ σ =
      (((Omega : Set E).Nonempty ∧ Bornology.IsBounded (Omega : Set E) ∧
          Convex ℝ (Omega : Set E)) ∧
        (cells.Nonempty ∧ 0 < h ∧ 0 < υ ∧ 0 < σ) ∧
        (∀ K ∈ cells, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
          interior K ⊆ (Omega : Set E)) ∧
        (cells : Set (Set E)).PairwiseDisjoint interior ∧
        volume ((Omega : Set E) \ ⋃ K ∈ cells, interior K) = 0 ∧
        (∀ K ∈ cells, Metric.diam K ≤ h) ∧ (∃ K ∈ cells, Metric.diam K = h) ∧
        ∀ K ∈ cells, σ * h ≤ Metric.diam K ∧
          ∃ x₀ : E, ∃ ρ_K > 0, Metric.closedBall x₀ (ρ_K / 2) ⊆ K ∧ Metric.diam K ≤ υ * ρ_K) :=
  rfl

@[simp, grind =]
theorem isConvexCellMeshWith_iff {Omega : Opens E} {cells : Finset (Set E)} {h υ σ : ℝ} :
    IsConvexCellMeshWith Omega cells h υ σ ↔
      ((Omega : Set E).Nonempty ∧ Bornology.IsBounded (Omega : Set E) ∧
          Convex ℝ (Omega : Set E)) ∧
        (cells.Nonempty ∧ 0 < h ∧ 0 < υ ∧ 0 < σ) ∧
        (∀ K ∈ cells, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
          interior K ⊆ (Omega : Set E)) ∧
        (cells : Set (Set E)).PairwiseDisjoint interior ∧
        volume ((Omega : Set E) \ ⋃ K ∈ cells, interior K) = 0 ∧
        (∀ K ∈ cells, Metric.diam K ≤ h) ∧ (∃ K ∈ cells, Metric.diam K = h) ∧
        ∀ K ∈ cells, σ * h ≤ Metric.diam K ∧
          ∃ x₀ : E, ∃ ρ_K > 0, Metric.closedBall x₀ (ρ_K / 2) ⊆ K ∧ Metric.diam K ≤ υ * ρ_K :=
  Iff.rfl

section Projections

variable {Omega : Opens E} {cells : Finset (Set E)} {h υ σ : ℝ}

/-- The underlying domain `Omega` of a convex-cell mesh is nonempty. -/
theorem IsConvexCellMeshWith.omega_nonempty (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    (Omega : Set E).Nonempty :=
  hMesh.1.1

/-- The underlying domain `Omega` of a convex-cell mesh is bounded. -/
theorem IsConvexCellMeshWith.isBounded_omega (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    Bornology.IsBounded (Omega : Set E) :=
  hMesh.1.2.1

/-- The underlying domain `Omega` of a convex-cell mesh is convex. -/
theorem IsConvexCellMeshWith.convex_omega (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    Convex ℝ (Omega : Set E) :=
  hMesh.1.2.2

/-- A convex-cell mesh has at least one cell. -/
theorem IsConvexCellMeshWith.cells_nonempty (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    cells.Nonempty :=
  hMesh.2.1.1

/-- The mesh width `h` of a convex-cell mesh is strictly positive. -/
theorem IsConvexCellMeshWith.h_pos (hMesh : IsConvexCellMeshWith Omega cells h υ σ) : 0 < h :=
  hMesh.2.1.2.1

/-- The shape-regularity constant `υ` of a convex-cell mesh is strictly positive. -/
theorem IsConvexCellMeshWith.upsilon_pos (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    0 < υ :=
  hMesh.2.1.2.2.1

/-- The quasi-uniformity constant `σ` of a convex-cell mesh is strictly positive. -/
theorem IsConvexCellMeshWith.sigma_pos (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    0 < σ :=
  hMesh.2.1.2.2.2

/-- Every cell of a convex-cell mesh is compact. -/
theorem IsConvexCellMeshWith.isCompact_cell (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {K : Set E} (hK : K ∈ cells) : IsCompact K :=
  (hMesh.2.2.1 K hK).1

/-- Every cell of a convex-cell mesh is convex. -/
theorem IsConvexCellMeshWith.convex_cell (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {K : Set E} (hK : K ∈ cells) : Convex ℝ K :=
  (hMesh.2.2.1 K hK).2.1

/-- Every cell of a convex-cell mesh has nonempty interior. -/
theorem IsConvexCellMeshWith.interior_nonempty (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {K : Set E} (hK : K ∈ cells) : (interior K).Nonempty :=
  (hMesh.2.2.1 K hK).2.2.1

/-- Every cell interior of a convex-cell mesh is contained in `Omega`. -/
theorem IsConvexCellMeshWith.interior_subset_omega (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {K : Set E} (hK : K ∈ cells) : interior K ⊆ (Omega : Set E) :=
  (hMesh.2.2.1 K hK).2.2.2

/-- Distinct cells of a convex-cell mesh have disjoint interiors. -/
theorem IsConvexCellMeshWith.pairwiseDisjoint_interior
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    (cells : Set (Set E)).PairwiseDisjoint interior :=
  hMesh.2.2.2.1

/-- The complement in `Omega` of the union of all cell interiors has Lebesgue measure zero. -/
theorem IsConvexCellMeshWith.volume_sdiff_iUnion_interior
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    volume ((Omega : Set E) \ ⋃ K ∈ cells, interior K) = 0 :=
  hMesh.2.2.2.2.1

/-- Every cell of a convex-cell mesh has diameter at most `h`. -/
theorem IsConvexCellMeshWith.diam_le (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {K : Set E} (hK : K ∈ cells) : Metric.diam K ≤ h :=
  hMesh.2.2.2.2.2.1 K hK

/-- Some cell of a convex-cell mesh attains the maximum diameter `h`. -/
theorem IsConvexCellMeshWith.exists_diam_eq (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    ∃ K ∈ cells, Metric.diam K = h :=
  hMesh.2.2.2.2.2.2.1

/-- Every cell of a convex-cell mesh satisfies the quasi-uniformity lower bound
`σ * h ≤ Metric.diam K`. -/
theorem IsConvexCellMeshWith.sigma_mul_h_le_diam (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {K : Set E} (hK : K ∈ cells) : σ * h ≤ Metric.diam K :=
  (hMesh.2.2.2.2.2.2.2 K hK).1

/-- Every cell of a convex-cell mesh contains a closed ball of diameter `ρ_K > 0` satisfying the
shape-regularity bound `Metric.diam K ≤ υ * ρ_K`. -/
theorem IsConvexCellMeshWith.exists_inscribed_closedBall
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {K : Set E} (hK : K ∈ cells) :
    ∃ x₀ : E, ∃ ρ_K > 0, Metric.closedBall x₀ (ρ_K / 2) ⊆ K ∧ Metric.diam K ≤ υ * ρ_K :=
  (hMesh.2.2.2.2.2.2.2 K hK).2

/-- Restricting Lebesgue measure to a bounded open set yields a finite measure. -/
theorem isFiniteMeasure_restrict_of_isBounded (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) :
    IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
  isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hBounded.isCompact_closure.measure_lt_top).ne

/-- Restricting Lebesgue measure to the domain `Omega` of a convex-cell mesh yields a finite
measure. -/
theorem IsConvexCellMeshWith.isFiniteMeasure_restrict
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
  isFiniteMeasure_restrict_of_isBounded Omega hMesh.isBounded_omega

/-- Every cell interior of a convex-cell mesh has strictly positive, finite Lebesgue measure. -/
theorem IsConvexCellMeshWith.volume_interior_pos (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {K : Set E} (hK : K ∈ cells) : 0 < volume (interior K) :=
  isOpen_interior.measure_pos volume (hMesh.interior_nonempty hK)

/-- Every cell interior of a convex-cell mesh has finite Lebesgue measure. -/
theorem IsConvexCellMeshWith.volume_interior_lt_top
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {K : Set E} (hK : K ∈ cells) :
    volume (interior K) < ∞ :=
  (measure_mono interior_subset).trans_lt (hMesh.isCompact_cell hK).measure_lt_top

/-- Every cell interior of a convex-cell mesh has strictly positive real Lebesgue volume. -/
theorem IsConvexCellMeshWith.volume_real_interior_pos
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {K : Set E} (hK : K ∈ cells) :
    0 < volume.real (interior K) :=
  ENNReal.toReal_pos (hMesh.volume_interior_pos hK).ne' (hMesh.volume_interior_lt_top hK).ne

/-- Every cell `K` of a convex-cell mesh is the closure of its interior. -/
theorem IsConvexCellMeshWith.closure_interior_eq
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {K : Set E} (hK : K ∈ cells) :
    closure (interior K) = K := by
  rw [(hMesh.convex_cell hK).closure_interior_eq_closure_of_nonempty_interior
    (hMesh.interior_nonempty hK), (hMesh.isCompact_cell hK).isClosed.closure_eq]

/-- For every cell `K` of a convex-cell mesh, `Metric.diam (interior K) = Metric.diam K`. -/
theorem IsConvexCellMeshWith.diam_interior_eq
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {K : Set E} (hK : K ∈ cells) :
    Metric.diam (interior K) = Metric.diam K := by
  rw [← Metric.diam_closure, hMesh.closure_interior_eq hK]

/-- Every cell `K` of a convex-cell mesh agrees with its interior up to Lebesgue measure zero. -/
theorem IsConvexCellMeshWith.interior_ae_eq_self
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {K : Set E} (hK : K ∈ cells) :
    interior K =ᵐ[volume] K :=
  interior_ae_eq_of_null_frontier ((hMesh.convex_cell hK).addHaar_frontier volume)

/-- The union of all cell interiors of a convex-cell mesh equals `Omega` up to Lebesgue measure
zero. -/
theorem IsConvexCellMeshWith.biUnion_interior_ae_eq_omega
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    (⋃ K ∈ cells, interior K) =ᵐ[volume] (Omega : Set E) := by
  have hsub : (⋃ K ∈ cells, interior K) ⊆ (Omega : Set E) :=
    iUnion₂_subset fun K hK ↦ hMesh.interior_subset_omega hK
  rw [ae_eq_set]
  exact ⟨measure_mono_null (Set.sdiff_eq_empty.2 hsub ▸ Subset.rfl) measure_empty,
    hMesh.volume_sdiff_iUnion_interior⟩

/-- Restricting Lebesgue measure to `Omega` coincides with restricting it to the disjoint union of
all cell interiors. -/
theorem IsConvexCellMeshWith.restrict_omega_eq_restrict_biUnion
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    volume.restrict (Omega : Set E) = volume.restrict (⋃ K ∈ cells, interior K) :=
  Measure.restrict_congr_set hMesh.biUnion_interior_ae_eq_omega.symm

/-- A property holds almost everywhere on `Omega` if and only if it holds almost everywhere on
`interior K` for every cell `K ∈ cells`. -/
theorem IsConvexCellMeshWith.ae_restrict_omega_iff
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {P : E → Prop} :
    (∀ᵐ x ∂volume.restrict (Omega : Set E), P x) ↔
      ∀ K ∈ cells, ∀ᵐ x ∂volume.restrict (interior K), P x := by
  rw [hMesh.restrict_omega_eq_restrict_biUnion]
  exact ae_restrict_biUnion_finset_iff interior cells P

/-- Integrating an integrable scalar or vector function over `Omega` decomposes into the sum of its
integrals over the pairwise disjoint cell interiors. -/
theorem IsConvexCellMeshWith.setIntegral_omega_eq_sum {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {f : E → F}
    (hf : IntegrableOn f (Omega : Set E) volume) :
    ∫ x in (Omega : Set E), f x = ∑ K ∈ cells, ∫ x in interior K, f x := by
  have hf_union : IntegrableOn f (⋃ K ∈ cells, interior K) volume :=
    hf.mono_set (iUnion₂_subset fun K hK ↦ hMesh.interior_subset_omega hK)
  calc ∫ x in (Omega : Set E), f x
      = ∫ x in (⋃ K ∈ cells, interior K), f x := by
        rw [hMesh.restrict_omega_eq_restrict_biUnion]
    _ = ∑ K ∈ cells, ∫ x in interior K, f x :=
        integral_biUnion_finset cells (fun _ _ ↦ isOpen_interior.measurableSet)
          hMesh.pairwiseDisjoint_interior fun K hK ↦
            hf_union.mono_set (subset_iUnion₂ (s := fun K _ ↦ interior K) K hK)

end Projections

/-! ### 2. Piecewise Constant Subspace `p0Submodule` and Cellwise-Average Projection -/

/-- On a bounded open set `Omega`, the restricted Lebesgue measure of any subset is finite. -/
theorem restrict_omega_measure_ne_top (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) (s : Set E) :
    (volume.restrict (Omega : Set E)) s ≠ ∞ := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict_of_isBounded Omega hBounded
  exact measure_ne_top _ _

/-- The `L²(Omega)` class of the indicator function `1_{interior K}` of the interior of a cell
`K : Set E`. -/
def cellIndicatorL2 (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (K : Set E) : Lp ℝ 2 (volume.restrict (Omega : Set E)) :=
  MeasureTheory.indicatorConstLp 2 isOpen_interior.measurableSet
    (restrict_omega_measure_ne_top Omega hBounded (interior K)) (1 : ℝ)

theorem cellIndicatorL2_def (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (K : Set E) :
    cellIndicatorL2 Omega hBounded K =
      MeasureTheory.indicatorConstLp 2 isOpen_interior.measurableSet
        (restrict_omega_measure_ne_top Omega hBounded (interior K)) (1 : ℝ) :=
  rfl

/-- Almost everywhere on `Omega`, `cellIndicatorL2 Omega hBounded K` agrees with the indicator of
`interior K`. -/
theorem cellIndicatorL2_coeFn (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (K : Set E) :
    (cellIndicatorL2 Omega hBounded K : E → ℝ) =ᵐ[volume.restrict (Omega : Set E)]
      (interior K).indicator fun _ ↦ (1 : ℝ) := by
  rw [cellIndicatorL2_def]
  exact MeasureTheory.indicatorConstLp_coeFn

/-- On `interior K ⊆ Omega`, `cellIndicatorL2 Omega hBounded K` equals `1` almost everywhere. -/
theorem cellIndicatorL2_ae_eq_one {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {K : Set E}
    (hK : interior K ⊆ (Omega : Set E)) :
    (cellIndicatorL2 Omega hBounded K : E → ℝ) =ᵐ[volume.restrict (interior K)]
      fun _ ↦ (1 : ℝ) := by
  have hsub := ae_restrict_of_ae_restrict_of_subset hK (cellIndicatorL2_coeFn Omega hBounded K)
  filter_upwards [hsub, ae_restrict_mem isOpen_interior.measurableSet] with x hx hxK
  rw [hx, Set.indicator_of_mem hxK]

/-- On any measurable set `S ⊆ Omega` disjoint from `interior K`, `cellIndicatorL2 Omega hBounded K`
equals `0` almost everywhere. -/
theorem cellIndicatorL2_ae_eq_zero_of_disjoint {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {K S : Set E}
    (hS : S ⊆ (Omega : Set E)) (hSm : MeasurableSet S) (hd : Disjoint (interior K) S) :
    (cellIndicatorL2 Omega hBounded K : E → ℝ) =ᵐ[volume.restrict S] fun _ ↦ (0 : ℝ) := by
  have hsub := ae_restrict_of_ae_restrict_of_subset hS (cellIndicatorL2_coeFn Omega hBounded K)
  filter_upwards [hsub, ae_restrict_mem hSm] with x hx hxS
  rw [hx, Set.indicator_of_notMem (Set.disjoint_right.1 hd hxS)]

/-- The piecewise constant ($P_0$) finite element subspace $U_h \subset L^2(\Omega)$ spanned by the
cell-interior indicator classes `{cellIndicatorL2 Omega hBounded K | K ∈ cells}`. -/
def p0Submodule (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (cells : Finset (Set E)) : Submodule ℝ (Lp ℝ 2 (volume.restrict (Omega : Set E))) :=
  Submodule.span ℝ (cellIndicatorL2 Omega hBounded '' (cells : Set (Set E)))

theorem p0Submodule_def (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (cells : Finset (Set E)) :
    p0Submodule Omega hBounded cells =
      Submodule.span ℝ (cellIndicatorL2 Omega hBounded '' (cells : Set (Set E))) :=
  rfl

@[simp]
theorem cellIndicatorL2_mem_p0Submodule {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {K : Set E}
    (hK : K ∈ cells) :
    cellIndicatorL2 Omega hBounded K ∈ p0Submodule Omega hBounded cells :=
  Submodule.subset_span ⟨K, Finset.mem_coe.2 hK, rfl⟩

/-- The piecewise constant finite element subspace `p0Submodule` is finite-dimensional. -/
instance instFiniteDimensionalP0Submodule (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) (cells : Finset (Set E)) :
    FiniteDimensional ℝ (p0Submodule Omega hBounded cells) :=
  FiniteDimensional.span_of_finite ℝ
    (cells.finite_toSet.image (cellIndicatorL2 Omega hBounded))

/-- Being finite-dimensional over `ℝ`, `p0Submodule` is a complete Hilbert subspace of
`L²(Omega)` (hence admits an orthogonal projection `starProjection`). -/
instance instCompleteSpaceP0Submodule (Omega : Opens E)
    (hBounded : Bornology.IsBounded (Omega : Set E)) (cells : Finset (Set E)) :
    CompleteSpace (p0Submodule Omega hBounded cells) :=
  FiniteDimensional.completeSpace ℝ (p0Submodule Omega hBounded cells)

/-- The piecewise constant subspace `p0Submodule` is topologically closed in `L²(Omega)`. -/
theorem isClosed_p0Submodule (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (cells : Finset (Set E)) :
    IsClosed (p0Submodule Omega hBounded cells : Set (Lp ℝ 2 (volume.restrict (Omega : Set E)))) :=
  (p0Submodule Omega hBounded cells).isClosed_of_finiteDimensional

private theorem sum_smul_cellIndicatorL2_ae_eq {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) (c : Set E → ℝ) {K : Set E}
    (hK : K ∈ cells) :
    (∑ J ∈ cells, c J • cellIndicatorL2 Omega hBounded J :
        Lp ℝ 2 (volume.restrict (Omega : Set E))) =ᵐ[volume.restrict (interior K)]
      fun _ ↦ c K := by
  have hsum := ae_restrict_of_ae_restrict_of_subset (hMesh.interior_subset_omega hK)
    (Lp.coeFn_fun_finsetSum cells fun J ↦ c J • cellIndicatorL2 Omega hBounded J)
  have hterm : ∀ J ∈ cells,
      (c J • cellIndicatorL2 Omega hBounded J : Lp ℝ 2 (volume.restrict (Omega : Set E)))
        =ᵐ[volume.restrict (interior K)]
      fun _ ↦ if J = K then c K else 0 := by
    intro J hJ
    have hsmul := ae_restrict_of_ae_restrict_of_subset (hMesh.interior_subset_omega hK)
      (Lp.coeFn_smul (c J) (cellIndicatorL2 Omega hBounded J))
    by_cases hJK : J = K
    · subst hJK
      filter_upwards [hsmul, cellIndicatorL2_ae_eq_one hBounded (hMesh.interior_subset_omega hK)]
        with x hx1 hx2
      simp [hx1, hx2]
    · have hd : Disjoint (interior J) (interior K) :=
        hMesh.pairwiseDisjoint_interior (Finset.mem_coe.2 hJ) (Finset.mem_coe.2 hK) hJK
      filter_upwards [hsmul, cellIndicatorL2_ae_eq_zero_of_disjoint hBounded
        (hMesh.interior_subset_omega hK) isOpen_interior.measurableSet hd] with x hx1 hx2
      simp [hx1, hx2, hJK]
  have hall : ∀ᵐ x ∂volume.restrict (interior K), ∀ J ∈ cells,
      (c J • cellIndicatorL2 Omega hBounded J) x = if J = K then c K else 0 :=
    (ae_ball_iff cells.countable_toSet).2 fun J hJ ↦ hterm J (Finset.mem_coe.1 hJ)
  filter_upwards [hsum, hall] with x hxsum hxall
  rw [hxsum, Finset.sum_congr rfl fun J hJ ↦ hxall J hJ]
  simp [hK]

/-- On a convex-cell mesh, an `L²(Omega)` class belongs to `p0Submodule` if and only if on every
cell interior `interior K` (`K ∈ cells`) it agrees almost everywhere with a constant. -/
theorem mem_p0Submodule_iff {Omega : Opens E} {hBounded : Bornology.IsBounded (Omega : Set E)}
    {cells : Finset (Set E)} {h υ σ : ℝ} (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))} :
    u_h ∈ p0Submodule Omega hBounded cells ↔
      ∀ K ∈ cells, ∃ c_K : ℝ, u_h =ᵐ[volume.restrict (interior K)] fun _ ↦ c_K := by
  refine ⟨fun hu ↦ ?_, fun hc ↦ ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨K₀, hK₀, rfl⟩ K hK
      by_cases hKK₀ : K₀ = K
      · subst hKK₀
        exact ⟨1, cellIndicatorL2_ae_eq_one hBounded (hMesh.interior_subset_omega hK)⟩
      · have hd : Disjoint (interior K₀) (interior K) :=
          hMesh.pairwiseDisjoint_interior hK₀ (Finset.mem_coe.2 hK) hKK₀
        exact ⟨0, cellIndicatorL2_ae_eq_zero_of_disjoint hBounded
          (hMesh.interior_subset_omega hK) isOpen_interior.measurableSet hd⟩
    · intro K hK
      refine ⟨0, ?_⟩
      exact ae_restrict_of_ae_restrict_of_subset (hMesh.interior_subset_omega hK)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set E)))
    · intro w₁ w₂ _ _ hw₁ hw₂ K hK
      obtain ⟨c₁, hc₁⟩ := hw₁ K hK
      obtain ⟨c₂, hc₂⟩ := hw₂ K hK
      refine ⟨c₁ + c₂, ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hMesh.interior_subset_omega hK)
        (Lp.coeFn_add w₁ w₂), hc₁, hc₂] with x hx h₁ h₂
      rw [hx, Pi.add_apply, h₁, h₂]
    · intro a w _ hw K hK
      obtain ⟨c, hc⟩ := hw K hK
      refine ⟨a * c, ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hMesh.interior_subset_omega hK)
        (Lp.coeFn_smul a w), hc] with x hx h₁
      rw [hx, Pi.smul_apply, h₁, smul_eq_mul]
  · let w : Lp ℝ 2 (volume.restrict (Omega : Set E)) :=
      ∑ K ∈ cells, (⨍ x in interior K, u_h x ∂volume) • cellIndicatorL2 Omega hBounded K
    have hw_mem : w ∈ p0Submodule Omega hBounded cells :=
      Submodule.sum_mem _ fun K hK ↦ Submodule.smul_mem _ _ (cellIndicatorL2_mem_p0Submodule hK)
    suffices u_h = w from this ▸ hw_mem
    refine Lp.ext (hMesh.ae_restrict_omega_iff.2 fun K hK ↦ ?_)
    obtain ⟨c_K, hc_K⟩ := hc K hK
    have hK0 : volume (interior K) ≠ 0 := (hMesh.volume_interior_pos hK).ne'
    have hKtop : volume (interior K) ≠ ∞ := (hMesh.volume_interior_lt_top hK).ne
    have hfin : IsFiniteMeasure (volume.restrict (interior K)) :=
      isFiniteMeasure_restrict.2 hKtop
    have hne : NeZero (volume.restrict (interior K)) :=
      ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
    have havg : (⨍ x in interior K, u_h x ∂volume) = c_K := by
      rw [average_congr hc_K, average_eq, integral_const, measureReal_restrict_apply_univ,
        smul_smul, inv_mul_cancel₀ (hMesh.volume_real_interior_pos hK).ne', one_smul]
    exact hc_K.trans (havg ▸ (sum_smul_cellIndicatorL2_ae_eq hBounded hMesh
      (fun J ↦ ⨍ x in interior J, u_h x ∂volume) hK).symm)

/-- Every piecewise constant element `u_h ∈ p0Submodule` is essentially bounded on `Omega`,
matching $U_h \subset L^\infty(D)$. -/
theorem memLp_top_of_mem_p0Submodule {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hu : u_h ∈ p0Submodule Omega hBounded cells) :
    MemLp u_h ∞ (volume.restrict (Omega : Set E)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Omega : Set E)) := hMesh.isFiniteMeasure_restrict
  have hc := (mem_p0Submodule_iff hMesh).1 hu
  choose c hc_ae using fun K : cells ↦ hc K.1 K.2
  let M : ℝ := ∑ K : cells, |c K|
  refine MemLp.of_bound (Lp.aestronglyMeasurable u_h) M
    (hMesh.ae_restrict_omega_iff.2 fun K hK ↦ ?_)
  filter_upwards [hc_ae ⟨K, hK⟩] with x hx
  rw [hx, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun J : cells ↦ |c J|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ (⟨K, hK⟩ : cells))

/-- Combined characterization of `p0Submodule` matching the source definition
$U_h = \{u_h \in L^\infty(\Omega) : u_h|_K \text{ is constant for each } K \in \mathcal{T}_h\}$. -/
theorem mem_p0Submodule_iff_memLp_top_and_ae_const {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {u_h : Lp ℝ 2 (volume.restrict (Omega : Set E))} :
    u_h ∈ p0Submodule Omega hBounded cells ↔
      MemLp u_h ∞ (volume.restrict (Omega : Set E)) ∧
        ∀ K ∈ cells, ∃ c_K : ℝ, u_h =ᵐ[volume.restrict (interior K)] fun _ ↦ c_K :=
  ⟨fun hu ↦ ⟨memLp_top_of_mem_p0Submodule hMesh hu, (mem_p0Submodule_iff hMesh).1 hu⟩,
    fun h ↦ (mem_p0Submodule_iff hMesh).2 h.2⟩

/-- **Cellwise-average formula for the $L^2(\Omega)$-orthogonal projection onto `p0Submodule`.**
For every `v ∈ L²(Omega)`, `(p0Submodule Omega hBounded cells).starProjection v` is the finite sum
of cell averages $\sum_{K \in \mathcal{T}_h} (\fint_{\mathring{K}} v) \mathbf{1}_{\mathring{K}}$. -/
theorem starProjection_p0Submodule_eq_sum {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    (v : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    (p0Submodule Omega hBounded cells).starProjection v =
      ∑ K ∈ cells, (⨍ x in interior K, v x ∂volume) • cellIndicatorL2 Omega hBounded K := by
  let w : Lp ℝ 2 (volume.restrict (Omega : Set E)) :=
    ∑ K ∈ cells, (⨍ x in interior K, v x ∂volume) • cellIndicatorL2 Omega hBounded K
  have hw_mem : w ∈ p0Submodule Omega hBounded cells :=
    Submodule.sum_mem _ fun K hK ↦ Submodule.smul_mem _ _ (cellIndicatorL2_mem_p0Submodule hK)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem fun z hz ↦ ?_
  refine Submodule.span_induction ?_ (by simp)
    (fun z₁ z₂ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
    (fun a z₁ _ h₁ ↦ by rw [inner_smul_right, h₁, mul_zero]) hz
  rintro _ ⟨K₀, hK₀_coe, rfl⟩
  have hK₀ : K₀ ∈ cells := Finset.mem_coe.1 hK₀_coe
  have hsub₀ : interior K₀ ⊆ (Omega : Set E) := hMesh.interior_subset_omega hK₀
  have hrest₀ : (volume.restrict (Omega : Set E)).restrict (interior K₀) =
      volume.restrict (interior K₀) :=
    Measure.restrict_restrict_of_subset hsub₀
  have hinner_v : ⟪cellIndicatorL2 Omega hBounded K₀, v⟫_ℝ = ∫ x in interior K₀, v x ∂volume := by
    rw [cellIndicatorL2_def, L2.inner_indicatorConstLp_one, hrest₀]
  have hinner_w : ⟪cellIndicatorL2 Omega hBounded K₀, w⟫_ℝ = ∫ x in interior K₀, v x ∂volume := by
    dsimp only [w]
    rw [inner_sum, Finset.sum_eq_single K₀]
    · rw [inner_smul_right, cellIndicatorL2_def,
        L2.inner_indicatorConstLp_one_indicatorConstLp_one isOpen_interior.measurableSet
          isOpen_interior.measurableSet
          (restrict_omega_measure_ne_top Omega hBounded (interior K₀))
          (restrict_omega_measure_ne_top Omega hBounded (interior K₀)),
        Set.inter_self]
      have hvol_eq : (volume.restrict (Omega : Set E)).real (interior K₀) =
          volume.real (interior K₀) := by
        rw [← measureReal_restrict_apply_univ, hrest₀, measureReal_restrict_apply_univ]
      have hfin₀ : IsFiniteMeasure (volume.restrict (interior K₀)) :=
        isFiniteMeasure_restrict.2 (hMesh.volume_interior_lt_top hK₀).ne
      rw [hvol_eq, mul_comm, ← smul_eq_mul, ← measureReal_restrict_apply_univ]
      exact measure_smul_average (volume.restrict (interior K₀)) v
    · intro K hK hKK₀
      have hd : Disjoint (interior K₀) (interior K) :=
        hMesh.pairwiseDisjoint_interior hK₀_coe (Finset.mem_coe.2 hK) (Ne.symm hKK₀)
      rw [inner_smul_right, cellIndicatorL2_def, cellIndicatorL2_def,
        L2.inner_indicatorConstLp_one_indicatorConstLp_one isOpen_interior.measurableSet
          isOpen_interior.measurableSet
          (restrict_omega_measure_ne_top Omega hBounded (interior K₀))
          (restrict_omega_measure_ne_top Omega hBounded (interior K)),
        hd.inter_eq, measureReal_empty]
      simp
    · exact fun hnot ↦ absurd hK₀ hnot
  rw [real_inner_comm, inner_sub_right, hinner_v, hinner_w, sub_self]

/-- On the interior of each cell `K ∈ cells`, the $L^2(\Omega)$-orthogonal projection onto
`p0Submodule` equals the cell average $\fint_{\mathring{K}} v$ almost everywhere. -/
theorem starProjection_p0Submodule_ae_eq_setAverage {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    (v : Lp ℝ 2 (volume.restrict (Omega : Set E))) {K : Set E} (hK : K ∈ cells) :
    ((p0Submodule Omega hBounded cells).starProjection v : E → ℝ)
      =ᵐ[volume.restrict (interior K)] fun _ ↦ ⨍ x in interior K, v x ∂volume := by
  rw [starProjection_p0Submodule_eq_sum hBounded hMesh v]
  exact sum_smul_cellIndicatorL2_ae_eq hBounded hMesh
    (fun J ↦ ⨍ x in interior J, v x ∂volume) hK

/-! ### 3. Order, Lattice, Constant, and $L^1$ Stability of the Cellwise-Average Projection -/

/-- The cellwise-average projection onto `p0Submodule` is order-preserving with respect to the
almost-everywhere partial order on $L^2(\Omega)$. -/
theorem starProjection_p0Submodule_mono {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {v₁ v₂ : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hle : v₁ ≤ v₂) :
    (p0Submodule Omega hBounded cells).starProjection v₁ ≤
      (p0Submodule Omega hBounded cells).starProjection v₂ := by
  rw [← Lp.coeFn_le] at hle ⊢
  refine hMesh.ae_restrict_omega_iff.2 fun K hK ↦ ?_
  have hsub : interior K ⊆ (Omega : Set E) := hMesh.interior_subset_omega hK
  have hle_K : (v₁ : E → ℝ) ≤ᵐ[volume.restrict (interior K)] v₂ :=
    ae_restrict_of_ae_restrict_of_subset hsub hle
  have hfin : IsFiniteMeasure (volume.restrict (Omega : Set E)) := hMesh.isFiniteMeasure_restrict
  have hint₁ : IntegrableOn v₁ (interior K) volume :=
    ((Lp.memLp v₁).integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hint₂ : IntegrableOn v₂ (interior K) volume :=
    ((Lp.memLp v₂).integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)
  have havg_le : (⨍ x in interior K, v₁ x ∂volume) ≤ ⨍ x in interior K, v₂ x ∂volume := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae hint₁ hint₂ hle_K)
      (inv_nonneg.2 measureReal_nonneg)
  filter_upwards [starProjection_p0Submodule_ae_eq_setAverage hBounded hMesh v₁ hK,
    starProjection_p0Submodule_ae_eq_setAverage hBounded hMesh v₂ hK] with x hx₁ hx₂
  rw [hx₁, hx₂]
  exact havg_le

/-- Box-constraint invariance of the cellwise-average projection: if `v ∈ [l, u]` in $L^2(\Omega)$,
then $\Pi_h v \in U_h \cap [\Pi_h l, \Pi_h u]$. -/
theorem starProjection_p0Submodule_mem_inter_Icc {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {l u v : Lp ℝ 2 (volume.restrict (Omega : Set E))} (hv : v ∈ Set.Icc l u) :
    (p0Submodule Omega hBounded cells).starProjection v ∈
      (p0Submodule Omega hBounded cells : Set (Lp ℝ 2 (volume.restrict (Omega : Set E)))) ∩
        Set.Icc ((p0Submodule Omega hBounded cells).starProjection l)
          ((p0Submodule Omega hBounded cells).starProjection u) :=
  ⟨Submodule.starProjection_apply_mem _ v,
    starProjection_p0Submodule_mono hMesh hv.1,
    starProjection_p0Submodule_mono hMesh hv.2⟩

/-- Every constant function in $L^2(\Omega)$ belongs to `p0Submodule`. -/
theorem const_mem_p0Submodule {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    [IsFiniteMeasure (volume.restrict (Omega : Set E))] (c : ℝ) :
    Lp.const 2 (volume.restrict (Omega : Set E)) c ∈ p0Submodule Omega hBounded cells := by
  refine (mem_p0Submodule_iff hMesh).2 fun K hK ↦ ⟨c, ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset (hMesh.interior_subset_omega hK)
    (Lp.coeFn_const 2 (volume.restrict (Omega : Set E)) c)

/-- The cellwise-average projection fixes every constant function in $L^2(\Omega)$. -/
theorem starProjection_p0Submodule_const {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    [IsFiniteMeasure (volume.restrict (Omega : Set E))] (c : ℝ) :
    (p0Submodule Omega hBounded cells).starProjection
        (Lp.const 2 (volume.restrict (Omega : Set E)) c) =
      Lp.const 2 (volume.restrict (Omega : Set E)) c :=
  Submodule.starProjection_eq_self_iff.2 (const_mem_p0Submodule hMesh c)

/-- The piecewise constant subspace `p0Submodule` is closed under pointwise supremum `⊔`. -/
theorem sup_mem_p0Submodule {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {u₁ u₂ : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hu₁ : u₁ ∈ p0Submodule Omega hBounded cells)
    (hu₂ : u₂ ∈ p0Submodule Omega hBounded cells) :
    u₁ ⊔ u₂ ∈ p0Submodule Omega hBounded cells := by
  refine (mem_p0Submodule_iff hMesh).2 fun K hK ↦ ?_
  obtain ⟨c₁, hc₁⟩ := (mem_p0Submodule_iff hMesh).1 hu₁ K hK
  obtain ⟨c₂, hc₂⟩ := (mem_p0Submodule_iff hMesh).1 hu₂ K hK
  refine ⟨c₁ ⊔ c₂, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hMesh.interior_subset_omega hK)
    (Lp.coeFn_sup u₁ u₂), hc₁, hc₂] with x hx h₁ h₂
  rw [hx, Pi.sup_apply, h₁, h₂]

/-- The piecewise constant subspace `p0Submodule` is closed under pointwise infimum `⊓`. -/
theorem inf_mem_p0Submodule {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {u₁ u₂ : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hu₁ : u₁ ∈ p0Submodule Omega hBounded cells)
    (hu₂ : u₂ ∈ p0Submodule Omega hBounded cells) :
    u₁ ⊓ u₂ ∈ p0Submodule Omega hBounded cells := by
  refine (mem_p0Submodule_iff hMesh).2 fun K hK ↦ ?_
  obtain ⟨c₁, hc₁⟩ := (mem_p0Submodule_iff hMesh).1 hu₁ K hK
  obtain ⟨c₂, hc₂⟩ := (mem_p0Submodule_iff hMesh).1 hu₂ K hK
  refine ⟨c₁ ⊓ c₂, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hMesh.interior_subset_omega hK)
    (Lp.coeFn_inf u₁ u₂), hc₁, hc₂] with x hx h₁ h₂
  rw [hx, Pi.inf_apply, h₁, h₂]

/-- The piecewise constant subspace `p0Submodule` is closed under pointwise absolute value `|·|`. -/
theorem abs_mem_p0Submodule {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    {u : Lp ℝ 2 (volume.restrict (Omega : Set E))}
    (hu : u ∈ p0Submodule Omega hBounded cells) :
    |u| ∈ p0Submodule Omega hBounded cells :=
  sup_mem_p0Submodule hMesh hu ((p0Submodule Omega hBounded cells).neg_mem hu)

/-- **$L^1(\Omega)$ contractivity of the cellwise-average projection**: for every
`u ∈ L²(Omega)`, `∫ x in Omega, |Π_h u x| ≤ ∫ x in Omega, |u x|`. -/
theorem setIntegral_abs_starProjection_p0Submodule_le {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ)
    (u : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    ∫ x in (Omega : Set E), |(p0Submodule Omega hBounded cells).starProjection u x| ≤
      ∫ x in (Omega : Set E), |u x| := by
  have hfin : IsFiniteMeasure (volume.restrict (Omega : Set E)) := hMesh.isFiniteMeasure_restrict
  set pu := (p0Submodule Omega hBounded cells).starProjection u
  have hint_pu : IntegrableOn (fun x ↦ |pu x|) (Omega : Set E) volume :=
    ((Lp.memLp pu).integrable one_le_two).abs
  have hint_u : IntegrableOn (fun x ↦ |u x|) (Omega : Set E) volume :=
    ((Lp.memLp u).integrable one_le_two).abs
  rw [hMesh.setIntegral_omega_eq_sum hint_pu, hMesh.setIntegral_omega_eq_sum hint_u]
  refine Finset.sum_le_sum fun K hK ↦ ?_
  have hfin_K : IsFiniteMeasure (volume.restrict (interior K)) :=
    isFiniteMeasure_restrict.2 (hMesh.volume_interior_lt_top hK).ne
  have hae_K := starProjection_p0Submodule_ae_eq_setAverage hBounded hMesh u hK
  have hint_K : IntegrableOn u (interior K) volume :=
    ((Lp.memLp u).integrable one_le_two).mono_measure
      (Measure.restrict_mono (hMesh.interior_subset_omega hK) le_rfl)
  calc ∫ x in interior K, |pu x|
      = ∫ _x in interior K, |⨍ y in interior K, u y ∂volume| :=
        integral_congr_ae (hae_K.mono fun x hx ↦ congrArg abs hx)
    _ = volume.real (interior K) * |⨍ y in interior K, u y ∂volume| := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    _ = |volume.real (interior K) * ⨍ y in interior K, u y ∂volume| := by
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    _ = |∫ y in interior K, u y| := by
        rw [← smul_eq_mul, ← measureReal_restrict_apply_univ, measure_smul_average]
    _ ≤ ∫ y in interior K, |u y| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (u : E → ℝ)
          (μ := volume.restrict (interior K))

/-! ### 4. Poincaré $P_0$-Projection Error Bounds -/

/-- Cellwise and global $H^1$-to-$L^2$ Poincaré error bounds for the $L^2(\Omega)$-orthogonal
projection onto `p0Submodule` with constant `c_Pi > 0` and mesh width `h`. -/
def HasP0PoincareBound (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (cells : Finset (Set E)) (h c_Pi : ℝ) : Prop :=
  0 < c_Pi ∧
    ∀ v : TauCeti.W1p volume Omega 2,
      (∀ K ∈ cells,
        ∫ x in interior K,
            ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) x -
              TauCeti.W1p.value v x) ^ 2 ≤
          (c_Pi * Metric.diam K) ^ 2 * ∫ x in interior K, ‖TauCeti.W1p.gradient v x‖ ^ 2) ∧
      ‖(p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) -
          TauCeti.W1p.value v‖ ≤
        c_Pi * h * ‖TauCeti.W1p.gradient v‖

theorem hasP0PoincareBound_def (Omega : Opens E) (hBounded : Bornology.IsBounded (Omega : Set E))
    (cells : Finset (Set E)) (h c_Pi : ℝ) :
    HasP0PoincareBound Omega hBounded cells h c_Pi =
      (0 < c_Pi ∧
        ∀ v : TauCeti.W1p volume Omega 2,
          (∀ K ∈ cells,
            ∫ x in interior K,
                ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) x -
                  TauCeti.W1p.value v x) ^ 2 ≤
              (c_Pi * Metric.diam K) ^ 2 * ∫ x in interior K, ‖TauCeti.W1p.gradient v x‖ ^ 2) ∧
          ‖(p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) -
              TauCeti.W1p.value v‖ ≤
            c_Pi * h * ‖TauCeti.W1p.gradient v‖) :=
  rfl

@[simp, grind =]
theorem hasP0PoincareBound_iff {Omega : Opens E} {hBounded : Bornology.IsBounded (Omega : Set E)}
    {cells : Finset (Set E)} {h c_Pi : ℝ} :
    HasP0PoincareBound Omega hBounded cells h c_Pi ↔
      0 < c_Pi ∧
        ∀ v : TauCeti.W1p volume Omega 2,
          (∀ K ∈ cells,
            ∫ x in interior K,
                ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) x -
                  TauCeti.W1p.value v x) ^ 2 ≤
              (c_Pi * Metric.diam K) ^ 2 * ∫ x in interior K, ‖TauCeti.W1p.gradient v x‖ ^ 2) ∧
          ‖(p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) -
              TauCeti.W1p.value v‖ ≤
            c_Pi * h * ‖TauCeti.W1p.gradient v‖ :=
  Iff.rfl

/-- The Poincaré projection constant `c_Pi` is strictly positive. -/
theorem HasP0PoincareBound.c_Pi_pos {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h c_Pi : ℝ}
    (hP : HasP0PoincareBound Omega hBounded cells h c_Pi) : 0 < c_Pi :=
  hP.1

/-- Cellwise squared $L^2(\mathring{K})$ projection error bound from `HasP0PoincareBound`. -/
theorem HasP0PoincareBound.setIntegral_sub_sq_le {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h c_Pi : ℝ}
    (hP : HasP0PoincareBound Omega hBounded cells h c_Pi)
    (v : TauCeti.W1p volume Omega 2) {K : Set E} (hK : K ∈ cells) :
    ∫ x in interior K,
        ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) x -
          TauCeti.W1p.value v x) ^ 2 ≤
      (c_Pi * Metric.diam K) ^ 2 * ∫ x in interior K, ‖TauCeti.W1p.gradient v x‖ ^ 2 :=
  (hP.2 v).1 K hK

/-- Global $L^2(\Omega)$ projection error bound `‖Π_h v - v‖ ≤ c_Pi * h * ‖∇v‖` from
`HasP0PoincareBound`. -/
theorem HasP0PoincareBound.norm_starProjection_sub_le {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h c_Pi : ℝ}
    (hP : HasP0PoincareBound Omega hBounded cells h c_Pi)
    (v : TauCeti.W1p volume Omega 2) :
    ‖(p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) -
        TauCeti.W1p.value v‖ ≤
      c_Pi * h * ‖TauCeti.W1p.gradient v‖ :=
  (hP.2 v).2

/-- Symmetric global $L^2(\Omega)$ projection error bound `‖v - Π_h v‖ ≤ c_Pi * h * ‖∇v‖`. -/
theorem HasP0PoincareBound.norm_sub_starProjection_le {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h c_Pi : ℝ}
    (hP : HasP0PoincareBound Omega hBounded cells h c_Pi)
    (v : TauCeti.W1p volume Omega 2) :
    ‖TauCeti.W1p.value v -
        (p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v)‖ ≤
      c_Pi * h * ‖TauCeti.W1p.gradient v‖ := by
  rw [norm_sub_rev]
  exact hP.norm_starProjection_sub_le v

/-- Summing the cellwise $P_0$ Poincaré estimates over all `K ∈ cells` of a convex-cell mesh
yields the global $L^2(\Omega)$ estimate and hence `HasP0PoincareBound`. -/
theorem hasP0PoincareBound_of_cellwise {Omega : Opens E}
    {hBounded : Bornology.IsBounded (Omega : Set E)} {cells : Finset (Set E)} {h υ σ c_Pi : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) (hc : 0 < c_Pi)
    (hcell : ∀ (v : TauCeti.W1p volume Omega 2), ∀ K ∈ cells,
      ∫ x in interior K,
          ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) x -
            TauCeti.W1p.value v x) ^ 2 ≤
        (c_Pi * Metric.diam K) ^ 2 * ∫ x in interior K, ‖TauCeti.W1p.gradient v x‖ ^ 2) :
    HasP0PoincareBound Omega hBounded cells h c_Pi := by
  refine ⟨hc, fun v ↦ ⟨hcell v, ?_⟩⟩
  set pv := (p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v)
  set d := pv - TauCeti.W1p.value v
  have hd_sq_eq : ‖d‖ ^ 2 = ∫ x in (Omega : Set E), (pv x - TauCeti.W1p.value v x) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq d]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub pv (TauCeti.W1p.value v)] with x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have hd_int :
      IntegrableOn (fun x ↦ (pv x - TauCeti.W1p.value v x) ^ 2) (Omega : Set E) volume := by
    refine ((Lp.memLp d).integrable_sq).congr ?_
    filter_upwards [Lp.coeFn_sub pv (TauCeti.W1p.value v)] with x hx
    rw [hx, Pi.sub_apply]
  have hg_int : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient v x‖ ^ 2) (Omega : Set E) volume :=
    (Lp.memLp (TauCeti.W1p.gradient v)).norm.integrable_sq
  have hsq_le : ‖d‖ ^ 2 ≤ (c_Pi * h * ‖TauCeti.W1p.gradient v‖) ^ 2 := by
    rw [hd_sq_eq, hMesh.setIntegral_omega_eq_sum hd_int, mul_pow,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v,
      hMesh.setIntegral_omega_eq_sum hg_int, Finset.mul_sum]
    refine Finset.sum_le_sum fun K hK ↦ (hcell v K hK).trans ?_
    have hg_nn : 0 ≤ ∫ x in interior K, ‖TauCeti.W1p.gradient v x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hdiam_le : c_Pi * Metric.diam K ≤ c_Pi * h :=
      mul_le_mul_of_nonneg_left (hMesh.diam_le hK) hc.le
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hc.le Metric.diam_nonneg) hdiam_le 2) hg_nn
  have hrhs_nn : 0 ≤ c_Pi * h * ‖TauCeti.W1p.gradient v‖ :=
    mul_nonneg (mul_nonneg hc.le hMesh.h_pos.le) (norm_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) hrhs_nn).1 hsq_le

/-- **General shape-regular convex-cell Poincaré $P_0$-projection theorem**: every shape-regular,
quasi-uniform convex-cell mesh on a finite-dimensional real inner product space `E` satisfies
`HasP0PoincareBound` with explicit constant `(2 * υ) ^ Module.finrank ℝ E > 0`, covering both
one-dimensional interval meshes and two-dimensional triangular meshes (as well as convex polytopal
meshes in any dimension). -/
theorem hasP0PoincareBound_of_isConvexCellMeshWith {Omega : Opens E}
    (hBounded : Bornology.IsBounded (Omega : Set E)) {cells : Finset (Set E)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    HasP0PoincareBound Omega hBounded cells h ((2 * υ) ^ finrank ℝ E) := by
  set d := finrank ℝ E
  set c_Pi : ℝ := (2 * υ) ^ d
  have hc_pos : 0 < c_Pi := pow_pos (mul_pos zero_lt_two hMesh.upsilon_pos) d
  refine hasP0PoincareBound_of_cellwise hMesh hc_pos fun v K hK ↦ ?_
  let U_K : Opens E := ⟨interior K, isOpen_interior⟩
  have hU_le : U_K ≤ Omega := hMesh.interior_subset_omega hK
  set u_K : TauCeti.W1p volume U_K 2 := TauCeti.W1p.restrictL hU_le v
  have hval_ae : TauCeti.W1p.value u_K =ᵐ[volume.restrict (interior K)] TauCeti.W1p.value v :=
    TauCeti.W1p.value_restrictL_ae hU_le v
  have hgrad_ae : TauCeti.W1p.gradient u_K =ᵐ[volume.restrict (interior K)]
      TauCeti.W1p.gradient v :=
    TauCeti.W1p.gradient_restrictL_ae hU_le v
  set m := ⨍ y in interior K, TauCeti.W1p.value v y ∂volume
  have hm_eq : (⨍ y in interior K, TauCeti.W1p.value u_K y ∂volume) = m := average_congr hval_ae
  have hPW := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex (Omega := U_K) (S := interior K)
    (p := 2) (by simp) (hMesh.convex_cell hK).interior
    ((hMesh.isCompact_cell hK).isBounded.subset interior_subset)
    isOpen_interior.measurableSet.nullMeasurableSet subset_rfl
    (hMesh.volume_interior_pos hK).ne' u_K
  rw [hm_eq] at hPW
  obtain ⟨x₀, ρ_K, hρ_pos, hball_sub, hdiam_le⟩ := hMesh.exists_inscribed_closedBall hK
  have hopen_sub : Metric.ball x₀ (ρ_K / 2) ⊆ interior K :=
    interior_maximal (Metric.ball_subset_closedBall.trans hball_sub) Metric.isOpen_ball
  have hvol_ball : volume.real (Metric.ball x₀ (ρ_K / 2)) =
      (ρ_K / 2) ^ d * volume.real (Metric.ball (0 : E) 1) :=
    Measure.addHaar_real_ball_of_pos volume x₀ (half_pos hρ_pos)
  have hvol_le :
      (ρ_K / 2) ^ d * volume.real (Metric.ball (0 : E) 1) ≤ volume.real (interior K) := by
    rw [← hvol_ball]
    exact measureReal_mono hopen_sub (hMesh.volume_interior_lt_top hK).ne
  have hconst_le : volume.real (Metric.ball (0 : E) 1) *
        Metric.diam (interior K) ^ (d + 1) / volume.real (interior K) ≤
      c_Pi * Metric.diam K := by
    rw [hMesh.diam_interior_eq hK, div_le_iff₀ (hMesh.volume_real_interior_pos hK)]
    have hpow : (υ * ρ_K) ^ d = c_Pi * (ρ_K / 2) ^ d := by
      dsimp only [c_Pi]
      rw [← mul_pow]
      congr 1
      ring
    calc volume.real (Metric.ball (0 : E) 1) * Metric.diam K ^ (d + 1)
        = volume.real (Metric.ball (0 : E) 1) * (Metric.diam K ^ d * Metric.diam K) := by
          rw [pow_succ]
      _ ≤ volume.real (Metric.ball (0 : E) 1) * ((υ * ρ_K) ^ d * Metric.diam K) := by
          gcongr
      _ = c_Pi * Metric.diam K * ((ρ_K / 2) ^ d * volume.real (Metric.ball (0 : E) 1)) := by
          rw [hpow]
          ring
      _ ≤ c_Pi * Metric.diam K * volume.real (interior K) :=
          mul_le_mul_of_nonneg_left hvol_le (mul_nonneg hc_pos.le Metric.diam_nonneg)
  have hfin_K : IsFiniteMeasure (volume.restrict (interior K)) :=
    isFiniteMeasure_restrict.2 (hMesh.volume_interior_lt_top hK).ne
  have hmem : MemLp (fun x ↦ TauCeti.W1p.value u_K x - m) 2 (volume.restrict (interior K)) :=
    (Lp.memLp (TauCeti.W1p.value u_K)).sub (memLp_const m)
  have hPW' : eLpNorm (fun x ↦ TauCeti.W1p.value u_K x - m) 2 (volume.restrict (interior K)) ≤
      ENNReal.ofReal (c_Pi * Metric.diam K) * ‖TauCeti.W1p.gradient u_K‖ₑ :=
    hPW.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hconst_le) le_rfl)
  have hnorm_le : ‖hmem.toLp _‖ ≤ c_Pi * Metric.diam K * ‖TauCeti.W1p.gradient u_K‖ := by
    have hprod_nn : 0 ≤ c_Pi * Metric.diam K := mul_nonneg hc_pos.le Metric.diam_nonneg
    rw [Lp.norm_toLp, ← toReal_eNorm (TauCeti.W1p.gradient u_K),
      ← ENNReal.toReal_ofReal hprod_nn, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) hPW'
  have hLHS : ∫ x in interior K,
      ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) x -
        TauCeti.W1p.value v x) ^ 2 = ‖hmem.toLp _‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [starProjection_p0Submodule_ae_eq_setAverage hBounded hMesh
      (TauCeti.W1p.value v) hK, hmem.coeFn_toLp, hval_ae] with x hproj htoLp hvx
    rw [hproj, htoLp, hvx, Real.norm_eq_abs, sq_abs]
    ring
  have hRHS : ‖TauCeti.W1p.gradient u_K‖ ^ 2 =
      ∫ x in interior K, ‖TauCeti.W1p.gradient v x‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u_K]
    exact integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hLHS, ← hRHS, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

end ConvexCellMesh

/-! ### 5. Sharp One-Dimensional $1/\pi$ Wirtinger Bound and Equidistant Unit-Interval Mesh -/

section OneDimensional

/-- Every cell `K` of a one-dimensional convex-cell mesh is a non-degenerate closed interval
`Set.Icc a_K b_K` with `a_K < b_K`. -/
theorem IsConvexCellMeshWith.exists_eq_Icc_of_mem {Omega : Opens ℝ} {cells : Finset (Set ℝ)}
    {h υ σ : ℝ} (hMesh : IsConvexCellMeshWith Omega cells h υ σ) {K : Set ℝ} (hK : K ∈ cells) :
    ∃ a_K b_K : ℝ, a_K < b_K ∧ K = Set.Icc a_K b_K := by
  have hcomp : IsCompact K := hMesh.isCompact_cell hK
  have hne : K.Nonempty := (hMesh.interior_nonempty hK).mono interior_subset
  let a_K : ℝ := sInf K
  let b_K : ℝ := sSup K
  have ha_mem : a_K ∈ K := hcomp.isClosed.csInf_mem hne hcomp.bddBelow
  have hb_mem : b_K ∈ K := hcomp.isClosed.csSup_mem hne hcomp.bddAbove
  have hK_eq : K = Set.Icc a_K b_K := Subset.antisymm
    (fun x hx ↦ ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩)
    ((hMesh.convex_cell hK).isPreconnected.ordConnected.out ha_mem hb_mem)
  have hab : a_K < b_K := by
    have hint := hMesh.interior_nonempty hK
    rw [hK_eq, interior_Icc] at hint
    exact nonempty_Ioo.1 hint
  exact ⟨a_K, b_K, hab, hK_eq⟩

private lemma integral_reflect_left {a b : ℝ} {g : ℝ → ℝ} :
    ∫ t in (2 * a - b)..a, g (2 * a - t) = ∫ s in a..b, g s := by
  have hsub := intervalIntegral.integral_comp_sub_left g (2 * a) (a := 2 * a - b) (b := a)
  rw [show 2 * a - (2 * a - b) = b by ring, show 2 * a - a = a by ring] at hsub
  exact hsub

private lemma intervalIntegrable_reflect_left {a b : ℝ} {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t ↦ g (2 * a - t)) volume (2 * a - b) a := by
  have h1 := hg.symm.comp_sub_left (2 * a)
  rw [show 2 * a - a = a by ring, show 2 * a - b = 2 * a - b by ring] at h1
  simpa only [sub_sub_cancel] using h1

private lemma integral_sub_average_sq_le_wirtinger_interval {a b : ℝ} (hab : a < b)
    (u : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in a..b, (TauCeti.W1p.value u x - ⨍ y in a..b, (TauCeti.W1p.value u : ℝ → ℝ) y) ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, TauCeti.W1p.gradient u x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict
      ((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
  set m := ⨍ y in a..b, (TauCeti.W1p.value u : ℝ → ℝ) y
  let f : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hab u (Set.projIcc a b hab.le x)
  let f' : ℝ → ℝ := TauCeti.W1p.gradient u
  have hf_cont : Continuous f :=
    (TauCeti.W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hf_ae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u
  have hm_eq : m = ⨍ y in a..b, f y := by
    simp only [m, interval_average_eq]
    congr 1
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hf_ae
  have hf'_memLp : MemLp f' 2 (volume.restrict (Set.Ioo a b)) := Lp.memLp _
  have hf'_ii : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (hf'_memLp.integrable one_le_two)
  have hf'2_ii : IntervalIntegrable (fun x ↦ f' x ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (by
      change Integrable (fun x ↦ f' x ^ 2) (volume.restrict (Set.Ioo a b))
      simpa only [Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
        (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq)
  let F' : ℝ → ℝ := fun t ↦ if t < a then -f' (2 * a - t) else f' t
  let F : ℝ → ℝ := fun t ↦ f a + ∫ s in a..t, F' s
  have ha_mem : a ∈ Set.uIcc (2 * a - b) b := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by linarith, hab.le⟩
  have hF'_L : IntervalIntegrable F' volume (2 * a - b) a := by
    refine (intervalIntegrable_reflect_left hf'_ii).neg.congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume a),
      ae_restrict_mem measurableSet_uIoc] with t hne ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne ht.2 hne) h).symm
  have hF'_R : IntervalIntegrable F' volume a b := by
    refine hf'_ii.congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
    rw [Set.uIoc_of_le hab.le] at ht
    exact (ite_eq_right_iff.mpr fun h ↦ absurd ht.1.le (not_le.mpr h)).symm
  have hF'_ii : IntervalIntegrable F' volume (2 * a - b) b := hF'_L.trans hF'_R
  have hF_AC : AbsolutelyContinuousOnInterval F (2 * a - b) b :=
    (LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval.fun_add
      (hF'_ii.absolutelyContinuousOnInterval_intervalIntegral ha_mem)
  have hF_deriv : ∀ᵐ t, t ∈ Set.uIoc (2 * a - b) b → HasDerivAt F (F' t) t :=
    hF'_ii.ae_hasDerivAt_integral.mono fun t ht hmem ↦
      (ht (Set.uIoc_subset_uIcc hmem) a ha_mem).const_add (f a)
  have hF_eq_right : ∀ t ∈ Set.Icc a b, F t = f t := fun t ht ↦ by
    have hsplit : ∫ s in a..t, F' s = ∫ s in a..t, f' s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le ht.1] at hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd hs.1.le (not_le.mpr h)
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
    change f a + ∫ s in a..t, F' s = f t
    rw [hsplit]
    dsimp only [f, f']
    rw [Set.projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), Set.projIcc_of_mem hab.le ht, hftc]
    ring
  have hF_eq_left : ∀ t ∈ Set.Icc (2 * a - b) a, F t = f (2 * a - t) := fun t ht ↦ by
    have h2at : 2 * a - t ∈ Set.Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hsplit : ∫ s in a..t, F' s = -∫ s in a..t, f' (2 * a - s) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume a] with s hne hs
      rw [Set.uIoc_of_ge ht.2] at hs
      simp [F', lt_of_le_of_ne hs.2 hne]
    have hcomp := intervalIntegral.integral_comp_sub_left f' (2 * a) (a := a) (b := t)
    simp only [show 2 * a - a = a by ring] at hcomp
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨2 * a - t, h2at⟩
    change f a + ∫ s in a..t, F' s = f (2 * a - t)
    rw [hsplit, hcomp, intervalIntegral.integral_symm, neg_neg]
    dsimp only [f, f']
    rw [Set.projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), Set.projIcc_of_mem hab.le h2at, hftc]
    ring
  have hFab : F (2 * a - b) = F b := by
    rw [hF_eq_left (2 * a - b) ⟨le_rfl, by linarith⟩, hF_eq_right b (right_mem_Icc.2 hab.le)]
    simp [show 2 * a - (2 * a - b) = b by ring]
  have hL2 : IntervalIntegrable (fun t ↦ F' t ^ 2) volume (2 * a - b) a := by
    refine (intervalIntegrable_reflect_left hf'2_ii).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume a),
      ae_restrict_mem measurableSet_uIoc] with t hne ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    simp [F', lt_of_le_of_ne ht.2 hne]
  have hR2 : IntervalIntegrable (fun t ↦ F' t ^ 2) volume a b := by
    refine hf'2_ii.congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
    rw [Set.uIoc_of_le hab.le] at ht
    simp [F', not_lt.2 ht.1.le]
  have hF'2_ii : IntervalIntegrable (fun t ↦ F' t ^ 2) volume (2 * a - b) b := hL2.trans hR2
  have hF'_memLp : MemLp F' 2 (volume.restrict (Set.Ioc (2 * a - b) b)) := by
    have hmeas : AEStronglyMeasurable F' (volume.restrict (Set.Ioc (2 * a - b) b)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : 2 * a - b ≤ b)).1
        hF'_ii).aestronglyMeasurable
    have h2 : Integrable (fun t ↦ F' t ^ 2) (volume.restrict (Set.Ioc (2 * a - b) b)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : 2 * a - b ≤ b)).1 hF'2_ii
    exact (memLp_two_iff_integrable_sq hmeas).2 h2
  have hRHS : ∫ t in (2 * a - b)..b, F' t ^ 2 = 2 * ∫ x in a..b, f' x ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hL2 hR2]
    have hL_eq : ∫ t in (2 * a - b)..a, F' t ^ 2 = ∫ x in a..b, f' x ^ 2 := by
      have hc : ∫ t in (2 * a - b)..a, F' t ^ 2 = ∫ t in (2 * a - b)..a, f' (2 * a - t) ^ 2 := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume a] with t hne ht
        rw [Set.uIoc_of_le (by linarith)] at ht
        simp [F', lt_of_le_of_ne ht.2 hne]
      rw [hc]
      exact integral_reflect_left (g := fun x ↦ f' x ^ 2)
    have hR_eq : ∫ t in a..b, F' t ^ 2 = ∫ x in a..b, f' x ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hab.le] at ht
      simp [F', not_lt.2 ht.1.le]
    rw [hL_eq, hR_eq, two_mul]
  have hF_cont : ContinuousOn F (Set.Icc (2 * a - b) b) := by
    simpa only [Set.uIcc_of_le (by linarith : 2 * a - b ≤ b)] using hF_AC.continuousOn
  have hF_int_L : IntervalIntegrable F volume (2 * a - b) a :=
    (hF_cont.mono (Icc_subset_Icc_right hab.le)).intervalIntegrable_of_Icc (by linarith)
  have hF_int_R : IntervalIntegrable F volume a b :=
    (hF_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hab.le
  have hmean : (⨍ y in (2 * a - b)..b, F y) = m := by
    rw [interval_average_eq, ← intervalIntegral.integral_add_adjacent_intervals hF_int_L hF_int_R,
      hm_eq, interval_average_eq]
    have hL : ∫ t in (2 * a - b)..a, F t = ∫ s in a..b, f s := by
      rw [intervalIntegral.integral_congr fun t ht ↦
          hF_eq_left t ((Set.uIcc_of_le (show 2 * a - b ≤ a by linarith)) ▸ ht)]
      exact integral_reflect_left
    have hR : ∫ t in a..b, F t = ∫ t in a..b, f t :=
      intervalIntegral.integral_congr fun t ht ↦ hF_eq_right t (Set.uIcc_of_le hab.le ▸ ht)
    rw [hL, hR, smul_eq_mul, smul_eq_mul]
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    rw [show b - (2 * a - b) = 2 * (b - a) by ring]
    field_simp [hba]
    ring
  have hwirt := TauCeti.integral_norm_sub_average_sq_le (show 2 * a - b < b by linarith) hF_AC
    hF_deriv hFab hF'_memLp
  rw [hmean] at hwirt
  simp only [Real.norm_eq_abs, sq_abs] at hwirt
  have hFm2_cont : ContinuousOn (fun t ↦ (F t - m) ^ 2) (Set.Icc (2 * a - b) b) :=
    (hF_cont.sub continuousOn_const).pow 2
  have hFm2_L : IntervalIntegrable (fun t ↦ (F t - m) ^ 2) volume (2 * a - b) a :=
    (hFm2_cont.mono (Icc_subset_Icc_right hab.le)).intervalIntegrable_of_Icc (by linarith)
  have hFm2_R : IntervalIntegrable (fun t ↦ (F t - m) ^ 2) volume a b :=
    (hFm2_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hab.le
  have hLHS : ∫ t in (2 * a - b)..b, (F t - m) ^ 2 = 2 * ∫ x in a..b, (f x - m) ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hFm2_L hFm2_R]
    have hL : ∫ t in (2 * a - b)..a, (F t - m) ^ 2 = ∫ x in a..b, (f x - m) ^ 2 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ by
        rw [hF_eq_left t ((Set.uIcc_of_le (show 2 * a - b ≤ a by linarith)) ▸ ht)]]
      exact integral_reflect_left (g := fun x ↦ (f x - m) ^ 2)
    have hR : ∫ t in a..b, (F t - m) ^ 2 = ∫ x in a..b, (f x - m) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [hF_eq_right t (Set.uIcc_of_le hab.le ▸ ht)]
    rw [hL, hR, two_mul]
  have hper : ((b - (2 * a - b)) / (2 * Real.pi)) ^ 2 = ((b - a) / Real.pi) ^ 2 := by
    congr 1; field_simp [Real.pi_ne_zero]; ring
  rw [hLHS, hRHS, hper] at hwirt
  have heq : ∫ x in a..b, (TauCeti.W1p.value u x - m) ^ 2 = ∫ x in a..b, (f x - m) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with x hx
    exact congrArg (fun y ↦ (y - m) ^ 2) hx
  rw [heq]
  linarith

/-- **Sharp one-dimensional Bebendorf--Wirtinger $P_0$-projection theorem**: on any one-dimensional
convex-cell mesh, `HasP0PoincareBound` holds with the sharp constant `1 / π`. -/
theorem hasP0PoincareBound_one_div_pi {Omega : Opens ℝ}
    (hBounded : Bornology.IsBounded (Omega : Set ℝ)) {cells : Finset (Set ℝ)} {h υ σ : ℝ}
    (hMesh : IsConvexCellMeshWith Omega cells h υ σ) :
    HasP0PoincareBound Omega hBounded cells h (1 / Real.pi) := by
  refine hasP0PoincareBound_of_cellwise hMesh (one_div_pos.2 Real.pi_pos) fun v K hK ↦ ?_
  obtain ⟨a_K, b_K, hab, rfl⟩ := hMesh.exists_eq_Icc_of_mem hK
  have hsub : Set.Ioo a_K b_K ⊆ (Omega : Set ℝ) := by
    simpa only [interior_Icc] using hMesh.interior_subset_omega hK
  let U_K : Opens ℝ := ⟨Set.Ioo a_K b_K, isOpen_Ioo⟩
  have hU_le : U_K ≤ Omega := hsub
  set u_K : TauCeti.W1p volume U_K 2 := TauCeti.W1p.restrictL hU_le v
  have hval_ae : TauCeti.W1p.value u_K =ᵐ[volume.restrict (Set.Ioo a_K b_K)]
      TauCeti.W1p.value v :=
    TauCeti.W1p.value_restrictL_ae hU_le v
  have hgrad_ae : TauCeti.W1p.gradient u_K =ᵐ[volume.restrict (Set.Ioo a_K b_K)]
      TauCeti.W1p.gradient v :=
    TauCeti.W1p.gradient_restrictL_ae hU_le v
  have hwirt := integral_sub_average_sq_le_wirtinger_interval hab u_K
  have havg_eq : (⨍ y in a_K..b_K, (TauCeti.W1p.value u_K : ℝ → ℝ) y) =
      ⨍ y in Set.Ioo a_K b_K, TauCeti.W1p.value v y ∂volume := by
    rw [interval_average_eq, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, setAverage_eq, Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.2 hab.le), integral_congr_ae hval_ae]
  rw [havg_eq, intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hwirt
  have hLHS : ∫ x in interior (Set.Icc a_K b_K),
      ((p0Submodule Omega hBounded cells).starProjection (TauCeti.W1p.value v) x -
        TauCeti.W1p.value v x) ^ 2 =
      ∫ x in Set.Ioo a_K b_K,
        (TauCeti.W1p.value u_K x -
          ⨍ y in Set.Ioo a_K b_K, TauCeti.W1p.value v y ∂volume) ^ 2 := by
    have hproj_ae := starProjection_p0Submodule_ae_eq_setAverage hBounded hMesh
      (TauCeti.W1p.value v) hK
    rw [interior_Icc] at hproj_ae ⊢
    refine integral_congr_ae ?_
    filter_upwards [hproj_ae, hval_ae] with x hproj hvx
    rw [hproj, hvx]
    ring
  have hRHS : ∫ x in Set.Ioo a_K b_K, TauCeti.W1p.gradient u_K x ^ 2 =
      ∫ x in interior (Set.Icc a_K b_K), ‖TauCeti.W1p.gradient v x‖ ^ 2 := by
    rw [interior_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_ae] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [hLHS, Real.diam_Icc hab.le, show (1 / Real.pi * (b_K - a_K)) ^ 2 =
    ((b_K - a_K) / Real.pi) ^ 2 by ring, ← hRHS]
  exact hwirt

/-- The equidistant `n`-cell partition $\{[j/n, (j+1)/n] : 0 \le j < n\}$ of the unit interval
`[0, 1]`. -/
def equidistantUnitMesh (n : ℕ) : Finset (Set ℝ) :=
  @Finset.image ℕ (Set ℝ) (Classical.decEq (Set ℝ))
    (fun j : ℕ ↦ Set.Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n)) (Finset.range n)

theorem equidistantUnitMesh_def (n : ℕ) :
    equidistantUnitMesh n =
      @Finset.image ℕ (Set ℝ) (Classical.decEq (Set ℝ))
        (fun j : ℕ ↦ Set.Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n)) (Finset.range n) :=
  rfl

@[simp, grind =]
theorem mem_equidistantUnitMesh_iff {n : ℕ} {K : Set ℝ} :
    K ∈ equidistantUnitMesh n ↔
      ∃ j < n, Set.Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n) = K := by
  classical
  simp [equidistantUnitMesh]

/-- For `n : ℕ`, `equidistantUnitMesh n` has cardinality `n`. -/
@[simp]
theorem card_equidistantUnitMesh (n : ℕ) : (equidistantUnitMesh n).card = n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [equidistantUnitMesh]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [equidistantUnitMesh, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ _ j₂ _ heq
  dsimp only at heq
  have hlt₁ : (j₁ : ℝ) / n < ((j₁ : ℝ) + 1) / n :=
    div_lt_div_of_pos_right (by linarith) hn_pos
  have hmem : (j₁ : ℝ) / n ∈ Set.Icc ((j₂ : ℝ) / n) (((j₂ : ℝ) + 1) / n) := by
    rw [← heq]
    exact left_mem_Icc.2 hlt₁.le
  have hlt₂ : (j₂ : ℝ) / n < ((j₂ : ℝ) + 1) / n :=
    div_lt_div_of_pos_right (by linarith) hn_pos
  have hmem' : (j₂ : ℝ) / n ∈ Set.Icc ((j₁ : ℝ) / n) (((j₁ : ℝ) + 1) / n) := by
    rw [heq]
    exact left_mem_Icc.2 hlt₂.le
  have h₁ : (j₂ : ℝ) ≤ j₁ := (div_le_div_iff_of_pos_right hn_pos).1 hmem.1
  have h₂ : (j₁ : ℝ) ≤ j₂ := (div_le_div_iff_of_pos_right hn_pos).1 hmem'.1
  exact_mod_cast le_antisymm h₂ h₁

/-- For `1 ≤ n`, `equidistantUnitMesh n` is a shape-regular, quasi-uniform convex-cell mesh of
`(0, 1)` with mesh width `1 / n`, shape-regularity constant `1`, and quasi-uniformity constant
`1`. -/
theorem isConvexCellMeshWith_equidistantUnitMesh {n : ℕ} (hn : 1 ≤ n) :
    IsConvexCellMeshWith ⟨Set.Ioo 0 1, isOpen_Ioo⟩ (equidistantUnitMesh n) (1 / (n : ℝ)) 1 1 := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hcell_lt : ∀ j : ℕ, (j : ℝ) / n < ((j : ℝ) + 1) / n := fun j ↦
    div_lt_div_of_pos_right (by linarith) hn_pos
  have hmesh_ne : (equidistantUnitMesh n).Nonempty :=
    ⟨Set.Icc (((0 : ℕ) : ℝ) / n) ((((0 : ℕ) : ℝ) + 1) / n),
      mem_equidistantUnitMesh_iff.2 ⟨0, by omega, rfl⟩⟩
  refine ⟨⟨⟨1 / 2, by norm_num⟩, Metric.isBounded_Ioo 0 1, convex_Ioo 0 1⟩,
    ⟨hmesh_ne, div_pos zero_lt_one hn_pos, zero_lt_one, zero_lt_one⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨j, hj, rfl⟩ := mem_equidistantUnitMesh_iff.1 hK
    refine ⟨isCompact_Icc, convex_Icc _ _, ?_, ?_⟩
    · rw [interior_Icc]
      exact nonempty_Ioo.2 (hcell_lt j)
    · rw [interior_Icc]
      intro x hx
      have hj0 : 0 ≤ (j : ℝ) / n := div_nonneg (Nat.cast_nonneg j) hn_pos.le
      have hj1 : ((j : ℝ) + 1) / n ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast Nat.succ_le_of_lt hj
      exact ⟨lt_of_le_of_lt hj0 hx.1, lt_of_lt_of_le hx.2 hj1⟩
  · intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨j₁, _, rfl⟩ := mem_equidistantUnitMesh_iff.1 (Finset.mem_coe.1 hK₁)
    obtain ⟨j₂, _, rfl⟩ := mem_equidistantUnitMesh_iff.1 (Finset.mem_coe.1 hK₂)
    have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
    change Disjoint (interior (Set.Icc ((j₁ : ℝ) / n) (((j₁ : ℝ) + 1) / n)))
      (interior (Set.Icc ((j₂ : ℝ) / n) (((j₂ : ℝ) + 1) / n)))
    rw [interior_Icc, interior_Icc, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hle : ((j₁ : ℝ) + 1) / n ≤ (j₂ : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hn_pos.le
      linarith [hx₁.2, hx₂.1]
    · have hle : ((j₂ : ℝ) + 1) / n ≤ (j₁ : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hn_pos.le
      linarith [hx₂.2, hx₁.1]
  · let nodes : Finset ℝ := (Finset.range n).image fun j : ℕ ↦ (j : ℝ) / n
    refine measure_mono_null (t := (nodes : Set ℝ)) (fun x hx ↦ ?_)
      (nodes.finite_toSet.measure_zero volume)
    rcases hx with ⟨⟨hx0, hx1⟩, hxnot⟩
    let j : ℕ := ⌊x * n⌋₊
    have hxn_nn : 0 ≤ x * n := mul_nonneg hx0.le hn_pos.le
    have hj_lt : j < n := (Nat.floor_lt hxn_nn).2 (by nlinarith)
    have hlo : (j : ℝ) / n ≤ x :=
      (div_le_iff₀ hn_pos).2 (Nat.floor_le hxn_nn)
    have hhi : x < ((j : ℝ) + 1) / n :=
      (lt_div_iff₀ hn_pos).2 (Nat.lt_floor_add_one (x * n))
    rcases lt_or_eq_of_le hlo with hlt | heq
    · exfalso
      refine hxnot (mem_iUnion₂.2 ⟨Set.Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n), ?_, ?_⟩)
      · exact mem_equidistantUnitMesh_iff.2 ⟨j, hj_lt, rfl⟩
      · rw [interior_Icc]
        exact ⟨hlt, hhi⟩
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj_lt, heq⟩)
  · intro K hK
    obtain ⟨j, _, rfl⟩ := mem_equidistantUnitMesh_iff.1 hK
    rw [Real.diam_Icc (hcell_lt j).le]
    ring_nf
    exact le_rfl
  · refine ⟨Set.Icc (((0 : ℕ) : ℝ) / n) ((((0 : ℕ) : ℝ) + 1) / n),
      mem_equidistantUnitMesh_iff.2 ⟨0, by omega, rfl⟩, ?_⟩
    rw [Real.diam_Icc (hcell_lt 0).le]
    push_cast
    ring
  · intro K hK
    obtain ⟨j, _, rfl⟩ := mem_equidistantUnitMesh_iff.1 hK
    have hdiam : Metric.diam (Set.Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n)) = 1 / (n : ℝ) := by
      rw [Real.diam_Icc (hcell_lt j).le]
      ring
    refine ⟨by linarith [hdiam], ((j : ℝ) + 1 / 2) / n, 1 / (n : ℝ),
      div_pos zero_lt_one hn_pos, ?_, by linarith [hdiam]⟩
    rw [Real.closedBall_eq_Icc]
    have hL : ((j : ℝ) + 1 / 2) / n - 1 / (n : ℝ) / 2 = (j : ℝ) / n := by
      field_simp [hn_ne]; ring
    have hR : ((j : ℝ) + 1 / 2) / n + 1 / (n : ℝ) / 2 = ((j : ℝ) + 1) / n := by
      field_simp [hn_ne]; ring
    rw [hL, hR]

/-- For `1 ≤ n`, the equidistant `n`-cell partition of `(0, 1)` satisfies the $P_0$ Poincaré
projection error bound with mesh width `1 / n` and sharp constant `1 / π`. -/
theorem hasP0PoincareBound_equidistantUnitMesh {n : ℕ} (hn : 1 ≤ n) :
    HasP0PoincareBound ⟨Set.Ioo 0 1, isOpen_Ioo⟩ (Metric.isBounded_Ioo 0 1)
      (equidistantUnitMesh n) (1 / (n : ℝ)) (1 / Real.pi) :=
  hasP0PoincareBound_one_div_pi (Metric.isBounded_Ioo 0 1)
    (isConvexCellMeshWith_equidistantUnitMesh hn)

/-- On each open subinterval `(j / n, (j + 1) / n)` (`j < n`), the orthogonal projection onto the
equidistant $P_0$ subspace on `(0, 1)` equals the cell average of `v`. -/
theorem starProjection_equidistantUnitMesh_ae_eq
    (hBounded : Bornology.IsBounded (Set.Ioo (0 : ℝ) 1))
    {n j : ℕ} (hj : j < n) (v : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ((p0Submodule ⟨Set.Ioo 0 1, isOpen_Ioo⟩ hBounded (equidistantUnitMesh n)).starProjection v :
        ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n))]
      fun _ ↦ ⨍ x in Set.Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n), v x := by
  have hn : 1 ≤ n := by omega
  have hmem : Set.Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n) ∈ equidistantUnitMesh n :=
    mem_equidistantUnitMesh_iff.2 ⟨j, hj, rfl⟩
  simpa only [interior_Icc] using starProjection_p0Submodule_ae_eq_setAverage hBounded
    (isConvexCellMeshWith_equidistantUnitMesh hn) v hmem

end OneDimensional

end Papers.arxiv_2402_15948
