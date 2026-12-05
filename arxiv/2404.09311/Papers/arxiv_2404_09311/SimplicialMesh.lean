module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tuan Anh Dao, Murtazo Nazarov, "A nodal based high order nonlinear stabilization for finite element
approximation of Magnetohydrodynamics", arXiv:2404.09311 (v1, 2024-04-14),
https://arxiv.org/abs/2404.09311v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.EquilateralSimplex
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexQuadrature
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Simplicial Meshes, Lagrange Finite Element Spaces, Mass Matrices, and Viscous Forms

Formalizes the conforming simplicial finite element mesh hierarchy, continuous piecewise-linear
(`P₁`) and high-order (`P_k`, `k ≥ 1`) Lagrange spaces, nodal patches, consistent and lumped mass
matrices, nodal mesh quality, patch gradient indicators, nodal viscosity scaling constants, and
the Guermond–Nazarov viscous bilinear form from Dao–Nazarov (`arXiv:2404.09311v1`, 2024-04-14),
proved under standard Lean axioms:

1. **Conforming `P₁` simplicial mesh (`SimplicialP1Mesh`)**: genuine positive-volume `d`-simplices,
   injective vertex incidence `vert`, nodal patches, strict gradient
   positivity `0 < ‖M.cellShapeGrad K j‖` and `0 < M.shapeGradNorm j`, and convex-combination
   enclosure `M.evalOnCell K Q x ∈ Set.Icc qMin qMax`.
2. **Mass matrices and nodal mesh quality**: `consistentMass`, `lumpedMass`, row-sum and closed-form
   identities, `maxPatchVol`, `minPatchVol`, `meshQuality ≥ 1`, and two-sided
   lumped-mass bounds.
3. **Viscous bilinear form and nodal viscosity invariants**: `cellViscousForm` and
`viscousForm`, equilateral stiffness integral,
   vertex-average viscosity quadrature, `patchGradIndicator`, and `nodalViscosityConst`.
4. **High-order conforming Lagrange mesh (`ConformingLagrangeMesh`, `k ≥ 1`)**: principal-lattice
   degree-`k` conforming mesh, coarse patch invariants,
   `ConformingLagrangeMesh.nodalViscosityConst`, and `SimplicialP1Mesh.toConformingLagrangeMesh`.

## Source correspondence

* Staged source `mhd2.tex`: Section 2.1, Section 3, and
  Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_09311

open MeasureTheory Set FiniteElement
open scoped RealInnerProductSpace

noncomputable section

private lemma exists_fin_ne {d : ℕ} [NeZero d] (a : Fin (d + 1)) :
    ∃ b : Fin (d + 1), b ≠ a := by
  have hlt : 1 < d + 1 := Nat.succ_lt_succ (NeZero.pos d)
  by_cases ha0 : a = ⟨0, Nat.zero_lt_succ d⟩
  · refine ⟨⟨1, hlt⟩, fun h ↦ ?_⟩; rw [ha0] at h; exact absurd (congrArg Fin.val h) (by norm_num)
  · exact ⟨⟨0, Nat.zero_lt_succ d⟩, Ne.symm ha0⟩

private lemma affineMap_sum_apply {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb ih => simp [Finset.sum_insert hb, ih]

private lemma sup_inv_eq_inv_inf {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {v : κ → ℝ}
    (hv : ∀ K ∈ s, 0 < v K) : s.sup' hs (fun K ↦ (v K)⁻¹) = (s.inf' hs v)⁻¹ := by
  have hinf : 0 < s.inf' hs v := (Finset.lt_inf'_iff hs).mpr hv
  refine le_antisymm ((Finset.sup'_le_iff hs _).mpr fun K hK ↦ inv_anti₀ hinf (s.inf'_le v hK)) ?_
  obtain ⟨K, hK, hmin⟩ := Finset.exists_mem_eq_inf' hs v
  rw [hmin]; exact Finset.le_sup' (fun K ↦ (v K)⁻¹) hK

private lemma gnAlpha_inv_eq (d : ℕ) {n m : ℝ} (hn : n ≠ 0) (hm : m ≠ 0) :
    (((d : ℝ) + 1) / 2) * (1 / n) * m⁻¹ = (1 / (gnAlpha d * n)) * (1 / m) := by
  rw [gnAlpha_def]; have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd1, hn, hm]

/-! ### 1. Conforming Simplicial `P₁` Mesh Structure and Nodal Patches -/

/-- A conforming simplicial triangulation `T_h` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with finite
cell index set `κ` and vertex index set `ι`, genuine positive-volume `d`-simplices, injective cell
vertex incidence `vert`, and full vertex coverage. -/
structure SimplicialP1Mesh (d : ℕ) [NeZero d] (κ ι : Type*) [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] where
  /-- Simplicial cell `K` as a genuine nondegenerate `d`-simplex in `EuclideanSpace ℝ (Fin d)`. -/
  cell : κ → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d
  /-- Global vertex coordinates `N_i ∈ ℝ^d` for `i : ι`. -/
  node : ι → EuclideanSpace ℝ (Fin d)
  /-- Local-to-global vertex incidence map for each cell `K`. -/
  vert : κ → Fin (d + 1) → ι
  /-- Each cell's vertices match the global nodal coordinates. -/
  cell_points_eq : ∀ K a, (cell K).points a = node (vert K a)
  /-- The `d + 1` local vertices of each cell map to distinct global nodes. -/
  vert_injective : ∀ K, Function.Injective (vert K)
  /-- Every cell has strictly positive `d`-dimensional Lebesgue volume `|K| > 0`. -/
  cellVol_pos : ∀ K, 0 < volume.real (cell K).closedInterior
  /-- Every vertex `i : ι` belongs to at least one cell `K : κ`. -/
  vertex_covered : ∀ i : ι, ∃ K : κ, ∃ a : Fin (d + 1), vert K a = i

namespace SimplicialP1Mesh

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Any mesh with at least one vertex has at least one cell. -/
theorem nonempty_cell_of_nonempty_node [Nonempty ι] (M : SimplicialP1Mesh d κ ι) : Nonempty κ := by
  obtain ⟨i⟩ := ‹Nonempty ι›; obtain ⟨K, _, _⟩ := M.vertex_covered i; exact ⟨K⟩

/-- Compactness of the closed simplex `(M.cell K).closedInterior`. -/
theorem cellClosedInterior_isCompact (M : SimplicialP1Mesh d κ ι) (K : κ) :
    IsCompact (M.cell K).closedInterior := by
  rw [← (M.cell K).convexHull_eq_closedInterior]
  exact (Set.finite_range (M.cell K).points).isCompact_convexHull ℝ

/-- Nonemptiness of the closed simplex `(M.cell K).closedInterior`. -/
theorem cellClosedInterior_nonempty (M : SimplicialP1Mesh d κ ι) (K : κ) :
    (M.cell K).closedInterior.Nonempty :=
  ⟨_, (M.cell K).principalNode_mem_closedInterior (default : MvPolynomial.PrincipalLattice d 0)⟩

/-- Lebesgue volume `|K| = volume.real (M.cell K).closedInterior` of cell `K`. -/
def cellVol (M : SimplicialP1Mesh d κ ι) (K : κ) : ℝ := volume.real (M.cell K).closedInterior
theorem cellVol_def (M : SimplicialP1Mesh d κ ι) (K : κ) :
    M.cellVol K = volume.real (M.cell K).closedInterior := by rfl
theorem cellVol_pos' (M : SimplicialP1Mesh d κ ι) (K : κ) : 0 < M.cellVol K := by
  exact M.cellVol_pos K
theorem cellVol_nonneg (M : SimplicialP1Mesh d κ ι) (K : κ) : 0 ≤ M.cellVol K :=
  (M.cellVol_pos' K).le

/-- Set `I(K)` of global vertex indices of cell `K`. -/
def cellVerts (M : SimplicialP1Mesh d κ ι) (K : κ) : Finset ι := Finset.univ.image (M.vert K)
theorem cellVerts_def (M : SimplicialP1Mesh d κ ι) (K : κ) :
    M.cellVerts K = Finset.univ.image (M.vert K) := by rfl
theorem mem_cellVerts_iff (M : SimplicialP1Mesh d κ ι) {K : κ} {i : ι} :
    i ∈ M.cellVerts K ↔ ∃ a : Fin (d + 1), M.vert K a = i := by simp [cellVerts]
@[simp] theorem card_cellVerts (M : SimplicialP1Mesh d κ ι) (K : κ) :
    (M.cellVerts K).card = d + 1 := by
  rw [cellVerts, Finset.card_image_of_injective _ (M.vert_injective K), Finset.card_univ,
    Fintype.card_fin]
theorem cellVerts_nonempty (M : SimplicialP1Mesh d κ ι) (K : κ) :
    (M.cellVerts K).Nonempty := by rw [← Finset.card_pos, M.card_cellVerts]; omega

/-- Patch `S_i` of all cells containing vertex `i`. -/
def patchCells (M : SimplicialP1Mesh d κ ι) (i : ι) : Finset κ :=
  Finset.univ.filter fun K ↦ i ∈ M.cellVerts K
theorem patchCells_def (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.patchCells i = Finset.univ.filter fun K ↦ i ∈ M.cellVerts K := by rfl
@[simp, grind =] theorem mem_patchCells_iff (M : SimplicialP1Mesh d κ ι) {i : ι} {K : κ} :
    K ∈ M.patchCells i ↔ i ∈ M.cellVerts K := by simp [patchCells]
theorem patchCells_nonempty (M : SimplicialP1Mesh d κ ι) (i : ι) : (M.patchCells i).Nonempty := by
  obtain ⟨K, a, ha⟩ := M.vertex_covered i
  exact ⟨K, (M.mem_patchCells_iff).mpr ((M.mem_cellVerts_iff).mpr ⟨a, ha⟩)⟩

/-- Number of elements `Nel(S_i) = |(patchCells M i)|` in the nodal patch `S_i`. -/
def nel (M : SimplicialP1Mesh d κ ι) (i : ι) : ℕ := (M.patchCells i).card
theorem nel_def (M : SimplicialP1Mesh d κ ι) (i : ι) : M.nel i = (M.patchCells i).card := by rfl
theorem nel_pos (M : SimplicialP1Mesh d κ ι) (i : ι) : 0 < M.nel i := by
  exact Finset.card_pos.mpr (M.patchCells_nonempty i)
theorem nel_cast_pos (M : SimplicialP1Mesh d κ ι) (i : ι) : (0 : ℝ) < (M.nel i : ℝ) :=
  Nat.cast_pos.mpr (M.nel_pos i)

/-- Set `I(S_i)` of all global vertex indices lying in at least one cell of the patch `S_i`. -/
def patchVerts (M : SimplicialP1Mesh d κ ι) (i : ι) : Finset ι :=
  (M.patchCells i).biUnion M.cellVerts
theorem patchVerts_def (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.patchVerts i = (M.patchCells i).biUnion M.cellVerts := by rfl
theorem mem_patchVerts_iff (M : SimplicialP1Mesh d κ ι) {i j : ι} :
    j ∈ M.patchVerts i ↔ ∃ K ∈ M.patchCells i, j ∈ M.cellVerts K := by simp [patchVerts]
theorem mem_patchVerts_self (M : SimplicialP1Mesh d κ ι) (i : ι) : i ∈ M.patchVerts i := by
  obtain ⟨K, hK⟩ := M.patchCells_nonempty i
  exact (M.mem_patchVerts_iff).mpr ⟨K, hK, (M.mem_patchCells_iff).mp hK⟩
theorem patchVerts_nonempty (M : SimplicialP1Mesh d κ ι) (i : ι) : (M.patchVerts i).Nonempty :=
  ⟨i, M.mem_patchVerts_self i⟩
theorem cellVerts_subset_patchVerts (M : SimplicialP1Mesh d κ ι) {i : ι} {K : κ}
    (hK : K ∈ M.patchCells i) : M.cellVerts K ⊆ M.patchVerts i :=
  fun _ hj ↦ (M.mem_patchVerts_iff).mpr ⟨K, hK, hj⟩
theorem mem_patchVerts_symm (M : SimplicialP1Mesh d κ ι) {i j : ι}
    (h : j ∈ M.patchVerts i) : i ∈ M.patchVerts j := by
  obtain ⟨K, hKi, hjK⟩ := (M.mem_patchVerts_iff).mp h
  exact (M.mem_patchVerts_iff).mpr ⟨K, (M.mem_patchCells_iff).mpr hjK,
    (M.mem_patchCells_iff).mp hKi⟩

/-- Neighbor vertices `I(S_i) \ {i}` excluding `i` (nonempty for `d ≥ 1`). -/
def patchNeighbors (M : SimplicialP1Mesh d κ ι) (i : ι) : Finset ι := (M.patchVerts i).erase i
theorem patchNeighbors_def (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.patchNeighbors i = (M.patchVerts i).erase i := by rfl
theorem mem_patchNeighbors_iff (M : SimplicialP1Mesh d κ ι) {i j : ι} :
    j ∈ M.patchNeighbors i ↔ j ≠ i ∧ j ∈ M.patchVerts i := by simp [patchNeighbors]
theorem patchNeighbors_nonempty (M : SimplicialP1Mesh d κ ι) (i : ι) :
    (M.patchNeighbors i).Nonempty := by
  obtain ⟨K, a, ha⟩ := M.vertex_covered i; obtain ⟨b, hba⟩ := exists_fin_ne a
  refine ⟨M.vert K b, (M.mem_patchNeighbors_iff).mpr ⟨fun heq ↦ ?_, ?_⟩⟩
  · rw [← ha] at heq; exact hba (M.vert_injective K heq)
  · exact (M.mem_patchVerts_iff).mpr ⟨K,
      (M.mem_patchCells_iff).mpr ((M.mem_cellVerts_iff).mpr ⟨a, ha⟩),
      (M.mem_cellVerts_iff).mpr ⟨b, rfl⟩⟩

/-! ### 2. Cellwise `P₁` Shape Functions, Gradients, and Convex-Combination Bounds -/

/-- Local affine restriction `φ_i|_K : ℝ^d →ᵃ[ℝ] ℝ` of the global `P₁` hat function `φ_i`. -/
def cellShape (M : SimplicialP1Mesh d κ ι) (K : κ) (i : ι) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  if h : i ∈ M.cellVerts K then
    barycentricCoord (M.cell K) (Classical.choose ((M.mem_cellVerts_iff).mp h))
  else 0
theorem cellShape_def (M : SimplicialP1Mesh d κ ι) (K : κ) (i : ι) :
    M.cellShape K i =
      if h : i ∈ M.cellVerts K then
        barycentricCoord (M.cell K) (Classical.choose ((M.mem_cellVerts_iff).mp h))
      else 0 := by rfl
@[simp] theorem cellShape_vert (M : SimplicialP1Mesh d κ ι) (K : κ) (a : Fin (d + 1)) :
    M.cellShape K (M.vert K a) = barycentricCoord (M.cell K) a := by
  have hmem : M.vert K a ∈ M.cellVerts K := (M.mem_cellVerts_iff).mpr ⟨a, rfl⟩
  simp only [cellShape, hmem, ↓reduceDIte]
  rw [M.vert_injective K (Classical.choose_spec ((M.mem_cellVerts_iff).mp hmem))]
theorem cellShape_of_notMem (M : SimplicialP1Mesh d κ ι) {K : κ} {i : ι}
    (h : i ∉ M.cellVerts K) : M.cellShape K i = 0 := by simp [cellShape, h]

/-- Constant gradient `∇(φ_i|_K) ∈ ℝ^d` of the `P₁` hat function `φ_i` on cell `K`. -/
def cellShapeGrad (M : SimplicialP1Mesh d κ ι) (K : κ) (i : ι) : EuclideanSpace ℝ (Fin d) :=
  affineGrad (M.cellShape K i)
theorem cellShapeGrad_def (M : SimplicialP1Mesh d κ ι) (K : κ) (i : ι) :
    M.cellShapeGrad K i = affineGrad (M.cellShape K i) := by rfl
@[simp] theorem cellShapeGrad_vert (M : SimplicialP1Mesh d κ ι) (K : κ) (a : Fin (d + 1)) :
    M.cellShapeGrad K (M.vert K a) = affineGrad (barycentricCoord (M.cell K) a) := by
  rw [cellShapeGrad_def, cellShape_vert]
theorem cellShapeGrad_of_notMem (M : SimplicialP1Mesh d κ ι) {K : κ} {i : ι}
    (h : i ∉ M.cellVerts K) : M.cellShapeGrad K i = 0 := by
  rw [cellShapeGrad_def, cellShape_of_notMem M h]; exact affineGrad_const (0 : ℝ)

/-- Every vertex shape function on an incident cell (`d ≥ 1`) has strictly positive gradient norm.
-/
theorem norm_cellShapeGrad_pos (M : SimplicialP1Mesh d κ ι) {K : κ} {j : ι}
    (hK : K ∈ M.patchCells j) : 0 < ‖M.cellShapeGrad K j‖ := by
  obtain ⟨a, rfl⟩ := (M.mem_cellVerts_iff).mp ((M.mem_patchCells_iff).mp hK)
  obtain ⟨b, hba⟩ := exists_fin_ne a
  rw [M.cellShapeGrad_vert, norm_pos_iff]; intro hg
  have hdiff := inner_affineGrad_sub (barycentricCoord (M.cell K) a)
    ((M.cell K).points b) ((M.cell K).points a)
  rw [hg, inner_zero_left, barycentricCoord_apply_vertex, barycentricCoord_apply_vertex,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ (hba h.symm).elim] at hdiff
  norm_num at hdiff

/-- Maximum cellwise gradient norm `|∇φ_j|` of shape function `φ_j` across its support cells. -/
def shapeGradNorm (M : SimplicialP1Mesh d κ ι) (j : ι) : ℝ :=
  (M.patchCells j).sup' (M.patchCells_nonempty j) fun K ↦ ‖M.cellShapeGrad K j‖
theorem shapeGradNorm_def (M : SimplicialP1Mesh d κ ι) (j : ι) :
    M.shapeGradNorm j =
      (M.patchCells j).sup' (M.patchCells_nonempty j) fun K ↦ ‖M.cellShapeGrad K j‖ := by rfl
theorem norm_cellShapeGrad_le_shapeGradNorm (M : SimplicialP1Mesh d κ ι) {K : κ} {j : ι}
    (hK : K ∈ M.patchCells j) : ‖M.cellShapeGrad K j‖ ≤ M.shapeGradNorm j := by
  exact Finset.le_sup' (fun K ↦ ‖M.cellShapeGrad K j‖) hK

/-- Strict positivity `0 < M.shapeGradNorm j` of the maximum shape-function gradient norm. -/
theorem shapeGradNorm_pos (M : SimplicialP1Mesh d κ ι) (j : ι) : 0 < M.shapeGradNorm j := by
  obtain ⟨K, hK⟩ := M.patchCells_nonempty j
  exact (M.norm_cellShapeGrad_pos hK).trans_le (M.norm_cellShapeGrad_le_shapeGradNorm hK)
theorem shapeGradNorm_nonneg (M : SimplicialP1Mesh d κ ι) (j : ι) : 0 ≤ M.shapeGradNorm j :=
  (M.shapeGradNorm_pos j).le
theorem norm_cellShapeGrad_le_shapeGradNorm_any (M : SimplicialP1Mesh d κ ι) (K : κ) (j : ι) :
    ‖M.cellShapeGrad K j‖ ≤ M.shapeGradNorm j := by
  by_cases hK : K ∈ M.patchCells j
  · exact M.norm_cellShapeGrad_le_shapeGradNorm hK
  · rw [M.cellShapeGrad_of_notMem (by rwa [← M.mem_patchCells_iff]), norm_zero]
    exact M.shapeGradNorm_nonneg j

/-- Nonnegativity of `cellShape M K i x` on the closed simplex `(M.cell K).closedInterior`. -/
theorem cellShape_nonneg (M : SimplicialP1Mesh d κ ι) (K : κ) (i : ι)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell K).closedInterior) :
    0 ≤ M.cellShape K i x := by
  by_cases h : i ∈ M.cellVerts K
  · obtain ⟨a, rfl⟩ := (M.mem_cellVerts_iff).mp h
    rw [M.cellShape_vert]; exact barycentricCoord_nonneg_of_mem_closedInterior hx a
  · rw [M.cellShape_of_notMem h]; rfl

/-- Partition of unity on cell `K`: `∑ j ∈ cellVerts M K, cellShape M K j x = 1`. -/
theorem sum_cellShape_cellVerts (M : SimplicialP1Mesh d κ ι) (K : κ)
    (x : EuclideanSpace ℝ (Fin d)) : ∑ j ∈ M.cellVerts K, M.cellShape K j x = 1 := by
  rw [cellVerts, Finset.sum_image (fun a _ b _ h ↦ M.vert_injective K h)]
  simp_rw [M.cellShape_vert]; exact sum_barycentricCoord (M.cell K) x

/-- Partition of unity summed over all vertices `ι` on cell `K`. -/
theorem sum_cellShape_univ (M : SimplicialP1Mesh d κ ι) (K : κ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : ι, M.cellShape K j x = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (M.cellVerts K))]
  · exact M.sum_cellShape_cellVerts K x
  · intro j _ hj; rw [M.cellShape_of_notMem hj]; rfl

/-- Zero gradient sum on cell `K`: `∑ j ∈ cellVerts M K, cellShapeGrad M K j = 0`. -/
theorem sum_cellShapeGrad_eq_zero (M : SimplicialP1Mesh d κ ι) (K : κ) :
    ∑ j ∈ M.cellVerts K, M.cellShapeGrad K j = 0 := by
  rw [cellVerts, Finset.sum_image (fun a _ b _ h ↦ M.vert_injective K h)]
  simp_rw [M.cellShapeGrad_vert, ← affineGrad_sum]
  have hconst : ∑ a : Fin (d + 1), barycentricCoord (M.cell K) a =
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (1 : ℝ) := by
    ext x; rw [affineMap_sum_apply, sum_barycentricCoord]; rfl
  rw [hconst, affineGrad_const]

/-- Affine `P₁` function on cell `K` determined by nodal values `Q : ι → ℝ`. -/
def evalOnCell (M : SimplicialP1Mesh d κ ι) (K : κ) (Q : ι → ℝ) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := ∑ j ∈ M.cellVerts K, Q j • M.cellShape K j
theorem evalOnCell_def (M : SimplicialP1Mesh d κ ι) (K : κ) (Q : ι → ℝ) :
    M.evalOnCell K Q = ∑ j ∈ M.cellVerts K, Q j • M.cellShape K j := by rfl
theorem evalOnCell_apply (M : SimplicialP1Mesh d κ ι) (K : κ) (Q : ι → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    M.evalOnCell K Q x = ∑ j ∈ M.cellVerts K, Q j * M.cellShape K j x := by
  rw [evalOnCell, affineMap_sum_apply]; rfl
@[simp] theorem evalOnCell_vertex (M : SimplicialP1Mesh d κ ι) (K : κ) (Q : ι → ℝ)
    (a : Fin (d + 1)) : M.evalOnCell K Q ((M.cell K).points a) = Q (M.vert K a) := by
  rw [M.evalOnCell_apply, cellVerts, Finset.sum_image (fun x _ y _ h ↦ M.vert_injective K h)]
  simp_rw [M.cellShape_vert, barycentricCoord_apply_vertex]; simp

/-- Convex-combination enclosure of a cellwise `P₁` function on `(M.cell K).closedInterior`. -/
theorem evalOnCell_mem_Icc (M : SimplicialP1Mesh d κ ι) (K : κ) {Q : ι → ℝ} {qMin qMax : ℝ}
    (hQ : ∀ j ∈ M.cellVerts K, qMin ≤ Q j ∧ Q j ≤ qMax)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell K).closedInterior) :
    M.evalOnCell K Q x ∈ Set.Icc qMin qMax := by
  rw [M.evalOnCell_apply]
  refine ⟨?_, ?_⟩
  · calc
      qMin = ∑ j ∈ M.cellVerts K, qMin * M.cellShape K j x := by
        rw [← Finset.mul_sum, M.sum_cellShape_cellVerts, mul_one]
      _ ≤ ∑ j ∈ M.cellVerts K, Q j * M.cellShape K j x :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_right (hQ j hj).1 (M.cellShape_nonneg K j hx)
  · calc
      ∑ j ∈ M.cellVerts K, Q j * M.cellShape K j x
        ≤ ∑ j ∈ M.cellVerts K, qMax * M.cellShape K j x :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_right (hQ j hj).2 (M.cellShape_nonneg K j hx)
      _ = qMax := by rw [← Finset.mul_sum, M.sum_cellShape_cellVerts, mul_one]

/-- Constant gradient `∇(q_h|_K) = ∑_{j ∈ I(K)} Q_j ∇φ_j|_K` of a `P₁` function on cell `K`. -/
def gradOnCell (M : SimplicialP1Mesh d κ ι) (K : κ) (Q : ι → ℝ) : EuclideanSpace ℝ (Fin d) :=
  affineGrad (M.evalOnCell K Q)
theorem gradOnCell_def (M : SimplicialP1Mesh d κ ι) (K : κ) (Q : ι → ℝ) :
    M.gradOnCell K Q = affineGrad (M.evalOnCell K Q) := by rfl
theorem gradOnCell_eq_sum (M : SimplicialP1Mesh d κ ι) (K : κ) (Q : ι → ℝ) :
    M.gradOnCell K Q = ∑ j ∈ M.cellVerts K, Q j • M.cellShapeGrad K j := by
  rw [gradOnCell, evalOnCell, affineGrad_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [affineGrad_smul, cellShapeGrad_def]

/-- Integral of a `P₁` hat function over a cell containing its vertex equals `|K| / (d + 1)`. -/
theorem setIntegral_cellShape_eq_cellVol_div (M : SimplicialP1Mesh d κ ι) {K : κ} {i : ι}
    (hK : K ∈ M.patchCells i) :
    ∫ x in (M.cell K).closedInterior, M.cellShape K i x ∂volume = M.cellVol K / ((d : ℝ) + 1) := by
  obtain ⟨a, ha⟩ := (M.mem_cellVerts_iff).mp ((M.mem_patchCells_iff).mp hK)
  rw [← ha, M.cellShape_vert, setIntegral_barycentricCoord_eq_volume_div, M.cellVol_def]

/-! ### 3. Consistent and Lumped Mass Matrices and Nodal Mesh Quality -/

/-- Consistent mass matrix entry `m_{ij} = ∑_{K ∈ T_h} ∫_K φ_j φ_i dx`. -/
def consistentMass (M : SimplicialP1Mesh d κ ι) (i j : ι) : ℝ :=
  ∑ K : κ, ∫ x in (M.cell K).closedInterior, M.cellShape K j x * M.cellShape K i x ∂volume
theorem consistentMass_def (M : SimplicialP1Mesh d κ ι) (i j : ι) :
    M.consistentMass i j = ∑ K : κ,
      ∫ x in (M.cell K).closedInterior, M.cellShape K j x * M.cellShape K i x ∂volume := by rfl

/-- Lumped mass matrix entry `m_i = ∑_{K ∈ S_i} ∫_K φ_i dx`. -/
def lumpedMass (M : SimplicialP1Mesh d κ ι) (i : ι) : ℝ :=
  ∑ K ∈ M.patchCells i, ∫ x in (M.cell K).closedInterior, M.cellShape K i x ∂volume
theorem lumpedMass_def (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.lumpedMass i =
      ∑ K ∈ M.patchCells i, ∫ x in (M.cell K).closedInterior, M.cellShape K i x ∂volume := by rfl

/-- Exact row-sum identity `m_i = ∑_{j ∈ V} m_{ij}` from partition of unity `∑_j φ_j = 1`. -/
theorem lumpedMass_eq_sum_consistentMass (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.lumpedMass i = ∑ j : ι, M.consistentMass i j := by
  rw [lumpedMass_def]; simp_rw [consistentMass]; rw [Finset.sum_comm]
  have hall : ∀ K : κ,
      ∑ j : ι, ∫ x in (M.cell K).closedInterior, M.cellShape K j x * M.cellShape K i x ∂volume =
      ∫ x in (M.cell K).closedInterior, M.cellShape K i x ∂volume := fun K ↦ by
    have hint : ∀ j : ι, IntegrableOn (fun x ↦ M.cellShape K j x * M.cellShape K i x)
        (M.cell K).closedInterior volume := fun j ↦
      ((M.cellShape K j).continuous_of_finiteDimensional.mul
        (M.cellShape K i).continuous_of_finiteDimensional).continuousOn.integrableOn_compact
        (M.cellClosedInterior_isCompact K)
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j]
    congr 1; ext x; rw [← Finset.sum_mul, M.sum_cellShape_univ K x, one_mul]
  simp_rw [hall]
  refine Finset.sum_subset (Finset.subset_univ (M.patchCells i)) fun K _ hK ↦ ?_
  rw [M.cellShape_of_notMem (by rwa [← M.mem_patchCells_iff])]; simp

/-- Closed-form lumped mass formula `m_i = ∑_{K ∈ S_i} |K| / (d + 1)`. -/
theorem lumpedMass_eq_sum_cellVol_div (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.lumpedMass i = ∑ K ∈ M.patchCells i, M.cellVol K / ((d : ℝ) + 1) := by
  rw [lumpedMass_def]
  exact Finset.sum_congr rfl fun _ hK ↦ M.setIntegral_cellShape_eq_cellVol_div hK

/-- Strict positivity `m_i > 0` of the lumped mass matrix entry for every node `i ∈ V`. -/
theorem lumpedMass_pos (M : SimplicialP1Mesh d κ ι) (i : ι) : 0 < M.lumpedMass i := by
  rw [M.lumpedMass_eq_sum_cellVol_div]
  exact Finset.sum_pos (fun K _ ↦ div_pos (M.cellVol_pos K) (by positivity))
    (M.patchCells_nonempty i)

/-- Maximum cell volume `|K_{max,i}| = max_{K ∈ S_i} |K|` in the patch `S_i`. -/
def maxPatchVol (M : SimplicialP1Mesh d κ ι) (i : ι) : ℝ :=
  (M.patchCells i).sup' (M.patchCells_nonempty i) M.cellVol
theorem maxPatchVol_def (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.maxPatchVol i = (M.patchCells i).sup' (M.patchCells_nonempty i) M.cellVol := by rfl
/-- Minimum cell volume `|K_{min,i}| = min_{K ∈ S_i} |K|` in the patch `S_i`. -/
def minPatchVol (M : SimplicialP1Mesh d κ ι) (i : ι) : ℝ :=
  (M.patchCells i).inf' (M.patchCells_nonempty i) M.cellVol
theorem minPatchVol_def (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.minPatchVol i = (M.patchCells i).inf' (M.patchCells_nonempty i) M.cellVol := by rfl
theorem le_minPatchVol_iff (M : SimplicialP1Mesh d κ ι) {i : ι} {r : ℝ} :
    r ≤ M.minPatchVol i ↔ ∀ K ∈ M.patchCells i, r ≤ M.cellVol K := by
  rw [minPatchVol_def, Finset.le_inf'_iff]
theorem minPatchVol_pos (M : SimplicialP1Mesh d κ ι) (i : ι) : 0 < M.minPatchVol i := by
  rw [minPatchVol_def, Finset.lt_inf'_iff]; exact fun K _ ↦ M.cellVol_pos K
theorem maxPatchVol_pos (M : SimplicialP1Mesh d κ ι) (i : ι) : 0 < M.maxPatchVol i := by
  obtain ⟨K, hK⟩ := M.patchCells_nonempty i
  exact (M.cellVol_pos K).trans_le (Finset.le_sup' M.cellVol hK)
theorem minPatchVol_le_cellVol (M : SimplicialP1Mesh d κ ι) {i : ι} {K : κ}
    (hK : K ∈ M.patchCells i) : M.minPatchVol i ≤ M.cellVol K := by
  exact Finset.inf'_le M.cellVol hK
theorem cellVol_le_maxPatchVol (M : SimplicialP1Mesh d κ ι) {i : ι} {K : κ}
    (hK : K ∈ M.patchCells i) : M.cellVol K ≤ M.maxPatchVol i := by
  exact Finset.le_sup' M.cellVol hK
theorem minPatchVol_le_maxPatchVol (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.minPatchVol i ≤ M.maxPatchVol i := by
  obtain ⟨K, hK⟩ := M.patchCells_nonempty i
  exact (M.minPatchVol_le_cellVol hK).trans (M.cellVol_le_maxPatchVol hK)

/-- Identity `max_{K ∈ S_i} |K|⁻¹ = (min_{K ∈ S_i} |K|)⁻¹` on any nodal patch `S_i`. -/
theorem sup_inv_cellVol_eq_inv_minPatchVol (M : SimplicialP1Mesh d κ ι) (i : ι) :
    (M.patchCells i).sup' (M.patchCells_nonempty i) (fun K ↦ (M.cellVol K)⁻¹) =
      (M.minPatchVol i)⁻¹ := by
  exact sup_inv_eq_inv_inf (M.patchCells_nonempty i) fun K _ ↦ M.cellVol_pos K

/-- Nodal mesh quality `ϰ_i = |K_{max,i}| / |K_{min,i}|`. -/
def meshQuality (M : SimplicialP1Mesh d κ ι) (i : ι) : ℝ := M.maxPatchVol i / M.minPatchVol i
theorem meshQuality_def (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.meshQuality i = M.maxPatchVol i / M.minPatchVol i := by rfl
theorem one_le_meshQuality (M : SimplicialP1Mesh d κ ι) (i : ι) : 1 ≤ M.meshQuality i := by
  rw [meshQuality_def, one_le_div (M.minPatchVol_pos i)]; exact M.minPatchVol_le_maxPatchVol i
theorem meshQuality_pos (M : SimplicialP1Mesh d κ ι) (i : ι) : 0 < M.meshQuality i :=
  zero_lt_one.trans_le (M.one_le_meshQuality i)

/-- Lower lumped-mass estimate `m_i ≥ Nel(S_i) * |K_{min,i}| / (d + 1)`. -/
theorem lumpedMass_ge_nel_mul_minPatchVol_div (M : SimplicialP1Mesh d κ ι) (i : ι) :
    (M.nel i : ℝ) * (1 / ((d : ℝ) + 1)) * M.minPatchVol i ≤ M.lumpedMass i := by
  rw [M.lumpedMass_eq_sum_cellVol_div, nel_def]
  refine le_trans ?_ (Finset.sum_le_sum fun K hK ↦
    div_le_div_of_nonneg_right (M.minPatchVol_le_cellVol hK) (by positivity))
  rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl

/-- Upper lumped-mass estimate `m_i ≤ Nel(S_i) * |K_{max,i}| / (d + 1)`. -/
theorem lumpedMass_le_nel_mul_maxPatchVol_div (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.lumpedMass i ≤ (1 / ((d : ℝ) + 1)) * (M.nel i : ℝ) * M.maxPatchVol i := by
  rw [M.lumpedMass_eq_sum_cellVol_div, nel_def]
  refine (Finset.sum_le_sum fun K hK ↦
    div_le_div_of_nonneg_right (M.cellVol_le_maxPatchVol hK) (by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl

/-! ### 4. Guermond–Nazarov Viscous Bilinear Form and Affine Quadrature -/

/-- Continuous linear adjoint `J_Kᵀ` of `equilateralAffineEquiv (M.cell K)`. -/
def cellJacobianAdj (M : SimplicialP1Mesh d κ ι) (K : κ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let e := (equilateralAffineEquiv (M.cell K)).toContinuousAffineEquiv
  e.toContinuousAffineMap.contLinear.adjoint
theorem cellJacobianAdj_def (M : SimplicialP1Mesh d κ ι) (K : κ) :
    M.cellJacobianAdj K = (equilateralAffineEquiv
      (M.cell K)).toContinuousAffineEquiv.toContinuousAffineMap.contLinear.adjoint := by rfl

/-- Cellwise Guermond–Nazarov viscous bilinear form `∫_K ε_h(x) ⟪J_Kᵀ ∇u_h, J_Kᵀ ∇v_h⟫ dx`. -/
def cellViscousForm (M : SimplicialP1Mesh d κ ι) (K : κ) (ε u v : ι → ℝ) : ℝ :=
  ∫ x in (M.cell K).closedInterior,
    M.evalOnCell K ε x *
      ⟪M.cellJacobianAdj K (M.gradOnCell K u), M.cellJacobianAdj K (M.gradOnCell K v)⟫ ∂volume
theorem cellViscousForm_def (M : SimplicialP1Mesh d κ ι) (K : κ) (ε u v : ι → ℝ) :
    M.cellViscousForm K ε u v = ∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
      ⟪M.cellJacobianAdj K (M.gradOnCell K u), M.cellJacobianAdj K (M.gradOnCell K v)⟫ ∂volume := by
  rfl

/-- Global Guermond–Nazarov viscous bilinear form `b(u_h, v_h) = ∑_{K ∈ T_h} b_K(u_h, v_h)`. -/
def viscousForm (M : SimplicialP1Mesh d κ ι) (ε u v : ι → ℝ) : ℝ :=
  ∑ K : κ, M.cellViscousForm K ε u v
theorem viscousForm_def (M : SimplicialP1Mesh d κ ι) (ε u v : ι → ℝ) :
    M.viscousForm ε u v = ∑ K : κ, M.cellViscousForm K ε u v := by rfl

/-- Exact Guermond–Nazarov cell stiffness integral on cell `K` for `i, j ∈ cellVerts M K`. -/
theorem setIntegral_cellJacobianAdj_shapeGrad (M : SimplicialP1Mesh d κ ι) {K : κ} {i j : ι}
    (hi : i ∈ M.cellVerts K) (hj : j ∈ M.cellVerts K) :
    ∫ _x in (M.cell K).closedInterior,
      ⟪M.cellJacobianAdj K (M.cellShapeGrad K j),
        M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume =
      (if i = j then gnGamma d else -gnAlpha d) * M.cellVol K := by
  obtain ⟨a, rfl⟩ := (M.mem_cellVerts_iff).mp hi; obtain ⟨b, rfl⟩ := (M.mem_cellVerts_iff).mp hj
  rw [M.cellShapeGrad_vert, M.cellShapeGrad_vert, cellJacobianAdj,
    setIntegral_adjoint_equilateralAffineEquiv, M.cellVol_def,
    if_congr (M.vert_injective K).eq_iff rfl rfl]

/-- Exact vertex-average affine viscosity integration identity on cell `K`. -/
theorem setIntegral_visc_inner_cellShapeGrad (M : SimplicialP1Mesh d κ ι) (K : κ) (ε : ι → ℝ)
    (i j : ι) :
    ∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
      ⟪M.cellJacobianAdj K (M.cellShapeGrad K j), M.cellJacobianAdj K (M.cellShapeGrad K i)⟫
      ∂volume = (((d : ℝ) + 1)⁻¹ * ∑ l ∈ M.cellVerts K, ε l) *
        ∫ _x in (M.cell K).closedInterior,
          ⟪M.cellJacobianAdj K (M.cellShapeGrad K j),
            M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume := by
  rw [integral_mul_const, setIntegral_affineMap_eq_sum_vertices (M.cell K) (M.evalOnCell K ε),
    setIntegral_const, smul_eq_mul, ← M.cellVol_def, cellVerts,
    Finset.sum_image (fun x _ y _ h ↦ M.vert_injective K h)]
  simp_rw [M.evalOnCell_vertex]; ring

/-- Expansion of `cellViscousForm M K ε Q (Pi.single i 1)` over `j ∈ cellVerts M K`. -/
theorem cellViscousForm_single_right (M : SimplicialP1Mesh d κ ι) (K : κ) (ε Q : ι → ℝ) (i : ι) :
    M.cellViscousForm K ε Q (Pi.single i 1) =
      ∑ j ∈ M.cellVerts K, Q j * ∫ x in (M.cell K).closedInterior, M.evalOnCell K ε x *
        ⟪M.cellJacobianAdj K (M.cellShapeGrad K j),
          M.cellJacobianAdj K (M.cellShapeGrad K i)⟫ ∂volume := by
  have hgi : M.gradOnCell K (Pi.single i (1 : ℝ)) = M.cellShapeGrad K i := by
    rw [M.gradOnCell_eq_sum]
    by_cases hi : i ∈ M.cellVerts K
    · exact Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hni ↦ absurd hi hni) |>.trans (by simp)
    · rw [M.cellShapeGrad_of_notMem hi]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [Pi.single_eq_of_ne fun h : j = i ↦ hi (h ▸ hj)]
  rw [cellViscousForm, hgi, M.gradOnCell_eq_sum K Q, map_sum, sum_inner, integral_mul_const,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, real_inner_smul_left, integral_mul_const]; ring

/-- Global viscous form against shape function `φ_i` reduces to cells in `patchCells M i`. -/
theorem viscousForm_single_right (M : SimplicialP1Mesh d κ ι) (ε Q : ι → ℝ) (i : ι) :
    M.viscousForm ε Q (Pi.single i 1) =
      ∑ K ∈ M.patchCells i, M.cellViscousForm K ε Q (Pi.single i 1) := by
  rw [viscousForm]; symm
  refine Finset.sum_subset (Finset.subset_univ (M.patchCells i)) fun K _ hK ↦ ?_
  rw [M.cellViscousForm_single_right]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hi_not : i ∉ M.cellVerts K := by rwa [← M.mem_patchCells_iff]
  rw [M.cellShapeGrad_of_notMem hi_not]; simp

end SimplicialP1Mesh

/-! ### 5. Patch Gradient Indicator and Nodal Artificial Viscosity Scaling Constant -/

section PatchViscosityInvariants

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Local patch gradient indicator `Φ_i^{P₁,fine} = max_{j ∈ I(S_i^{fine}) \ {i}} |∇φ_j^{fine}|`. -/
def patchGradIndicator (Mfine : SimplicialP1Mesh d κ ι) (i : ι) : ℝ :=
  (Mfine.patchNeighbors i).sup' (Mfine.patchNeighbors_nonempty i) Mfine.shapeGradNorm
theorem patchGradIndicator_def (Mfine : SimplicialP1Mesh d κ ι) (i : ι) :
    patchGradIndicator Mfine i =
      (Mfine.patchNeighbors i).sup' (Mfine.patchNeighbors_nonempty i) Mfine.shapeGradNorm := by rfl
theorem shapeGradNorm_le_patchGradIndicator (Mfine : SimplicialP1Mesh d κ ι) {i j : ι}
    (hj : j ∈ Mfine.patchNeighbors i) : Mfine.shapeGradNorm j ≤ patchGradIndicator Mfine i := by
  exact Finset.le_sup' Mfine.shapeGradNorm hj
theorem patchGradIndicator_pos (Mfine : SimplicialP1Mesh d κ ι) (i : ι) :
    0 < patchGradIndicator Mfine i := by
  obtain ⟨j, hj⟩ := Mfine.patchNeighbors_nonempty i
  exact (Mfine.shapeGradNorm_pos j).trans_le (shapeGradNorm_le_patchGradIndicator Mfine hj)
theorem patchGradIndicator_nonneg (Mfine : SimplicialP1Mesh d κ ι) (i : ι) :
    0 ≤ patchGradIndicator Mfine i := (patchGradIndicator_pos Mfine i).le

/-- Nodal artificial viscosity scaling constant
`C_i = ((d + 1) / 2) * (1 / Nel(S_i)) * max_{K ∈ S_i} |K|⁻¹` on a simplicial `P₁` mesh. -/
def nodalViscosityConst (M : SimplicialP1Mesh d κ ι) (i : ι) : ℝ :=
  (((d : ℝ) + 1) / 2) * (1 / (M.nel i : ℝ)) *
    (M.patchCells i).sup' (M.patchCells_nonempty i) (fun K ↦ (M.cellVol K)⁻¹)
theorem nodalViscosityConst_def (M : SimplicialP1Mesh d κ ι) (i : ι) :
    nodalViscosityConst M i = (((d : ℝ) + 1) / 2) * (1 / (M.nel i : ℝ)) *
      (M.patchCells i).sup' (M.patchCells_nonempty i) (fun K ↦ (M.cellVol K)⁻¹) := by rfl
theorem nodalViscosityConst_eq_inv_gnAlpha (M : SimplicialP1Mesh d κ ι) (i : ι) :
    nodalViscosityConst M i = (1 / (gnAlpha d * (M.nel i : ℝ))) * (1 / M.minPatchVol i) := by
  rw [nodalViscosityConst_def, M.sup_inv_cellVol_eq_inv_minPatchVol]
  exact gnAlpha_inv_eq d (M.nel_cast_pos i).ne' (M.minPatchVol_pos i).ne'
theorem nodalViscosityConst_pos (M : SimplicialP1Mesh d κ ι) (i : ι) :
    0 < nodalViscosityConst M i := by
  rw [nodalViscosityConst_eq_inv_gnAlpha]
  have := gnAlpha_pos d; have := M.nel_cast_pos i; have := M.minPatchVol_pos i; positivity

end PatchViscosityInvariants

/-! ### 6. High-Order Conforming Simplicial Lagrange Mesh (`P_k`, `k ≥ 1`) -/

/-- Conforming degree-`k` (`k ≥ 1`) simplicial Lagrange finite element mesh on `ℝ^d` (`d ≥ 1`) with
finite cell index set `κ` and global Lagrange node index set `ι` indexed locally by
`MvPolynomial.PrincipalLattice d k`. -/
structure ConformingLagrangeMesh (d k : ℕ) [NeZero d] [NeZero k] (κ ι : Type*)
    [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] where
  /-- Simplicial cell `K` as a genuine nondegenerate `d`-simplex in `EuclideanSpace ℝ (Fin d)`. -/
  cell : κ → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d
  /-- Global Lagrange nodal coordinates `N_i ∈ ℝ^d` for `i : ι`. -/
  node : ι → EuclideanSpace ℝ (Fin d)
  /-- Local-to-global principal-lattice degree-of-freedom map for each cell `K`. -/
  dof : κ → MvPolynomial.PrincipalLattice d k → ι
  /-- Every local principal lattice node coincides with its assigned global Lagrange node. -/
  cell_principalNode_eq : ∀ K α, (cell K).principalNode α = node (dof K α)
  /-- Local principal lattice nodes on each cell map to distinct global degrees of freedom. -/
  dof_injective : ∀ K, Function.Injective (dof K)
  /-- Every cell has strictly positive `d`-dimensional Lebesgue volume `|K| > 0`. -/
  cellVol_pos : ∀ K, 0 < volume.real (cell K).closedInterior
  /-- Every global Lagrange node belongs to at least one cell. -/
  node_covered : ∀ i : ι, ∃ K : κ, ∃ α : MvPolynomial.PrincipalLattice d k, dof K α = i

namespace ConformingLagrangeMesh

variable {d k : ℕ} [NeZero d] [NeZero k] {κ ι : Type*} [Fintype κ] [Fintype ι]
  [DecidableEq κ] [DecidableEq ι]

/-- Lebesgue volume `|K|` of coarse cell `K`. -/
def cellVol (M : ConformingLagrangeMesh d k κ ι) (K : κ) : ℝ :=
  volume.real (M.cell K).closedInterior
theorem cellVol_def (M : ConformingLagrangeMesh d k κ ι) (K : κ) :
    M.cellVol K = volume.real (M.cell K).closedInterior := by rfl

/-- Coarse cell patch `S_i` supporting the degree-`k` shape function `φ_i`. -/
def patchCells (M : ConformingLagrangeMesh d k κ ι) (i : ι) : Finset κ :=
  Finset.univ.filter fun K ↦ ∃ α, M.dof K α = i
theorem patchCells_def (M : ConformingLagrangeMesh d k κ ι) (i : ι) :
    M.patchCells i = Finset.univ.filter fun K ↦ ∃ α, M.dof K α = i := by rfl
@[simp, grind =] theorem mem_patchCells_iff (M : ConformingLagrangeMesh d k κ ι) {i : ι} {K : κ} :
    K ∈ M.patchCells i ↔ ∃ α, M.dof K α = i := by simp [patchCells]
theorem patchCells_nonempty (M : ConformingLagrangeMesh d k κ ι) (i : ι) :
    (M.patchCells i).Nonempty := by
  obtain ⟨K, α, hα⟩ := M.node_covered i; exact ⟨K, (M.mem_patchCells_iff).mpr ⟨α, hα⟩⟩

/-- Number of coarse elements `Nel(S_i)` in the support patch `S_i` of node `i`. -/
def nel (M : ConformingLagrangeMesh d k κ ι) (i : ι) : ℕ := (M.patchCells i).card
theorem nel_def (M : ConformingLagrangeMesh d k κ ι) (i : ι) :
    M.nel i = (M.patchCells i).card := by rfl
theorem nel_pos (M : ConformingLagrangeMesh d k κ ι) (i : ι) : 0 < M.nel i := by
  exact Finset.card_pos.mpr (M.patchCells_nonempty i)
theorem nel_cast_pos (M : ConformingLagrangeMesh d k κ ι) (i : ι) : (0 : ℝ) < (M.nel i : ℝ) :=
  Nat.cast_pos.mpr (M.nel_pos i)

/-- Minimum cell volume `|K_{min,i}| = min_{K ∈ S_i} |K|` across coarse cells containing node `i`.
-/
def minPatchVol (M : ConformingLagrangeMesh d k κ ι) (i : ι) : ℝ :=
  (M.patchCells i).inf' (M.patchCells_nonempty i) M.cellVol
theorem minPatchVol_def (M : ConformingLagrangeMesh d k κ ι) (i : ι) :
    M.minPatchVol i = (M.patchCells i).inf' (M.patchCells_nonempty i) M.cellVol := by rfl
theorem minPatchVol_pos (M : ConformingLagrangeMesh d k κ ι) (i : ι) : 0 < M.minPatchVol i := by
  rw [minPatchVol, Finset.lt_inf'_iff]; exact fun K _ ↦ M.cellVol_pos K
theorem minPatchVol_le_cellVol (M : ConformingLagrangeMesh d k κ ι) {i : ι} {K : κ}
    (hK : K ∈ M.patchCells i) : M.minPatchVol i ≤ M.cellVol K := by
  exact Finset.inf'_le M.cellVol hK
theorem sup_inv_cellVol_eq_inv_minPatchVol (M : ConformingLagrangeMesh d k κ ι) (i : ι) :
    (M.patchCells i).sup' (M.patchCells_nonempty i) (fun K ↦ (M.cellVol K)⁻¹) =
      (M.minPatchVol i)⁻¹ := by
  exact sup_inv_eq_inv_inf (M.patchCells_nonempty i) fun K _ ↦ M.cellVol_pos K

/-- Coarse-mesh nodal artificial viscosity scaling constant
`C_i = ((d + 1) / 2) * (1 / Nel(S_i)) * max_{K ∈ S_i} |K|⁻¹`. -/
def nodalViscosityConst (M : ConformingLagrangeMesh d k κ ι) (i : ι) : ℝ :=
  (((d : ℝ) + 1) / 2) * (1 / (M.nel i : ℝ)) *
    (M.patchCells i).sup' (M.patchCells_nonempty i) (fun K ↦ (M.cellVol K)⁻¹)
theorem nodalViscosityConst_def (M : ConformingLagrangeMesh d k κ ι) (i : ι) :
    M.nodalViscosityConst i = (((d : ℝ) + 1) / 2) * (1 / (M.nel i : ℝ)) *
      (M.patchCells i).sup' (M.patchCells_nonempty i) (fun K ↦ (M.cellVol K)⁻¹) := by rfl
theorem nodalViscosityConst_eq_inv_gnAlpha (M : ConformingLagrangeMesh d k κ ι) (i : ι) :
    M.nodalViscosityConst i = (1 / (gnAlpha d * (M.nel i : ℝ))) * (1 / M.minPatchVol i) := by
  rw [nodalViscosityConst_def, M.sup_inv_cellVol_eq_inv_minPatchVol]
  exact gnAlpha_inv_eq d (M.nel_cast_pos i).ne' (M.minPatchVol_pos i).ne'
theorem nodalViscosityConst_pos (M : ConformingLagrangeMesh d k κ ι) (i : ι) :
    0 < M.nodalViscosityConst i := by
  rw [nodalViscosityConst_eq_inv_gnAlpha]
  have := gnAlpha_pos d; have := M.nel_cast_pos i; have := M.minPatchVol_pos i; positivity

end ConformingLagrangeMesh

private def finToPrincipalOne {d : ℕ} (a : Fin (d + 1)) : MvPolynomial.PrincipalLattice d 1 :=
  Fin.lastCases ⟨0, by simp⟩ (fun j ↦ ⟨Pi.single j 1, by simp⟩) a

private lemma principalNode_finToPrincipalOne {d : ℕ}
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (a : Fin (d + 1)) :
    S.principalNode (finToPrincipalOne a) = S.points a := by
  rw [← S.refAffineEquiv_refSimplexNode finrank_euclideanSpace_fin Nat.one_pos]
  refine Fin.lastCases ?_ (fun j ↦ ?_) a
  · rw [finToPrincipalOne, Fin.lastCases_last, show MvPolynomial.refSimplexNode
      (⟨0, by simp⟩ : MvPolynomial.PrincipalLattice d 1) = 0 by
        ext k; simp [MvPolynomial.refSimplexNode_apply_of_pos Nat.one_pos], S.refAffineEquiv_zero]
  · rw [finToPrincipalOne, Fin.lastCases_castSucc, show MvPolynomial.refSimplexNode
      (⟨Pi.single j 1, by simp⟩ : MvPolynomial.PrincipalLattice d 1) = Pi.single j 1 by
        ext k; by_cases h : k = j <;>
          simp [MvPolynomial.refSimplexNode_apply_of_pos Nat.one_pos, h], S.refAffineEquiv_single]

private def principalOneEquiv (d : ℕ) [NeZero d] :
    MvPolynomial.PrincipalLattice d 1 ≃ Fin (d + 1) :=
  (Equiv.ofBijective finToPrincipalOne <|
    (Fintype.bijective_iff_injective_and_card finToPrincipalOne).mpr
      ⟨fun _ _ h ↦ (unitEquilateralSimplex d).independent.injective <| by
        rw [← principalNode_finToPrincipalOne, ← principalNode_finToPrincipalOne, h],
       by rw [Fintype.card_fin, MvPolynomial.card_principalLattice, Nat.choose_one_right]⟩).symm

namespace SimplicialP1Mesh

variable {d : ℕ} [NeZero d] {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Canonical degree-`1` `ConformingLagrangeMesh` associated with a `SimplicialP1Mesh`. -/
def toConformingLagrangeMesh (M : SimplicialP1Mesh d κ ι) : ConformingLagrangeMesh d 1 κ ι where
  cell := M.cell
  node := M.node
  dof K α := M.vert K (principalOneEquiv d α)
  cell_principalNode_eq K α := by
    have hα : finToPrincipalOne (principalOneEquiv d α) = α :=
      (principalOneEquiv d).symm_apply_apply α
    conv_lhs => rw [← hα]; rw [principalNode_finToPrincipalOne, M.cell_points_eq]
  dof_injective K := (M.vert_injective K).comp (principalOneEquiv d).injective
  cellVol_pos := M.cellVol_pos
  node_covered i := by
    obtain ⟨K, a, ha⟩ := M.vertex_covered i; exact ⟨K, (principalOneEquiv d).symm a, by simp [ha]⟩

@[simp] theorem toConformingLagrangeMesh_patchCells (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.toConformingLagrangeMesh.patchCells i = M.patchCells i := by
  ext K; rw [ConformingLagrangeMesh.mem_patchCells_iff, M.mem_patchCells_iff, M.mem_cellVerts_iff]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨principalOneEquiv d α, hα⟩,
    fun ⟨a, ha⟩ ↦ ⟨(principalOneEquiv d).symm a, by simpa [toConformingLagrangeMesh] using ha⟩⟩
@[simp] theorem toConformingLagrangeMesh_nel (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.toConformingLagrangeMesh.nel i = M.nel i := by
  simp [ConformingLagrangeMesh.nel_def, M.nel_def]
@[simp] theorem toConformingLagrangeMesh_minPatchVol (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.toConformingLagrangeMesh.minPatchVol i = M.minPatchVol i := by
  refine le_antisymm ((M.le_minPatchVol_iff).mpr fun _ hK ↦
    M.toConformingLagrangeMesh.minPatchVol_le_cellVol (by simpa using hK)) ?_
  rw [ConformingLagrangeMesh.minPatchVol_def, Finset.le_inf'_iff]
  exact fun _ hK ↦ M.minPatchVol_le_cellVol (by simpa using hK)
@[simp] theorem toConformingLagrangeMesh_nodalViscosityConst (M : SimplicialP1Mesh d κ ι) (i : ι) :
    M.toConformingLagrangeMesh.nodalViscosityConst i = nodalViscosityConst M i := by
  rw [ConformingLagrangeMesh.nodalViscosityConst_eq_inv_gnAlpha,
    nodalViscosityConst_eq_inv_gnAlpha, M.toConformingLagrangeMesh_nel,
    M.toConformingLagrangeMesh_minPatchVol]

end SimplicialP1Mesh

end

end Papers.arxiv_2404_09311
