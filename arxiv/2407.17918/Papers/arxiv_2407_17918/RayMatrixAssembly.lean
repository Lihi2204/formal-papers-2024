module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2407_17918.TriangleInterpolation

/-!
# Triangular Finite-Element Ray Matrix Assembly and Potential-Drop Telescoping

Formalization of 2D triangular finite-element meshes, midpoint-barycentric assembly of the
longitudinal and transverse ray matrices, exact segment-by-segment integral reproduction,
telescoping of piecewise-linear negative gradients along ray chains, and non-vacuity evaluation on
a two-triangle unit-square mesh from Sections 3.2, 3.5, and 4.1.2 of Koulouri, Brookes, and
Rimpilainen (`arXiv:2407.17918v1`).

## Main declarations

* `Papers.arxiv_2407_17918.TriMesh2D`, `Papers.arxiv_2407_17918.TriMesh2D.triangle`,
  `Papers.arxiv_2407_17918.elemNodeCoeff`:
  2D triangular mesh carrier and midpoint-barycentric element-node weight accumulator.
* `Papers.arxiv_2407_17918.assembleRayMatrixX`,
  `Papers.arxiv_2407_17918.assembleRayMatrixY`,
  `Papers.arxiv_2407_17918.assembleRayMatrix`,
  `Papers.arxiv_2407_17918.assembleRayMatrixLin`,
  `Papers.arxiv_2407_17918.longitudinalRayMatrix`,
  `Papers.arxiv_2407_17918.transverseRayMatrix`,
  `Papers.arxiv_2407_17918.transverseRayMatrix_perpUnit2`:
  Component and block ray matrix operators `[R_x, R_y]` on `Fin N ⊕ Fin N` and `Fin (2 * N)` for
  longitudinal (`ŝ_i`) and transverse (`-perpUnit2 ŝ_i`) directions.
* `Papers.arxiv_2407_17918.assembleRayMatrix_mulVec_eq_add`,
  `Papers.arxiv_2407_17918.assembleRayMatrixLin_mulVec_eq`,
  `Papers.arxiv_2407_17918.assembleRayMatrix_mulVec_eq_sum_segmentIntegral`,
  `Papers.arxiv_2407_17918.longitudinalRayMatrix_mulVec_eq_sum_segmentIntegral`,
  `Papers.arxiv_2407_17918.transverseRayMatrix_mulVec_eq_sum_segmentIntegral`:
  Exact reproduction of summed elementwise segment line integrals of piecewise-linear interpolated
  electric fields.
* `Papers.arxiv_2407_17918.sum_segmentIntegral_negGrad_telescope`,
  `Papers.arxiv_2407_17918.sum_segmentIntegral_p1Grad_telescope`:
  Discrete boundary potential-drop telescoping along contiguous segment chains for elementwise
  negative `P₁` scalar gradients.
* `Papers.arxiv_2407_17918.unitSquareNodes`, `Papers.arxiv_2407_17918.unitSquareMesh`,
  `Papers.arxiv_2407_17918.unitSquareMesh_isNondegenerate`,
  `Papers.arxiv_2407_17918.unitSquareMesh_rayMatrix_witness`:
  Concrete two-triangle mesh of `[0, 1]²` verifying ray matrix entries and potential-drop action.

## Source correspondence

From `UNMARKED_revision_koulouri.tex` (`arXiv:2407.17918v1`):
* Section 4.1 (`\label{eq:longitudlanLineIntegralapproximation}`, lines 770–779) and Section 4.1.2
  (Equation 872, Table 1 `\label{rmc}`, lines 867–931): block decomposition
  `R‖ = [R_x‖, R_y‖] ∈ ℝ^{m×2N}`, element-by-element entry accumulation using the repaired
  midpoint coordinates from `TriangleInterpolation`, and transverse assembly via perpendicular ray
  vectors.
* Section 3.2: telescoping of longitudinal
  line integrals of `-∇u` to boundary potential differences.

## Formalization Notes

None (uses the midpoint barycentric coordinate vector `c = J_j⁻¹(x_j^{A_i} + (1/2) Δx_{ij} - v₁)`
established in `Papers.arxiv_2407_17918.TriangleInterpolation`).
-/

public section

namespace Papers.arxiv_2407_17918

open scoped InnerProductSpace Matrix Interval
open MeasureTheory BigOperators

/-! ### Section 4.1.2: 2D Triangular Mesh and Ray Matrix Assembly (Table 1) -/

section RayMatrixAssembly

/-- A 2D triangular finite-element mesh with `N` nodes and `N_E` triangular elements. -/
@[ext]
structure TriMesh2D (N N_E : ℕ) where
  /-- Nodal coordinate map `Fin N → EuclideanSpace ℝ (Fin 2)`. -/
  nodes : Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Element-to-node connectivity `(j₀, j₁, j₂) : Fin 3 → Fin N` for each element `j`. -/
  elems : Fin N_E → Fin 3 → Fin N

/-- The `j`-th triangular element of `mesh` as a `Triangle2D`. -/
def TriMesh2D.triangle {N N_E : ℕ} (mesh : TriMesh2D N N_E) (j : Fin N_E) : Triangle2D :=
  ⟨mesh.nodes (mesh.elems j 0), mesh.nodes (mesh.elems j 1), mesh.nodes (mesh.elems j 2)⟩
/-- Definitional unfolding of `TriMesh2D.triangle`. -/
lemma TriMesh2D.triangle_def {N N_E : ℕ} (mesh : TriMesh2D N N_E) (j : Fin N_E) :
    mesh.triangle j =
      ⟨mesh.nodes (mesh.elems j 0), mesh.nodes (mesh.elems j 1),
        mesh.nodes (mesh.elems j 2)⟩ := by rfl

/-- Single element-node contribution `‖xB - xA‖ * weight(p)` using the segment midpoint
barycentric coordinates `(mesh.triangle j).baryCoords (xA + (1 / 2) • (xB - xA))`. -/
noncomputable def elemNodeCoeff {N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (segs : Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (j : Fin N_E) (p : Fin N) : ℝ :=
  match segs with
  | none => 0
  | some (xA, xB) =>
    let c := (mesh.triangle j).baryCoords (xA + (1 / 2 : ℝ) • (xB - xA))
    ‖xB - xA‖ *
      ((if p = mesh.elems j 0 then 1 - c 0 - c 1 else 0) +
        (if p = mesh.elems j 1 then c 0 else 0) +
        (if p = mesh.elems j 2 then c 1 else 0))

/-- Definitional unfolding of `elemNodeCoeff`. -/
lemma elemNodeCoeff_def {N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (segs : Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (j : Fin N_E) (p : Fin N) :
    elemNodeCoeff mesh segs j p = match segs with
      | none => 0
      | some (xA, xB) =>
        let c := (mesh.triangle j).baryCoords (xA + (1 / 2 : ℝ) • (xB - xA))
        ‖xB - xA‖ *
          ((if p = mesh.elems j 0 then 1 - c 0 - c 1 else 0) +
            (if p = mesh.elems j 1 then c 0 else 0) +
            (if p = mesh.elems j 2 then c 1 else 0)) := by rfl

@[simp]
lemma elemNodeCoeff_none {N N_E : ℕ} (mesh : TriMesh2D N N_E) (j : Fin N_E) (p : Fin N) :
    elemNodeCoeff mesh none j p = 0 := by rfl

@[simp]
lemma elemNodeCoeff_some {N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (xA xB : EuclideanSpace ℝ (Fin 2)) (j : Fin N_E) (p : Fin N) :
    elemNodeCoeff mesh (some (xA, xB)) j p =
      let c := (mesh.triangle j).baryCoords (xA + (1 / 2 : ℝ) • (xB - xA))
      ‖xB - xA‖ *
        ((if p = mesh.elems j 0 then 1 - c 0 - c 1 else 0) +
          (if p = mesh.elems j 1 then c 0 else 0) +
          (if p = mesh.elems j 2 then c 1 else 0)) := by rfl

/-- The `x`-component ray matrix block `R_x ∈ ℝ^{m×N}` accumulated over mesh elements using
midpoint barycentric weights. -/
noncomputable def assembleRayMatrixX {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    Matrix (Fin m) (Fin N) ℝ :=
  Matrix.of fun i p ↦ ∑ j : Fin N_E, (dirs i).ofLp 0 * elemNodeCoeff mesh (segs i j) j p
/-- Definitional unfolding of `assembleRayMatrixX`. -/
lemma assembleRayMatrixX_def {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    assembleRayMatrixX mesh dirs segs =
      Matrix.of fun i p ↦ ∑ j : Fin N_E, (dirs i).ofLp 0 * elemNodeCoeff mesh (segs i j) j p := by
  rfl

@[simp, grind =]
theorem assembleRayMatrixX_apply {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (i : Fin m) (p : Fin N) :
    assembleRayMatrixX mesh dirs segs i p =
      ∑ j : Fin N_E, (dirs i).ofLp 0 * elemNodeCoeff mesh (segs i j) j p := by rfl

/-- The `y`-component ray matrix block `R_y ∈ ℝ^{m×N}` accumulated over mesh elements using
midpoint barycentric weights. -/
noncomputable def assembleRayMatrixY {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    Matrix (Fin m) (Fin N) ℝ :=
  Matrix.of fun i p ↦ ∑ j : Fin N_E, (dirs i).ofLp 1 * elemNodeCoeff mesh (segs i j) j p
/-- Definitional unfolding of `assembleRayMatrixY`. -/
lemma assembleRayMatrixY_def {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    assembleRayMatrixY mesh dirs segs =
      Matrix.of fun i p ↦ ∑ j : Fin N_E, (dirs i).ofLp 1 * elemNodeCoeff mesh (segs i j) j p := by
  rfl

@[simp, grind =]
theorem assembleRayMatrixY_apply {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (i : Fin m) (p : Fin N) :
    assembleRayMatrixY mesh dirs segs i p =
      ∑ j : Fin N_E, (dirs i).ofLp 1 * elemNodeCoeff mesh (segs i j) j p := by rfl

/-- Block ray matrix `R = [R_x, R_y] : Matrix (Fin m) (Fin N ⊕ Fin N) ℝ`. -/
noncomputable def assembleRayMatrix {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    Matrix (Fin m) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromCols (assembleRayMatrixX mesh dirs segs) (assembleRayMatrixY mesh dirs segs)
/-- Definitional unfolding of `assembleRayMatrix`. -/
lemma assembleRayMatrix_def {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    assembleRayMatrix mesh dirs segs =
      Matrix.fromCols (assembleRayMatrixX mesh dirs segs)
        (assembleRayMatrixY mesh dirs segs) := by rfl

/-- Reindexed `m × (2 * N)` form of `assembleRayMatrix` on stacked `[e_x, e_y]` coordinates. -/
noncomputable def assembleRayMatrixLin {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    Matrix (Fin m) (Fin (2 * N)) ℝ :=
  Matrix.of fun i k ↦
    assembleRayMatrix mesh dirs segs i
      ((finSumFinEquiv.trans (Equiv.cast (congrArg Fin (two_mul N).symm))).symm k)
/-- Definitional unfolding of `assembleRayMatrixLin`. -/
lemma assembleRayMatrixLin_def {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    assembleRayMatrixLin mesh dirs segs =
      Matrix.of fun i k ↦
        assembleRayMatrix mesh dirs segs i
          ((finSumFinEquiv.trans (Equiv.cast (congrArg Fin (two_mul N).symm))).symm k) := by rfl

/-- Longitudinal ray matrix `R‖ : Matrix (Fin m) (Fin N ⊕ Fin N) ℝ` along tangent directions
`dirs`. -/
noncomputable def longitudinalRayMatrix {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    Matrix (Fin m) (Fin N ⊕ Fin N) ℝ :=
  assembleRayMatrix mesh dirs segs
/-- Definitional unfolding of `longitudinalRayMatrix`. -/
lemma longitudinalRayMatrix_def {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    longitudinalRayMatrix mesh dirs segs = assembleRayMatrix mesh dirs segs := by rfl

/-- Transverse ray matrix `R⊥ : Matrix (Fin m) (Fin N ⊕ Fin N) ℝ` along perpendicular directions
`fun i ↦ -MeasureTheory.perpUnit2 (dirs i)` (recovering `normals i` when
`dirs i = MeasureTheory.perpUnit2 (normals i)`). -/
noncomputable def transverseRayMatrix {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    Matrix (Fin m) (Fin N ⊕ Fin N) ℝ :=
  assembleRayMatrix mesh (fun i ↦ -MeasureTheory.perpUnit2 (dirs i)) segs
/-- Definitional unfolding of `transverseRayMatrix`. -/
lemma transverseRayMatrix_def {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    transverseRayMatrix mesh dirs segs =
      assembleRayMatrix mesh (fun i ↦ -MeasureTheory.perpUnit2 (dirs i)) segs := by rfl

private lemma neg_perpUnit2_perpUnit2 (ω : EuclideanSpace ℝ (Fin 2)) :
    -MeasureTheory.perpUnit2 (MeasureTheory.perpUnit2 ω) = ω := by
  ext k; fin_cases k <;> simp [MeasureTheory.perpUnit2_ofLp_zero, MeasureTheory.perpUnit2_ofLp_one]

/-- When tangent directions are `dirs i = MeasureTheory.perpUnit2 (normals i)`,
`transverseRayMatrix` coincides with `assembleRayMatrix mesh normals segs`. -/
theorem transverseRayMatrix_perpUnit2 {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (normals : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    transverseRayMatrix mesh (fun i ↦ MeasureTheory.perpUnit2 (normals i)) segs =
      assembleRayMatrix mesh normals segs := by
  simp only [transverseRayMatrix_def, neg_perpUnit2_perpUnit2]

/-- Block action identity splitting `assembleRayMatrix *ᵥ Sum.elim e_x e_y` into `x`- and
`y`-component blocks. -/
theorem assembleRayMatrix_mulVec_eq_add {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (e_x e_y : Fin N → ℝ) (i : Fin m) :
    (assembleRayMatrix mesh dirs segs).mulVec (Sum.elim e_x e_y) i =
      (assembleRayMatrixX mesh dirs segs).mulVec e_x i +
        (assembleRayMatrixY mesh dirs segs).mulVec e_y i := by
  rw [assembleRayMatrix_def, Matrix.fromCols_mulVec_sumElim]; rfl

/-- Equivalence between `assembleRayMatrixLin` (`Fin (2 * N)` columns) and `assembleRayMatrix`
(`Fin N ⊕ Fin N` columns) acting on stacked nodal components `[e_x, e_y]`. -/
theorem assembleRayMatrixLin_mulVec_eq {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (e_x e_y : Fin N → ℝ) :
    let eEquiv := finSumFinEquiv.trans (Equiv.cast (congrArg Fin (two_mul N).symm))
    (assembleRayMatrixLin mesh dirs segs).mulVec (Sum.elim e_x e_y ∘ eEquiv.symm) =
      (assembleRayMatrix mesh dirs segs).mulVec (Sum.elim e_x e_y) := by
  intro eEquiv; ext i
  simp only [Matrix.mulVec, dotProduct, assembleRayMatrixLin_def, Matrix.of_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv eEquiv.symm _ _ fun _ ↦ rfl

private lemma sum_elemNodeCoeff_mul_eq {N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (xA xB : EuclideanSpace ℝ (Fin 2)) (j : Fin N_E) (e_comp : Fin N → ℝ) :
    (∑ p : Fin N, elemNodeCoeff mesh (some (xA, xB)) j p * e_comp p) =
      let c := (mesh.triangle j).baryCoords (xA + (1 / 2 : ℝ) • (xB - xA))
      ‖xB - xA‖ *
        ((1 - c 0 - c 1) * e_comp (mesh.elems j 0) +
          c 0 * e_comp (mesh.elems j 1) + c 1 * e_comp (mesh.elems j 2)) := by
  dsimp only; simp_rw [elemNodeCoeff_some]
  set c := (mesh.triangle j).baryCoords (xA + (1 / 2 : ℝ) • (xB - xA))
  have hexpand : ∀ p : Fin N,
      ‖xB - xA‖ * ((if p = mesh.elems j 0 then 1 - c 0 - c 1 else 0) +
        (if p = mesh.elems j 1 then c 0 else 0) +
        (if p = mesh.elems j 2 then c 1 else 0)) * e_comp p =
      ‖xB - xA‖ * ((if p = mesh.elems j 0 then (1 - c 0 - c 1) * e_comp p else 0) +
        (if p = mesh.elems j 1 then c 0 * e_comp p else 0) +
        (if p = mesh.elems j 2 then c 1 * e_comp p else 0)) := fun p ↦ by split_ifs <;> ring
  simp_rw [hexpand, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Ray matrix assembly correctness: for any nodal vector field `(e_x, e_y)`, the `i`-th entry of
`assembleRayMatrix mesh dirs segs *ᵥ Sum.elim e_x e_y` equals the sum over all intersected
elements `j` (`segs i j = some (xA, xB)`) of the length-scaled chord line integral of the
elementwise linearly interpolated field along `xA + t • (xB - xA)`. -/
theorem assembleRayMatrix_mulVec_eq_sum_segmentIntegral {m N N_E : ℕ} (mesh : TriMesh2D N N_E)
    (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (e_x e_y : Fin N → ℝ) (i : Fin m) :
    let fieldAt : Fin N → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![e_x p, e_y p]
    (assembleRayMatrix mesh dirs segs).mulVec (Sum.elim e_x e_y) i =
      ∑ j : Fin N_E, match segs i j with
        | none => 0
        | some (xA, xB) =>
          ‖xB - xA‖ * ∫ t in (0 : ℝ)..1,
            ⟪dirs i,
              (mesh.triangle j).linearInterp
                (fieldAt (mesh.elems j 0)) (fieldAt (mesh.elems j 1)) (fieldAt (mesh.elems j 2))
                (xA + t • (xB - xA))⟫_ℝ := by
  intro fieldAt; rw [assembleRayMatrix_mulVec_eq_add]
  have hX : (assembleRayMatrixX mesh dirs segs).mulVec e_x i =
      ∑ j : Fin N_E, (dirs i).ofLp 0 * ∑ p : Fin N, elemNodeCoeff mesh (segs i j) j p * e_x p := by
    simp only [Matrix.mulVec, dotProduct, assembleRayMatrixX_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hY : (assembleRayMatrixY mesh dirs segs).mulVec e_y i =
      ∑ j : Fin N_E, (dirs i).ofLp 1 * ∑ p : Fin N, elemNodeCoeff mesh (segs i j) j p * e_y p := by
    simp only [Matrix.mulVec, dotProduct, assembleRayMatrixY_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hX, hY, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases hseg : segs i j with
  | none => simp [elemNodeCoeff_none]
  | some seg =>
    rcases seg with ⟨xA, xB⟩
    dsimp only
    rw [sum_elemNodeCoeff_mul_eq, sum_elemNodeCoeff_mul_eq, scaledSegmentIntegral_linearInterp_eq]
    dsimp only
    set c := (mesh.triangle j).baryCoords (xA + (1 / 2 : ℝ) • (xB - xA))
    have hinner :
        ⟪dirs i, (1 - c 0 - c 1) • fieldAt (mesh.elems j 0) +
          c 0 • fieldAt (mesh.elems j 1) + c 1 • fieldAt (mesh.elems j 2)⟫_ℝ =
        (dirs i).ofLp 0 * ((1 - c 0 - c 1) * e_x (mesh.elems j 0) +
          c 0 * e_x (mesh.elems j 1) + c 1 * e_x (mesh.elems j 2)) +
        (dirs i).ofLp 1 * ((1 - c 0 - c 1) * e_y (mesh.elems j 0) +
          c 0 * e_y (mesh.elems j 1) + c 1 * e_y (mesh.elems j 2)) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fieldAt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
        conj_trivial]
      ring
    rw [hinner]; ring

/-- Longitudinal ray matrix assembly reproduces the sum of elementwise longitudinal chord line
integrals along `dirs i`. -/
theorem longitudinalRayMatrix_mulVec_eq_sum_segmentIntegral {m N N_E : ℕ}
    (mesh : TriMesh2D N N_E) (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (e_x e_y : Fin N → ℝ) (i : Fin m) :
    let fieldAt : Fin N → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![e_x p, e_y p]
    (longitudinalRayMatrix mesh dirs segs).mulVec (Sum.elim e_x e_y) i =
      ∑ j : Fin N_E, match segs i j with
        | none => 0
        | some (xA, xB) =>
          ‖xB - xA‖ * ∫ t in (0 : ℝ)..1,
            ⟪dirs i,
              (mesh.triangle j).linearInterp
                (fieldAt (mesh.elems j 0)) (fieldAt (mesh.elems j 1)) (fieldAt (mesh.elems j 2))
                (xA + t • (xB - xA))⟫_ℝ := by
  rw [longitudinalRayMatrix_def]
  exact assembleRayMatrix_mulVec_eq_sum_segmentIntegral mesh dirs segs e_x e_y i

/-- Transverse ray matrix assembly reproduces the sum of elementwise transverse chord line
integrals along `-MeasureTheory.perpUnit2 (dirs i)`. -/
theorem transverseRayMatrix_mulVec_eq_sum_segmentIntegral {m N N_E : ℕ}
    (mesh : TriMesh2D N N_E) (dirs : Fin m → EuclideanSpace ℝ (Fin 2))
    (segs : Fin m → Fin N_E → Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (e_x e_y : Fin N → ℝ) (i : Fin m) :
    let fieldAt : Fin N → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![e_x p, e_y p]
    (transverseRayMatrix mesh dirs segs).mulVec (Sum.elim e_x e_y) i =
      ∑ j : Fin N_E, match segs i j with
        | none => 0
        | some (xA, xB) =>
          ‖xB - xA‖ * ∫ t in (0 : ℝ)..1,
            ⟪-MeasureTheory.perpUnit2 (dirs i),
              (mesh.triangle j).linearInterp
                (fieldAt (mesh.elems j 0)) (fieldAt (mesh.elems j 1)) (fieldAt (mesh.elems j 2))
                (xA + t • (xB - xA))⟫_ℝ := by
  rw [transverseRayMatrix_def]
  exact assembleRayMatrix_mulVec_eq_sum_segmentIntegral
    mesh (fun i ↦ -MeasureTheory.perpUnit2 (dirs i)) segs e_x e_y i

private lemma sum_fin_chain_sub {k : ℕ}
    (seg : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (u_h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hchain : ∀ r : Fin k, (seg r.castSucc).2 = (seg r.succ).1) :
    (∑ r : Fin (k + 1), (u_h (seg r).1 - u_h (seg r).2)) =
      u_h (seg 0).1 - u_h (seg (Fin.last k)).2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun r ↦ seg r.castSucc) (fun r ↦ hchain r.castSucc)
    have hcast0 : ((0 : Fin (k + 1)).castSucc : Fin (k + 2)) = (0 : Fin (k + 2)) := rfl
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    have hlink : (seg (Fin.last k).castSucc).2 = (seg (Fin.last (k + 1))).1 := by
      rw [← hlast]; exact hchain (Fin.last k)
    rw [hcast0] at hprev; rw [hprev, hlink]; ring

/-- Discrete telescoping along a contiguous chain of segments `seg 0, ..., seg k` traversing
elements `T 0, ..., T k` with `(seg r.castSucc).2 = (seg r.succ).1`: constant element fields
`e_elem r` satisfying `⟪(seg r).2 - (seg r).1, e_elem r⟫_ℝ = u_h (seg r).1 - u_h (seg r).2`
integrate to the boundary potential difference `u_h (seg 0).1 - u_h (seg (Fin.last k)).2`. -/
theorem sum_segmentIntegral_negGrad_telescope {k : ℕ}
    (T : Fin (k + 1) → Triangle2D)
    (e_elem : Fin (k + 1) → EuclideanSpace ℝ (Fin 2))
    (seg : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (s_hat : EuclideanSpace ℝ (Fin 2))
    (u_h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hchain : ∀ r : Fin k, (seg r.castSucc).2 = (seg r.succ).1)
    (hdir : ∀ r : Fin (k + 1), ‖(seg r).2 - (seg r).1‖ • s_hat = (seg r).2 - (seg r).1)
    (hgrad : ∀ r : Fin (k + 1),
      ⟪(seg r).2 - (seg r).1, e_elem r⟫_ℝ = u_h (seg r).1 - u_h (seg r).2) :
    (∑ r : Fin (k + 1),
        ‖(seg r).2 - (seg r).1‖ * ∫ t in (0 : ℝ)..1,
          ⟪s_hat, (T r).linearInterp (e_elem r) (e_elem r) (e_elem r)
            ((seg r).1 + t • ((seg r).2 - (seg r).1))⟫_ℝ) =
      u_h (seg 0).1 - u_h (seg (Fin.last k)).2 := by
  have hterm : ∀ r : Fin (k + 1),
      (‖(seg r).2 - (seg r).1‖ * ∫ t in (0 : ℝ)..1,
          ⟪s_hat, (T r).linearInterp (e_elem r) (e_elem r) (e_elem r)
            ((seg r).1 + t • ((seg r).2 - (seg r).1))⟫_ℝ) =
        u_h (seg r).1 - u_h (seg r).2 := fun r ↦ by
    rw [scaledSegmentIntegral_linearInterp_eq]; dsimp only
    set c := (T r).baryCoords ((seg r).1 + (1 / 2 : ℝ) • ((seg r).2 - (seg r).1))
    have hconst : (1 - c 0 - c 1) • e_elem r + c 0 • e_elem r + c 1 • e_elem r = e_elem r := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hconst, ← real_inner_smul_left, hdir r, hgrad r]
  simp_rw [hterm]
  exact sum_fin_chain_sub seg u_h hchain

/-- Mesh `P₁` nodal-potential specialization of `sum_segmentIntegral_negGrad_telescope`: for a
nodal potential `u : Fin N → ℝ` whose continuous piecewise-linear extension `u_h` agrees with
`(mesh.triangle (elemSeq r)).scalarInterp` at segment endpoints, longitudinal integrals of
elementwise `-p1Grad` telescope to `u_h (seg 0).1 - u_h (seg (Fin.last k)).2`. -/
theorem sum_segmentIntegral_p1Grad_telescope {N N_E k : ℕ}
    (mesh : TriMesh2D N N_E) (u : Fin N → ℝ) (elemSeq : Fin (k + 1) → Fin N_E)
    (seg : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (s_hat : EuclideanSpace ℝ (Fin 2))
    (u_h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hchain : ∀ r : Fin k, (seg r.castSucc).2 = (seg r.succ).1)
    (hdir : ∀ r : Fin (k + 1), ‖(seg r).2 - (seg r).1‖ • s_hat = (seg r).2 - (seg r).1)
    (huA : ∀ r : Fin (k + 1),
      (mesh.triangle (elemSeq r)).scalarInterp
        (u (mesh.elems (elemSeq r) 0)) (u (mesh.elems (elemSeq r) 1))
        (u (mesh.elems (elemSeq r) 2)) (seg r).1 = u_h (seg r).1)
    (huB : ∀ r : Fin (k + 1),
      (mesh.triangle (elemSeq r)).scalarInterp
        (u (mesh.elems (elemSeq r) 0)) (u (mesh.elems (elemSeq r) 1))
        (u (mesh.elems (elemSeq r) 2)) (seg r).2 = u_h (seg r).2) :
    let e_elem : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) := fun r ↦
      -(mesh.triangle (elemSeq r)).p1Grad
        (u (mesh.elems (elemSeq r) 0)) (u (mesh.elems (elemSeq r) 1))
        (u (mesh.elems (elemSeq r) 2))
    (∑ r : Fin (k + 1),
        ‖(seg r).2 - (seg r).1‖ * ∫ t in (0 : ℝ)..1,
          ⟪s_hat, (mesh.triangle (elemSeq r)).linearInterp (e_elem r) (e_elem r) (e_elem r)
            ((seg r).1 + t • ((seg r).2 - (seg r).1))⟫_ℝ) =
      u_h (seg 0).1 - u_h (seg (Fin.last k)).2 := by
  intro e_elem
  refine sum_segmentIntegral_negGrad_telescope (fun r ↦ mesh.triangle (elemSeq r)) e_elem seg
    s_hat u_h hchain hdir fun r ↦ ?_
  dsimp only [e_elem]
  rw [Triangle2D.inner_sub_neg_p1Grad, huA r, huB r]

/-! #### Concrete Non-Degenerate Two-Triangle Unit-Square Mesh Witness -/

/-- Vertices of the unit square `[0, 1]²`: `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)`. -/
def unitSquareNodes : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![1, 1]
  | 3 => WithLp.toLp 2 ![0, 1]

/-- Two-triangle split of `[0, 1]²` along the diagonal `(0, 0)–(1, 1)` (`N = 4`, `N_E = 2`). -/
def unitSquareMesh : TriMesh2D 4 2 where
  nodes := unitSquareNodes
  elems
    | 0 => ![0, 1, 2]
    | 1 => ![0, 2, 3]

/-- Both triangles of `unitSquareMesh` are nondegenerate (`det J₀ = 1`, `det J₁ = 1`). -/
theorem unitSquareMesh_isNondegenerate :
    (unitSquareMesh.triangle 0).IsNondegenerate ∧
      (unitSquareMesh.triangle 1).IsNondegenerate := by
  have h0 : (unitSquareMesh.triangle 0).jacobian =
      Matrix.of fun k j : Fin 2 ↦ if j = 0 then ![1, 0] k else ![1, 1] k := by
    ext k j; fin_cases k <;> fin_cases j <;>
      simp [TriMesh2D.triangle_def, unitSquareMesh, unitSquareNodes]
  have h1 : (unitSquareMesh.triangle 1).jacobian =
      Matrix.of fun k j : Fin 2 ↦ if j = 0 then ![1, 1] k else ![0, 1] k := by
    ext k j; fin_cases k <;> fin_cases j <;>
      simp [TriMesh2D.triangle_def, unitSquareMesh, unitSquareNodes]
  have hdet0 : (unitSquareMesh.triangle 0).jacobian.det = 1 := by
    rw [h0, Matrix.det_fin_two]; norm_num
  have hdet1 : (unitSquareMesh.triangle 1).jacobian.det = 1 := by
    rw [h1, Matrix.det_fin_two]; norm_num
  exact ⟨by rw [Triangle2D.isNondegenerate_iff, hdet0]; exact one_ne_zero,
    by rw [Triangle2D.isNondegenerate_iff, hdet1]; exact one_ne_zero⟩

/-- Explicit ray matrix evaluation and potential-drop verification on `unitSquareMesh` for the
horizontal midline ray `(0, 1 / 2) → (1, 1 / 2)` (`dirs 0 = (1, 0)`): `R‖` has `x`-block
`[3 / 8, 1 / 8, 3 / 8, 1 / 8]` and `y`-block `0`, `R⊥` has `x`-block `0` and `y`-block
`[-3 / 8, -1 / 8, -3 / 8, -1 / 8]`, and `R‖ *ᵥ (-1, 0) = -1 = u(0, 1 / 2) - u(1, 1 / 2)`. -/
theorem unitSquareMesh_rayMatrix_witness :
    let dirs : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let segs : Fin 1 → Fin 2 →
        Option (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
      fun _ j ↦ match j with
        | 0 => some (WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![1, 1 / 2])
        | 1 => some (WithLp.toLp 2 ![0, 1 / 2], WithLp.toLp 2 ![1 / 2, 1 / 2])
    let Rpar := longitudinalRayMatrix unitSquareMesh dirs segs
    let Rperp := transverseRayMatrix unitSquareMesh dirs segs
    let Rx := assembleRayMatrixX unitSquareMesh dirs segs
    let Ry := assembleRayMatrixY unitSquareMesh dirs segs
    Rx 0 0 = 3 / 8 ∧ Rx 0 1 = 1 / 8 ∧ Rx 0 2 = 3 / 8 ∧ Rx 0 3 = 1 / 8 ∧
      (∀ p : Fin 4, Ry 0 p = 0) ∧
      (∀ p : Fin 4, Rpar 0 (Sum.inl p) = Rx 0 p) ∧
      (∀ p : Fin 4, Rpar 0 (Sum.inr p) = 0) ∧
      (∀ p : Fin 4, Rperp 0 (Sum.inl p) = 0) ∧
      (∀ p : Fin 4, Rperp 0 (Sum.inr p) = -Rx 0 p) ∧
      Rpar.mulVec (Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (0 : ℝ))) 0 = -1 := by
  intro dirs segs Rpar Rperp Rx Ry
  have hJ0 : (unitSquareMesh.triangle 0).jacobian =
      Matrix.of fun k j : Fin 2 ↦ if j = 0 then ![(1 : ℝ), 0] k else ![1, 1] k := by
    ext k j; fin_cases k <;> fin_cases j <;>
      simp [TriMesh2D.triangle_def, unitSquareMesh, unitSquareNodes]
  have hJ0_inv : (unitSquareMesh.triangle 0).jacobian⁻¹ =
      Matrix.of fun k j : Fin 2 ↦ if j = 0 then ![(1 : ℝ), 0] k else ![-1, 1] k := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hJ0]; ext k j; fin_cases k <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hJ1 : (unitSquareMesh.triangle 1).jacobian =
      Matrix.of fun k j : Fin 2 ↦ if j = 0 then ![(1 : ℝ), 1] k else ![0, 1] k := by
    ext k j; fin_cases k <;> fin_cases j <;>
      simp [TriMesh2D.triangle_def, unitSquareMesh, unitSquareNodes]
  have hJ1_inv : (unitSquareMesh.triangle 1).jacobian⁻¹ =
      Matrix.of fun k j : Fin 2 ↦ if j = 0 then ![(1 : ℝ), -1] k else ![0, 1] k := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hJ1]; ext k j; fin_cases k <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hc0 : (unitSquareMesh.triangle 0).baryCoords
      (WithLp.toLp 2 ![1 / 2, 1 / 2] + (1 / 2 : ℝ) •
        (WithLp.toLp 2 ![1, 1 / 2] - WithLp.toLp 2 ![1 / 2, 1 / 2])) = ![1 / 4, 1 / 2] := by
    rw [Triangle2D.baryCoords_def, hJ0_inv]; ext k; fin_cases k
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TriMesh2D.triangle_def,
        unitSquareMesh, unitSquareNodes]
      norm_num
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TriMesh2D.triangle_def,
        unitSquareMesh, unitSquareNodes]
  have hc1 : (unitSquareMesh.triangle 1).baryCoords
      (WithLp.toLp 2 ![0, 1 / 2] + (1 / 2 : ℝ) •
        (WithLp.toLp 2 ![1 / 2, 1 / 2] - WithLp.toLp 2 ![0, 1 / 2])) = ![1 / 4, 1 / 4] := by
    rw [Triangle2D.baryCoords_def, hJ1_inv]; ext k; fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TriMesh2D.triangle_def,
        unitSquareMesh, unitSquareNodes] <;> norm_num
  have hlen0 : ‖WithLp.toLp 2 ![(1 : ℝ), 1 / 2] - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ = 1 / 2 := by
    have hsq : ‖WithLp.toLp 2 ![(1 : ℝ), 1 / 2] - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ ^ 2 =
        (1 / 2 : ℝ) ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hlen1 : ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] - WithLp.toLp 2 ![0, 1 / 2]‖ = 1 / 2 := by
    have hsq : ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] - WithLp.toLp 2 ![0, 1 / 2]‖ ^ 2 =
        (1 / 2 : ℝ) ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have helem0 : ∀ p : Fin 4,
      elemNodeCoeff unitSquareMesh (segs 0 0) 0 p =
        (1 / 2 : ℝ) * ((if p = 0 then 1 / 4 else 0) + (if p = 1 then 1 / 4 else 0) +
          (if p = 2 then 1 / 2 else 0)) := fun p ↦ by
    change elemNodeCoeff unitSquareMesh
      (some (WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![1, 1 / 2])) 0 p = _
    rw [elemNodeCoeff_some, hc0, hlen0]
    change _ * ((if p = 0 then _ else _) + (if p = 1 then _ else _) +
      (if p = 2 then _ else _)) = _
    norm_num
  have helem1 : ∀ p : Fin 4,
      elemNodeCoeff unitSquareMesh (segs 0 1) 1 p =
        (1 / 2 : ℝ) * ((if p = 0 then 1 / 2 else 0) + (if p = 2 then 1 / 4 else 0) +
          (if p = 3 then 1 / 4 else 0)) := fun p ↦ by
    change elemNodeCoeff unitSquareMesh
      (some (WithLp.toLp 2 ![0, 1 / 2], WithLp.toLp 2 ![1 / 2, 1 / 2])) 1 p = _
    rw [elemNodeCoeff_some, hc1, hlen1]
    change _ * ((if p = 0 then _ else _) + (if p = 2 then _ else _) +
      (if p = 3 then _ else _)) = _
    norm_num
  have hRx_eval : ∀ p : Fin 4,
      Rx 0 p = elemNodeCoeff unitSquareMesh (segs 0 0) 0 p +
        elemNodeCoeff unitSquareMesh (segs 0 1) 1 p := fun p ↦ by
    simp [Rx, assembleRayMatrixX_apply, Fin.sum_univ_two, dirs]
  have hRx0 : Rx 0 0 = 3 / 8 := by rw [hRx_eval 0, helem0 0, helem1 0]; norm_num
  have hRx1 : Rx 0 1 = 1 / 8 := by rw [hRx_eval 1, helem0 1, helem1 1]; norm_num
  have hRx2 : Rx 0 2 = 3 / 8 := by rw [hRx_eval 2, helem0 2, helem1 2]; norm_num
  have hRx3 : Rx 0 3 = 1 / 8 := by rw [hRx_eval 3, helem0 3, helem1 3]; norm_num
  have hRy : ∀ p : Fin 4, Ry 0 p = 0 := fun p ↦ by simp [Ry, assembleRayMatrixY_apply, dirs]
  have hRpar_inl : ∀ p : Fin 4, Rpar 0 (Sum.inl p) = Rx 0 p := fun p ↦ by
    simp [Rpar, Rx, longitudinalRayMatrix_def, assembleRayMatrix_def]
  have hRpar_inr : ∀ p : Fin 4, Rpar 0 (Sum.inr p) = 0 := fun p ↦ by
    simpa [Rpar, Ry, longitudinalRayMatrix_def, assembleRayMatrix_def] using hRy p
  have hrot : -MeasureTheory.perpUnit2 (dirs 0) = WithLp.toLp 2 ![0, -1] := by
    ext k; fin_cases k <;>
      simp [dirs, MeasureTheory.perpUnit2_ofLp_zero, MeasureTheory.perpUnit2_ofLp_one]
  have hRperp_inl : ∀ p : Fin 4, Rperp 0 (Sum.inl p) = 0 := fun p ↦ by
    simp [Rperp, transverseRayMatrix_def, assembleRayMatrix_def, Matrix.fromCols_apply_inl,
      assembleRayMatrixX_apply, hrot]
  have hRperp_inr : ∀ p : Fin 4, Rperp 0 (Sum.inr p) = -Rx 0 p := fun p ↦ by
    simp only [Rperp, transverseRayMatrix_def, assembleRayMatrix_def, Matrix.fromCols_apply_inr,
      assembleRayMatrixY_apply, Fin.sum_univ_two, hrot, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hRx_eval p]
    ring
  have hmul : Rpar.mulVec (Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (0 : ℝ))) 0 = -1 := by
    dsimp only [Rpar]
    rw [longitudinalRayMatrix_def, assembleRayMatrix_mulVec_eq_add]
    change (Rx.mulVec (fun _ ↦ (-1 : ℝ)) 0) + (Ry.mulVec (fun _ ↦ (0 : ℝ)) 0) = -1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hRx0, hRx1, hRx2, hRx3, hRy]
    norm_num
  exact ⟨hRx0, hRx1, hRx2, hRx3, hRy, hRpar_inl, hRpar_inr, hRperp_inl, hRperp_inr, hmul⟩

end RayMatrixAssembly

end Papers.arxiv_2407_17918
