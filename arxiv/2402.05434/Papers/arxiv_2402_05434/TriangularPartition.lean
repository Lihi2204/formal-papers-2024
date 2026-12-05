module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparna M. P., P. Paramanathan, "Bivariate
   Bernstein Fractal Interpolation and Numerical Integration on Triangular Domains",
   arXiv:2402.05434 (v1), https://arxiv.org/abs/2402.05434. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05434.BernsteinApproximation
public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Combination

/-!
# 3-Colored Triangular Partitions and Piecewise Affine Interpolants

Formalizes the triangular domain partition, invertible subtriangle affine maps `L_n`,
3-coloring, and piecewise affine interpolant `h` from Section 6 of Aparna M. P. and
P. Paramanathan, *"Bivariate Bernstein Fractal Interpolation and Numerical Integration on
Triangular Domains"* (`arXiv:2402.05434v1`) under standard Lean axioms:

1. **Closed triangles and barycentric characterization**:
   - Defines `closedTriangle T` via nonnegative barycentric coordinates and proves equivalence with
     `convexHull ℝ (Set.range T.points)` (`closedTriangle_eq_convexHull`), yielding compactness,
     closedness, convexity, and nonemptiness.
2. **Invertible affine triangle maps `L_n`**:
   - Constructs `triangleAffineEquiv D T : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)` mapping `D.points j ↦ T.points j`
     and preserving barycentric coordinates (`barycentricCoord_triangleAffineEquiv`), together with
     explicit matrix entries `triAffineA11`–`triAffineB2` matching equation `\label{2IFSBernGen}`
     and determinant formula `triAffineDet_eq`.
3. **3-colored triangular partitions and chromatic number**:
   - Defines `TriangularPartition D` with `N ≥ 1` subtriangles, a consistent 3-coloring
     `color : (ℝ × ℝ) → Fin 3`, union coverage `iUnion_sub`, and edge-intersection containment
     `inter_sub_subset_convexHull`.
   - Proves edge gluing `(P.subAffineEquiv n).symm x = (P.subAffineEquiv m).symm x` on subtriangle
     intersections (`subAffineEquiv_symm_eq_on_inter`) and proves that the mesh vertex graph has
     chromatic number `3` (`chromaticNumber_meshGraph`).
4. **Piecewise affine interpolant `h` and affine pullbacks `h ∘ L_n`**:
   - Defines `P.piecewiseAffine z` via `Set.piecewiseCover`, proves agreement on each subtriangle
     (`piecewiseAffine_eq_on_sub`), continuity on `closedTriangle D`
     (`continuousOn_piecewiseAffine`), vertex interpolation (`piecewiseAffine_vertex`), and the
     affine composition formula `h(L_n(u_1, u_2)) = f_n u_1 + k_n u_2 + j_n`
     (`piecewiseAffine_comp_subAffineEquiv`).
5. **Concrete 3-colored midpoint partition witness**:
   - Constructs `midpointTriangularPartition D : TriangularPartition D` (`N = 4`) for every
     nondegenerate planar triangle `D`.

## Main declarations

- `Papers.arxiv_2402_05434.closedTriangle`,
  `Papers.arxiv_2402_05434.closedTriangle_eq_convexHull`
- `Papers.arxiv_2402_05434.triangleAffineEquiv`,
  `Papers.arxiv_2402_05434.triAffineDet_eq`
- `Papers.arxiv_2402_05434.TriangularPartition`,
  `Papers.arxiv_2402_05434.TriangularPartition.subAffineEquiv_symm_eq_on_inter`,
  `Papers.arxiv_2402_05434.TriangularPartition.chromaticNumber_meshGraph`
- `Papers.arxiv_2402_05434.TriangularPartition.piecewiseAffine`,
  `Papers.arxiv_2402_05434.TriangularPartition.continuousOn_piecewiseAffine`,
  `Papers.arxiv_2402_05434.TriangularPartition.piecewiseAffine_comp_subAffineEquiv`
- `Papers.arxiv_2402_05434.midpointTriangularPartition`

## Source correspondence

- `Paper.tex` (`arXiv:2402.05434v1`):
  - Section 6 (lines 503–508): `closedTriangle`, `triangleAffineEquiv`, `TriangularPartition`,
    `TriangularPartition.subAffineEquiv`, `TriangularPartition.subAffineEquiv_symm_eq_on_inter`,
    `TriangularPartition.chromaticNumber_meshGraph`
  - Equation `\label{2IFSBernGen}` (lines 510–522): `triAffineA11`, `triAffineA12`, `triAffineA21`,
    `triAffineA22`, `triAffineB1`, `triAffineB2`, `triangleAffineEquiv_apply_eq_matrix`
  - Line 524 (`h ∘ L_n(x, y) = f_n x + k_n y + j_n`): `TriangularPartition.piecewiseAffine`,
    `TriangularPartition.subInterpCoeffX`, `TriangularPartition.subInterpCoeffY`,
    `TriangularPartition.subInterpConst`, `TriangularPartition.piecewiseAffine_comp_subAffineEquiv`
  - Section 7 line 656 (`\delta_n = \det L_n`): `TriangularPartition.subDetRatio`,
    `TriangularPartition.triAffineDet_sub_eq`,
    `TriangularPartition.abs_triAffineDet_eq_abs_subDetRatio`
-/

public section

namespace Papers.arxiv_2402_05434

open Set Finset
open scoped BigOperators

/-! ### Part 1: Closed Triangles and Barycentric Characterization -/

section ClosedTriangle

/-- Closed planar triangle consisting of points with nonnegative barycentric coordinates. -/
def closedTriangle (T : Affine.Triangle ℝ (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {v | ∀ j : Fin 3, 0 ≤ T.barycentricCoord v j}

lemma closedTriangle_def (T : Affine.Triangle ℝ (ℝ × ℝ)) :
    closedTriangle T = {v | ∀ j : Fin 3, 0 ≤ T.barycentricCoord v j} := by rfl

@[simp] lemma mem_closedTriangle_iff (T : Affine.Triangle ℝ (ℝ × ℝ)) (v : ℝ × ℝ) :
    v ∈ closedTriangle T ↔ ∀ j : Fin 3, 0 ≤ T.barycentricCoord v j := by rfl

/-- Barycentric coordinates of a convex combination `a • x + b • y` (`a + b = 1`). -/
theorem barycentricCoord_add_smul (T : Affine.Triangle ℝ (ℝ × ℝ)) {a b : ℝ} (hab : a + b = 1)
    (x y : ℝ × ℝ) (j : Fin 3) :
    T.barycentricCoord (a • x + b • y) j =
      a * T.barycentricCoord x j + b * T.barycentricCoord y j := by
  let w : Fin 3 → ℝ := fun k ↦ a * T.barycentricCoord x k + b * T.barycentricCoord y k
  have hw_sum : ∑ k : Fin 3, w k = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, sum_barycentricCoord_triangle]
    linarith
  have hw_comb : Finset.univ.affineCombination ℝ T.points w = a • x + b • y := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ T.points w hw_sum]
    simp only [w, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [sum_barycentricCoord_smul_points, sum_barycentricCoord_smul_points]
  have heq := T.barycentricCoord_affineCombination hw_sum
  rw [hw_comb] at heq
  exact congrFun heq j

/-- Convexity of `closedTriangle T`. -/
theorem convex_closedTriangle (T : Affine.Triangle ℝ (ℝ × ℝ)) : Convex ℝ (closedTriangle T) := by
  intro x hx y hy a b ha hb hab
  rw [mem_closedTriangle_iff] at hx hy ⊢
  intro j
  rw [barycentricCoord_add_smul T hab x y j]
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

/-- Every vertex `T.points j` belongs to `closedTriangle T`. -/
theorem points_mem_closedTriangle (T : Affine.Triangle ℝ (ℝ × ℝ)) (j : Fin 3) :
    T.points j ∈ closedTriangle T := by
  rw [mem_closedTriangle_iff]
  intro k
  rw [barycentricCoord_triangle_points]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [Pi.single_eq_of_ne hkj]

/-- Characterization of `closedTriangle T` as the convex hull of its three vertices. -/
theorem closedTriangle_eq_convexHull (T : Affine.Triangle ℝ (ℝ × ℝ)) :
    closedTriangle T = convexHull ℝ (Set.range T.points) := by
  apply Set.Subset.antisymm
  · intro v hv
    rw [mem_closedTriangle_iff] at hv
    have hsum : 0 < ∑ j : Fin 3, T.barycentricCoord v j := by
      rw [sum_barycentricCoord_triangle]
      exact zero_lt_one
    have hmem := Finset.univ.centerMass_mem_convexHull
      (z := T.points) (fun j _ ↦ hv j) hsum (fun j _ ↦ Set.mem_range_self j)
    have hcm : Finset.univ.centerMass (T.barycentricCoord v) T.points = v := by
      rw [Finset.centerMass, sum_barycentricCoord_triangle, inv_one, one_smul]
      exact sum_barycentricCoord_smul_points T v
    rwa [hcm] at hmem
  · exact convexHull_min (Set.range_subset_iff.mpr (points_mem_closedTriangle T))
      (convex_closedTriangle T)

/-- Compactness of `closedTriangle T`. -/
theorem isCompact_closedTriangle (T : Affine.Triangle ℝ (ℝ × ℝ)) :
    IsCompact (closedTriangle T) := by
  rw [closedTriangle_eq_convexHull]
  exact (Set.finite_range T.points).isCompact_convexHull (𝕜 := ℝ)

/-- Closedness of `closedTriangle T`. -/
theorem isClosed_closedTriangle (T : Affine.Triangle ℝ (ℝ × ℝ)) :
    IsClosed (closedTriangle T) :=
  (isCompact_closedTriangle T).isClosed

/-- Nonemptiness of `closedTriangle T`. -/
theorem nonempty_closedTriangle (T : Affine.Triangle ℝ (ℝ × ℝ)) :
    (closedTriangle T).Nonempty :=
  ⟨T.points 0, points_mem_closedTriangle T 0⟩

end ClosedTriangle

/-! ### Part 2: Invertible Affine Triangle Maps `L_n` -/

section TriangleAffineEquiv

/-- Entry `\alpha_{n1}` of the linear part of the affine map sending `D` to `T`. -/
noncomputable def triAffineA11 (D T : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ :=
  triBern1CoeffX D (fun j ↦ (T.points j).1)

lemma triAffineA11_def (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triAffineA11 D T = triBern1CoeffX D (fun j ↦ (T.points j).1) := by rfl

/-- Entry `\alpha_{n2}` of the linear part of the affine map sending `D` to `T`. -/
noncomputable def triAffineA12 (D T : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ :=
  triBern1CoeffY D (fun j ↦ (T.points j).1)

lemma triAffineA12_def (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triAffineA12 D T = triBern1CoeffY D (fun j ↦ (T.points j).1) := by rfl

/-- Entry `\alpha_{n3}` of the linear part of the affine map sending `D` to `T`. -/
noncomputable def triAffineA21 (D T : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ :=
  triBern1CoeffX D (fun j ↦ (T.points j).2)

lemma triAffineA21_def (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triAffineA21 D T = triBern1CoeffX D (fun j ↦ (T.points j).2) := by rfl

/-- Entry `\alpha_{n4}` of the linear part of the affine map sending `D` to `T`. -/
noncomputable def triAffineA22 (D T : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ :=
  triBern1CoeffY D (fun j ↦ (T.points j).2)

lemma triAffineA22_def (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triAffineA22 D T = triBern1CoeffY D (fun j ↦ (T.points j).2) := by rfl

/-- Translation entry `\beta_{n1}` of the affine map sending `D` to `T`. -/
noncomputable def triAffineB1 (D T : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ :=
  triBern1Const D (fun j ↦ (T.points j).1)

lemma triAffineB1_def (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triAffineB1 D T = triBern1Const D (fun j ↦ (T.points j).1) := by rfl

/-- Translation entry `\beta_{n2}` of the affine map sending `D` to `T`. -/
noncomputable def triAffineB2 (D T : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ :=
  triBern1Const D (fun j ↦ (T.points j).2)

lemma triAffineB2_def (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triAffineB2 D T = triBern1Const D (fun j ↦ (T.points j).2) := by rfl

/-- Linear determinant `\alpha_{n1} \alpha_{n4} - \alpha_{n2} \alpha_{n3}` of the affine map
sending `D` to `T`. -/
noncomputable def triAffineDet (D T : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ :=
  triAffineA11 D T * triAffineA22 D T - triAffineA12 D T * triAffineA21 D T

lemma triAffineDet_def (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triAffineDet D T =
      triAffineA11 D T * triAffineA22 D T - triAffineA12 D T * triAffineA21 D T := by rfl

/-- Signed area ratio identity `\det(D L_n) = \det(T) / \det(D)`. -/
theorem triAffineDet_eq (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triAffineDet D T = triangleDet T / triangleDet D := by
  have hdetD : triangleDet D ≠ 0 := triangleDet_ne_zero D
  simp only [triAffineDet_def, triAffineA11_def, triAffineA12_def, triAffineA21_def,
    triAffineA22_def, triBern1CoeffX_def, triBern1CoeffY_def]
  field_simp
  rw [triangleDet_eq, triangleDet_eq]
  ring

/-- Nonvanishing of `\det(D L_n)` for nondegenerate planar triangles `D` and `T`. -/
theorem triAffineDet_ne_zero (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triAffineDet D T ≠ 0 := by
  rw [triAffineDet_eq]
  exact div_ne_zero (triangleDet_ne_zero T) (triangleDet_ne_zero D)

private lemma barycentric_sum_eq_matrix (D T : Affine.Triangle ℝ (ℝ × ℝ)) (u : ℝ × ℝ) :
    (∑ j : Fin 3, D.barycentricCoord u j • T.points j) =
      (triAffineA11 D T * u.1 + triAffineA12 D T * u.2 + triAffineB1 D T,
       triAffineA21 D T * u.1 + triAffineA22 D T * u.2 + triAffineB2 D T) := by
  have hdetD : triangleDet D ≠ 0 := triangleDet_ne_zero D
  obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq D u
  ext
  · simp only [Fin.sum_univ_three, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      barycentricCoord_eq_det_div, hb0, hb1, hb2, triAffineA11_def, triAffineA12_def,
      triAffineB1_def, triBern1CoeffX_def, triBern1CoeffY_def, triBern1Const_def]
    field_simp
    ring
  · simp only [Fin.sum_univ_three, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      barycentricCoord_eq_det_div, hb0, hb1, hb2, triAffineA21_def, triAffineA22_def,
      triAffineB2_def, triBern1CoeffX_def, triBern1CoeffY_def, triBern1Const_def]
    field_simp
    ring

private noncomputable def triangleLinearMap (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun v :=
    (triAffineA11 D T * v.1 + triAffineA12 D T * v.2,
     triAffineA21 D T * v.1 + triAffineA22 D T * v.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

private noncomputable def triangleAffineMap (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun u := ∑ j : Fin 3, D.barycentricCoord u j • T.points j
  linear := triangleLinearMap D T
  map_vadd' p v := by
    rw [barycentric_sum_eq_matrix, barycentric_sum_eq_matrix]
    ext <;> simp [triangleLinearMap, vadd_eq_add] <;> ring

private lemma triangleAffineMap_linear (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    (triangleAffineMap D T).linear = triangleLinearMap D T := rfl

private lemma triangleAffineMap_comp_apply (D T : Affine.Triangle ℝ (ℝ × ℝ)) (u : ℝ × ℝ) :
    triangleAffineMap T D (triangleAffineMap D T u) = u := by
  have hcomb : Finset.univ.affineCombination ℝ T.points (D.barycentricCoord u) =
      triangleAffineMap D T u :=
    Finset.affineCombination_eq_linear_combination Finset.univ T.points
      (D.barycentricCoord u) (sum_barycentricCoord_triangle D u)
  have hbar : T.barycentricCoord (triangleAffineMap D T u) = D.barycentricCoord u := by
    have h := T.barycentricCoord_affineCombination (sum_barycentricCoord_triangle D u)
    rwa [hcomb] at h
  change ∑ j : Fin 3, T.barycentricCoord (triangleAffineMap D T u) j • D.points j = u
  rw [hbar]
  exact sum_barycentricCoord_smul_points D u

private lemma triangleLinearMap_comp_apply (D T : Affine.Triangle ℝ (ℝ × ℝ)) (v : ℝ × ℝ) :
    triangleLinearMap T D (triangleLinearMap D T v) = v := by
  have h1 := (triangleAffineMap D T).map_vadd 0 v
  have h2 := (triangleAffineMap T D).map_vadd (triangleAffineMap D T 0) (triangleLinearMap D T v)
  rw [triangleAffineMap_linear] at h1 h2
  simp only [vadd_eq_add, add_zero] at h1 h2
  have hcomp1 := triangleAffineMap_comp_apply D T v
  have hcomp0 := triangleAffineMap_comp_apply D T 0
  rw [← h1, hcomp1, hcomp0, add_zero] at h2
  exact h2.symm

private noncomputable def triangleLinearEquiv (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  { triangleLinearMap D T with
    invFun := triangleLinearMap T D
    left_inv := triangleLinearMap_comp_apply D T
    right_inv := triangleLinearMap_comp_apply T D }

/-- Canonical invertible affine equivalence `L : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)` mapping the vertices of
`D` onto the corresponding vertices of `T`. -/
noncomputable def triangleAffineEquiv (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) where
  toFun := triangleAffineMap D T
  invFun := triangleAffineMap T D
  left_inv := triangleAffineMap_comp_apply D T
  right_inv := triangleAffineMap_comp_apply T D
  linear := triangleLinearEquiv D T
  map_vadd' p v := (triangleAffineMap D T).map_vadd p v

@[simp] lemma triangleAffineEquiv_apply (D T : Affine.Triangle ℝ (ℝ × ℝ)) (u : ℝ × ℝ) :
    triangleAffineEquiv D T u = ∑ j : Fin 3, D.barycentricCoord u j • T.points j := by rfl

@[simp] lemma triangleAffineEquiv_symm (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    (triangleAffineEquiv D T).symm = triangleAffineEquiv T D := by
  ext u <;> rfl

/-- Matrix form of `triangleAffineEquiv D T`, matching `\label{2IFSBernGen}` in `Paper.tex`. -/
theorem triangleAffineEquiv_apply_eq_matrix (D T : Affine.Triangle ℝ (ℝ × ℝ)) (u : ℝ × ℝ) :
    triangleAffineEquiv D T u =
      (triAffineA11 D T * u.1 + triAffineA12 D T * u.2 + triAffineB1 D T,
       triAffineA21 D T * u.1 + triAffineA22 D T * u.2 + triAffineB2 D T) :=
  barycentric_sum_eq_matrix D T u

/-- `triangleAffineEquiv D T` sends vertex `D.points j` to `T.points j`. -/
theorem triangleAffineEquiv_points (D T : Affine.Triangle ℝ (ℝ × ℝ)) (j : Fin 3) :
    triangleAffineEquiv D T (D.points j) = T.points j := by
  rw [triangleAffineEquiv_apply, barycentricCoord_triangle_points]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- `(triangleAffineEquiv D T).symm` sends vertex `T.points j` to `D.points j`. -/
theorem triangleAffineEquiv_symm_points (D T : Affine.Triangle ℝ (ℝ × ℝ)) (j : Fin 3) :
    (triangleAffineEquiv D T).symm (T.points j) = D.points j :=
  triangleAffineEquiv_points T D j

/-- Barycentric invariance `T.barycentricCoord (L u) j = D.barycentricCoord u j`. -/
theorem barycentricCoord_triangleAffineEquiv (D T : Affine.Triangle ℝ (ℝ × ℝ))
    (u : ℝ × ℝ) (j : Fin 3) :
    T.barycentricCoord (triangleAffineEquiv D T u) j = D.barycentricCoord u j := by
  have hcomb : Finset.univ.affineCombination ℝ T.points (D.barycentricCoord u) =
      triangleAffineEquiv D T u :=
    Finset.affineCombination_eq_linear_combination Finset.univ T.points
      (D.barycentricCoord u) (sum_barycentricCoord_triangle D u)
  have h := T.barycentricCoord_affineCombination (sum_barycentricCoord_triangle D u)
  rw [hcomb] at h
  exact congrFun h j

/-- `triangleAffineEquiv D T` maps `closedTriangle D` onto `closedTriangle T`. -/
theorem image_triangleAffineEquiv_closedTriangle (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    triangleAffineEquiv D T '' closedTriangle D = closedTriangle T := by
  ext v
  simp only [Set.mem_image, mem_closedTriangle_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩ j
    rw [barycentricCoord_triangleAffineEquiv]
    exact hu j
  · intro hv
    refine ⟨(triangleAffineEquiv D T).symm v, fun j ↦ ?_,
      (triangleAffineEquiv D T).apply_symm_apply v⟩
    rw [triangleAffineEquiv_symm, barycentricCoord_triangleAffineEquiv]
    exact hv j

end TriangleAffineEquiv

/-! ### Part 3: 3-Colored Triangular Partitions and Chromatic Number -/

section TriangularPartition

/-- A 3-colored triangulation of a planar triangle `D` into `N ≥ 1` subtriangles (`Paper.tex`
Section 6): each vertex receives a color in `Fin 3` matching its local vertex index in every
subtriangle, the subtriangles cover `closedTriangle D`, and pairwise intersections lie in the
convex hull of their common vertices. -/
structure TriangularPartition (D : Affine.Triangle ℝ (ℝ × ℝ)) where
  /-- Number of subtriangles `N ≥ 1`. -/
  N : ℕ
  /-- Positivity `0 < N`. -/
  hn : 0 < N
  /-- Subtriangles `D_n` (`n = 0, ..., N - 1`). -/
  sub : Fin N → Affine.Triangle ℝ (ℝ × ℝ)
  /-- 3-coloring of the plane assigning color `j` to the `j`-th vertex of every subtriangle. -/
  color : (ℝ × ℝ) → Fin 3
  /-- Domain vertices have colors `0, 1, 2`. -/
  color_domain_points : ∀ j : Fin 3, color (D.points j) = j
  /-- Subtriangle vertices have colors `0, 1, 2`. -/
  color_sub_points : ∀ (n : Fin N) (j : Fin 3), color ((sub n).points j) = j
  /-- Subtriangles cover `closedTriangle D`. -/
  iUnion_sub : (⋃ n : Fin N, closedTriangle (sub n)) = closedTriangle D
  /-- Two subtriangles meet only within the convex hull of their shared vertices. -/
  inter_sub_subset_convexHull : ∀ n m : Fin N,
    closedTriangle (sub n) ∩ closedTriangle (sub m) ⊆
      convexHull ℝ (Set.range (sub n).points ∩ Set.range (sub m).points)

namespace TriangularPartition

variable {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)

instance instNeZeroN : NeZero P.N := ⟨Nat.ne_of_gt P.hn⟩

/-- Invertible affine equivalence `L_n : D ≃ᵃ[ℝ] D_n` for the `n`-th subtriangle. -/
noncomputable def subAffineEquiv (n : Fin P.N) : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  triangleAffineEquiv D (P.sub n)

lemma subAffineEquiv_def (n : Fin P.N) :
    P.subAffineEquiv n = triangleAffineEquiv D (P.sub n) := by rfl

@[simp] lemma subAffineEquiv_apply (n : Fin P.N) (u : ℝ × ℝ) :
    P.subAffineEquiv n u = ∑ j : Fin 3, D.barycentricCoord u j • (P.sub n).points j := by rfl

theorem subAffineEquiv_points (n : Fin P.N) (j : Fin 3) :
    P.subAffineEquiv n (D.points j) = (P.sub n).points j :=
  triangleAffineEquiv_points D (P.sub n) j

@[simp] theorem subAffineEquiv_symm_points (n : Fin P.N) (j : Fin 3) :
    (P.subAffineEquiv n).symm ((P.sub n).points j) = D.points j :=
  triangleAffineEquiv_symm_points D (P.sub n) j

theorem image_subAffineEquiv_closedTriangle (n : Fin P.N) :
    P.subAffineEquiv n '' closedTriangle D = closedTriangle (P.sub n) :=
  image_triangleAffineEquiv_closedTriangle D (P.sub n)

/-- Signed determinant ratio `\delta_n = \det(D_n) / \det(D)` (`Paper.tex` Section 7). -/
noncomputable def subDetRatio (n : Fin P.N) : ℝ :=
  triangleDet (P.sub n) / triangleDet D

lemma subDetRatio_def (n : Fin P.N) :
    P.subDetRatio n = triangleDet (P.sub n) / triangleDet D := by rfl

theorem triAffineDet_sub_eq (n : Fin P.N) :
    triAffineDet D (P.sub n) = P.subDetRatio n :=
  triAffineDet_eq D (P.sub n)

theorem abs_triAffineDet_eq_abs_subDetRatio (n : Fin P.N) :
    |triAffineDet D (P.sub n)| = |P.subDetRatio n| := by
  rw [P.triAffineDet_sub_eq]

theorem subDetRatio_ne_zero (n : Fin P.N) : P.subDetRatio n ≠ 0 := by
  rw [← P.triAffineDet_sub_eq]
  exact triAffineDet_ne_zero D (P.sub n)

/-- Edge-gluing compatibility: on any common intersection `D_n ∩ D_m`, the inverse affine maps
`L_n⁻¹` and `L_m⁻¹` agree identically (`Paper.tex` Section 6, proof of Theorem 6.3). -/
theorem subAffineEquiv_symm_eq_on_inter {n m : Fin P.N} {x : ℝ × ℝ}
    (hx : x ∈ closedTriangle (P.sub n) ∩ closedTriangle (P.sub m)) :
    (P.subAffineEquiv n).symm x = (P.subAffineEquiv m).symm x := by
  have hx_hull := P.inter_sub_subset_convexHull n m hx
  let E : Set (ℝ × ℝ) := {y | (P.subAffineEquiv n).symm y = (P.subAffineEquiv m).symm y}
  have hsub : Set.range (P.sub n).points ∩ Set.range (P.sub m).points ⊆ E := by
    rintro v ⟨⟨j, rfl⟩, ⟨k, hk⟩⟩
    have hjk : j = k := by
      have hjc := P.color_sub_points n j
      have hkc := P.color_sub_points m k
      rw [hk] at hkc
      exact hjc.symm.trans hkc
    subst hjk
    simp only [E, Set.mem_ofPred_eq, subAffineEquiv_symm_points]
    rw [← hk, subAffineEquiv_symm_points]
  have hconv : Convex ℝ E := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [E, Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
    have hb' : b = 1 - a := by linarith
    subst hb'
    have hline' : a • y₁ + (1 - a) • y₂ = AffineMap.lineMap y₁ y₂ (1 - a) := by
      rw [AffineMap.lineMap_apply_module]
      module
    rw [hline', AffineEquiv.apply_lineMap, AffineEquiv.apply_lineMap, hy₁, hy₂]
  exact convexHull_min hsub hconv hx_hull

/-- Set of all mesh vertices `\bigcup_{n=0}^{N-1} \{v_{n,0}, v_{n,1}, v_{n,2}\}`. -/
def vertexSet : Set (ℝ × ℝ) :=
  ⋃ n : Fin P.N, Set.range (P.sub n).points

lemma vertexSet_def :
    P.vertexSet = ⋃ n : Fin P.N, Set.range (P.sub n).points := by rfl

/-- Mesh adjacency graph on `P.vertexSet`: two distinct mesh vertices are adjacent iff they
belong to a common subtriangle. -/
def meshGraph : SimpleGraph P.vertexSet where
  Adj u v := u ≠ v ∧ ∃ n : Fin P.N,
    u.1 ∈ Set.range (P.sub n).points ∧ v.1 ∈ Set.range (P.sub n).points
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hn ↦ ⟨hn.2, hn.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Proper 3-coloring of `P.meshGraph` induced by `P.color`. -/
def meshColoring : P.meshGraph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun u ↦ P.color u.1) fun hadj ↦ by
    rcases hadj with ⟨hne, n, ⟨j, hj⟩, ⟨k, hk⟩⟩
    intro hcol
    have hjk : j = k := by
      have hjc := P.color_sub_points n j
      have hkc := P.color_sub_points n k
      rw [hj] at hjc
      rw [hk] at hkc
      exact hjc.symm.trans (hcol.trans hkc)
    apply hne
    apply Subtype.ext
    rw [← hj, ← hk, hjk]

/-- `P.meshGraph` is 3-colorable. -/
theorem colorable_meshGraph : P.meshGraph.Colorable 3 :=
  ⟨P.meshColoring⟩

/-- The chromatic number of the triangular partition mesh graph equals `3`. -/
theorem chromaticNumber_meshGraph : P.meshGraph.chromaticNumber = 3 := by
  apply le_antisymm P.colorable_meshGraph.chromaticNumber_le
  let n₀ : Fin P.N := ⟨0, P.hn⟩
  let v : Fin 3 → P.vertexSet := fun j ↦
    ⟨(P.sub n₀).points j, Set.mem_iUnion.mpr ⟨n₀, j, rfl⟩⟩
  have hv_inj : Function.Injective v := fun j k hjk ↦
    (P.sub n₀).independent.injective (congrArg Subtype.val hjk)
  let s : Finset P.vertexSet := Finset.univ.image v
  have hs_card : s.card = 3 := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin]
  have hs_clique : P.meshGraph.IsClique (s : Set P.vertexSet) := by
    intro a ha b hb hab
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    rcases ha with ⟨j, rfl⟩
    rcases hb with ⟨k, rfl⟩
    exact ⟨hab, n₀, ⟨j, rfl⟩, ⟨k, rfl⟩⟩
  have hle := hs_clique.card_le_chromaticNumber
  rwa [hs_card] at hle

/-! ### Part 4: Piecewise Affine Interpolant `h` and Affine Pullbacks -/

/-- Piecewise affine interpolant `h : ℝ × ℝ → ℝ` agreeing with `B_1(z, ·)` on each subtriangle
`D_n`, defined via `Set.piecewiseCover`. -/
noncomputable def piecewiseAffine (z : (ℝ × ℝ) → ℝ) : ℝ × ℝ → ℝ :=
  Set.piecewiseCover (fun n : Fin P.N ↦ closedTriangle (P.sub n))
    (fun n ↦ triangleBernsteinApprox (P.sub n) 1 z) z

lemma piecewiseAffine_def (z : (ℝ × ℝ) → ℝ) :
    P.piecewiseAffine z =
      Set.piecewiseCover (fun n : Fin P.N ↦ closedTriangle (P.sub n))
        (fun n ↦ triangleBernsteinApprox (P.sub n) 1 z) z := by rfl

private theorem piecewiseAffine_overlap (z : (ℝ × ℝ) → ℝ) ⦃n m : Fin P.N⦄ ⦃x : ℝ × ℝ⦄
    (hxn : x ∈ closedTriangle (P.sub n)) (hxm : x ∈ closedTriangle (P.sub m)) :
    triangleBernsteinApprox (P.sub n) 1 z x = triangleBernsteinApprox (P.sub m) 1 z x := by
  have hx_hull := P.inter_sub_subset_convexHull n m ⟨hxn, hxm⟩
  let E : Set (ℝ × ℝ) :=
    {y | triangleBernsteinApprox (P.sub n) 1 z y = triangleBernsteinApprox (P.sub m) 1 z y}
  have hsub : Set.range (P.sub n).points ∩ Set.range (P.sub m).points ⊆ E := by
    rintro v ⟨⟨j, rfl⟩, ⟨k, hk⟩⟩
    simp only [E, Set.mem_ofPred_eq, triangleBernsteinApprox_points _ one_ne_zero]
    rw [← hk, triangleBernsteinApprox_points _ one_ne_zero, hk]
  have hconv : Convex ℝ E := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [E, Set.mem_ofPred_eq, triangleBernsteinApprox_one_eq] at hy₁ hy₂ ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination a * hy₁ + b * hy₂ -
      (triBern1Const (P.sub n) (fun j ↦ z ((P.sub n).points j)) -
        triBern1Const (P.sub m) (fun j ↦ z ((P.sub m).points j))) * hab
  exact convexHull_min hsub hconv hx_hull

/-- On each subtriangle `D_n`, `P.piecewiseAffine z` agrees with
`triangleBernsteinApprox (P.sub n) 1 z`. -/
theorem piecewiseAffine_eq_on_sub (z : (ℝ × ℝ) → ℝ) (n : Fin P.N) {x : ℝ × ℝ}
    (hx : x ∈ closedTriangle (P.sub n)) :
    P.piecewiseAffine z x = triangleBernsteinApprox (P.sub n) 1 z x :=
  Set.piecewiseCover_of_mem (P.piecewiseAffine_overlap z) hx

/-- Continuity of `P.piecewiseAffine z` on `closedTriangle D`. -/
theorem continuousOn_piecewiseAffine (z : (ℝ × ℝ) → ℝ) :
    ContinuousOn (P.piecewiseAffine z) (closedTriangle D) := by
  rw [← P.iUnion_sub]
  exact Set.continuousOn_piecewiseCover_iUnion
    (fun n ↦ isClosed_closedTriangle (P.sub n))
    (P.piecewiseAffine_overlap z)
    (fun n ↦ (continuous_triangleBernsteinApprox (P.sub n) 1 z).continuousOn)

/-- Vertex interpolation `h(v_{n,j}) = z(v_{n,j})` at every subtriangle vertex. -/
@[simp] theorem piecewiseAffine_vertex (z : (ℝ × ℝ) → ℝ) (n : Fin P.N) (j : Fin 3) :
    P.piecewiseAffine z ((P.sub n).points j) = z ((P.sub n).points j) := by
  rw [P.piecewiseAffine_eq_on_sub z n (points_mem_closedTriangle _ j),
    triangleBernsteinApprox_points _ one_ne_zero]

/-- Every domain vertex `D.points j` is a vertex of at least one subtriangle. -/
theorem domain_point_mem_range_sub (j : Fin 3) :
    ∃ n : Fin P.N, D.points j ∈ Set.range (P.sub n).points := by
  have hj_mem : D.points j ∈ closedTriangle D := points_mem_closedTriangle D j
  rw [← P.iUnion_sub, Set.mem_iUnion] at hj_mem
  rcases hj_mem with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hsum_one : ∑ k : Fin 3, (P.sub n).barycentricCoord (D.points j) k = 1 :=
    sum_barycentricCoord_triangle (P.sub n) (D.points j)
  have hrecon : ∑ k : Fin 3, (P.sub n).barycentricCoord (D.points j) k • (P.sub n).points k =
      D.points j :=
    sum_barycentricCoord_smul_points (P.sub n) (D.points j)
  have hb_coord : ∑ k : Fin 3,
      (P.sub n).barycentricCoord (D.points j) k *
        D.barycentricCoord ((P.sub n).points k) j = 1 := by
    have h := congrArg (fun v ↦ D.barycentricCoord v j) hrecon
    rw [barycentricCoord_triangle_points, Pi.single_eq_same] at h
    have hlin : D.barycentricCoord
        (∑ k : Fin 3, (P.sub n).barycentricCoord (D.points j) k • (P.sub n).points k) j =
        ∑ k : Fin 3,
          (P.sub n).barycentricCoord (D.points j) k *
            D.barycentricCoord ((P.sub n).points k) j := by
      have hcomb : Finset.univ.affineCombination ℝ (P.sub n).points
          ((P.sub n).barycentricCoord (D.points j)) =
          ∑ k : Fin 3, (P.sub n).barycentricCoord (D.points j) k • (P.sub n).points k :=
        Finset.affineCombination_eq_linear_combination Finset.univ (P.sub n).points
          ((P.sub n).barycentricCoord (D.points j)) hsum_one
      have h1 : D.barycentricCoord (Finset.univ.affineCombination ℝ (P.sub n).points
          ((P.sub n).barycentricCoord (D.points j))) j =
          ∑ k : Fin 3,
            (P.sub n).barycentricCoord (D.points j) k *
              D.barycentricCoord ((P.sub n).points k) j := by
        rw [Finset.affineCombination_eq_linear_combination Finset.univ (P.sub n).points
          ((P.sub n).barycentricCoord (D.points j)) hsum_one,
          Fin.sum_univ_three, Fin.sum_univ_three, add_assoc]
        have h01 : (P.sub n).barycentricCoord (D.points j) 0 +
            ((P.sub n).barycentricCoord (D.points j) 1 +
              (P.sub n).barycentricCoord (D.points j) 2) = 1 := by
          simpa [Fin.sum_univ_three, add_assoc] using hsum_one
        by_cases h12 : (P.sub n).barycentricCoord (D.points j) 1 +
            (P.sub n).barycentricCoord (D.points j) 2 = 0
        · have hnn_n := (mem_closedTriangle_iff (P.sub n) (D.points j)).mp hn
          have hw0 : (P.sub n).barycentricCoord (D.points j) 0 = 1 := by linarith
          have hw1 : (P.sub n).barycentricCoord (D.points j) 1 = 0 := by
            linarith [hnn_n 1, hnn_n 2]
          have hw2 : (P.sub n).barycentricCoord (D.points j) 2 = 0 := by
            linarith [hnn_n 1, hnn_n 2]
          rw [hw0, hw1, hw2]
          simp only [zero_smul, one_smul, add_zero, zero_mul, one_mul]
        · let s12 := (P.sub n).barycentricCoord (D.points j) 1 +
            (P.sub n).barycentricCoord (D.points j) 2
          have hdecomp :
              (P.sub n).barycentricCoord (D.points j) 0 • (P.sub n).points 0 +
                ((P.sub n).barycentricCoord (D.points j) 1 • (P.sub n).points 1 +
                  (P.sub n).barycentricCoord (D.points j) 2 • (P.sub n).points 2) =
              (P.sub n).barycentricCoord (D.points j) 0 • (P.sub n).points 0 +
                s12 • (((P.sub n).barycentricCoord (D.points j) 1 / s12) • (P.sub n).points 1 +
                  ((P.sub n).barycentricCoord (D.points j) 2 / s12) • (P.sub n).points 2) := by
            simp only [s12, smul_add, smul_smul, mul_div_cancel₀ _ h12]
          rw [hdecomp, barycentricCoord_add_smul D h01,
            barycentricCoord_add_smul D (by simp [s12, ← add_div, div_self h12])]
          simp only [s12]
          field_simp
          ring
      rwa [hcomb] at h1
    exact hlin.symm.trans h
  have hsubD : ∀ k : Fin 3, (P.sub n).points k ∈ closedTriangle D := by
    intro k
    rw [← P.iUnion_sub]
    exact Set.mem_iUnion.mpr ⟨n, points_mem_closedTriangle (P.sub n) k⟩
  have hle_one : ∀ k : Fin 3, D.barycentricCoord ((P.sub n).points k) j ≤ 1 := by
    intro k
    have hsumD := sum_barycentricCoord_triangle D ((P.sub n).points k)
    have hnn := (mem_closedTriangle_iff D ((P.sub n).points k)).mp (hsubD k)
    simp only [Fin.sum_univ_three] at hsumD
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hcases with rfl | rfl | rfl <;> linarith [hnn 0, hnn 1, hnn 2]
  have hex : ∃ k : Fin 3, 0 < (P.sub n).barycentricCoord (D.points j) k := by
    by_contra! hall
    have hle : ∑ k : Fin 3, (P.sub n).barycentricCoord (D.points j) k ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ hall k
    linarith
  rcases hex with ⟨k, hk_pos⟩
  have hck_eq : D.barycentricCoord ((P.sub n).points k) j = 1 := by
    by_contra hne1
    have hlt1 : D.barycentricCoord ((P.sub n).points k) j < 1 :=
      lt_of_le_of_ne (hle_one k) hne1
    have hstrict :
        (P.sub n).barycentricCoord (D.points j) k * D.barycentricCoord ((P.sub n).points k) j <
          (P.sub n).barycentricCoord (D.points j) k :=
      mul_lt_of_lt_one_right hk_pos hlt1
    have hrest : ∀ l ∈ Finset.univ.erase k,
        (P.sub n).barycentricCoord (D.points j) l * D.barycentricCoord ((P.sub n).points l) j ≤
          (P.sub n).barycentricCoord (D.points j) l := fun l _ ↦
      mul_le_of_le_one_right (hn l) (hle_one l)
    have hlt_sum : ∑ l : Fin 3,
        (P.sub n).barycentricCoord (D.points j) l * D.barycentricCoord ((P.sub n).points l) j <
          ∑ l : Fin 3, (P.sub n).barycentricCoord (D.points j) l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      exact add_lt_add_of_lt_of_le hstrict (Finset.sum_le_sum hrest)
    linarith
  refine ⟨k, ?_⟩
  rw [← sum_barycentricCoord_smul_points D ((P.sub n).points k)]
  have hsingle : ∀ l : Fin 3, l ≠ j → D.barycentricCoord ((P.sub n).points k) l = 0 := by
    have hsumD := sum_barycentricCoord_triangle D ((P.sub n).points k)
    have hnn := (mem_closedTriangle_iff D ((P.sub n).points k)).mp (hsubD k)
    simp only [Fin.sum_univ_three] at hsumD
    intro l hlj
    have hcases_j : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    have hcases_l : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
    rcases hcases_j with rfl | rfl | rfl <;> rcases hcases_l with rfl | rfl | rfl <;>
      simp_all only [ne_eq, Fin.isValue, not_true_eq_false] <;>
      linarith [hnn 0, hnn 1, hnn 2]
  rw [Finset.sum_eq_single j]
  · rw [hck_eq, one_smul]
  · intro l _ hlj; simp [hsingle l hlj]
  · intro hj_not; exact absurd (Finset.mem_univ j) hj_not

/-- Domain vertex interpolation `h(v_j) = z(v_j)`. -/
@[simp] theorem piecewiseAffine_domain_vertex (z : (ℝ × ℝ) → ℝ) (j : Fin 3) :
    P.piecewiseAffine z (D.points j) = z (D.points j) := by
  rcases P.domain_point_mem_range_sub j with ⟨n, k, hk⟩
  rw [← hk, P.piecewiseAffine_vertex]

/-- Coefficient `f_n` of `x` in `h(L_n(x, y)) = f_n x + k_n y + j_n` (`Paper.tex` line 524). -/
noncomputable def subInterpCoeffX (z : (ℝ × ℝ) → ℝ) (n : Fin P.N) : ℝ :=
  triBern1CoeffX D (fun j ↦ z ((P.sub n).points j))

lemma subInterpCoeffX_def (z : (ℝ × ℝ) → ℝ) (n : Fin P.N) :
    P.subInterpCoeffX z n = triBern1CoeffX D (fun j ↦ z ((P.sub n).points j)) := by rfl

/-- Coefficient `k_n` of `y` in `h(L_n(x, y)) = f_n x + k_n y + j_n` (`Paper.tex` line 524). -/
noncomputable def subInterpCoeffY (z : (ℝ × ℝ) → ℝ) (n : Fin P.N) : ℝ :=
  triBern1CoeffY D (fun j ↦ z ((P.sub n).points j))

lemma subInterpCoeffY_def (z : (ℝ × ℝ) → ℝ) (n : Fin P.N) :
    P.subInterpCoeffY z n = triBern1CoeffY D (fun j ↦ z ((P.sub n).points j)) := by rfl

/-- Constant term `j_n` in `h(L_n(x, y)) = f_n x + k_n y + j_n` (`Paper.tex` line 524). -/
noncomputable def subInterpConst (z : (ℝ × ℝ) → ℝ) (n : Fin P.N) : ℝ :=
  triBern1Const D (fun j ↦ z ((P.sub n).points j))

lemma subInterpConst_def (z : (ℝ × ℝ) → ℝ) (n : Fin P.N) :
    P.subInterpConst z n = triBern1Const D (fun j ↦ z ((P.sub n).points j)) := by rfl

/-- Affine composition identity `h(L_n(u_1, u_2)) = f_n u_1 + k_n u_2 + j_n`
for `u ∈ closedTriangle D`, matching `Paper.tex` line 524. -/
theorem piecewiseAffine_comp_subAffineEquiv (z : (ℝ × ℝ) → ℝ) (n : Fin P.N) {u : ℝ × ℝ}
    (hu : u ∈ closedTriangle D) :
    P.piecewiseAffine z (P.subAffineEquiv n u) =
      P.subInterpCoeffX z n * u.1 + P.subInterpCoeffY z n * u.2 + P.subInterpConst z n := by
  have hmem : P.subAffineEquiv n u ∈ closedTriangle (P.sub n) := by
    rw [← P.image_subAffineEquiv_closedTriangle n]
    exact Set.mem_image_of_mem _ hu
  rw [P.piecewiseAffine_eq_on_sub z n hmem]
  have hpull : triangleBernsteinApprox (P.sub n) 1 z (P.subAffineEquiv n u) =
      triangleBernsteinApprox D 1 (fun x ↦ z (P.subAffineEquiv n x)) u := by
    rw [triangleBernsteinApprox_eq_sum, triangleBernsteinApprox_eq_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_sum : ∑ j : Fin 3, (a j : ℝ) = 1 := by
      exact_mod_cast MvPolynomial.mem_simplexIndex_iff.mp ha
    have hcomb : Finset.univ.affineCombination ℝ D.points (fun j ↦ (a j : ℝ)) =
        ∑ j : Fin 3, (a j : ℝ) • D.points j :=
      Finset.affineCombination_eq_linear_combination Finset.univ D.points
        (fun j ↦ (a j : ℝ)) ha_sum
    have hbar : D.barycentricCoord (∑ j : Fin 3, (a j : ℝ) • D.points j) =
        fun j ↦ (a j : ℝ) := by
      have h := D.barycentricCoord_affineCombination ha_sum
      rwa [hcomb] at h
    have hpt : (∑ j : Fin 3, ((a j : ℝ) / (1 : ℕ)) • (P.sub n).points j) =
        P.subAffineEquiv n (∑ j : Fin 3, ((a j : ℝ) / (1 : ℕ)) • D.points j) := by
      simp only [Nat.cast_one, div_one, subAffineEquiv_apply, hbar]
    rw [hpt]
    congr 2
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [subAffineEquiv_def, barycentricCoord_triangleAffineEquiv]
  rw [hpull, triangleBernsteinApprox_one_eq]
  simp only [subAffineEquiv_points, subInterpCoeffX_def, subInterpCoeffY_def, subInterpConst_def]

end TriangularPartition

end TriangularPartition

/-! ### Part 5: Concrete 3-Colored Midpoint Partition Witness -/

section MidpointPartition

private noncomputable def midpointSubTriangles (D : Affine.Triangle ℝ (ℝ × ℝ)) :
    Fin 4 → Affine.Triangle ℝ (ℝ × ℝ) :=
  let v₀ := D.points 0
  let v₁ := D.points 1
  let v₂ := D.points 2
  let m₁₂ := (1 / 2 : ℝ) • (v₁ + v₂)
  let m₀₂ := (1 / 2 : ℝ) • (v₀ + v₂)
  let m₀₁ := (1 / 2 : ℝ) • (v₀ + v₁)
  have hdetD : triangleDet D ≠ 0 := triangleDet_ne_zero D
  fun n ↦ match n with
  | 0 => mkPlanarTriangle v₀ m₀₂ m₀₁ (by
      have h := triangleDet_eq D
      simp only [v₀, m₀₂, m₀₁, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at *
      intro hz; apply hdetD; linarith)
  | 1 => mkPlanarTriangle m₁₂ v₁ m₀₁ (by
      have h := triangleDet_eq D
      simp only [m₁₂, v₁, m₀₁, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at *
      intro hz; apply hdetD; linarith)
  | 2 => mkPlanarTriangle m₁₂ m₀₂ v₂ (by
      have h := triangleDet_eq D
      simp only [m₁₂, m₀₂, v₂, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at *
      intro hz; apply hdetD; linarith)
  | 3 => mkPlanarTriangle m₁₂ m₀₂ m₀₁ (by
      have h := triangleDet_eq D
      simp only [m₁₂, m₀₂, m₀₁, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at *
      intro hz; apply hdetD; linarith)

private lemma midpointSubTriangles_points (D : Affine.Triangle ℝ (ℝ × ℝ)) :
    (midpointSubTriangles D 0).points 0 = D.points 0 ∧
    (midpointSubTriangles D 0).points 1 = (1 / 2 : ℝ) • (D.points 0 + D.points 2) ∧
    (midpointSubTriangles D 0).points 2 = (1 / 2 : ℝ) • (D.points 0 + D.points 1) ∧
    (midpointSubTriangles D 1).points 0 = (1 / 2 : ℝ) • (D.points 1 + D.points 2) ∧
    (midpointSubTriangles D 1).points 1 = D.points 1 ∧
    (midpointSubTriangles D 1).points 2 = (1 / 2 : ℝ) • (D.points 0 + D.points 1) ∧
    (midpointSubTriangles D 2).points 0 = (1 / 2 : ℝ) • (D.points 1 + D.points 2) ∧
    (midpointSubTriangles D 2).points 1 = (1 / 2 : ℝ) • (D.points 0 + D.points 2) ∧
    (midpointSubTriangles D 2).points 2 = D.points 2 ∧
    (midpointSubTriangles D 3).points 0 = (1 / 2 : ℝ) • (D.points 1 + D.points 2) ∧
    (midpointSubTriangles D 3).points 1 = (1 / 2 : ℝ) • (D.points 0 + D.points 2) ∧
    (midpointSubTriangles D 3).points 2 = (1 / 2 : ℝ) • (D.points 0 + D.points 1) := by
  simp [midpointSubTriangles, mkPlanarTriangle_points]

private noncomputable def midpointColor (D : Affine.Triangle ℝ (ℝ × ℝ)) (x : ℝ × ℝ) : Fin 3 :=
  if x = D.points 0 ∨ x = (1 / 2 : ℝ) • (D.points 1 + D.points 2) then 0
  else if x = D.points 1 ∨ x = (1 / 2 : ℝ) • (D.points 0 + D.points 2) then 1
  else 2

private lemma midpointNodes_barycentric (D : Affine.Triangle ℝ (ℝ × ℝ)) :
    D.barycentricCoord ((1 / 2 : ℝ) • (D.points 1 + D.points 2)) = ![0, 1 / 2, 1 / 2] ∧
    D.barycentricCoord ((1 / 2 : ℝ) • (D.points 0 + D.points 2)) = ![1 / 2, 0, 1 / 2] ∧
    D.barycentricCoord ((1 / 2 : ℝ) • (D.points 0 + D.points 1)) = ![1 / 2, 1 / 2, 0] := by
  have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;>
    rw [smul_add, barycentricCoord_add_smul D hhalf,
      barycentricCoord_triangle_points, barycentricCoord_triangle_points] <;>
    fin_cases j <;> simp

private lemma midpointNodes_distinct (D : Affine.Triangle ℝ (ℝ × ℝ)) :
    let v₀ := D.points 0
    let v₁ := D.points 1
    let v₂ := D.points 2
    let m₁₂ := (1 / 2 : ℝ) • (v₁ + v₂)
    let m₀₂ := (1 / 2 : ℝ) • (v₀ + v₂)
    let m₀₁ := (1 / 2 : ℝ) • (v₀ + v₁)
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ m₀₂ ∧ v₀ ≠ m₀₁ ∧
    v₁ ≠ v₂ ∧ v₁ ≠ m₁₂ ∧ v₁ ≠ m₀₁ ∧
    v₂ ≠ m₁₂ ∧ v₂ ≠ m₀₂ ∧
    m₁₂ ≠ m₀₂ ∧ m₁₂ ≠ m₀₁ ∧ m₀₂ ≠ m₀₁ := by
  obtain ⟨hb12, hb02, hb01⟩ := midpointNodes_barycentric D
  have hv0 := barycentricCoord_triangle_points D 0
  have hv1 := barycentricCoord_triangle_points D 1
  have hv2 := barycentricCoord_triangle_points D 2
  have hv0_0 : D.barycentricCoord (D.points 0) 0 = 1 := by simp [hv0]
  have hv0_1 : D.barycentricCoord (D.points 0) 1 = 0 := by simp [hv0]
  have hv1_0 : D.barycentricCoord (D.points 1) 0 = 0 := by simp [hv1]
  have hv1_1 : D.barycentricCoord (D.points 1) 1 = 1 := by simp [hv1]
  have hv2_0 : D.barycentricCoord (D.points 2) 0 = 0 := by simp [hv2]
  have hv2_1 : D.barycentricCoord (D.points 2) 1 = 0 := by simp [hv2]
  have hm12_0 : D.barycentricCoord ((1 / 2 : ℝ) • (D.points 1 + D.points 2)) 0 = 0 := by
    rw [hb12]; rfl
  have hm12_1 : D.barycentricCoord ((1 / 2 : ℝ) • (D.points 1 + D.points 2)) 1 = 1 / 2 := by
    rw [hb12]; rfl
  have hm02_0 : D.barycentricCoord ((1 / 2 : ℝ) • (D.points 0 + D.points 2)) 0 = 1 / 2 := by
    rw [hb02]; rfl
  have hm02_1 : D.barycentricCoord ((1 / 2 : ℝ) • (D.points 0 + D.points 2)) 1 = 0 := by
    rw [hb02]; rfl
  have hm01_0 : D.barycentricCoord ((1 / 2 : ℝ) • (D.points 0 + D.points 1)) 0 = 1 / 2 := by
    rw [hb01]; rfl
  have hm01_1 : D.barycentricCoord ((1 / 2 : ℝ) • (D.points 0 + D.points 1)) 1 = 1 / 2 := by
    rw [hb01]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    first
    | (have h0 := congrArg (fun x ↦ D.barycentricCoord x 0) h
       simp only [hv0_0, hv1_0, hv2_0, hm12_0, hm02_0, hm01_0] at h0
       norm_num at h0
       done)
    | (have h1 := congrArg (fun x ↦ D.barycentricCoord x 1) h
       simp only [hv1_1, hv2_1, hm12_1, hm02_1, hm01_1] at h1
       norm_num at h1)

private lemma midpointColor_eq (D : Affine.Triangle ℝ (ℝ × ℝ)) :
    midpointColor D (D.points 0) = 0 ∧
    midpointColor D (D.points 1) = 1 ∧
    midpointColor D (D.points 2) = 2 ∧
    midpointColor D ((1 / 2 : ℝ) • (D.points 1 + D.points 2)) = 0 ∧
    midpointColor D ((1 / 2 : ℝ) • (D.points 0 + D.points 2)) = 1 ∧
    midpointColor D ((1 / 2 : ℝ) • (D.points 0 + D.points 1)) = 2 := by
  obtain ⟨h01, h02, h0_02, h0_01, h12, h1_12, h1_01, h2_12, h2_02, h12_02, h12_01, h02_01⟩ :=
    midpointNodes_distinct D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [midpointColor, h01, h0_02, h1_12, h2_12, h2_02,
      h12_02, h01.symm, h02.symm, h12.symm, h0_02.symm, h0_01.symm,
      h1_12.symm, h1_01.symm, h12_02.symm, h12_01.symm,
      h02_01.symm, ite_true, ite_false, or_true, true_or, or_false]

private lemma closedTriangle_mem_iff_three (T : Affine.Triangle ℝ (ℝ × ℝ)) (x : ℝ × ℝ) :
    x ∈ closedTriangle T ↔
      0 ≤ T.barycentricCoord x 0 ∧ 0 ≤ T.barycentricCoord x 1 ∧ 0 ≤ T.barycentricCoord x 2 := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ ?_⟩
  fin_cases j <;> assumption

private lemma midpointSub_mem_iff (D : Affine.Triangle ℝ (ℝ × ℝ)) (x : ℝ × ℝ) :
    let t₀ := D.barycentricCoord x 0
    let t₁ := D.barycentricCoord x 1
    let t₂ := D.barycentricCoord x 2
    (x ∈ closedTriangle (midpointSubTriangles D 0) ↔ 1 / 2 ≤ t₀ ∧ 0 ≤ t₁ ∧ 0 ≤ t₂) ∧
    (x ∈ closedTriangle (midpointSubTriangles D 1) ↔ 0 ≤ t₀ ∧ 1 / 2 ≤ t₁ ∧ 0 ≤ t₂) ∧
    (x ∈ closedTriangle (midpointSubTriangles D 2) ↔ 0 ≤ t₀ ∧ 0 ≤ t₁ ∧ 1 / 2 ≤ t₂) ∧
    (x ∈ closedTriangle (midpointSubTriangles D 3) ↔ t₀ ≤ 1 / 2 ∧ t₁ ≤ 1 / 2 ∧ t₂ ≤ 1 / 2) := by
  have hsum : D.barycentricCoord x 0 + D.barycentricCoord x 1 + D.barycentricCoord x 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_barycentricCoord_triangle D x
  have hdetD : triangleDet D ≠ 0 := triangleDet_ne_zero D
  obtain ⟨hx0, hx1, hx2⟩ := barycentricNumDet_eq D x
  obtain ⟨hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22, hp30, hp31, hp32⟩ :=
    midpointSubTriangles_points D
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [closedTriangle_mem_iff_three, barycentricCoord_eq_det_div, barycentricCoord_eq_det_div,
      barycentricCoord_eq_det_div]
    obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq (midpointSubTriangles D 0) x
    have hdet0 : triangleDet (midpointSubTriangles D 0) = -(1 / 4) * triangleDet D := by
      rw [triangleDet_eq, triangleDet_eq, hp00, hp01, hp02]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    have heq0 : barycentricNumDet (midpointSubTriangles D 0) x 0 /
        triangleDet (midpointSubTriangles D 0) = 2 * D.barycentricCoord x 0 - 1 := by
      rw [hb0, hdet0, barycentricCoord_eq_det_div, hx0, hp01, hp02]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      rw [triangleDet_eq]
      ring
    have heq1 : barycentricNumDet (midpointSubTriangles D 0) x 1 /
        triangleDet (midpointSubTriangles D 0) = 2 * D.barycentricCoord x 2 := by
      rw [hb1, hdet0, barycentricCoord_eq_det_div, hx2, hp00, hp02]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      ring
    have heq2 : barycentricNumDet (midpointSubTriangles D 0) x 2 /
        triangleDet (midpointSubTriangles D 0) = 2 * D.barycentricCoord x 1 := by
      rw [hb2, hdet0, barycentricCoord_eq_det_div, hx1, hp00, hp01]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      ring
    rw [heq0, heq1, heq2]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith⟩
  · rw [closedTriangle_mem_iff_three, barycentricCoord_eq_det_div, barycentricCoord_eq_det_div,
      barycentricCoord_eq_det_div]
    obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq (midpointSubTriangles D 1) x
    have hdet1 : triangleDet (midpointSubTriangles D 1) = -(1 / 4) * triangleDet D := by
      rw [triangleDet_eq, triangleDet_eq, hp10, hp11, hp12]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    have heq0 : barycentricNumDet (midpointSubTriangles D 1) x 0 /
        triangleDet (midpointSubTriangles D 1) = 2 * D.barycentricCoord x 2 := by
      rw [hb0, hdet1, barycentricCoord_eq_det_div, hx2, hp11, hp12]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      ring
    have heq1 : barycentricNumDet (midpointSubTriangles D 1) x 1 /
        triangleDet (midpointSubTriangles D 1) = 2 * D.barycentricCoord x 1 - 1 := by
      rw [hb1, hdet1, barycentricCoord_eq_det_div, hx1, hp10, hp12]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      rw [triangleDet_eq]
      ring
    have heq2 : barycentricNumDet (midpointSubTriangles D 1) x 2 /
        triangleDet (midpointSubTriangles D 1) = 2 * D.barycentricCoord x 0 := by
      rw [hb2, hdet1, barycentricCoord_eq_det_div, hx0, hp10, hp11]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      ring
    rw [heq0, heq1, heq2]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith⟩
  · rw [closedTriangle_mem_iff_three, barycentricCoord_eq_det_div, barycentricCoord_eq_det_div,
      barycentricCoord_eq_det_div]
    obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq (midpointSubTriangles D 2) x
    have hdet2 : triangleDet (midpointSubTriangles D 2) = -(1 / 4) * triangleDet D := by
      rw [triangleDet_eq, triangleDet_eq, hp20, hp21, hp22]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    have heq0 : barycentricNumDet (midpointSubTriangles D 2) x 0 /
        triangleDet (midpointSubTriangles D 2) = 2 * D.barycentricCoord x 1 := by
      rw [hb0, hdet2, barycentricCoord_eq_det_div, hx1, hp21, hp22]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      ring
    have heq1 : barycentricNumDet (midpointSubTriangles D 2) x 1 /
        triangleDet (midpointSubTriangles D 2) = 2 * D.barycentricCoord x 0 := by
      rw [hb1, hdet2, barycentricCoord_eq_det_div, hx0, hp20, hp22]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      ring
    have heq2 : barycentricNumDet (midpointSubTriangles D 2) x 2 /
        triangleDet (midpointSubTriangles D 2) = 2 * D.barycentricCoord x 2 - 1 := by
      rw [hb2, hdet2, barycentricCoord_eq_det_div, hx2, hp20, hp21]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      rw [triangleDet_eq]
      ring
    rw [heq0, heq1, heq2]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith⟩
  · rw [closedTriangle_mem_iff_three, barycentricCoord_eq_det_div, barycentricCoord_eq_det_div,
      barycentricCoord_eq_det_div]
    obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq (midpointSubTriangles D 3) x
    have hdet3 : triangleDet (midpointSubTriangles D 3) = (1 / 4) * triangleDet D := by
      rw [triangleDet_eq, triangleDet_eq, hp30, hp31, hp32]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      ring
    have heq0 : barycentricNumDet (midpointSubTriangles D 3) x 0 /
        triangleDet (midpointSubTriangles D 3) = 1 - 2 * D.barycentricCoord x 0 := by
      rw [hb0, hdet3, barycentricCoord_eq_det_div, hx0, hp31, hp32]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      rw [triangleDet_eq]
      ring
    have heq1 : barycentricNumDet (midpointSubTriangles D 3) x 1 /
        triangleDet (midpointSubTriangles D 3) = 1 - 2 * D.barycentricCoord x 1 := by
      rw [hb1, hdet3, barycentricCoord_eq_det_div, hx1, hp30, hp32]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      rw [triangleDet_eq]
      ring
    have heq2 : barycentricNumDet (midpointSubTriangles D 3) x 2 /
        triangleDet (midpointSubTriangles D 3) = 1 - 2 * D.barycentricCoord x 2 := by
      rw [hb2, hdet3, barycentricCoord_eq_det_div, hx2, hp30, hp31]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      field_simp
      rw [triangleDet_eq]
      ring
    rw [heq0, heq1, heq2]
    constructor <;> intro h <;> exact ⟨by linarith, by linarith, by linarith⟩

private lemma segment_mem_convexHull {a b x : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (ha : a ∈ S) (hb : b ∈ S) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (hx : w₁ • a + w₂ • b = x) :
    x ∈ convexHull ℝ S := by
  rw [← hx]
  exact convex_convexHull ℝ S (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb) hw₁ hw₂ hw

/-- Concrete 3-colored 4-subtriangle midpoint partition of any nondegenerate planar triangle `D`,
witnessing non-vacuity of `TriangularPartition D`. -/
noncomputable def midpointTriangularPartition (D : Affine.Triangle ℝ (ℝ × ℝ)) :
    TriangularPartition D where
  N := 4
  hn := by omega
  sub := midpointSubTriangles D
  color := midpointColor D
  color_domain_points j := by
    obtain ⟨hc0, hc1, hc2, _, _, _⟩ := midpointColor_eq D
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
  color_sub_points n j := by
    obtain ⟨hc0, hc1, hc2, hcm12, hcm02, hcm01⟩ := midpointColor_eq D
    obtain ⟨hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22, hp30, hp31, hp32⟩ :=
      midpointSubTriangles_points D
    have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by fin_cases n <;> simp
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hn_cases with rfl | rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl
    · rw [hp00]; exact hc0
    · rw [hp01]; exact hcm02
    · rw [hp02]; exact hcm01
    · rw [hp10]; exact hcm12
    · rw [hp11]; exact hc1
    · rw [hp12]; exact hcm01
    · rw [hp20]; exact hcm12
    · rw [hp21]; exact hcm02
    · rw [hp22]; exact hc2
    · rw [hp30]; exact hcm12
    · rw [hp31]; exact hcm02
    · rw [hp32]; exact hcm01
  iUnion_sub := by
    ext x
    have hex4 : (∃ n : Fin 4, x ∈ closedTriangle (midpointSubTriangles D n)) ↔
        x ∈ closedTriangle (midpointSubTriangles D 0) ∨
        x ∈ closedTriangle (midpointSubTriangles D 1) ∨
        x ∈ closedTriangle (midpointSubTriangles D 2) ∨
        x ∈ closedTriangle (midpointSubTriangles D 3) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨n, hn⟩
        fin_cases n <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hn <;>
          simp [hn]
      · rintro (h | h | h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
    rw [Set.mem_iUnion, hex4, closedTriangle_mem_iff_three D x]
    obtain ⟨hm0, hm1, hm2, hm3⟩ := midpointSub_mem_iff D x
    have hsum : D.barycentricCoord x 0 + D.barycentricCoord x 1 + D.barycentricCoord x 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_barycentricCoord_triangle D x
    constructor
    · rintro (h0 | h1 | h2 | h3)
      · obtain ⟨a, b, c⟩ := hm0.mp h0; exact ⟨by linarith, b, c⟩
      · obtain ⟨a, b, c⟩ := hm1.mp h1; exact ⟨a, by linarith, c⟩
      · obtain ⟨a, b, c⟩ := hm2.mp h2; exact ⟨a, b, by linarith⟩
      · obtain ⟨a, b, c⟩ := hm3.mp h3; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨ht0, ht1, ht2⟩
      by_cases h0 : 1 / 2 ≤ D.barycentricCoord x 0
      · exact Or.inl (hm0.mpr ⟨h0, ht1, ht2⟩)
      · by_cases h1 : 1 / 2 ≤ D.barycentricCoord x 1
        · exact Or.inr (Or.inl (hm1.mpr ⟨ht0, h1, ht2⟩))
        · by_cases h2 : 1 / 2 ≤ D.barycentricCoord x 2
          · exact Or.inr (Or.inr (Or.inl (hm2.mpr ⟨ht0, ht1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (hm3.mpr ⟨by linarith, by linarith, by linarith⟩)))
  inter_sub_subset_convexHull n m x hx := by
    obtain ⟨hm0, hm1, hm2, hm3⟩ := midpointSub_mem_iff D x
    have hsum : D.barycentricCoord x 0 + D.barycentricCoord x 1 + D.barycentricCoord x 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_barycentricCoord_triangle D x
    have hrecon : D.barycentricCoord x 0 • D.points 0 +
        D.barycentricCoord x 1 • D.points 1 + D.barycentricCoord x 2 • D.points 2 = x := by
      simpa [Fin.sum_univ_three, add_assoc] using sum_barycentricCoord_smul_points D x
    let m₁₂ := (1 / 2 : ℝ) • (D.points 1 + D.points 2)
    let m₀₂ := (1 / 2 : ℝ) • (D.points 0 + D.points 2)
    let m₀₁ := (1 / 2 : ℝ) • (D.points 0 + D.points 1)
    have hp02_0 : m₀₂ ∈ Set.range (midpointSubTriangles D 0).points :=
      ⟨1, by simp [midpointSubTriangles, mkPlanarTriangle_points, m₀₂]⟩
    have hp01_0 : m₀₁ ∈ Set.range (midpointSubTriangles D 0).points :=
      ⟨2, by simp [midpointSubTriangles, mkPlanarTriangle_points, m₀₁]⟩
    have hp12_1 : m₁₂ ∈ Set.range (midpointSubTriangles D 1).points :=
      ⟨0, by simp [midpointSubTriangles, mkPlanarTriangle_points, m₁₂]⟩
    have hp01_1 : m₀₁ ∈ Set.range (midpointSubTriangles D 1).points :=
      ⟨2, by simp [midpointSubTriangles, mkPlanarTriangle_points, m₀₁]⟩
    have hp12_2 : m₁₂ ∈ Set.range (midpointSubTriangles D 2).points :=
      ⟨0, by simp [midpointSubTriangles, mkPlanarTriangle_points, m₁₂]⟩
    have hp02_2 : m₀₂ ∈ Set.range (midpointSubTriangles D 2).points :=
      ⟨1, by simp [midpointSubTriangles, mkPlanarTriangle_points, m₀₂]⟩
    have hp12_3 : m₁₂ ∈ Set.range (midpointSubTriangles D 3).points :=
      ⟨0, by simp [midpointSubTriangles, mkPlanarTriangle_points, m₁₂]⟩
    have hp02_3 : m₀₂ ∈ Set.range (midpointSubTriangles D 3).points :=
      ⟨1, by simp [midpointSubTriangles, mkPlanarTriangle_points, m₀₂]⟩
    have hp01_3 : m₀₁ ∈ Set.range (midpointSubTriangles D 3).points :=
      ⟨2, by simp [midpointSubTriangles, mkPlanarTriangle_points, m₀₁]⟩
    rcases hx with ⟨hxn, hxm⟩
    fin_cases n <;> fin_cases m
    · rw [Set.inter_self, ← closedTriangle_eq_convexHull]; exact hxn
    · obtain ⟨a0, b0, c0⟩ := hm0.mp hxn; obtain ⟨a1, b1, c1⟩ := hm1.mp hxm
      have hxm01 : x = m₀₁ := by
        rw [← hrecon, show D.barycentricCoord x 0 = 1 / 2 by linarith,
          show D.barycentricCoord x 1 = 1 / 2 by linarith,
          show D.barycentricCoord x 2 = 0 by linarith]
        simp [m₀₁, smul_add]
      rw [hxm01]; exact subset_convexHull ℝ _ ⟨hp01_0, hp01_1⟩
    · obtain ⟨a0, b0, c0⟩ := hm0.mp hxn; obtain ⟨a2, b2, c2⟩ := hm2.mp hxm
      have hxm02 : x = m₀₂ := by
        rw [← hrecon, show D.barycentricCoord x 0 = 1 / 2 by linarith,
          show D.barycentricCoord x 1 = 0 by linarith,
          show D.barycentricCoord x 2 = 1 / 2 by linarith]
        simp [m₀₂, smul_add]
      rw [hxm02]; exact subset_convexHull ℝ _ ⟨hp02_0, hp02_2⟩
    · obtain ⟨a0, b0, c0⟩ := hm0.mp hxn; obtain ⟨a3, b3, c3⟩ := hm3.mp hxm
      refine segment_mem_convexHull ⟨hp02_0, hp02_3⟩ ⟨hp01_0, hp01_3⟩
        (w₁ := 2 * D.barycentricCoord x 2) (w₂ := 2 * D.barycentricCoord x 1)
        (by linarith) (by linarith) (by linarith) ?_
      have hb0 : D.barycentricCoord x 0 = 1 / 2 := by linarith
      have hb1 : D.barycentricCoord x 1 = 1 / 2 - D.barycentricCoord x 2 := by linarith
      rw [hb1]
      conv_rhs => rw [← hrecon, hb0, hb1]
      simp only [m₀₂, m₀₁, smul_add, smul_smul]; module
    · obtain ⟨a1, b1, c1⟩ := hm1.mp hxn; obtain ⟨a0, b0, c0⟩ := hm0.mp hxm
      have hxm01 : x = m₀₁ := by
        rw [← hrecon, show D.barycentricCoord x 0 = 1 / 2 by linarith,
          show D.barycentricCoord x 1 = 1 / 2 by linarith,
          show D.barycentricCoord x 2 = 0 by linarith]
        simp [m₀₁, smul_add]
      rw [hxm01]; exact subset_convexHull ℝ _ ⟨hp01_1, hp01_0⟩
    · rw [Set.inter_self, ← closedTriangle_eq_convexHull]; exact hxn
    · obtain ⟨a1, b1, c1⟩ := hm1.mp hxn; obtain ⟨a2, b2, c2⟩ := hm2.mp hxm
      have hxm12 : x = m₁₂ := by
        rw [← hrecon, show D.barycentricCoord x 0 = 0 by linarith,
          show D.barycentricCoord x 1 = 1 / 2 by linarith,
          show D.barycentricCoord x 2 = 1 / 2 by linarith]
        simp [m₁₂, smul_add]
      rw [hxm12]; exact subset_convexHull ℝ _ ⟨hp12_1, hp12_2⟩
    · obtain ⟨a1, b1, c1⟩ := hm1.mp hxn; obtain ⟨a3, b3, c3⟩ := hm3.mp hxm
      refine segment_mem_convexHull ⟨hp12_1, hp12_3⟩ ⟨hp01_1, hp01_3⟩
        (w₁ := 2 * D.barycentricCoord x 2) (w₂ := 2 * D.barycentricCoord x 0)
        (by linarith) (by linarith) (by linarith) ?_
      have hb1 : D.barycentricCoord x 1 = 1 / 2 := by linarith
      have hb0 : D.barycentricCoord x 0 = 1 / 2 - D.barycentricCoord x 2 := by linarith
      rw [hb0]
      conv_rhs => rw [← hrecon, hb1, hb0]
      simp only [m₁₂, m₀₁, smul_add, smul_smul]; module
    · obtain ⟨a2, b2, c2⟩ := hm2.mp hxn; obtain ⟨a0, b0, c0⟩ := hm0.mp hxm
      have hxm02 : x = m₀₂ := by
        rw [← hrecon, show D.barycentricCoord x 0 = 1 / 2 by linarith,
          show D.barycentricCoord x 1 = 0 by linarith,
          show D.barycentricCoord x 2 = 1 / 2 by linarith]
        simp [m₀₂, smul_add]
      rw [hxm02]; exact subset_convexHull ℝ _ ⟨hp02_2, hp02_0⟩
    · obtain ⟨a2, b2, c2⟩ := hm2.mp hxn; obtain ⟨a1, b1, c1⟩ := hm1.mp hxm
      have hxm12 : x = m₁₂ := by
        rw [← hrecon, show D.barycentricCoord x 0 = 0 by linarith,
          show D.barycentricCoord x 1 = 1 / 2 by linarith,
          show D.barycentricCoord x 2 = 1 / 2 by linarith]
        simp [m₁₂, smul_add]
      rw [hxm12]; exact subset_convexHull ℝ _ ⟨hp12_2, hp12_1⟩
    · rw [Set.inter_self, ← closedTriangle_eq_convexHull]; exact hxn
    · obtain ⟨a2, b2, c2⟩ := hm2.mp hxn; obtain ⟨a3, b3, c3⟩ := hm3.mp hxm
      refine segment_mem_convexHull ⟨hp12_2, hp12_3⟩ ⟨hp02_2, hp02_3⟩
        (w₁ := 2 * D.barycentricCoord x 1) (w₂ := 2 * D.barycentricCoord x 0)
        (by linarith) (by linarith) (by linarith) ?_
      have hb2 : D.barycentricCoord x 2 = 1 / 2 := by linarith
      have hb0 : D.barycentricCoord x 0 = 1 / 2 - D.barycentricCoord x 1 := by linarith
      rw [hb0]
      conv_rhs => rw [← hrecon, hb2, hb0]
      simp only [m₁₂, m₀₂, smul_add, smul_smul]; module
    · obtain ⟨a3, b3, c3⟩ := hm3.mp hxn; obtain ⟨a0, b0, c0⟩ := hm0.mp hxm
      refine segment_mem_convexHull ⟨hp02_3, hp02_0⟩ ⟨hp01_3, hp01_0⟩
        (w₁ := 2 * D.barycentricCoord x 2) (w₂ := 2 * D.barycentricCoord x 1)
        (by linarith) (by linarith) (by linarith) ?_
      have hb0 : D.barycentricCoord x 0 = 1 / 2 := by linarith
      have hb1 : D.barycentricCoord x 1 = 1 / 2 - D.barycentricCoord x 2 := by linarith
      rw [hb1]
      conv_rhs => rw [← hrecon, hb0, hb1]
      simp only [m₀₂, m₀₁, smul_add, smul_smul]; module
    · obtain ⟨a3, b3, c3⟩ := hm3.mp hxn; obtain ⟨a1, b1, c1⟩ := hm1.mp hxm
      refine segment_mem_convexHull ⟨hp12_3, hp12_1⟩ ⟨hp01_3, hp01_1⟩
        (w₁ := 2 * D.barycentricCoord x 2) (w₂ := 2 * D.barycentricCoord x 0)
        (by linarith) (by linarith) (by linarith) ?_
      have hb1 : D.barycentricCoord x 1 = 1 / 2 := by linarith
      have hb0 : D.barycentricCoord x 0 = 1 / 2 - D.barycentricCoord x 2 := by linarith
      rw [hb0]
      conv_rhs => rw [← hrecon, hb1, hb0]
      simp only [m₁₂, m₀₁, smul_add, smul_smul]; module
    · obtain ⟨a3, b3, c3⟩ := hm3.mp hxn; obtain ⟨a2, b2, c2⟩ := hm2.mp hxm
      refine segment_mem_convexHull ⟨hp12_3, hp12_2⟩ ⟨hp02_3, hp02_2⟩
        (w₁ := 2 * D.barycentricCoord x 1) (w₂ := 2 * D.barycentricCoord x 0)
        (by linarith) (by linarith) (by linarith) ?_
      have hb2 : D.barycentricCoord x 2 = 1 / 2 := by linarith
      have hb0 : D.barycentricCoord x 0 = 1 / 2 - D.barycentricCoord x 1 := by linarith
      rw [hb0]
      conv_rhs => rw [← hrecon, hb2, hb0]
      simp only [m₁₂, m₀₂, smul_add, smul_smul]; module
    · rw [Set.inter_self, ← closedTriangle_eq_convexHull]; exact hxn

@[simp] theorem midpointTriangularPartition_N (D : Affine.Triangle ℝ (ℝ × ℝ)) :
    (midpointTriangularPartition D).N = 4 := by rfl

/-- Explicit vertex coordinates of the four subtriangles in `midpointTriangularPartition D`. -/
theorem midpointTriangularPartition_sub_points (D : Affine.Triangle ℝ (ℝ × ℝ)) :
    ((midpointTriangularPartition D).sub 0).points 0 = D.points 0 ∧
    ((midpointTriangularPartition D).sub 0).points 1 = (1 / 2 : ℝ) • (D.points 0 + D.points 2) ∧
    ((midpointTriangularPartition D).sub 0).points 2 = (1 / 2 : ℝ) • (D.points 0 + D.points 1) ∧
    ((midpointTriangularPartition D).sub 1).points 0 = (1 / 2 : ℝ) • (D.points 1 + D.points 2) ∧
    ((midpointTriangularPartition D).sub 1).points 1 = D.points 1 ∧
    ((midpointTriangularPartition D).sub 1).points 2 = (1 / 2 : ℝ) • (D.points 0 + D.points 1) ∧
    ((midpointTriangularPartition D).sub 2).points 0 = (1 / 2 : ℝ) • (D.points 1 + D.points 2) ∧
    ((midpointTriangularPartition D).sub 2).points 1 = (1 / 2 : ℝ) • (D.points 0 + D.points 2) ∧
    ((midpointTriangularPartition D).sub 2).points 2 = D.points 2 ∧
    ((midpointTriangularPartition D).sub 3).points 0 = (1 / 2 : ℝ) • (D.points 1 + D.points 2) ∧
    ((midpointTriangularPartition D).sub 3).points 1 = (1 / 2 : ℝ) • (D.points 0 + D.points 2) ∧
    ((midpointTriangularPartition D).sub 3).points 2 =
      (1 / 2 : ℝ) • (D.points 0 + D.points 1) :=
  midpointSubTriangles_points D

end MidpointPartition

end Papers.arxiv_2402_05434
