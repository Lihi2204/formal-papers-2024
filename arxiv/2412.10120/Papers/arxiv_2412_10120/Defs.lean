module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "An $O(N)$ Algorithm for
   Solving the Smallest Enclosing Sphere Problem in the Presence of Degeneracies",
   arXiv:2412.10120 (v1), https://arxiv.org/abs/2412.10120v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Jung
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Prod.Lex.Basic

import PaperLib.Geometry.Convex.MinkowskiCaratheodory

import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Foundations: Orthonormal Plane Frames, Projections, Convex Hulls, and Smallest Enclosing Spheres

This module establishes the foundational geometric and combinatorial definitions for Netzer
Moriya's projection-based preprocessing method for the Smallest Enclosing Sphere (SES) problem in
$\mathbb{R}^3$, formalized under standard Lean axioms:

1. **Orthonormal plane frames (`PlaneFrame`)**: positively or negatively oriented orthonormal
   triples $(u, v, n)$ in $\mathbb{R}^3$ representing an oriented projection plane $\Pi$ with
   in-plane axes $(u, v)$ and unit normal $n$, together with spherical-angle frames
   (`sphericalFrame`), the three coordinate planes (`xyFrame`, `xzFrame`, `yzFrame`), the three
   diagonal planes (`diagXYFrame`, `diagYZFrame`, `diagZXFrame`), and the six-plane symmetric
   family (`sixSymmetricFrames`).
2. **Orthogonal projections and convexity preservation**: the ambient projection
   $\pi_n(p) = p - \langle p, n \rangle n$ (`orthProj3`, `orthProj3CLM`) and the 2D coordinate
   projection $\pi_f(p) = (\langle p, u \rangle, \langle p, v \rangle)$ (`planeProj`,
   `planeProjCLM`), surjectivity, openness, non-expansiveness, and preservation of convex hulls
   under linear maps and plane projections (`image_convexHull_linearMap`,
   `image_convexHull_orthProj3`, `image_convexHull_planeProj`).
3. **Convex hull, extreme vertices $P_{ch}$, and Smallest Enclosing Sphere**: the convex hull
   `convexHullSet`, its extreme-point vertex finset `convexHullVertices` ($P_{ch}$), the
   Smallest Enclosing Sphere predicate `IsSmallestEnclosingSphere`, the canonical SES center
   `sesCenter` and radius `sesRadius`, existence and uniqueness via Bruhat–Tits circumcenters, and
   characterization of `convexHullVertices` on the topological frontier.
4. **Lexicographic extreme-point selection and projected subset $P_s$**: raw coordinate extrema
   `IsPlaneCoordExtreme`, deterministic lexicographic maximization `lexMaxPoint` along
   3D frame keys `frameLexKey`, the four extreme points `planeExtremePoints` extracted per plane,
   and their union `projectedSubset` ($P_s$) across $K$ projection planes.

## Main declarations

- `PlaneFrame`, `PlaneFrame.expand`, `PlaneFrame.norm_sq_eq`, `PlaneFrame.coord_injective`
- `sphericalFrame`, `xyFrame`, `xzFrame`, `yzFrame`, `diagXYFrame`, `diagYZFrame`,
  `diagZXFrame`, `sixSymmetricFrames`
- `orthProj3`, `orthProj3CLM`, `planeProj`, `planeProjCLM`, `planeProj_surjective`,
  `isOpenMap_planeProj`, `norm_planeProj_le`
- `image_convexHull_linearMap`, `image_convexHull_orthProj3`, `image_convexHull_planeProj`
- `convexHullSet`, `mem_convexHullSet_iff_exists_sum`, `convexHullVertices`,
  `mem_convexHullVertices_iff`, `coe_convexHullVertices`, `convexHullVertices_subset`,
  `convexHull_convexHullVertices`, `convexHullVertices_nonempty`,
  `convexHullVertices_subset_frontier`
- `IsSmallestEnclosingSphere`, `sesCenter`, `sesRadius`,
  `isSmallestEnclosingSphere_iff_isCircumcenter`, `isSmallestEnclosingSphere_sesCenter_sesRadius`,
  `existsUnique_smallestEnclosingSphere`, `eq_sesCenter_and_sesRadius_of_isSmallestEnclosingSphere`
- `IsPlaneCoordExtreme`, `lexMaxPoint`, `frameLexKey`, `planeExtremePoints`, `projectedSubset`

## Source correspondence

Read against `main.tex` (`arXiv:2412.10120v1`):

- Section 3 (`\subsection{Preliminary Definitions and Lemmas}`, Definition 1):
  `convexHullSet`, `mem_convexHullSet_iff_exists_sum`.
- Section 3 (`\subsection{Preliminary Definitions and Lemmas}`, Definition 2):
  `convexHullVertices`, `mem_convexHullVertices_iff`, `coe_convexHullVertices`,
  `convexHullVertices_subset`, `convexHull_convexHullVertices`, `convexHullVertices_nonempty`,
  `convexHullVertices_subset_frontier`.
- Section 3 (`\subsection{Preliminary Definitions and Lemmas}`, Lemma 1):
  `image_convexHull_linearMap`, `image_convexHull_orthProj3`, `image_convexHull_planeProj`.
- Section 4 (`\subsection{Proof}`): `IsSmallestEnclosingSphere`, `sesCenter`, `sesRadius`,
  `isSmallestEnclosingSphere_iff_isCircumcenter`, `isSmallestEnclosingSphere_sesCenter_sesRadius`,
  `existsUnique_smallestEnclosingSphere`, `eq_sesCenter_and_sesRadius_of_isSmallestEnclosingSphere`.
- Section 6.1 (`\subsubsection{Problem Definition}`,
  `\subsubsection{Projections and Extreme Points}`):
  `PlaneFrame`, `orthProj3`, `planeProj`, `IsPlaneCoordExtreme`, `lexMaxPoint`, `frameLexKey`,
  `planeExtremePoints`, `projectedSubset`.
- Section 6.2 (`\subsection{Practical Bounds for $K_{min}$ and $K_{max}$}`):
  `xyFrame`, `xzFrame`, `yzFrame`, `diagXYFrame`, `diagYZFrame`, `diagZXFrame`,
  `sixSymmetricFrames`.

## Formalization Notes

`diagXYFrame`, `diagYZFrame`, and `diagZXFrame` represent the diagonal planes `x = y`, `y = z`,
and `z = x` with `45°`-rotated orthonormal in-plane coordinate axes.
-/

public section

open Set
open scoped Topology

namespace Papers.arxiv_2412_10120

/-! ### 1. Orthonormal Plane Frames -/

private lemma inner_euclidean_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma norm_sq_euclidean_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidean_fin3]
  ring

private lemma norm_vec3_eq_one {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_euclidean_fin3]
    simpa using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y, z] : EuclideanSpace ℝ (Fin 3))]

private lemma inner_vec3_eq_zero {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h : x₁ * x₂ + y₁ * y₂ + z₁ * z₂ = 0) :
    inner ℝ (WithLp.toLp 2 ![x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![x₂, y₂, z₂] : EuclideanSpace ℝ (Fin 3)) = 0 := by
  rw [inner_euclidean_fin3]
  simpa using h

private lemma inv_sqrt_two_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- An orthonormal frame `(u, v, n)` in `EuclideanSpace ℝ (Fin 3)` representing an oriented
projection plane spanned by unit vectors `u` and `v` with unit normal `n`. -/
@[ext]
structure PlaneFrame where
  /-- First unit coordinate axis in the projection plane. -/
  u : EuclideanSpace ℝ (Fin 3)
  /-- Second unit coordinate axis in the projection plane. -/
  v : EuclideanSpace ℝ (Fin 3)
  /-- Unit normal vector orthogonal to the projection plane. -/
  n : EuclideanSpace ℝ (Fin 3)
  /-- Unit norm of `u`. -/
  norm_u : ‖u‖ = 1
  /-- Unit norm of `v`. -/
  norm_v : ‖v‖ = 1
  /-- Unit norm of `n`. -/
  norm_n : ‖n‖ = 1
  /-- Orthogonality of `u` and `v`. -/
  inner_uv : inner ℝ u v = 0
  /-- Orthogonality of `u` and `n`. -/
  inner_un : inner ℝ u n = 0
  /-- Orthogonality of `v` and `n`. -/
  inner_vn : inner ℝ v n = 0

attribute [simp] PlaneFrame.norm_u PlaneFrame.norm_v PlaneFrame.norm_n
  PlaneFrame.inner_uv PlaneFrame.inner_un PlaneFrame.inner_vn

namespace PlaneFrame

/-- The first in-plane basis vector `f.u` is nonzero. -/
theorem u_ne_zero (f : PlaneFrame) : f.u ≠ 0 := by
  intro h
  have hn := f.norm_u
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- The second in-plane basis vector `f.v` is nonzero. -/
theorem v_ne_zero (f : PlaneFrame) : f.v ≠ 0 := by
  intro h
  have hn := f.norm_v
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- The normal vector `f.n` is nonzero. -/
theorem n_ne_zero (f : PlaneFrame) : f.n ≠ 0 := by
  intro h
  have hn := f.norm_n
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- Symmetry of orthogonality between `f.v` and `f.u`. -/
@[simp]
theorem inner_vu (f : PlaneFrame) : inner ℝ f.v f.u = 0 := by
  rw [real_inner_comm, f.inner_uv]

/-- Symmetry of orthogonality between `f.n` and `f.u`. -/
@[simp]
theorem inner_nu (f : PlaneFrame) : inner ℝ f.n f.u = 0 := by
  rw [real_inner_comm, f.inner_un]

/-- Symmetry of orthogonality between `f.n` and `f.v`. -/
@[simp]
theorem inner_nv (f : PlaneFrame) : inner ℝ f.n f.v = 0 := by
  rw [real_inner_comm, f.inner_vn]

/-- Self inner product of `f.u` equals `1`. -/
theorem inner_uu (f : PlaneFrame) : inner ℝ f.u f.u = 1 := by
  rw [real_inner_self_eq_norm_sq, f.norm_u, one_pow]

/-- Self inner product of `f.v` equals `1`. -/
theorem inner_vv (f : PlaneFrame) : inner ℝ f.v f.v = 1 := by
  rw [real_inner_self_eq_norm_sq, f.norm_v, one_pow]

/-- Self inner product of `f.n` equals `1`. -/
theorem inner_nn (f : PlaneFrame) : inner ℝ f.n f.n = 1 := by
  rw [real_inner_self_eq_norm_sq, f.norm_n, one_pow]

/-- Orthonormal expansion of any vector `x : EuclideanSpace ℝ (Fin 3)` in the basis
`(f.u, f.v, f.n)`. -/
theorem expand (f : PlaneFrame) (x : EuclideanSpace ℝ (Fin 3)) :
    x = inner ℝ x f.u • f.u + inner ℝ x f.v • f.v + inner ℝ x f.n • f.n := by
  let vec : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![f.u, f.v, f.n]
  have hv : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [vec]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range vec) := by
    simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using
      (basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent hcard).span_eq.ge
  let b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := OrthonormalBasis.mk hv hsp
  have hsum : ∑ i : Fin 3, inner ℝ (b i) x • b i = x := b.sum_repr' x
  have hb : ∀ i : Fin 3, b i = vec i := fun i ↦ congrFun (OrthonormalBasis.coe_mk hv hsp) i
  have hb0 : b 0 = f.u := by rw [hb]; rfl
  have hb1 : b 1 = f.v := by rw [hb]; rfl
  have hb2 : b 2 = f.n := by rw [hb]; rfl
  rw [Fin.sum_univ_three, hb0, hb1, hb2,
    real_inner_comm x f.u, real_inner_comm x f.v, real_inner_comm x f.n] at hsum
  exact hsum.symm

/-- Parseval's identity for an orthonormal plane frame `f`: the squared Euclidean norm of `x`
equals the sum of squares of its coordinates along `f.u`, `f.v`, and `f.n`. -/
theorem norm_sq_eq (f : PlaneFrame) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = inner ℝ x f.u ^ 2 + inner ℝ x f.v ^ 2 + inner ℝ x f.n ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [f.expand x]
  simp only [inner_add_right, inner_smul_right]
  ring

/-- Two points in `EuclideanSpace ℝ (Fin 3)` with identical coordinates along `f.u`, `f.v`, and
`f.n` are equal. -/
theorem coord_injective (f : PlaneFrame) {x y : EuclideanSpace ℝ (Fin 3)}
    (hu : inner ℝ x f.u = inner ℝ y f.u) (hv : inner ℝ x f.v = inner ℝ y f.v)
    (hn : inner ℝ x f.n = inner ℝ y f.n) : x = y := by
  rw [f.expand x, f.expand y, hu, hv, hn]

end PlaneFrame

/-- The orthonormal plane frame parameterized by spherical angles `(θ, φ)` with normal
`n = (sin θ cos φ, sin θ sin φ, cos θ)` and in-plane tangent axes
`u = (cos θ cos φ, cos θ sin φ, -sin θ)` and `v = (-sin φ, cos φ, 0)`. -/
noncomputable def sphericalFrame (θ φ : ℝ) : PlaneFrame where
  u := WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]
  v := WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0]
  n := WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
  norm_u := by
    exact norm_vec3_eq_one <| by
      linear_combination Real.cos θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ
  norm_v := by
    exact norm_vec3_eq_one <| by
      linear_combination Real.sin_sq_add_cos_sq φ
  norm_n := by
    exact norm_vec3_eq_one <| by
      linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ
  inner_uv := by exact inner_vec3_eq_zero (by ring)
  inner_un := by
    exact inner_vec3_eq_zero <| by
      linear_combination Real.cos θ * Real.sin θ * Real.sin_sq_add_cos_sq φ
  inner_vn := by exact inner_vec3_eq_zero (by ring)

/-- Coordinate evaluation of `(sphericalFrame θ φ).u`. -/
@[simp]
theorem sphericalFrame_u_apply (θ φ : ℝ) (i : Fin 3) :
    (sphericalFrame θ φ).u i =
      ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] i := by
  rfl

/-- Coordinate evaluation of `(sphericalFrame θ φ).v`. -/
@[simp]
theorem sphericalFrame_v_apply (θ φ : ℝ) (i : Fin 3) :
    (sphericalFrame θ φ).v i = ![-Real.sin φ, Real.cos φ, 0] i := by
  rfl

/-- Coordinate evaluation of `(sphericalFrame θ φ).n`. -/
@[simp]
theorem sphericalFrame_n_apply (θ φ : ℝ) (i : Fin 3) :
    (sphericalFrame θ φ).n i =
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] i := by
  rfl

/-- Standard `xy`-coordinate plane frame with `u = (1, 0, 0)`, `v = (0, 1, 0)`, and
`n = (0, 0, 1)`. -/
noncomputable def xyFrame : PlaneFrame where
  u := WithLp.toLp 2 ![1, 0, 0]
  v := WithLp.toLp 2 ![0, 1, 0]
  n := WithLp.toLp 2 ![0, 0, 1]
  norm_u := by exact norm_vec3_eq_one (by norm_num)
  norm_v := by exact norm_vec3_eq_one (by norm_num)
  norm_n := by exact norm_vec3_eq_one (by norm_num)
  inner_uv := by exact inner_vec3_eq_zero (by norm_num)
  inner_un := by exact inner_vec3_eq_zero (by norm_num)
  inner_vn := by exact inner_vec3_eq_zero (by norm_num)

/-- Standard `xz`-coordinate plane frame with `u = (1, 0, 0)`, `v = (0, 0, 1)`, and
`n = (0, 1, 0)`. -/
noncomputable def xzFrame : PlaneFrame where
  u := WithLp.toLp 2 ![1, 0, 0]
  v := WithLp.toLp 2 ![0, 0, 1]
  n := WithLp.toLp 2 ![0, 1, 0]
  norm_u := by exact norm_vec3_eq_one (by norm_num)
  norm_v := by exact norm_vec3_eq_one (by norm_num)
  norm_n := by exact norm_vec3_eq_one (by norm_num)
  inner_uv := by exact inner_vec3_eq_zero (by norm_num)
  inner_un := by exact inner_vec3_eq_zero (by norm_num)
  inner_vn := by exact inner_vec3_eq_zero (by norm_num)

/-- Standard `yz`-coordinate plane frame with `u = (0, 1, 0)`, `v = (0, 0, 1)`, and
`n = (1, 0, 0)`. -/
noncomputable def yzFrame : PlaneFrame where
  u := WithLp.toLp 2 ![0, 1, 0]
  v := WithLp.toLp 2 ![0, 0, 1]
  n := WithLp.toLp 2 ![1, 0, 0]
  norm_u := by exact norm_vec3_eq_one (by norm_num)
  norm_v := by exact norm_vec3_eq_one (by norm_num)
  norm_n := by exact norm_vec3_eq_one (by norm_num)
  inner_uv := by exact inner_vec3_eq_zero (by norm_num)
  inner_un := by exact inner_vec3_eq_zero (by norm_num)
  inner_vn := by exact inner_vec3_eq_zero (by norm_num)

/-- Diagonal `x = y` plane frame with `45°`-rotated in-plane axes `u = (1/2, 1/2, 1/√2)`,
`v = (1/2, 1/2, -1/√2)`, and unit normal `n = (1/√2, -1/√2, 0)`. -/
noncomputable def diagXYFrame : PlaneFrame where
  u := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / Real.sqrt 2]
  v := WithLp.toLp 2 ![1 / 2, 1 / 2, -(1 / Real.sqrt 2)]
  n := WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]
  norm_u := by exact norm_vec3_eq_one (by linear_combination inv_sqrt_two_sq)
  norm_v := by exact norm_vec3_eq_one (by linear_combination inv_sqrt_two_sq)
  norm_n := by exact norm_vec3_eq_one (by linear_combination 2 * inv_sqrt_two_sq)
  inner_uv := by exact inner_vec3_eq_zero (by linear_combination -inv_sqrt_two_sq)
  inner_un := by exact inner_vec3_eq_zero (by ring)
  inner_vn := by exact inner_vec3_eq_zero (by ring)

/-- Diagonal `y = z` plane frame with `45°`-rotated in-plane axes `u = (1/√2, 1/2, 1/2)`,
`v = (-1/√2, 1/2, 1/2)`, and unit normal `n = (0, 1/√2, -1/√2)`. -/
noncomputable def diagYZFrame : PlaneFrame where
  u := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / 2, 1 / 2]
  v := WithLp.toLp 2 ![-(1 / Real.sqrt 2), 1 / 2, 1 / 2]
  n := WithLp.toLp 2 ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
  norm_u := by exact norm_vec3_eq_one (by linear_combination inv_sqrt_two_sq)
  norm_v := by exact norm_vec3_eq_one (by linear_combination inv_sqrt_two_sq)
  norm_n := by exact norm_vec3_eq_one (by linear_combination 2 * inv_sqrt_two_sq)
  inner_uv := by exact inner_vec3_eq_zero (by linear_combination -inv_sqrt_two_sq)
  inner_un := by exact inner_vec3_eq_zero (by ring)
  inner_vn := by exact inner_vec3_eq_zero (by ring)

/-- Diagonal `z = x` plane frame with `45°`-rotated in-plane axes `u = (1/2, 1/√2, 1/2)`,
`v = (1/2, -1/√2, 1/2)`, and unit normal `n = (-1/√2, 0, 1/√2)`. -/
noncomputable def diagZXFrame : PlaneFrame where
  u := WithLp.toLp 2 ![1 / 2, 1 / Real.sqrt 2, 1 / 2]
  v := WithLp.toLp 2 ![1 / 2, -(1 / Real.sqrt 2), 1 / 2]
  n := WithLp.toLp 2 ![-(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2]
  norm_u := by exact norm_vec3_eq_one (by linear_combination inv_sqrt_two_sq)
  norm_v := by exact norm_vec3_eq_one (by linear_combination inv_sqrt_two_sq)
  norm_n := by exact norm_vec3_eq_one (by linear_combination 2 * inv_sqrt_two_sq)
  inner_uv := by exact inner_vec3_eq_zero (by linear_combination -inv_sqrt_two_sq)
  inner_un := by exact inner_vec3_eq_zero (by ring)
  inner_vn := by exact inner_vec3_eq_zero (by ring)

/-- The canonical six-plane symmetric projection family consisting of the three coordinate planes
(`xy`, `xz`, `yz`) and the three diagonal planes `x = y`, `y = z`, `z = x`
(`diagXY`, `diagYZ`, `diagZX`). -/
noncomputable def sixSymmetricFrames : Fin 6 → PlaneFrame :=
  ![xyFrame, xzFrame, yzFrame, diagXYFrame, diagYZFrame, diagZXFrame]

/-- Coordinate evaluation of `xyFrame.u`. -/
@[simp] theorem xyFrame_u_apply (i : Fin 3) : xyFrame.u i = ![1, 0, 0] i := by rfl
/-- Coordinate evaluation of `xyFrame.v`. -/
@[simp] theorem xyFrame_v_apply (i : Fin 3) : xyFrame.v i = ![0, 1, 0] i := by rfl
/-- Coordinate evaluation of `xyFrame.n`. -/
@[simp] theorem xyFrame_n_apply (i : Fin 3) : xyFrame.n i = ![0, 0, 1] i := by rfl

/-- Coordinate evaluation of `xzFrame.u`. -/
@[simp] theorem xzFrame_u_apply (i : Fin 3) : xzFrame.u i = ![1, 0, 0] i := by rfl
/-- Coordinate evaluation of `xzFrame.v`. -/
@[simp] theorem xzFrame_v_apply (i : Fin 3) : xzFrame.v i = ![0, 0, 1] i := by rfl
/-- Coordinate evaluation of `xzFrame.n`. -/
@[simp] theorem xzFrame_n_apply (i : Fin 3) : xzFrame.n i = ![0, 1, 0] i := by rfl

/-- Coordinate evaluation of `yzFrame.u`. -/
@[simp] theorem yzFrame_u_apply (i : Fin 3) : yzFrame.u i = ![0, 1, 0] i := by rfl
/-- Coordinate evaluation of `yzFrame.v`. -/
@[simp] theorem yzFrame_v_apply (i : Fin 3) : yzFrame.v i = ![0, 0, 1] i := by rfl
/-- Coordinate evaluation of `yzFrame.n`. -/
@[simp] theorem yzFrame_n_apply (i : Fin 3) : yzFrame.n i = ![1, 0, 0] i := by rfl

/-- Coordinate evaluation of `diagXYFrame.u`. -/
@[simp] theorem diagXYFrame_u_apply (i : Fin 3) :
    diagXYFrame.u i = ![1 / 2, 1 / 2, 1 / Real.sqrt 2] i := by rfl
/-- Coordinate evaluation of `diagXYFrame.v`. -/
@[simp] theorem diagXYFrame_v_apply (i : Fin 3) :
    diagXYFrame.v i = ![1 / 2, 1 / 2, -(1 / Real.sqrt 2)] i := by rfl
/-- Coordinate evaluation of `diagXYFrame.n`. -/
@[simp] theorem diagXYFrame_n_apply (i : Fin 3) :
    diagXYFrame.n i = ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0] i := by rfl

/-- Coordinate evaluation of `diagYZFrame.u`. -/
@[simp] theorem diagYZFrame_u_apply (i : Fin 3) :
    diagYZFrame.u i = ![1 / Real.sqrt 2, 1 / 2, 1 / 2] i := by rfl
/-- Coordinate evaluation of `diagYZFrame.v`. -/
@[simp] theorem diagYZFrame_v_apply (i : Fin 3) :
    diagYZFrame.v i = ![-(1 / Real.sqrt 2), 1 / 2, 1 / 2] i := by rfl
/-- Coordinate evaluation of `diagYZFrame.n`. -/
@[simp] theorem diagYZFrame_n_apply (i : Fin 3) :
    diagYZFrame.n i = ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)] i := by rfl

/-- Coordinate evaluation of `diagZXFrame.u`. -/
@[simp] theorem diagZXFrame_u_apply (i : Fin 3) :
    diagZXFrame.u i = ![1 / 2, 1 / Real.sqrt 2, 1 / 2] i := by rfl
/-- Coordinate evaluation of `diagZXFrame.v`. -/
@[simp] theorem diagZXFrame_v_apply (i : Fin 3) :
    diagZXFrame.v i = ![1 / 2, -(1 / Real.sqrt 2), 1 / 2] i := by rfl
/-- Coordinate evaluation of `diagZXFrame.n`. -/
@[simp] theorem diagZXFrame_n_apply (i : Fin 3) :
    diagZXFrame.n i = ![-(1 / Real.sqrt 2), 0, 1 / Real.sqrt 2] i := by rfl

/-- Evaluation of `sixSymmetricFrames` at any index `k : Fin 6`. -/
@[simp]
theorem sixSymmetricFrames_apply (k : Fin 6) :
    sixSymmetricFrames k =
      ![xyFrame, xzFrame, yzFrame, diagXYFrame, diagYZFrame, diagZXFrame] k := by
  rfl

/-! ### 2. Orthogonal Projections and Convexity Preservation -/

/-- Orthogonal projection in `EuclideanSpace ℝ (Fin 3)` onto the plane through the origin with
normal `n`, sending `p ↦ p - inner ℝ p n • n`. -/
noncomputable def orthProj3 (n : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun p := p - inner ℝ p n • n
  map_add' p q := by
    rw [inner_add_left, add_smul]
    abel
  map_smul' c p := by
    simp [inner_smul_left, mul_smul, smul_sub]

/-- Continuous linear map version of `orthProj3`. -/
noncomputable def orthProj3CLM (n : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (orthProj3 n).toContinuousLinearMap

/-- Orthogonal projection of `EuclideanSpace ℝ (Fin 3)` onto `EuclideanSpace ℝ (Fin 2)` in the
orthonormal coordinates `(f.u, f.v)` of a plane frame `f`. -/
noncomputable def planeProj (f : PlaneFrame) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![inner ℝ p f.u, inner ℝ p f.v]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [inner_add_left]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp [inner_smul_left]

/-- Continuous linear map version of `planeProj`. -/
noncomputable def planeProjCLM (f : PlaneFrame) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (planeProj f).toContinuousLinearMap

/-- Explicit formula for `orthProj3 n p`. -/
@[simp, grind =]
theorem orthProj3_apply (n p : EuclideanSpace ℝ (Fin 3)) :
    orthProj3 n p = p - inner ℝ p n • n := by
  rfl

/-- Application of `orthProj3CLM` agrees with `orthProj3`. -/
@[simp]
theorem orthProj3CLM_apply (n p : EuclideanSpace ℝ (Fin 3)) :
    orthProj3CLM n p = orthProj3 n p := by
  rfl

/-- Explicit coordinate formula for `planeProj f p`. -/
theorem planeProj_apply (f : PlaneFrame) (p : EuclideanSpace ℝ (Fin 3)) :
    planeProj f p = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![inner ℝ p f.u, inner ℝ p f.v] :=
  by rfl

/-- Application of `planeProjCLM` agrees with `planeProj`. -/
@[simp]
theorem planeProjCLM_apply (f : PlaneFrame) (p : EuclideanSpace ℝ (Fin 3)) :
    planeProjCLM f p = planeProj f p := by rfl

/-- Zeroth coordinate of `planeProj f p` is `inner ℝ p f.u`. -/
@[simp, grind =]
theorem planeProj_zero_coord (f : PlaneFrame) (p : EuclideanSpace ℝ (Fin 3)) :
    planeProj f p 0 = inner ℝ p f.u := by rfl

/-- First coordinate of `planeProj f p` is `inner ℝ p f.v`. -/
@[simp, grind =]
theorem planeProj_one_coord (f : PlaneFrame) (p : EuclideanSpace ℝ (Fin 3)) :
    planeProj f p 1 = inner ℝ p f.v := by rfl

/-- Expansion of `orthProj3 f.n p` in the in-plane basis `(f.u, f.v)`. -/
theorem orthProj3_frame_eq (f : PlaneFrame) (p : EuclideanSpace ℝ (Fin 3)) :
    orthProj3 f.n p = inner ℝ p f.u • f.u + inner ℝ p f.v • f.v := by
  rw [orthProj3_apply]
  conv_lhs => lhs; rw [f.expand p]
  abel

/-- The 2D plane projection `planeProj f` is surjective onto `EuclideanSpace ℝ (Fin 2)`. -/
theorem planeProj_surjective (f : PlaneFrame) : Function.Surjective (planeProj f) := by
  intro y
  refine ⟨y 0 • f.u + y 1 • f.v, ?_⟩
  ext i
  fin_cases i <;> simp

/-- The 2D plane projection `planeProj f` is an open map. -/
theorem isOpenMap_planeProj (f : PlaneFrame) : IsOpenMap (planeProj f) :=
  (planeProjCLM f).isOpenMap (planeProj_surjective f)

/-- The continuous linear map `planeProjCLM f` is an open map. -/
theorem isOpenMap_planeProjCLM (f : PlaneFrame) : IsOpenMap (planeProjCLM f) :=
  isOpenMap_planeProj f

/-- Orthogonal projection onto a plane frame does not increase Euclidean norm. -/
theorem norm_planeProj_le (f : PlaneFrame) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖planeProj f p‖ ≤ ‖p‖ := by
  have hsq : ‖planeProj f p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, f.norm_sq_eq p,
      planeProj_zero_coord, planeProj_one_coord]
    linarith [sq_nonneg (inner ℝ p f.n)]
  nlinarith [norm_nonneg (planeProj f p), norm_nonneg p]

/-- Any real linear map commutes with the real convex hull operation. -/
theorem image_convexHull_linearMap {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F) (S : Set E) :
    L '' convexHull ℝ S = convexHull ℝ (L '' S) :=
  L.image_convexHull S

/-- Orthogonal projection `orthProj3 n` commutes with the real convex hull in `ℝ³`. -/
theorem image_convexHull_orthProj3 (n : EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    orthProj3 n '' convexHull ℝ S = convexHull ℝ (orthProj3 n '' S) :=
  (orthProj3 n).image_convexHull S

/-- Orthogonal 2D plane projection `planeProj f` commutes with the real convex hull. -/
theorem image_convexHull_planeProj (f : PlaneFrame) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    planeProj f '' convexHull ℝ S = convexHull ℝ (planeProj f '' S) :=
  (planeProj f).image_convexHull S

/-! ### 3. Convex Hull, Extreme Vertices, and Smallest Enclosing Sphere -/

/-- The real convex hull of a finite point set `P` in `EuclideanSpace ℝ (Fin 3)`. -/
def convexHullSet (P : Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))

/-- Definitional unfolding of `convexHullSet`. -/
theorem convexHullSet_def (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    convexHullSet P = convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) := by
  rfl

/-- Membership in `convexHullSet P` characterized by finite nonnegative convex combinations. -/
theorem mem_convexHullSet_iff_exists_sum (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ convexHullSet P ↔
      ∃ w : EuclideanSpace ℝ (Fin 3) → ℝ,
        (∀ y ∈ P, 0 ≤ w y) ∧ ∑ y ∈ P, w y = 1 ∧ ∑ y ∈ P, w y • y = x :=
  P.mem_convexHull'

/-- The finset $P_{ch}$ of vertices of the convex hull of `P`, defined as the points of `P` that
are extreme points of `convexHullSet P`. -/
noncomputable def convexHullVertices (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact P.filter (· ∈ (convexHullSet P).extremePoints ℝ)

/-- Membership criterion for `convexHullVertices P`. -/
@[simp, grind =]
theorem mem_convexHullVertices_iff (P : Finset (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ convexHullVertices P ↔ x ∈ P ∧ x ∈ (convexHullSet P).extremePoints ℝ := by
  classical
  unfold convexHullVertices
  exact Finset.mem_filter

/-- As a subset of `EuclideanSpace ℝ (Fin 3)`, `convexHullVertices P` coincides with the set of
extreme points of `convexHullSet P`. -/
theorem coe_convexHullVertices (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))) =
      (convexHullSet P).extremePoints ℝ := by
  ext x
  simp only [Finset.mem_coe, mem_convexHullVertices_iff]
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨extremePoints_convexHull_subset hx, hx⟩⟩

/-- Every convex hull vertex belongs to the original point set `P`. -/
theorem convexHullVertices_subset (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    convexHullVertices P ⊆ P := by
  intro x hx
  exact (mem_convexHullVertices_iff P x).1 hx |>.1

/-- The convex hull of the vertex set `convexHullVertices P` equals `convexHullSet P`. -/
theorem convexHull_convexHullVertices (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    convexHull ℝ (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))) = convexHullSet P := by
  rw [coe_convexHullVertices]
  exact (P.finite_toSet.isCompact.convexHull).convexHull_extremePoints (convex_convexHull ℝ _)

/-- Every nonempty finite point set `P` has at least one convex hull vertex. -/
theorem convexHullVertices_nonempty {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : P.Nonempty) :
    (convexHullVertices P).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  obtain ⟨x, hx⟩ := hP
  have hx_hull : x ∈ convexHullSet P := subset_convexHull ℝ _ hx
  rw [← convexHull_convexHullVertices P, h, Finset.coe_empty, convexHull_empty] at hx_hull
  exact hx_hull

/-- Every convex hull vertex lies on the topological frontier of `convexHullSet P`. -/
theorem convexHullVertices_subset_frontier (P : Finset (EuclideanSpace ℝ (Fin 3))) :
    (convexHullVertices P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier (convexHullSet P) := by
  rw [coe_convexHullVertices]
  intro x hx
  exact ⟨subset_closure hx.1, Set.disjoint_right.mp (disjoint_interior_extremePoints _) hx⟩

/-- A closed ball of center `c` and radius `r ≥ 0` is a Smallest Enclosing Sphere (SES) of `S`
if it contains `S` and no closed ball of strictly smaller radius `r' ≥ 0` contains `S`. -/
def IsSmallestEnclosingSphere (S : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ x ∈ S, dist x c ≤ r) ∧
    ∀ c' : EuclideanSpace ℝ (Fin 3), ∀ r' : ℝ, 0 ≤ r' → (∀ x ∈ S, dist x c' ≤ r') → r ≤ r'

/-- Definitional unfolding of `IsSmallestEnclosingSphere`. -/
theorem isSmallestEnclosingSphere_def (S : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsSmallestEnclosingSphere S c r =
      (0 ≤ r ∧ (∀ x ∈ S, dist x c ≤ r) ∧
        ∀ c' : EuclideanSpace ℝ (Fin 3), ∀ r' : ℝ,
          0 ≤ r' → (∀ x ∈ S, dist x c' ≤ r') → r ≤ r') := by
  rfl

/-- The unique center of the Smallest Enclosing Sphere of a nonempty finite point set `P`. -/
noncomputable def sesCenter (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    EuclideanSpace ℝ (Fin 3) :=
  Metric.circumcenter hP P.finite_toSet.isBounded

/-- The unique radius of the Smallest Enclosing Sphere of a nonempty finite point set `P`. -/
noncomputable def sesRadius (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) : ℝ :=
  Metric.circumradius (P : Set (EuclideanSpace ℝ (Fin 3))) (sesCenter P hP)

/-- Equivalence between `IsSmallestEnclosingSphere S c r` and `Metric.IsCircumcenter S c` with
`r = Metric.circumradius S c` for any nonempty bounded set `S`. -/
theorem isSmallestEnclosingSphere_iff_isCircumcenter
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S.Nonempty) (hbdd : Bornology.IsBounded S)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsSmallestEnclosingSphere S c r ↔
      Metric.IsCircumcenter S c ∧ r = Metric.circumradius S c := by
  refine ⟨fun ⟨_, hdist, hmin⟩ ↦ ?_, fun ⟨hc, hr⟩ ↦ ?_⟩
  · have hle : Metric.circumradius S c ≤ r :=
      Metric.circumradius_le hS fun x hx ↦ by rw [dist_comm]; exact hdist x hx
    have hge : r ≤ Metric.circumradius S c :=
      hmin c (Metric.circumradius S c) (Metric.circumradius_nonneg S c) fun x hx ↦ by
        rw [dist_comm]; exact Metric.dist_le_circumradius hbdd hx c
    have hreq : r = Metric.circumradius S c := le_antisymm hge hle
    refine ⟨Metric.isCircumcenter_iff.2 fun c' ↦ ?_, hreq⟩
    rw [← hreq]
    exact hmin c' (Metric.circumradius S c') (Metric.circumradius_nonneg S c') fun x hx ↦ by
      rw [dist_comm]; exact Metric.dist_le_circumradius hbdd hx c'
  · subst hr
    refine ⟨Metric.circumradius_nonneg S c,
      fun x hx ↦ by rw [dist_comm]; exact Metric.dist_le_circumradius hbdd hx c,
      fun c' r' _ hdist' ↦ ?_⟩
    exact (Metric.isCircumcenter_iff.1 hc c').trans
      (Metric.circumradius_le hS fun x hx ↦ by rw [dist_comm]; exact hdist' x hx)

/-- `(sesCenter P hP, sesRadius P hP)` is a Smallest Enclosing Sphere of `P`. -/
theorem isSmallestEnclosingSphere_sesCenter_sesRadius
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) :
    IsSmallestEnclosingSphere (P : Set (EuclideanSpace ℝ (Fin 3)))
      (sesCenter P hP) (sesRadius P hP) := by
  rw [isSmallestEnclosingSphere_iff_isCircumcenter hP P.finite_toSet.isBounded]
  exact ⟨Metric.isCircumcenter_circumcenter hP P.finite_toSet.isBounded, rfl⟩

/-- Every nonempty bounded subset of `EuclideanSpace ℝ (Fin 3)` admits a unique Smallest
Enclosing Sphere `(c, r)`. -/
theorem existsUnique_smallestEnclosingSphere
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    ∃! p : EuclideanSpace ℝ (Fin 3) × ℝ, IsSmallestEnclosingSphere S p.1 p.2 := by
  refine ⟨(Metric.circumcenter hS hbdd, Metric.circumradius S (Metric.circumcenter hS hbdd)),
    ?_, ?_⟩
  · dsimp only
    rw [isSmallestEnclosingSphere_iff_isCircumcenter hS hbdd]
    exact ⟨Metric.isCircumcenter_circumcenter hS hbdd, rfl⟩
  · rintro ⟨c, r⟩ hcr
    dsimp only at hcr ⊢
    rw [isSmallestEnclosingSphere_iff_isCircumcenter hS hbdd] at hcr
    obtain ⟨hc, rfl⟩ := hcr
    have hceq : c = Metric.circumcenter hS hbdd :=
      Metric.eq_circumcenter_of_isCircumcenter hS hbdd hc
    refine Prod.ext hceq ?_
    dsimp only
    rw [hceq]

/-- Any Smallest Enclosing Sphere `(c, r)` of `P` has `c = sesCenter P hP` and
`r = sesRadius P hP`. -/
theorem eq_sesCenter_and_sesRadius_of_isSmallestEnclosingSphere
    {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : P.Nonempty)
    {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (h : IsSmallestEnclosingSphere (P : Set (EuclideanSpace ℝ (Fin 3))) c r) :
    c = sesCenter P hP ∧ r = sesRadius P hP := by
  rw [isSmallestEnclosingSphere_iff_isCircumcenter hP P.finite_toSet.isBounded] at h
  obtain ⟨hc, rfl⟩ := h
  have hceq : c = sesCenter P hP :=
    Metric.eq_circumcenter_of_isCircumcenter hP P.finite_toSet.isBounded hc
  exact ⟨hceq, by rw [sesRadius, ← hceq]⟩

/-! ### 4. Extreme-Point Selection and Projected Subset -/

/-- A point `p ∈ P` is a raw coordinate extremum along plane frame `f` if it maximizes or
minimizes the `f.u`-coordinate or `f.v`-coordinate among all points of `P`. -/
def IsPlaneCoordExtreme (P : Finset (EuclideanSpace ℝ (Fin 3))) (f : PlaneFrame)
    (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  p ∈ P ∧
    ((∀ q ∈ P, inner ℝ q f.u ≤ inner ℝ p f.u) ∨
     (∀ q ∈ P, inner ℝ p f.u ≤ inner ℝ q f.u) ∨
     (∀ q ∈ P, inner ℝ q f.v ≤ inner ℝ p f.v) ∨
     (∀ q ∈ P, inner ℝ p f.v ≤ inner ℝ q f.v))

/-- Definitional unfolding of `IsPlaneCoordExtreme`. -/
theorem isPlaneCoordExtreme_def (P : Finset (EuclideanSpace ℝ (Fin 3))) (f : PlaneFrame)
    (p : EuclideanSpace ℝ (Fin 3)) :
    IsPlaneCoordExtreme P f p =
      (p ∈ P ∧
        ((∀ q ∈ P, inner ℝ q f.u ≤ inner ℝ p f.u) ∨
         (∀ q ∈ P, inner ℝ p f.u ≤ inner ℝ q f.u) ∨
         (∀ q ∈ P, inner ℝ q f.v ≤ inner ℝ p f.v) ∨
         (∀ q ∈ P, inner ℝ p f.v ≤ inner ℝ q f.v))) := by rfl

/-- A deterministic maximizer of a lexicographic key `φ : EuclideanSpace ℝ (Fin 3) → ℝ ×ₗ ℝ ×ₗ ℝ`
over a nonempty finite set `P`. -/
noncomputable def lexMaxPoint (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ ×ₗ ℝ ×ₗ ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (P.exists_max_image φ hP).choose

/-- `lexMaxPoint P hP φ` belongs to `P`. -/
@[simp]
theorem lexMaxPoint_mem (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ ×ₗ ℝ ×ₗ ℝ) :
    lexMaxPoint P hP φ ∈ P :=
  (P.exists_max_image φ hP).choose_spec.1

/-- `lexMaxPoint P hP φ` maximizes `φ` over `P`. -/
theorem lexMaxPoint_le (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ ×ₗ ℝ ×ₗ ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ P) :
    φ q ≤ φ (lexMaxPoint P hP φ) :=
  (P.exists_max_image φ hP).choose_spec.2 q hq

/-- If `φ` is injective and `p ∈ P` attains the maximum of `φ` on `P`, then
`lexMaxPoint P hP φ = p`. -/
theorem lexMaxPoint_eq_of_injective_le {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : P.Nonempty)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ ×ₗ ℝ ×ₗ ℝ} (hφ : Function.Injective φ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ P) (hmax : ∀ q ∈ P, φ q ≤ φ p) :
    lexMaxPoint P hP φ = p := by
  apply hφ
  exact le_antisymm (hmax _ (lexMaxPoint_mem P hP φ)) (lexMaxPoint_le P hP φ hp)

/-- If `p ∈ P` strictly maximizes the primary coordinate `(ofLex (φ ·)).1` over all other
points of `P`, then `lexMaxPoint P hP φ = p`. -/
theorem lexMaxPoint_eq_of_strict_fst {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : P.Nonempty)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ ×ₗ ℝ ×ₗ ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ P)
    (hstrict : ∀ q ∈ P, q ≠ p → (ofLex (φ q)).1 < (ofLex (φ p)).1) :
    lexMaxPoint P hP φ = p := by
  by_contra hne
  have hlt : (ofLex (φ (lexMaxPoint P hP φ))).1 < (ofLex (φ p)).1 :=
    hstrict _ (lexMaxPoint_mem P hP φ) hne
  have hlex : φ (lexMaxPoint P hP φ) < φ p :=
    Prod.Lex.lt_iff.mpr (Or.inl hlt)
  exact not_lt_of_ge (lexMaxPoint_le P hP φ hp) hlex

/-- Lexicographic 3D frame key `(inner ℝ p u, inner ℝ p v, inner ℝ p n)` in `ℝ ×ₗ ℝ ×ₗ ℝ`. -/
noncomputable def frameLexKey (u v n p : EuclideanSpace ℝ (Fin 3)) : ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (inner ℝ p u, toLex (inner ℝ p v, inner ℝ p n))

/-- Definitional unfolding of `frameLexKey`. -/
theorem frameLexKey_def (u v n p : EuclideanSpace ℝ (Fin 3)) :
    frameLexKey u v n p = toLex (inner ℝ p u, toLex (inner ℝ p v, inner ℝ p n)) := by
  rfl

/-- Primary coordinate of `frameLexKey u v n p` is `inner ℝ p u`. -/
@[simp]
theorem ofLex_frameLexKey_fst (u v n p : EuclideanSpace ℝ (Fin 3)) :
    (ofLex (frameLexKey u v n p)).1 = inner ℝ p u := by
  rfl

/-- For any orthonormal plane frame `f`, `frameLexKey f.u f.v f.n` is injective on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem frameLexKey_injective (f : PlaneFrame) :
    Function.Injective (frameLexKey f.u f.v f.n) := by
  intro x y h
  have h1 : inner ℝ x f.u = inner ℝ y f.u := congrArg (fun z ↦ (ofLex z).1) h
  have h23 : toLex (inner ℝ x f.v, inner ℝ x f.n) = toLex (inner ℝ y f.v, inner ℝ y f.n) :=
    congrArg (fun z ↦ (ofLex z).2) h
  have h2 : inner ℝ x f.v = inner ℝ y f.v := congrArg (fun z ↦ (ofLex z).1) h23
  have h3 : inner ℝ x f.n = inner ℝ y f.n := congrArg (fun z ↦ (ofLex z).2) h23
  exact f.coord_injective h1 h2 h3

/-- Any orthonormal triple `(u, v, n)` induces an injective lexicographic key
`frameLexKey u v n`. -/
theorem frameLexKey_injective_of_orthonormal {u v n : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : ‖n‖ = 1)
    (huv : inner ℝ u v = 0) (hun : inner ℝ u n = 0) (hvn : inner ℝ v n = 0) :
    Function.Injective (frameLexKey u v n) :=
  frameLexKey_injective ⟨u, v, n, hu, hv, hn, huv, hun, hvn⟩

/-- The finset of up to four extreme points of `P` selected by lexicographic maximization along
`(±u, ±v, ±n)` and `(±v, ±u, ±n)` for plane frame `f`. -/
noncomputable def planeExtremePoints (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (f : PlaneFrame) : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact {
    lexMaxPoint P hP (frameLexKey f.u f.v f.n),
    lexMaxPoint P hP (frameLexKey (-f.u) (-f.v) (-f.n)),
    lexMaxPoint P hP (frameLexKey f.v f.u f.n),
    lexMaxPoint P hP (frameLexKey (-f.v) (-f.u) (-f.n))
  }

/-- Membership characterization for `planeExtremePoints P hP f`. -/
theorem mem_planeExtremePoints (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (f : PlaneFrame) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ planeExtremePoints P hP f ↔
      p = lexMaxPoint P hP (frameLexKey f.u f.v f.n) ∨
      p = lexMaxPoint P hP (frameLexKey (-f.u) (-f.v) (-f.n)) ∨
      p = lexMaxPoint P hP (frameLexKey f.v f.u f.n) ∨
      p = lexMaxPoint P hP (frameLexKey (-f.v) (-f.u) (-f.n)) := by
  classical
  unfold planeExtremePoints
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- All selected extreme points for plane frame `f` belong to `P`. -/
theorem planeExtremePoints_subset (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (f : PlaneFrame) :
    planeExtremePoints P hP f ⊆ P := by
  intro p hp
  rw [mem_planeExtremePoints] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact lexMaxPoint_mem P hP _

/-- Every plane frame extracts at least one extreme point from a nonempty point set `P`. -/
theorem planeExtremePoints_nonempty (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (f : PlaneFrame) :
    (planeExtremePoints P hP f).Nonempty := by
  refine ⟨lexMaxPoint P hP (frameLexKey f.u f.v f.n), ?_⟩
  rw [mem_planeExtremePoints]
  exact Or.inl rfl

/-- Each plane frame contributes at most `4` points to `planeExtremePoints P hP f`. -/
theorem card_planeExtremePoints_le (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (f : PlaneFrame) :
    (planeExtremePoints P hP f).card ≤ 4 := by
  classical
  unfold planeExtremePoints
  have h1 := Finset.card_insert_le
    (lexMaxPoint P hP (frameLexKey f.u f.v f.n))
    ({lexMaxPoint P hP (frameLexKey (-f.u) (-f.v) (-f.n)),
      lexMaxPoint P hP (frameLexKey f.v f.u f.n),
      lexMaxPoint P hP (frameLexKey (-f.v) (-f.u) (-f.n))} :
        Finset (EuclideanSpace ℝ (Fin 3)))
  have h2 := Finset.card_insert_le
    (lexMaxPoint P hP (frameLexKey (-f.u) (-f.v) (-f.n)))
    ({lexMaxPoint P hP (frameLexKey f.v f.u f.n),
      lexMaxPoint P hP (frameLexKey (-f.v) (-f.u) (-f.n))} :
        Finset (EuclideanSpace ℝ (Fin 3)))
  have h3 := Finset.card_insert_le
    (lexMaxPoint P hP (frameLexKey f.v f.u f.n))
    ({lexMaxPoint P hP (frameLexKey (-f.v) (-f.u) (-f.n))} :
        Finset (EuclideanSpace ℝ (Fin 3)))
  rw [Finset.card_singleton] at h3
  omega

/-- Every point selected in `planeExtremePoints P hP f` is a raw coordinate extremum along `f.u`
or `f.v` in `P`. -/
theorem isPlaneCoordExtreme_of_mem_planeExtremePoints
    (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty) (f : PlaneFrame)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ planeExtremePoints P hP f) :
    IsPlaneCoordExtreme P f p := by
  refine ⟨planeExtremePoints_subset P hP f hp, ?_⟩
  rw [mem_planeExtremePoints] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · left
    intro q hq
    exact Prod.Lex.monotone_fst _ _ (lexMaxPoint_le P hP (frameLexKey f.u f.v f.n) hq)
  · right; left
    intro q hq
    have hle := Prod.Lex.monotone_fst _ _
      (lexMaxPoint_le P hP (frameLexKey (-f.u) (-f.v) (-f.n)) hq)
    simp only [ofLex_frameLexKey_fst, inner_neg_right, neg_le_neg_iff] at hle
    exact hle
  · right; right; left
    intro q hq
    exact Prod.Lex.monotone_fst _ _ (lexMaxPoint_le P hP (frameLexKey f.v f.u f.n) hq)
  · right; right; right
    intro q hq
    have hle := Prod.Lex.monotone_fst _ _
      (lexMaxPoint_le P hP (frameLexKey (-f.v) (-f.u) (-f.n)) hq)
    simp only [ofLex_frameLexKey_fst, inner_neg_right, neg_le_neg_iff] at hle
    exact hle

/-- The reduced subset $P_s = \bigcup_{k=1}^K P_{\mathrm{ext}, k}$ of extreme points extracted
across a family `F : Fin K → PlaneFrame` of `K` projection planes. -/
noncomputable def projectedSubset (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Finset.univ.biUnion (fun k ↦ planeExtremePoints P hP (F k))

/-- Membership characterization for `projectedSubset P hP K F`. -/
theorem mem_projectedSubset (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ projectedSubset P hP K F ↔ ∃ k : Fin K, p ∈ planeExtremePoints P hP (F k) := by
  simp [projectedSubset]

/-- The projected subset $P_s$ is always a subset of `P`. -/
theorem projectedSubset_subset (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame) :
    projectedSubset P hP K F ⊆ P :=
  Finset.biUnion_subset.mpr fun k _ ↦ planeExtremePoints_subset P hP (F k)

/-- The cardinality of $P_s$ is at most $4 K$. -/
theorem card_projectedSubset_le (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    (K : ℕ) (F : Fin K → PlaneFrame) :
    (projectedSubset P hP K F).card ≤ 4 * K := by
  calc
    (projectedSubset P hP K F).card
      ≤ ∑ k : Fin K, (planeExtremePoints P hP (F k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin K, 4 := Finset.sum_le_sum fun k _ ↦ card_planeExtremePoints_le P hP (F k)
    _ = 4 * K := by simp [Nat.mul_comm]

/-- Whenever `0 < K`, the projected subset $P_s$ is nonempty. -/
theorem projectedSubset_nonempty (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : P.Nonempty)
    {K : ℕ} (hK : 0 < K) (F : Fin K → PlaneFrame) :
    (projectedSubset P hP K F).Nonempty := by
  obtain ⟨p, hp⟩ := planeExtremePoints_nonempty P hP (F ⟨0, hK⟩)
  exact ⟨p, (mem_projectedSubset P hP K F p).2 ⟨⟨0, hK⟩, hp⟩⟩

end Papers.arxiv_2412_10120
