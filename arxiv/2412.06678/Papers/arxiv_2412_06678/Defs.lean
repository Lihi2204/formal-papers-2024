module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salah Eddargani, Carla Manni, Hendrik
   Speleers, "Quadrature rules for splines of high smoothness on uniformly refined triangles",
   arXiv:2412.06678, https://arxiv.org/abs/2412.06678, DOI: https://doi.org/10.1090/mcom/4058.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.TriangleSymmetry
public import PaperLib.NumericalAnalysis.SimplexSpline.MacroElement
public import PaperLib.NumericalAnalysis.SimplexSpline.Smoothness
public import PaperLib.NumericalAnalysis.SimplexSpline.Volumetric

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Preliminaries: Barycentric Coordinates, Macro-Element Spline Spaces, and Normalized Splines

This module formalizes Section 2 of Eddargani, Manni, and Speleers,
*Quadrature rules for splines of high smoothness on uniformly refined triangles*
(`arXiv:2412.06678`):

1. **Affine barycentric coordinates on a planar triangle**:
   `baryCoord`, vertex Kronecker values, partition of unity, affine point reconstruction,
   $\mathfrak{S}_3$-equivariance under `Quadrature.triPermEquiv`, and closed/open simplex
   characterizations.
2. **Bivariate polynomials and Bernstein basis on a triangle**:
   `polyOnTriangle`, `polyOnTriangleEquiv`, exact dimension $\binom{d+2}{2}$, Bernstein index
   triples `bernsteinTriples`, Bernstein basis functions `bernsteinFun` and `bernsteinOnTriangle`,
   linear independence, spanning, and exact integral $|T| / \binom{d+2}{2}$.
3. **General $C^\rho$ spline spaces $\mathbb{S}^\rho_d(\Delta)$ on planar triangle splits**:
   finite-closed-cover $C^\rho$ gluing via `HasFTaylorSeriesUpToOn`, vanishing of iterated Fréchet
   derivatives of smoothing cofactors along lines, `splineSpace`, zero-extension bridge
   `extendZeroLinear`, density uniqueness from open micro-triangles, and quadrature exactness
   transfer on `splineFunSet`.
4. **Normalized bivariate simplex splines**:
   volumetric normalization `normVolSimplexSpline`, recurrence normalization `normAreaSpline`,
   degree-$0$ indicator formula, Micchelli recurrence, directional derivative formula, knot
   insertion, and global polynomiality on convex off-knotline domains.

## Main declarations

- `Papers.arxiv_2412_06678.baryCoord`, `Papers.arxiv_2412_06678.polyOnTriangle`,
  `Papers.arxiv_2412_06678.finrank_polyOnTriangle`,
  `Papers.arxiv_2412_06678.bernsteinTriples`, `Papers.arxiv_2412_06678.bernsteinOnTriangle`,
  `Papers.arxiv_2412_06678.bernsteinBasisOnTriangle`.
- `Papers.arxiv_2412_06678.contDiffOn_of_piecewise_closed`,
  `Papers.arxiv_2412_06678.iteratedFDeriv_mul_affineToMvPoly_pow_eq_zero`,
  `Papers.arxiv_2412_06678.splineSpace`, `Papers.arxiv_2412_06678.splineFunSet`,
  `Papers.arxiv_2412_06678.extendZeroLinear`.
- `Papers.arxiv_2412_06678.normVolSimplexSpline`,
  `Papers.arxiv_2412_06678.normAreaSpline`,
  `Papers.arxiv_2412_06678.normAreaSpline_eq_polyEval2_on_convex_off_knotlines`.

## Source correspondence

- `EMS_MCOM_final.tex`, Section 2 (`\label{sec:prelim}`,
  lines 195--479) and equation `\label{eq:normalized-simplex}` (line 222), together with
  Bernstein polynomial properties used in `\label{eq:Bernstein}` (line 515).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_06678

open Finset MeasureTheory Set WithLp
open scoped Topology

/-! ### 1. Affine Barycentric Coordinates on a Planar Triangle -/

section Barycentric

/-- Affine functional `x ↦ SimplexSpline.signedArea u v x` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def signedAreaAffine (u v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun := SimplexSpline.signedArea u v
  linear :=
    { toFun := fun z ↦ ((v 0 - u 0) * z 1 - (v 1 - u 1) * z 0) / 2
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' _ _ := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp only [vadd_eq_add, SimplexSpline.signedArea_def, PiLp.add_apply]; ring

@[simp]
theorem signedAreaAffine_apply (u v x : EuclideanSpace ℝ (Fin 2)) :
    signedAreaAffine u v x = SimplexSpline.signedArea u v x := by rfl

/-- Unsigned area $|T|$ of a planar triangle `T`. -/
noncomputable def triAreaOf (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2)

theorem triAreaOf_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    triAreaOf T = SimplexSpline.triArea (T.points 0) (T.points 1) (T.points 2) := by rfl

/-- Every non-degenerate planar triangle `T` has strictly positive area `triAreaOf T > 0`. -/
theorem triAreaOf_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : 0 < triAreaOf T :=
  Quadrature.triArea_pos T

/-- Signed area of `T` is non-zero for every non-degenerate planar triangle `T`. -/
theorem signedArea_points_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) ≠ 0 :=
  (SimplexSpline.triArea_pos_iff _ _ _).mp (triAreaOf_pos T)

/-- The `i`-th barycentric coordinate affine functional
$\alpha_i \colon \mathbb{R}^2 \to \mathbb{R}$ with respect to a planar triangle `T`. -/
noncomputable def baryCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  let D := SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2)
  match i with
  | 0 => D⁻¹ • signedAreaAffine (T.points 1) (T.points 2)
  | 1 => D⁻¹ • signedAreaAffine (T.points 2) (T.points 0)
  | 2 => D⁻¹ • signedAreaAffine (T.points 0) (T.points 1)

theorem baryCoord_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    baryCoord T i =
      let D := SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2)
      match i with
      | 0 => D⁻¹ • signedAreaAffine (T.points 1) (T.points 2)
      | 1 => D⁻¹ • signedAreaAffine (T.points 2) (T.points 0)
      | 2 => D⁻¹ • signedAreaAffine (T.points 0) (T.points 1) := by rfl

/-- Explicit signed-area quotient formula for `baryCoord T 0`. -/
theorem baryCoord_apply_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    baryCoord T 0 x =
      SimplexSpline.signedArea x (T.points 1) (T.points 2) /
        SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) := by
  change (SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2))⁻¹ *
    signedAreaAffine (T.points 1) (T.points 2) x = _
  rw [signedAreaAffine_apply, SimplexSpline.signedArea_cycle x (T.points 1) (T.points 2),
    div_eq_inv_mul]

/-- Explicit signed-area quotient formula for `baryCoord T 1`. -/
theorem baryCoord_apply_one (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    baryCoord T 1 x =
      SimplexSpline.signedArea (T.points 0) x (T.points 2) /
        SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) := by
  change (SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2))⁻¹ *
    signedAreaAffine (T.points 2) (T.points 0) x = _
  rw [signedAreaAffine_apply, SimplexSpline.signedArea_cycle (T.points 2) (T.points 0) x,
    div_eq_inv_mul]

/-- Explicit signed-area quotient formula for `baryCoord T 2`. -/
theorem baryCoord_apply_two (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    baryCoord T 2 x =
      SimplexSpline.signedArea (T.points 0) (T.points 1) x /
        SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2) := by
  change (SimplexSpline.signedArea (T.points 0) (T.points 1) (T.points 2))⁻¹ *
    signedAreaAffine (T.points 0) (T.points 1) x = _
  rw [signedAreaAffine_apply, div_eq_inv_mul]

/-- Kronecker delta property of `baryCoord T` on the vertices of `T`. -/
@[simp]
theorem baryCoord_points (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j : Fin 3) :
    baryCoord T i (T.points j) = if i = j then 1 else 0 := by
  have hD := signedArea_points_ne_zero T
  fin_cases i <;> fin_cases j <;>
    simp [baryCoord_apply_zero, baryCoord_apply_one, baryCoord_apply_two, hD]

/-- Partition of unity: $\sum_{i=0}^2 \alpha_i(x) = 1$ for every $x \in \mathbb{R}^2$. -/
@[simp]
theorem sum_baryCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, baryCoord T i x = 1 := by
  rw [Fin.sum_univ_three, baryCoord_apply_zero, baryCoord_apply_one, baryCoord_apply_two]
  exact SimplexSpline.sum_signedArea_div (signedArea_points_ne_zero T) x

/-- Affine point reconstruction: $\sum_{i=0}^2 \alpha_i(x)\, p_i = x$ for all $x \in \mathbb{R}^2$.
-/
@[simp]
theorem triPoint_baryCoord (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    Quadrature.triPoint T (fun i ↦ baryCoord T i x) = x := by
  rw [Quadrature.triPoint_def, Fin.sum_univ_three, baryCoord_apply_zero, baryCoord_apply_one,
    baryCoord_apply_two]
  exact (SimplexSpline.sum_signedArea_smul (signedArea_points_ne_zero T) x).symm

/-- Evaluating `baryCoord T i` at `Quadrature.triPoint T α` recovers `α i` whenever `∑ α = 1`. -/
@[simp]
theorem baryCoord_triPoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {α : Fin 3 → ℝ}
    (hα : ∑ j, α j = 1) (i : Fin 3) :
    baryCoord T i (Quadrature.triPoint T α) = α i := by
  have hinj := Quadrature.triPoint_injective T (sum_baryCoord T (Quadrature.triPoint T α)) hα
    (triPoint_baryCoord T (Quadrature.triPoint T α))
  exact congrFun hinj i

/-- At the barycenter `Quadrature.type0Point T`, every barycentric coordinate equals `1 / 3`. -/
@[simp]
theorem baryCoord_type0Point (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    baryCoord T i (Quadrature.type0Point T) = 1 / 3 := by
  rw [Quadrature.type0Point_def]
  exact baryCoord_triPoint T (by norm_num [Fin.sum_univ_three]) i

/-- Every barycentric coordinate functional has non-zero linear part. -/
theorem baryCoord_linear_ne_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 3) :
    (baryCoord T i).linear ≠ 0 := by
  intro h0
  have heq := (baryCoord T i).map_vadd (T.points (i + 1)) (T.points i - T.points (i + 1))
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  simp [h0, vadd_eq_add, sub_add_cancel, baryCoord_points, hne] at heq

/-- $\mathfrak{S}_3$-equivariance of barycentric coordinates under `Quadrature.triPermEquiv`. -/
@[simp]
theorem baryCoord_triPermEquiv (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    baryCoord T i (Quadrature.triPermEquiv T σ x) = baryCoord T (σ.symm i) x := by
  conv_lhs => rw [← triPoint_baryCoord T x]
  rw [Quadrature.triPermEquiv_triPoint T σ (sum_baryCoord T x)]
  exact baryCoord_triPoint T ((Equiv.sum_comp σ.symm (fun j ↦ baryCoord T j x)).trans
    (sum_baryCoord T x)) i

/-- Membership in `T.closedSimplex` holds iff all three barycentric coordinates are non-negative.
-/
theorem mem_closedSimplex_iff_baryCoord_nonneg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ T.closedSimplex ↔ ∀ i : Fin 3, 0 ≤ baryCoord T i x := by
  refine ⟨fun hx i ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨α, hα0, hα1, rfl⟩ := T.mem_closedSimplex_iff.mp hx
    change 0 ≤ baryCoord T i (Quadrature.triPoint T α)
    rw [baryCoord_triPoint T hα1 i]
    exact hα0 i
  · rw [← triPoint_baryCoord T x]
    exact Quadrature.triPoint_mem_closedSimplex T h0 (sum_baryCoord T x)

/-- Membership in `T.openSimplex` holds iff all three barycentric coordinates are strictly
positive. -/
theorem mem_openSimplex_iff_baryCoord_pos (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ T.openSimplex ↔ ∀ i : Fin 3, 0 < baryCoord T i x := by
  refine ⟨fun hx i ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨u, hu0, hu1, rfl⟩ := T.mem_openSimplex_iff.mp hx
    let α : Fin 3 → ℝ := ![1 - (u 0 + u 1), u 0, u 1]
    have hα1 : ∑ j : Fin 3, α j = 1 := by simp [α, Fin.sum_univ_three]; ring
    have hpt : T.coordMap u = Quadrature.triPoint T α := by
      rw [Quadrature.triPoint_eq_coordMap T hα1]
      congr 1; ext j; fin_cases j <;> rfl
    rw [hpt, baryCoord_triPoint T hα1 i]
    fin_cases i
    · dsimp [α]; rw [Fin.sum_univ_two] at hu1; linarith
    · exact hu0 0
    · exact hu0 1
  · rw [← triPoint_baryCoord T x]
    exact Quadrature.triPoint_mem_openSimplex T h0 (sum_baryCoord T x)

/-- Reference affine coordinate map `T.coordMap` pulls back `baryCoord T` to
`(1 - u 0 - u 1, u 0, u 1)`. -/
theorem baryCoord_coordMap (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2)) :
    baryCoord T 0 (T.coordMap u) = 1 - u 0 - u 1 ∧
    baryCoord T 1 (T.coordMap u) = u 0 ∧
    baryCoord T 2 (T.coordMap u) = u 1 := by
  let α : Fin 3 → ℝ := ![1 - u 0 - u 1, u 0, u 1]
  have hα1 : ∑ j : Fin 3, α j = 1 := by simp [α, Fin.sum_univ_three]; ring
  have hpt : T.coordMap u = Quadrature.triPoint T α := by
    rw [Quadrature.triPoint_eq_coordMap T hα1]
    congr 1; ext j; fin_cases j <;> rfl
  rw [hpt]
  exact ⟨baryCoord_triPoint T hα1 0, baryCoord_triPoint T hα1 1, baryCoord_triPoint T hα1 2⟩

end Barycentric

/-! ### 2. Restriction, Zero Extension, Polynomial Space, and Bernstein Basis on `T` -/

section PolynomialAndBernstein

/-- Restriction linear map from functions on `ℝ²` to functions on `T.closedSimplex`. -/
def restrictTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (EuclideanSpace ℝ (Fin 2) → ℝ) →ₗ[ℝ] (T.closedSimplex → ℝ) where
  toFun f x := f x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ⇑(restrictTriangle T) =
      fun (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : T.closedSimplex) ↦ f x.1 := by rfl

@[simp]
theorem restrictTriangle_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : T.closedSimplex) :
    restrictTriangle T f x = f x.1 := by rfl

/-- Zero-extension linear map sending `s : T.closedSimplex → ℝ` to `x ↦ s x` on `T.closedSimplex`
and `0` outside `T.closedSimplex`. -/
noncomputable def extendZeroLinear (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (T.closedSimplex → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℝ) where
  toFun s x :=
    have := Classical.propDecidable (x ∈ T.closedSimplex)
    if hx : x ∈ T.closedSimplex then s ⟨x, hx⟩ else 0
  map_add' s₁ s₂ := by
    ext x; dsimp
    split_ifs <;> simp
  map_smul' c s := by
    ext x; dsimp
    split_ifs <;> simp

theorem extendZeroLinear_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (s : T.closedSimplex → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    extendZeroLinear T s x =
      (have := Classical.propDecidable (x ∈ T.closedSimplex)
       if hx : x ∈ T.closedSimplex then s ⟨x, hx⟩ else 0) := by rfl

@[simp]
theorem extendZeroLinear_apply_of_mem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (s : T.closedSimplex → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ T.closedSimplex) :
    extendZeroLinear T s x = s ⟨x, hx⟩ := by
  simp [extendZeroLinear_def, hx]

@[simp]
theorem extendZeroLinear_apply_of_notMem (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (s : T.closedSimplex → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ T.closedSimplex) :
    extendZeroLinear T s x = 0 := by
  simp [extendZeroLinear_def, hx]

@[simp]
theorem restrictTriangle_extendZeroLinear (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (s : T.closedSimplex → ℝ) :
    restrictTriangle T (extendZeroLinear T s) = s := by
  ext ⟨x, hx⟩; simp [hx]

/-- `extendZeroLinear T` is injective. -/
theorem extendZeroLinear_injective (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    Function.Injective (extendZeroLinear T) :=
  Function.LeftInverse.injective (restrictTriangle_extendZeroLinear T)

/-- For any `f : ℝ² → ℝ`, `extendZeroLinear T (restrictTriangle T f)` agrees with `f` on
`T.closedSimplex`, hence yields the same quadrature evaluation over `T`. -/
theorem quad_eval_extendZero_restrict (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (Q : Quadrature.TriangleQuadRule T) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Q.eval (extendZeroLinear T (restrictTriangle T f)) = Q.eval f :=
  Q.eval_congr_on_closedSimplex fun _ hx ↦ extendZeroLinear_apply_of_mem T _ hx

/-- For any `f : ℝ² → ℝ`, `extendZeroLinear T (restrictTriangle T f)` has the same set integral
over `T.closedSimplex` as `f`. -/
theorem setIntegral_extendZero_restrict (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∫ x in T.closedSimplex, extendZeroLinear T (restrictTriangle T f) x) =
      ∫ x in T.closedSimplex, f x :=
  MeasureTheory.setIntegral_congr_fun T.measurableSet_closedSimplex fun _ hx ↦
    extendZeroLinear_apply_of_mem T _ hx

/-- Space $\mathbb{P}_d(T)$ of bivariate polynomial functions of total degree $\le d$ restricted to
`T.closedSimplex`. -/
noncomputable def polyOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : ℕ) :
    Submodule ℝ (T.closedSimplex → ℝ) :=
  (SimplexSpline.polyFun2 d).map (restrictTriangle T)

theorem polyOnTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : ℕ) :
    polyOnTriangle T d = (SimplexSpline.polyFun2 d).map (restrictTriangle T) := by rfl

@[simp]
theorem mem_polyOnTriangle_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    {s : T.closedSimplex → ℝ} :
    s ∈ polyOnTriangle T d ↔ ∃ p ∈ SimplexSpline.polyFun2 d, restrictTriangle T p = s := by
  rw [polyOnTriangle_def]
  exact Submodule.mem_map

/-- Restriction to `T.closedSimplex` is injective on `SimplexSpline.polyFun2 d`. -/
theorem restrictTriangle_injOn_polyFun2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (d : ℕ) :
    Set.InjOn (restrictTriangle T) (SimplexSpline.polyFun2 d) := by
  rintro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨P₁, _, rfl⟩ := SimplexSpline.mem_polyFun2_iff.mp hp₁
  obtain ⟨P₂, _, rfl⟩ := SimplexSpline.mem_polyFun2_iff.mp hp₂
  have hzero : P₁ - P₂ = 0 :=
    SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open T.isOpen_openSimplex
      T.openSimplex_nonempty fun x hx ↦ by
        have hx' := T.openSimplex_subset_closedSimplex hx
        have h := congrFun heq ⟨x, hx'⟩
        simpa [restrictTriangle_apply, sub_eq_zero] using h
  rw [sub_eq_zero.mp hzero]

/-- Canonical linear equivalence `SimplexSpline.polyFun2 d ≃ₗ[ℝ] polyOnTriangle T d`. -/
noncomputable def polyOnTriangleEquiv (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : ℕ) :
    SimplexSpline.polyFun2 d ≃ₗ[ℝ] polyOnTriangle T d :=
  LinearEquiv.ofBijective
    (((restrictTriangle T).comp (SimplexSpline.polyFun2 d).subtype).codRestrict
      (polyOnTriangle T d) fun p ↦ mem_polyOnTriangle_iff T |>.mpr ⟨p.1, p.2, rfl⟩)
    ⟨fun p₁ p₂ h ↦ Subtype.ext <| restrictTriangle_injOn_polyFun2 T d p₁.2 p₂.2
        (congrArg Subtype.val h),
     fun ⟨_, hs⟩ ↦
       let ⟨p, hp, hps⟩ := (mem_polyOnTriangle_iff T).mp hs
       ⟨⟨p, hp⟩, Subtype.ext hps⟩⟩

@[simp]
theorem polyOnTriangleEquiv_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : ℕ)
    (p : SimplexSpline.polyFun2 d) (x : T.closedSimplex) :
    (polyOnTriangleEquiv T d p).1 x = p.1 x.1 := by rfl

/-- `polyOnTriangle T d` is finite-dimensional over `ℝ`. -/
instance instModuleFinitePolyOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (d : ℕ) : Module.Finite ℝ (polyOnTriangle T d) :=
  Module.Finite.equiv (polyOnTriangleEquiv T d)

/-- Exact dimension $\dim \mathbb{P}_d(T) = \binom{d+2}{2}$. -/
@[simp]
theorem finrank_polyOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : ℕ) :
    Module.finrank ℝ (polyOnTriangle T d) = (d + 2).choose 2 := by
  rw [← (polyOnTriangleEquiv T d).finrank_eq, SimplexSpline.finrank_polyFun2]

/-- Finite set of triples `(i, j, k) ∈ ℕ³` with `i, j, k ≥ 1` and `i + j + k = d + 3`, indexing
the normalized Bernstein simplex splines of degree `d`. -/
def bernsteinTriples (d : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 (d + 1) ×ˢ (Finset.Icc 1 (d + 1) ×ˢ Finset.Icc 1 (d + 1))).filter
    fun p ↦ p.1 + p.2.1 + p.2.2 = d + 3

theorem bernsteinTriples_def (d : ℕ) :
    bernsteinTriples d =
      (Finset.Icc 1 (d + 1) ×ˢ (Finset.Icc 1 (d + 1) ×ˢ Finset.Icc 1 (d + 1))).filter
        fun p ↦ p.1 + p.2.1 + p.2.2 = d + 3 := by rfl

@[simp]
theorem mem_bernsteinTriples_iff {d : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ bernsteinTriples d ↔
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ p.1 + p.2.1 + p.2.2 = d + 3 := by
  simp only [bernsteinTriples_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Exact cardinality `|bernsteinTriples d| = (d + 2).choose 2`. -/
@[simp]
theorem card_bernsteinTriples (d : ℕ) :
    (bernsteinTriples d).card = (d + 2).choose 2 := by
  let S := (Finset.range (d + 1)).sigma fun a ↦ Finset.range (d + 1 - a)
  have hcardS : S.card = (d + 2).choose 2 := by
    rw [Finset.card_sigma]
    simp only [Finset.card_range]
    induction d with
    | zero => decide
    | succ n ih =>
      have hsplit : ∑ a ∈ Finset.range (n + 2), (n + 2 - a) =
          (n + 2) + ∑ a ∈ Finset.range (n + 1), (n + 1 - a) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero]
        have hsum_eq : ∑ a ∈ Finset.range (n + 1), (n + 2 - (a + 1)) =
            ∑ a ∈ Finset.range (n + 1), (n + 1 - a) :=
          Finset.sum_congr rfl fun _ _ ↦ by omega
        rw [hsum_eq]; omega
      rw [hsplit, ih, show n + 1 + 2 = n + 2 + 1 by omega, Nat.choose_succ_succ (n + 2) 1,
        Nat.choose_one_right, add_comm]
  rw [← hcardS]
  symm
  refine Finset.card_bij (fun (q : (a : ℕ) × ℕ) _ ↦ (q.1 + 1, q.2 + 1, d - q.1 - q.2 + 1))
    (fun ⟨a, b⟩ hq ↦ ?_) (fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h ↦ ?_) (fun ⟨i, j, k⟩ hp ↦ ?_)
  · simp only [S, Finset.mem_sigma, Finset.mem_range] at hq
    rw [mem_bernsteinTriples_iff]; dsimp only; omega
  · simp only [S, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))
  · obtain ⟨h1, h2, h3, hsum⟩ := mem_bernsteinTriples_iff.mp hp
    dsimp only at h1 h2 h3 hsum
    refine ⟨⟨i - 1, j - 1⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Prod.mk.injEq]; omega

/-- Global bivariate polynomial `MvPolynomial (Fin 2) ℝ` representing the Bernstein polynomial
$\frac{(i+j+k-3)!}{(i-1)!(j-1)!(k-1)!}\alpha_0^{i-1}\alpha_1^{j-1}\alpha_2^{k-1}$ on `T`. -/
noncomputable def bernsteinMvPoly (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C
      (((i + j + k - 3).factorial : ℝ) /
        (((i - 1).factorial * (j - 1).factorial * (k - 1).factorial : ℕ) : ℝ)) *
    SimplexSpline.affineToMvPoly (baryCoord T 0) ^ (i - 1) *
    SimplexSpline.affineToMvPoly (baryCoord T 1) ^ (j - 1) *
    SimplexSpline.affineToMvPoly (baryCoord T 2) ^ (k - 1)

theorem bernsteinMvPoly_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k : ℕ) :
    bernsteinMvPoly T i j k =
      MvPolynomial.C
          (((i + j + k - 3).factorial : ℝ) /
            (((i - 1).factorial * (j - 1).factorial * (k - 1).factorial : ℕ) : ℝ)) *
        SimplexSpline.affineToMvPoly (baryCoord T 0) ^ (i - 1) *
        SimplexSpline.affineToMvPoly (baryCoord T 1) ^ (j - 1) *
        SimplexSpline.affineToMvPoly (baryCoord T 2) ^ (k - 1) := by rfl

/-- Bernstein polynomial function on `ℝ²` associated with multiplicities `(i, j, k)` on `T`. -/
noncomputable def bernsteinFun (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k : ℕ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  SimplexSpline.polyEval2 (bernsteinMvPoly T i j k)

theorem bernsteinFun_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k : ℕ) :
    bernsteinFun T i j k = SimplexSpline.polyEval2 (bernsteinMvPoly T i j k) := by rfl

@[simp]
theorem bernsteinFun_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    bernsteinFun T i j k x =
      (((i + j + k - 3).factorial : ℝ) /
        (((i - 1).factorial * (j - 1).factorial * (k - 1).factorial : ℕ) : ℝ)) *
      (baryCoord T 0 x) ^ (i - 1) *
      (baryCoord T 1 x) ^ (j - 1) *
      (baryCoord T 2 x) ^ (k - 1) := by
  rw [bernsteinFun_def, bernsteinMvPoly_def, SimplexSpline.polyEval2_mul,
    SimplexSpline.polyEval2_mul, SimplexSpline.polyEval2_mul, SimplexSpline.polyEval2_pow,
    SimplexSpline.polyEval2_pow, SimplexSpline.polyEval2_pow,
    SimplexSpline.polyEval2_affineToMvPoly, SimplexSpline.polyEval2_affineToMvPoly,
    SimplexSpline.polyEval2_affineToMvPoly, SimplexSpline.polyEval2_apply, MvPolynomial.eval_C]

/-- For `(i, j, k) ∈ bernsteinTriples d`, `bernsteinFun T i j k ∈ SimplexSpline.polyFun2 d`. -/
theorem bernsteinFun_mem_polyFun2 (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d i j k : ℕ} (h : (i, j, k) ∈ bernsteinTriples d) :
    bernsteinFun T i j k ∈ SimplexSpline.polyFun2 d := by
  obtain ⟨h1, h2, h3, hsum⟩ := mem_bernsteinTriples_iff.mp h
  dsimp only at h1 h2 h3 hsum
  refine SimplexSpline.mem_polyFun2_iff.mpr ⟨bernsteinMvPoly T i j k, ?_, rfl⟩
  rw [MvPolynomial.mem_restrictTotalDegree, bernsteinMvPoly_def]
  set c : ℝ := ((i + j + k - 3).factorial : ℝ) /
    (((i - 1).factorial * (j - 1).factorial * (k - 1).factorial : ℕ) : ℝ)
  set P₀ := SimplexSpline.affineToMvPoly (baryCoord T 0) ^ (i - 1)
  set P₁ := SimplexSpline.affineToMvPoly (baryCoord T 1) ^ (j - 1)
  set P₂ := SimplexSpline.affineToMvPoly (baryCoord T 2) ^ (k - 1)
  have hd0 : P₀.totalDegree ≤ (i - 1) * 1 := (MvPolynomial.totalDegree_pow _ (i - 1)).trans
    (Nat.mul_le_mul_left (i - 1) (SimplexSpline.totalDegree_affineToMvPoly_le (baryCoord T 0)))
  have hd1 : P₁.totalDegree ≤ (j - 1) * 1 := (MvPolynomial.totalDegree_pow _ (j - 1)).trans
    (Nat.mul_le_mul_left (j - 1) (SimplexSpline.totalDegree_affineToMvPoly_le (baryCoord T 1)))
  have hd2 : P₂.totalDegree ≤ (k - 1) * 1 := (MvPolynomial.totalDegree_pow _ (k - 1)).trans
    (Nat.mul_le_mul_left (k - 1) (SimplexSpline.totalDegree_affineToMvPoly_le (baryCoord T 2)))
  have hm1 := MvPolynomial.totalDegree_mul (MvPolynomial.C c) P₀
  rw [MvPolynomial.totalDegree_C, zero_add] at hm1
  have hm2 := MvPolynomial.totalDegree_mul (MvPolynomial.C c * P₀) P₁
  have hm3 := MvPolynomial.totalDegree_mul (MvPolynomial.C c * P₀ * P₁) P₂
  omega

/-- Restriction of `bernsteinFun T i j k` to `T.closedSimplex`. -/
noncomputable def bernsteinOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (i j k : ℕ) : T.closedSimplex → ℝ :=
  restrictTriangle T (bernsteinFun T i j k)

theorem bernsteinOnTriangle_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k : ℕ) :
    bernsteinOnTriangle T i j k = restrictTriangle T (bernsteinFun T i j k) := by rfl

@[simp]
theorem bernsteinOnTriangle_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (i j k : ℕ)
    (x : T.closedSimplex) :
    bernsteinOnTriangle T i j k x = bernsteinFun T i j k x.1 := by rfl

/-- Each degree-`d` Bernstein polynomial restricted to `T` lies in `polyOnTriangle T d`. -/
theorem bernsteinOnTriangle_mem_polyOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d i j k : ℕ} (h : (i, j, k) ∈ bernsteinTriples d) :
    bernsteinOnTriangle T i j k ∈ polyOnTriangle T d :=
  (mem_polyOnTriangle_iff T).mpr ⟨bernsteinFun T i j k, bernsteinFun_mem_polyFun2 T h,
    (bernsteinOnTriangle_def T i j k).symm⟩

/-- Exact integral of every degree-`d` Bernstein polynomial over `T.closedSimplex`:
$\int_T B_{i,j,k}(x)\,dx = \frac{|T|}{\binom{d+2}{2}}$. -/
theorem setIntegral_bernsteinFun (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d i j k : ℕ} (h : (i, j, k) ∈ bernsteinTriples d) :
    (∫ x in T.closedSimplex, bernsteinFun T i j k x) =
      triAreaOf T / ((d + 2).choose 2 : ℝ) := by
  obtain ⟨h1, h2, h3, hsum⟩ := mem_bernsteinTriples_iff.mp h
  dsimp only at h1 h2 h3 hsum
  set a := j - 1; set b := k - 1; set c := i - 1
  have habc : a + b + c = d := by omega
  have hd_eq : i + j + k - 3 = d := by omega
  rw [Quadrature.setIntegral_closedSimplex_eq_two_triArea_mul T, ← triAreaOf_def]
  have hpull : (fun u : EuclideanSpace ℝ (Fin 2) ↦ bernsteinFun T i j k (T.coordMap u)) =
      fun u : EuclideanSpace ℝ (Fin 2) ↦
        (((d.factorial : ℝ) / ((c.factorial * a.factorial * b.factorial : ℕ) : ℝ)) *
          ((1 - u 0 - u 1) ^ c * u 0 ^ a * u 1 ^ b)) := by
    ext u
    obtain ⟨hc0, hc1, hc2⟩ := baryCoord_coordMap T u
    rw [bernsteinFun_apply, hd_eq, hc0, hc1, hc2]
    ring
  rw [hpull, integral_const_mul]
  have hbeta : ∀ m p q : ℕ,
      (∫ u in TauCeti.fullSimplex 2, (1 - u 0 - u 1) ^ m * u 0 ^ p * u 1 ^ q) =
        (m.factorial : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ) /
          ((m + p + q + 2).factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro p q
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
      exact Quadrature.setIntegral_fullSimplex2_monomial p q
    | succ m ih =>
      intro p q
      have hsplit : (fun u : EuclideanSpace ℝ (Fin 2) ↦
          (1 - u 0 - u 1) ^ (m + 1) * u 0 ^ p * u 1 ^ q) =
          (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 - u 0 - u 1) ^ m * u 0 ^ p * u 1 ^ q -
            ((1 - u 0 - u 1) ^ m * u 0 ^ (p + 1) * u 1 ^ q +
             (1 - u 0 - u 1) ^ m * u 0 ^ p * u 1 ^ (q + 1))) := by
        ext u; rw [pow_succ]; ring
      have hint (m' p' q' : ℕ) : IntegrableOn
          (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 - u 0 - u 1) ^ m' * u 0 ^ p' * u 1 ^ q')
          (TauCeti.fullSimplex 2) := by
        have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 :=
          (EuclideanSpace.proj (0 : Fin 2)).continuous
        have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 :=
          (EuclideanSpace.proj (1 : Fin 2)).continuous
        exact (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦
          (1 - u 0 - u 1) ^ m' * u 0 ^ p' * u 1 ^ q').continuousOn.integrableOn_compact
          (TauCeti.isCompact_fullSimplex 2)
      have hint_sum : IntegrableOn
          (fun u : EuclideanSpace ℝ (Fin 2) ↦
            (1 - u 0 - u 1) ^ m * u 0 ^ (p + 1) * u 1 ^ q +
            (1 - u 0 - u 1) ^ m * u 0 ^ p * u 1 ^ (q + 1)) (TauCeti.fullSimplex 2) :=
        (hint m (p + 1) q).add (hint m p (q + 1))
      rw [hsplit, integral_sub (hint m p q) hint_sum,
        integral_add (hint m (p + 1) q) (hint m p (q + 1)), ih p q, ih (p + 1) q, ih p (q + 1)]
      have hm1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      have hp1 : ((p + 1).factorial : ℝ) = ((p + 1 : ℕ) : ℝ) * (p.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      have hq1 : ((q + 1).factorial : ℝ) = ((q + 1 : ℕ) : ℝ) * (q.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      have hn1 : m + (p + 1) + q + 2 = m + p + q + 2 + 1 := by omega
      have hn2 : m + p + (q + 1) + 2 = m + p + q + 2 + 1 := by omega
      have hn3 : m + 1 + p + q + 2 = m + p + q + 2 + 1 := by omega
      rw [hn1, hn2, hn3, hm1, hp1, hq1, Nat.factorial_succ (m + p + q + 2)]
      push_cast
      have hden1 : ((m + p + q + 2).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hden2 : ((m + p + q + 2 : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hden1, hden2]
      ring
  rw [hbeta c a b]
  have hsum_d : c + a + b + 2 = d + 2 := by omega
  rw [hsum_d]
  have hchoose : ((d + 2).choose 2 : ℝ) * (2 : ℝ) * (d.factorial : ℝ) =
      ((d + 2).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ d + 2)
    simp only [Nat.add_sub_cancel, Nat.factorial_two] at hnat
    exact_mod_cast hnat
  have hfac_abc : (((c.factorial * a.factorial * b.factorial : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.factorial_ne_zero c)
      (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero b)
  have hfac_d2 : ((d + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_ne : (((d + 2).choose 2 : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < (d + 2).choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast hpos.ne'
  push_cast at hfac_abc ⊢
  field_simp [hfac_abc, hfac_d2, hch_ne]
  linear_combination triAreaOf T * hchoose

/-- Linear independence of the degree-`d` Bernstein basis on `T.closedSimplex`. -/
theorem linearIndependent_bernsteinOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (d : ℕ) :
    LinearIndependent ℝ
      (fun p : bernsteinTriples d ↦ bernsteinOnTriangle T p.1.1 p.1.2.1 p.1.2.2) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  let Q : MvPolynomial (Fin 2) ℝ := ∑ p : bernsteinTriples d,
    MvPolynomial.C (w p * (((p.1.1 + p.1.2.1 + p.1.2.2 - 3).factorial : ℝ) /
      (((p.1.1 - 1).factorial * (p.1.2.1 - 1).factorial *
        (p.1.2.2 - 1).factorial : ℕ) : ℝ))) *
      MvPolynomial.X 0 ^ (p.1.2.1 - 1) * MvPolynomial.X 1 ^ (p.1.2.2 - 1)
  have hQ0 : Q = 0 := by
    refine SimplexSpline.polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      ((isOpen_Ioi (a := (0 : ℝ))).preimage (EuclideanSpace.proj (0 : Fin 2)).continuous |>.inter
        ((isOpen_Ioi (a := (0 : ℝ))).preimage (EuclideanSpace.proj (1 : Fin 2)).continuous))
      ⟨toLp 2 ![1, 1], by simp⟩ fun z ⟨hz0, hz1⟩ ↦ ?_
    change (0 : ℝ) < z 0 at hz0; change (0 : ℝ) < z 1 at hz1
    set den : ℝ := 1 + z 0 + z 1
    have hden : 0 < den := by positivity
    let u : EuclideanSpace ℝ (Fin 2) := toLp 2 ![z 0 / den, z 1 / den]
    have hu_mem : T.coordMap u ∈ T.closedSimplex := by
      rw [← T.image_coordMap_fullSimplex]
      refine ⟨u, TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩, rfl⟩
      · fin_cases i
        · change 0 ≤ z 0 / den; positivity
        · change 0 ≤ z 1 / den; positivity
      · rw [Fin.sum_univ_two]; simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← add_div, div_le_one hden]; dsimp [den]; linarith
    have heval := congrFun hw ⟨T.coordMap u, hu_mem⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      bernsteinOnTriangle_apply, bernsteinFun_apply] at heval
    obtain ⟨hc0, hc1, hc2⟩ := baryCoord_coordMap T u
    have hs : 1 - u 0 - u 1 = 1 / den := by
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hden.ne']; dsimp [den]; ring
    rw [hc0, hc1, hc2, hs] at heval
    have hmul : den ^ d * (∑ x : bernsteinTriples d, w x *
        (((x.1.1 + x.1.2.1 + x.1.2.2 - 3).factorial : ℝ) /
          (((x.1.1 - 1).factorial * (x.1.2.1 - 1).factorial *
            (x.1.2.2 - 1).factorial : ℕ) : ℝ) *
          (1 / den) ^ (x.1.1 - 1) * u 0 ^ (x.1.2.1 - 1) * u 1 ^ (x.1.2.2 - 1))) =
        SimplexSpline.polyEval2 Q z := by
      rw [Finset.mul_sum, SimplexSpline.polyEval2_apply]
      dsimp only [Q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      obtain ⟨h1, h2, h3, hsum⟩ := mem_bernsteinTriples_iff.mp p.2
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow,
        MvPolynomial.eval_C, MvPolynomial.eval_X, div_pow, one_pow]
      have hexp : (p.1.1 - 1) + (p.1.2.1 - 1) + (p.1.2.2 - 1) = d := by omega
      have hden_pow : den ^ d =
          den ^ (p.1.1 - 1) * den ^ (p.1.2.1 - 1) * den ^ (p.1.2.2 - 1) := by
        rw [← pow_add, ← pow_add, hexp]
      rw [hden_pow]
      have hd1 : den ^ (p.1.1 - 1) ≠ 0 := pow_ne_zero _ hden.ne'
      have hd2 : den ^ (p.1.2.1 - 1) ≠ 0 := pow_ne_zero _ hden.ne'
      have hd3 : den ^ (p.1.2.2 - 1) ≠ 0 := pow_ne_zero _ hden.ne'
      field_simp [hd1, hd2, hd3]
    rw [← hmul, heval, mul_zero]
  intro p
  obtain ⟨hp1, hp2, hp3, hpsum⟩ := mem_bernsteinTriples_iff.mp p.2
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 (p.1.2.1 - 1) + Finsupp.single 1 (p.1.2.2 - 1)
  have hcoeff : Q.coeff m = 0 := congrArg (fun R : MvPolynomial (Fin 2) ℝ ↦ R.coeff m) hQ0
  dsimp only [Q] at hcoeff
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single p] at hcoeff
  · have hmon : MvPolynomial.X (0 : Fin 2) ^ (p.1.2.1 - 1) *
        MvPolynomial.X (1 : Fin 2) ^ (p.1.2.2 - 1) =
        (MvPolynomial.monomial m 1 : MvPolynomial (Fin 2) ℝ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rw [mul_assoc, hmon, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial] at hcoeff
    simp only [↓reduceIte] at hcoeff
    have hfac_pos : (0 : ℝ) <
        (((p.1.1 + p.1.2.1 + p.1.2.2 - 3).factorial : ℝ) /
          (((p.1.1 - 1).factorial * (p.1.2.1 - 1).factorial *
            (p.1.2.2 - 1).factorial : ℕ) : ℝ)) := by
      have hnum : (0 : ℝ) < ((p.1.1 + p.1.2.1 + p.1.2.2 - 3).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hden : (0 : ℝ) <
          (((p.1.1 - 1).factorial * (p.1.2.1 - 1).factorial *
            (p.1.2.2 - 1).factorial : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
          (Nat.factorial_pos _)
      exact div_pos hnum hden
    exact (mul_eq_zero.mp hcoeff).resolve_right hfac_pos.ne'
  · intro q _ hqp
    obtain ⟨hq1, hq2, hq3, hqsum⟩ := mem_bernsteinTriples_iff.mp q.2
    let mq : Fin 2 →₀ ℕ := Finsupp.single 0 (q.1.2.1 - 1) + Finsupp.single 1 (q.1.2.2 - 1)
    have hmon : MvPolynomial.X (0 : Fin 2) ^ (q.1.2.1 - 1) *
        MvPolynomial.X (1 : Fin 2) ^ (q.1.2.2 - 1) =
        (MvPolynomial.monomial mq 1 : MvPolynomial (Fin 2) ℝ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    rw [mul_assoc, hmon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
      ite_eq_right_iff]
    intro hmq
    exfalso; apply hqp
    have he0 : q.1.2.1 - 1 = p.1.2.1 - 1 := by
      simpa [mq, m] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hmq
    have he1 : q.1.2.2 - 1 = p.1.2.2 - 1 := by
      simpa [mq, m] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hmq
    ext1; ext
    · omega
    · omega
    · omega
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- Bundled `Module.Basis` of `polyOnTriangle T d` formed by the degree-`d` Bernstein polynomials.
-/
noncomputable def bernsteinBasisOnTriangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (d : ℕ) : Module.Basis (bernsteinTriples d) ℝ (polyOnTriangle T d) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (Set.codRestrict
      (fun p : bernsteinTriples d ↦ bernsteinOnTriangle T p.1.1 p.1.2.1 p.1.2.2)
      (polyOnTriangle T d) fun p ↦ bernsteinOnTriangle_mem_polyOnTriangle T p.2)
    ((linearIndependent_bernsteinOnTriangle T d).codRestrict (polyOnTriangle T d)
      fun p ↦ bernsteinOnTriangle_mem_polyOnTriangle T p.2)
    (by rw [Fintype.card_coe, card_bernsteinTriples, finrank_polyOnTriangle])

/-- The degree-`d` Bernstein polynomials span `polyOnTriangle T d`. -/
theorem span_bernsteinOnTriangle_eq (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (d : ℕ) :
    Submodule.span ℝ
        (Set.range fun p : bernsteinTriples d ↦ bernsteinOnTriangle T p.1.1 p.1.2.1 p.1.2.2) =
      polyOnTriangle T d := by
  refine le_antisymm
    (Submodule.span_le.mpr <| by
      rintro _ ⟨p, rfl⟩; exact bernsteinOnTriangle_mem_polyOnTriangle T p.2)
    fun s hs ↦ ?_
  have hmem := (bernsteinBasisOnTriangle T d).mem_span ⟨s, hs⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, ?_⟩
  have hval := congrArg Subtype.val hc
  simpa [bernsteinBasisOnTriangle, Submodule.coe_sum, Submodule.coe_smul] using hval

end PolynomialAndBernstein

/-! ### 3. Finite-Closed-Cover $C^\rho$ Gluing and Spline Spaces $\mathbb{S}^\rho_d(\Delta)$ -/

section SplineSpaces

private lemma biUnion_insert_eq {ι : Type*} [DecidableEq ι] {X : Type*} (a : ι) (t : Finset ι)
    (A : ι → Set X) : (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i := by
  ext y; simp

private lemma continuousOn_biUnion_finset_of_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : Type*} (s : Finset ι) {A : ι → Set X}
    (hA : ∀ i ∈ s, IsClosed (A i)) {f : X → Y}
    (hf : ∀ i ∈ s, ContinuousOn f (A i)) :
    ContinuousOn f (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    rw [biUnion_insert_eq]
    exact (hf a (Finset.mem_insert_self a t)).union_of_isClosed
      (ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
      (hA a (Finset.mem_insert_self a t))
      (t.finite_toSet.isClosed_biUnion fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

private lemma hasFDerivWithinAt_biUnion_finset {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {A : ι → Set E} {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : ∀ i ∈ s, HasFDerivWithinAt f f' (A i) x) :
    HasFDerivWithinAt f f' (⋃ i ∈ s, A i) x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat _ ih =>
    rw [Finset.cons_eq_insert, biUnion_insert_eq]
    exact (hf a (Finset.mem_cons_self a t)).union
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- **Finite-closed-cover $C^\rho$ gluing theorem**: if `f` agrees on each closed set `A i`
(`i : ι`, `[Finite ι]`) with a `C^m` map `g i` whose iterated Fréchet derivatives up to order `m`
coincide on every pairwise intersection `A i ∩ A j`, then `f` is `C^m` on `⋃ i, A i`. -/
theorem contDiffOn_of_piecewise_closed {ι : Type*} [Finite ι]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ι → Set E) (hA : ∀ i, IsClosed (A i)) (m : ℕ)
    (f : E → F) (g : ι → E → F) (hg : ∀ i, ContDiff ℝ m (g i))
    (hagree : ∀ i, ∀ x ∈ A i, f x = g i x)
    (hinter : ∀ i j, ∀ k ≤ m, ∀ x ∈ A i ∩ A j,
      iteratedFDeriv ℝ k (g i) x = iteratedFDeriv ℝ k (g j) x) :
    ContDiffOn ℝ m f (⋃ i, A i) := by
  classical
  cases nonempty_fintype ι
  let p : E → FormalMultilinearSeries ℝ E F := fun x k ↦
    if hk : k ≤ m then
      if hx : ∃ i, x ∈ A i then ftaylorSeries ℝ (g (Classical.choose hx)) x k else 0
    else 0
  have hp_eq : ∀ i, ∀ x ∈ A i, ∀ k ≤ m, p x k = ftaylorSeries ℝ (g i) x k := by
    intro i x hx k hk
    have hex : ∃ j, x ∈ A j := ⟨i, hx⟩
    simp only [p, hk, hex, ↓reduceDIte]
    exact hinter (Classical.choose hex) i k hk x ⟨Classical.choose_spec hex, hx⟩
  have hser : HasFTaylorSeriesUpToOn (m : ℕ∞) f p (⋃ i, A i) :=
    { zero_eq := fun x hx ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        rw [hp_eq i x hi 0 (Nat.zero_le m), (hg i).ftaylorSeries.zero_eq x, hagree i x hi]
      fderivWithin := fun k hk x hx ↦ by
        have hkm : k < m := by exact_mod_cast hk
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx
        let Ix : Finset ι := Finset.univ.filter fun i ↦ x ∈ A i
        have hIx_ne : Ix.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
        have hopen : IsOpen (⋃ i ∈ Finset.univ \ Ix, A i)ᶜ :=
          ((Finset.univ \ Ix).finite_toSet.isClosed_biUnion fun i _ ↦ hA i).isOpen_compl
        have hx_compl : x ∈ (⋃ i ∈ Finset.univ \ Ix, A i)ᶜ := by
          intro hmem
          obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hmem
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
        have hunion : HasFDerivWithinAt (fun y ↦ p y k) (p x (k + 1)).curryLeft
            (⋃ i ∈ Ix, A i) x := by
          refine hasFDerivWithinAt_biUnion_finset hIx_ne fun i hi ↦ ?_
          have hxi : x ∈ A i := (Finset.mem_filter.mp hi).2
          have hfderiv := ((hg i).ftaylorSeries.hasFTaylorSeriesUpToOn (A i)).fderivWithin k
            (by exact_mod_cast hkm) x hxi
          rw [← hp_eq i x hxi (k + 1) (by omega)] at hfderiv
          exact hfderiv.congr (fun y hy ↦ hp_eq i y hy k (by omega))
            (hp_eq i x hxi k (by omega))
        refine hunion.mono_of_mem_nhdsWithin ?_
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hx_compl), self_mem_nhdsWithin] with
          y hy_compl hy_mem
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy_mem
        have hjIx : j ∈ Ix := by
          by_contra hj_not
          exact hy_compl (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not⟩) hj)
        exact Set.mem_biUnion hjIx hj
      cont := fun k hk ↦ by
        have hkm : k ≤ m := by exact_mod_cast hk
        rw [show (⋃ i, A i) = ⋃ i ∈ (Finset.univ : Finset ι), A i by simp]
        refine continuousOn_biUnion_finset_of_isClosed Finset.univ (fun i _ ↦ hA i) fun i _ ↦ ?_
        exact (((hg i).ftaylorSeries.hasFTaylorSeriesUpToOn (A i)).cont k hk).congr
          fun y hy ↦ hp_eq i y hy k hkm }
  intro x hx k hk
  refine ⟨⋃ i, A i, ?_, p, hser.of_le (by exact_mod_cast hk)⟩
  rw [Set.insert_eq_of_mem hx]
  exact self_mem_nhdsWithin

/-- Vanishing of all iterated Fréchet derivatives up to order `ρ` of a smoothing cofactor product
`Q * (affineToMvPoly ℓ)^(ρ + 1)` along the line `{x | ℓ x = 0}`. -/
theorem iteratedFDeriv_mul_affineToMvPoly_pow_eq_zero {ρ : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    (Q : MvPolynomial (Fin 2) ℝ) {k : ℕ} (hk : k ≤ ρ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ℓ x = 0) :
    iteratedFDeriv ℝ k (SimplexSpline.polyEval2 (Q * SimplexSpline.affineToMvPoly ℓ ^ (ρ + 1))) x =
      0 := by
  let G : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ SimplexSpline.polyEval2 Q y * SimplexSpline.posPow (ρ + 1) (ℓ y)
  have hG : ContDiff ℝ ρ G :=
    SimplexSpline.contDiff_mul_posPow_affine
      ((SimplexSpline.contDiff_polyEval2 Q).of_le le_top) ℓ
  let H : EuclideanSpace ℝ (Fin 2) → ℝ :=
    SimplexSpline.polyEval2 (Q * SimplexSpline.affineToMvPoly ℓ ^ (ρ + 1))
  have hH : ContDiff ℝ ρ H := (SimplexSpline.contDiff_polyEval2 _).of_le le_top
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), ℓ.linear u ≠ 0 := by
    by_contra! hall; exact hℓ (LinearMap.ext hall)
  let v : EuclideanSpace ℝ (Fin 2) := if 0 < ℓ.linear u then u else -u
  have hv_pos : 0 < ℓ.linear v := by
    dsimp [v]; split_ifs with h
    · exact h
    · simp only [map_neg, Left.neg_pos_iff]; exact lt_of_le_of_ne (not_lt.mp h) hu
  have hℓ_line (t : ℝ) : ℓ (x + t • v) = t * ℓ.linear v := by
    simpa [vadd_eq_add, add_comm, hx] using ℓ.map_vadd x (t • v)
  have hcont_line : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  have htend0 : Filter.Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (hcont_line.continuousAt (x := (0 : ℝ))).tendsto
  have htend_pos : Filter.Tendsto (fun t : ℝ ↦ x + t • v)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 x) := htend0.mono_left nhdsWithin_le_nhds
  have htend_neg : Filter.Tendsto (fun t : ℝ ↦ x + t • v)
      (nhdsWithin 0 (Set.Iio 0)) (𝓝 x) := htend0.mono_left nhdsWithin_le_nhds
  have hG0 : iteratedFDeriv ℝ k G x = 0 := by
    have hev : (fun t : ℝ ↦ iteratedFDeriv ℝ k G (x + t • v)) =ᶠ[nhdsWithin 0 (Set.Iio 0)]
        fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      have hneg : ℓ (x + t • v) < 0 := by rw [hℓ_line]; exact mul_neg_of_neg_of_pos ht hv_pos
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | ℓ z < 0} :=
        isOpen_Iio.preimage (SimplexSpline.contDiff_affineMap ℓ).continuous
      have hloc : G =ᶠ[𝓝 (x + t • v)] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
        filter_upwards [hopen.mem_nhds hneg] with z hz
        simp [G, SimplexSpline.posPow_of_neg hz]
      rw [(hloc.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero]; rfl
    exact tendsto_nhds_unique
      ((hG.continuous_iteratedFDeriv (by exact_mod_cast hk)).continuousAt.tendsto.comp htend_neg)
      (tendsto_const_nhds.congr' hev.symm)
  have hHG : iteratedFDeriv ℝ k H x = iteratedFDeriv ℝ k G x := by
    have hev : (fun t : ℝ ↦ iteratedFDeriv ℝ k H (x + t • v)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun t ↦ iteratedFDeriv ℝ k G (x + t • v) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hpos : 0 < ℓ (x + t • v) := by rw [hℓ_line]; exact mul_pos ht hv_pos
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < ℓ z} :=
        isOpen_Ioi.preimage (SimplexSpline.contDiff_affineMap ℓ).continuous
      have hloc : H =ᶠ[𝓝 (x + t • v)] G := by
        filter_upwards [hopen.mem_nhds hpos] with z (hz : 0 < ℓ z)
        dsimp only [H, G]
        rw [SimplexSpline.polyEval2_mul, SimplexSpline.polyEval2_pow,
          SimplexSpline.polyEval2_affineToMvPoly, SimplexSpline.posPow_of_nonneg hz.le]
      exact (hloc.iteratedFDeriv ℝ k).eq_of_nhds
    exact tendsto_nhds_unique
      ((hH.continuous_iteratedFDeriv (by exact_mod_cast hk)).continuousAt.tendsto.comp htend_pos)
      (((hG.continuous_iteratedFDeriv (by exact_mod_cast hk)).continuousAt.tendsto.comp
        htend_pos).congr' hev.symm)
  rw [hHG, hG0]

/-- Macro-element spline space $\mathbb{S}^\rho_d(\Delta)$ of smoothness $\rho$ and degree $d$ on a
triangulation $\Delta \colon \kappa \to \mathrm{Triangle}(\mathbb{R}^2)$ of `T`. -/
noncomputable def splineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {κ : Type*}
    (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    Submodule ℝ (T.closedSimplex → ℝ) where
  carrier := {s : T.closedSimplex → ℝ |
    ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ x : T.closedSimplex, F x.1 = s x) ∧
      ContDiffOn ℝ ρ F T.closedSimplex ∧
      ∀ τ : κ, ∃ p ∈ SimplexSpline.polyFun2 d, ∀ x ∈ (Δ τ).closedSimplex, F x = p x}
  zero_mem' := ⟨0, fun _ ↦ rfl, contDiffOn_const,
    fun _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := by
    rintro s₁ s₂ ⟨F₁, hF₁s, hF₁r, hF₁p⟩ ⟨F₂, hF₂s, hF₂r, hF₂p⟩
    refine ⟨F₁ + F₂, fun x ↦ by simp [hF₁s x, hF₂s x], hF₁r.add hF₂r, fun τ ↦ ?_⟩
    obtain ⟨p₁, hp₁, h₁⟩ := hF₁p τ; obtain ⟨p₂, hp₂, h₂⟩ := hF₂p τ
    exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, fun x hx ↦ by simp [h₁ x hx, h₂ x hx]⟩
  smul_mem' := by
    rintro c s ⟨F, hFs, hFr, hFp⟩
    refine ⟨c • F, fun x ↦ by simp [hFs x], hFr.const_smul c, fun τ ↦ ?_⟩
    obtain ⟨p, hp, h⟩ := hFp τ
    exact ⟨c • p, Submodule.smul_mem _ c hp, fun x hx ↦ by simp [h x hx]⟩

theorem splineSpace_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {κ : Type*}
    (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    (splineSpace T Δ ρ d : Set (T.closedSimplex → ℝ)) =
      {s : T.closedSimplex → ℝ |
        ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ x : T.closedSimplex, F x.1 = s x) ∧
          ContDiffOn ℝ ρ F T.closedSimplex ∧
          ∀ τ : κ, ∃ p ∈ SimplexSpline.polyFun2 d,
            ∀ x ∈ (Δ τ).closedSimplex, F x = p x} := by rfl

@[simp]
theorem mem_splineSpace_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {κ : Type*}
    {Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {ρ d : ℕ}
    {s : T.closedSimplex → ℝ} :
    s ∈ splineSpace T Δ ρ d ↔
      ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ x : T.closedSimplex, F x.1 = s x) ∧
        ContDiffOn ℝ ρ F T.closedSimplex ∧
        ∀ τ : κ, ∃ p ∈ SimplexSpline.polyFun2 d,
          ∀ x ∈ (Δ τ).closedSimplex, F x = p x := by
  change s ∈ (splineSpace T Δ ρ d : Set (T.closedSimplex → ℝ)) ↔ _
  rw [splineSpace_def]; rfl

/-- Every polynomial in `polyOnTriangle T d` belongs to `splineSpace T Δ ρ d`. -/
theorem polyOnTriangle_le_splineSpace (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {κ : Type*} (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    polyOnTriangle T d ≤ splineSpace T Δ ρ d := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := (mem_polyOnTriangle_iff T).mp hs
  exact (mem_splineSpace_iff T).mpr ⟨p, fun _ ↦ rfl,
    ((SimplexSpline.contDiff_of_mem_polyFun2 hp).of_le le_top).contDiffOn,
    fun _ ↦ ⟨p, hp, fun _ _ ↦ rfl⟩⟩

/-- Increasing smoothness shrinks the spline space: $\rho_1 \le \rho_2 \implies
\mathbb{S}^{\rho_2}_d(\Delta) \subseteq \mathbb{S}^{\rho_1}_d(\Delta)$. -/
theorem splineSpace_antitone (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {κ : Type*}
    (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {ρ₁ ρ₂ : ℕ} (hρ : ρ₁ ≤ ρ₂) (d : ℕ) :
    splineSpace T Δ ρ₂ d ≤ splineSpace T Δ ρ₁ d := by
  intro s hs
  obtain ⟨F, hFs, hFr, hFp⟩ := (mem_splineSpace_iff T).mp hs
  exact (mem_splineSpace_iff T).mpr ⟨F, hFs, hFr.of_le (by exact_mod_cast hρ), hFp⟩

/-- Every spline in `splineSpace T Δ ρ d` is continuous on `T.closedSimplex`. -/
theorem continuous_of_mem_splineSpace {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {κ : Type*} {Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {ρ d : ℕ}
    {s : T.closedSimplex → ℝ} (hs : s ∈ splineSpace T Δ ρ d) : Continuous s := by
  obtain ⟨F, hFs, hFr, _⟩ := (mem_splineSpace_iff T).mp hs
  have hc : Continuous (fun x : T.closedSimplex ↦ F x.1) :=
    hFr.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2
  exact hc.congr hFs

/-- Zero-extending any spline `s ∈ splineSpace T Δ ρ d` produces an `IntegrableOn` function on
`T.closedSimplex`. -/
theorem integrableOn_extendZero_of_mem_splineSpace
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {κ : Type*}
    {Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {ρ d : ℕ}
    {s : T.closedSimplex → ℝ} (hs : s ∈ splineSpace T Δ ρ d) :
    IntegrableOn (extendZeroLinear T s) T.closedSimplex := by
  obtain ⟨F, hFs, hFr, _⟩ := (mem_splineSpace_iff T).mp hs
  exact (hFr.continuousOn.integrableOn_compact T.isCompact_closedSimplex).congr_fun
    (fun x hx ↦ (hFs ⟨x, hx⟩).trans (extendZeroLinear_apply_of_mem T s hx).symm)
    T.measurableSet_closedSimplex

/-- **Density uniqueness on `splineSpace`**: if `Δ` covers `T.closedSimplex`, two splines in
`splineSpace` agreeing on every open micro-triangle `(Δ τ).openSimplex` are equal on all of
`T.closedSimplex`. -/
theorem eq_of_mem_splineSpace_of_eq_on_openSimplex
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {κ : Type*}
    {Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (hcov : ⋃ τ, (Δ τ).closedSimplex = T.closedSimplex)
    (hsub : ∀ τ, (Δ τ).closedSimplex ⊆ T.closedSimplex)
    {ρ₁ ρ₂ d₁ d₂ : ℕ} {s₁ s₂ : T.closedSimplex → ℝ}
    (hs₁ : s₁ ∈ splineSpace T Δ ρ₁ d₁) (hs₂ : s₂ ∈ splineSpace T Δ ρ₂ d₂)
    (heq : ∀ τ, ∀ x (hx : x ∈ (Δ τ).openSimplex),
      s₁ ⟨x, hsub τ ((Δ τ).openSimplex_subset_closedSimplex hx)⟩ =
      s₂ ⟨x, hsub τ ((Δ τ).openSimplex_subset_closedSimplex hx)⟩) :
    s₁ = s₂ := by
  obtain ⟨F₁, hF₁s, hF₁r, _⟩ := (mem_splineSpace_iff T).mp hs₁
  obtain ⟨F₂, hF₂s, hF₂r, _⟩ := (mem_splineSpace_iff T).mp hs₂
  ext ⟨x, hx⟩
  rw [← hF₁s ⟨x, hx⟩, ← hF₂s ⟨x, hx⟩]
  obtain ⟨τ, hxτ⟩ := Set.mem_iUnion.mp (hcov.symm ▸ hx)
  have hcl : x ∈ closure (Δ τ).openSimplex := (Δ τ).closure_openSimplex.symm ▸ hxτ
  have _ : (𝓝[(Δ τ).openSimplex] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hc₁ := (hF₁r.continuousOn.mono (hsub τ)).continuousWithinAt hxτ
  have hc₂ := (hF₂r.continuousOn.mono (hsub τ)).continuousWithinAt hxτ
  have ht₁ := hc₁.mono (Δ τ).openSimplex_subset_closedSimplex
  have ht₂ := hc₂.mono (Δ τ).openSimplex_subset_closedSimplex
  have hev : F₁ =ᶠ[𝓝[(Δ τ).openSimplex] x] F₂ := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyT := hsub τ ((Δ τ).openSimplex_subset_closedSimplex hy)
    rw [hF₁s ⟨y, hyT⟩, hF₂s ⟨y, hyT⟩, heq τ y hy]
  exact tendsto_nhds_unique ht₁ (ht₂.congr' hev.symm)

/-- Ambient function set `{f : ℝ² → ℝ | restrictTriangle T f ∈ splineSpace T Δ ρ d}` for direct
plug-in to `Quadrature.TriangleQuadRule.IsExactOn`. -/
def splineFunSet (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {κ : Type*}
    (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  {f : EuclideanSpace ℝ (Fin 2) → ℝ | restrictTriangle T f ∈ splineSpace T Δ ρ d}

theorem splineFunSet_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {κ : Type*}
    (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    splineFunSet T Δ ρ d =
      {f : EuclideanSpace ℝ (Fin 2) → ℝ | restrictTriangle T f ∈ splineSpace T Δ ρ d} := by rfl

@[simp]
theorem mem_splineFunSet_iff (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {κ : Type*}
    {Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {ρ d : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} :
    f ∈ splineFunSet T Δ ρ d ↔ restrictTriangle T f ∈ splineSpace T Δ ρ d := by
  rw [splineFunSet_def]; rfl

/-- `SimplexSpline.polyFun2 d` is a subset of `splineFunSet T Δ ρ d`. -/
theorem polyFun2_subset_splineFunSet (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {κ : Type*} (Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (ρ d : ℕ) :
    (SimplexSpline.polyFun2 d : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) ⊆ splineFunSet T Δ ρ d :=
  fun p hp ↦ (mem_splineFunSet_iff T).mpr <|
    polyOnTriangle_le_splineSpace T Δ ρ d ((mem_polyOnTriangle_iff T).mpr ⟨p, hp, rfl⟩)

/-- Exactness of a quadrature rule `Q` on `splineFunSet T Δ ρ d` follows from exactness of `Q` on
`extendZeroLinear T (b i)` for any spanning family `b` of `splineSpace T Δ ρ d`. -/
theorem isExactOn_splineFunSet_of_basis {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    {κ : Type*} {Δ : κ → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} {ρ d : ℕ} {ι : Type*}
    (Q : Quadrature.TriangleQuadRule T) (b : ι → T.closedSimplex → ℝ)
    (hb_mem : ∀ i, b i ∈ splineSpace T Δ ρ d)
    (hb_span : splineSpace T Δ ρ d ≤ Submodule.span ℝ (Set.range b))
    (hex : ∀ i, Q.eval (extendZeroLinear T (b i)) =
      ∫ x in T.closedSimplex, extendZeroLinear T (b i) x) :
    Q.IsExactOn (splineFunSet T Δ ρ d) := by
  let G : Set (EuclideanSpace ℝ (Fin 2) → ℝ) := Set.range fun i ↦ extendZeroLinear T (b i)
  have hspan_exact : Q.IsExactOn (Submodule.span ℝ G : Set (EuclideanSpace ℝ (Fin 2) → ℝ)) := by
    refine Q.isExactOn_span G ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact integrableOn_extendZero_of_mem_splineSpace (hb_mem i)
    · rintro _ ⟨i, rfl⟩; exact hex i
  intro f hf
  have hf' : restrictTriangle T f ∈ splineSpace T Δ ρ d := (mem_splineFunSet_iff T).mp hf
  have hf_ext_mem : extendZeroLinear T (restrictTriangle T f) ∈ Submodule.span ℝ G := by
    have hmap := Submodule.map_mono (f := extendZeroLinear T) hb_span
      ⟨restrictTriangle T f, hf', rfl⟩
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  rw [← quad_eval_extendZero_restrict T Q f, ← setIntegral_extendZero_restrict T f]
  exact hspan_exact _ hf_ext_mem

end SplineSpaces

/-! ### 4. Normalized Bivariate Simplex Splines -/

section NormalizedSimplexSplines

/-- Volumetric normalized bivariate simplex spline
$N_\sigma(x) := \frac{|T|}{\binom{d+2}{2}} S_\sigma(x)$. -/
noncomputable def normVolSimplexSpline (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d : ℕ} (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (2 + d))) (2 + d))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (triAreaOf T / ((d + 2).choose 2 : ℝ)) * SimplexSpline.volSimplexSpline σ x

theorem normVolSimplexSpline_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (2 + d))) (2 + d))
    (x : EuclideanSpace ℝ (Fin 2)) :
    normVolSimplexSpline T σ x =
      (triAreaOf T / ((d + 2).choose 2 : ℝ)) * SimplexSpline.volSimplexSpline σ x := by rfl

/-- Total integral of `normVolSimplexSpline T σ` over `ℝ²` equals `|T| / (d + 2).choose 2`. -/
theorem integral_normVolSimplexSpline (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {d : ℕ} (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (2 + d))) (2 + d)) :
    (∫ x, normVolSimplexSpline T σ x) = triAreaOf T / ((d + 2).choose 2 : ℝ) := by
  simp_rw [normVolSimplexSpline_def]
  rw [integral_const_mul, SimplexSpline.integral_volSimplexSpline_eq_one, mul_one]

/-- Area-normalized recurrence bivariate simplex spline $N_{\mathcal{P}}(x) = |T| M[\mathcal{P}](x)$
on `T` for a knot tuple `K : Fin (d + 3) → ℝ²`. -/
noncomputable def normAreaSpline (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  SimplexSpline.areaSpline (triAreaOf T) K x

theorem normAreaSpline_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    normAreaSpline T K x = SimplexSpline.areaSpline (triAreaOf T) K x := by rfl

/-- Global non-negativity of `normAreaSpline T K`. -/
theorem normAreaSpline_nonneg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ normAreaSpline T K x :=
  SimplexSpline.areaSpline_nonneg (triAreaOf_pos T).le K x

/-- Support containment: `normAreaSpline T K` vanishes outside `convexHull ℝ (Set.range K)`. -/
theorem normAreaSpline_eq_zero_of_notMem_convexHull
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    {K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ convexHull ℝ (Set.range K)) :
    normAreaSpline T K x = 0 := by
  rw [normAreaSpline_def, SimplexSpline.areaSpline_def,
    SimplexSpline.bivSpline_eq_zero_of_notMem_convexHull hx, mul_zero]

/-- Degree-`0` interior value of `normAreaSpline`: if `x` lies in the open interior of a
non-collinear triangle `S`, then `normAreaSpline T S.points x = |T| / |S|`. -/
theorem normAreaSpline_zero_of_mem_openSimplex
    (T S : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S.openSimplex) :
    normAreaSpline T S.points x = triAreaOf T / triAreaOf S := by
  have hS : SimplexSpline.signedArea (S.points 0) (S.points 1) (S.points 2) ≠ 0 :=
    signedArea_points_ne_zero S
  have hpos := (mem_openSimplex_iff_baryCoord_pos S).mp hx
  have hm : SimplexSpline.memHalfOpenTriangle (S.points 0) (S.points 1) (S.points 2) x :=
    SimplexSpline.memHalfOpenTriangle_of_pos_barycentric hS
      (by simpa [baryCoord_apply_zero] using hpos 0)
      (by simpa [baryCoord_apply_one] using hpos 1)
      (by simpa [baryCoord_apply_two] using hpos 2)
  simp only [normAreaSpline_def, SimplexSpline.areaSpline_zero hS, hm, ↓reduceIte, triAreaOf_def]

/-- Permutation invariance of `normAreaSpline T K` in the knot sequence `K`. -/
theorem normAreaSpline_comp_perm (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin (d + 3)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    normAreaSpline T (K ∘ σ) x = normAreaSpline T K x :=
  SimplexSpline.areaSpline_comp_perm (triAreaOf T) K σ x

/-- $\mathfrak{S}_3$ triangle-symmetry equivariance of `normAreaSpline` at off-knotline points. -/
theorem normAreaSpline_triPermEquiv (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (σ : Equiv.Perm (Fin 3)) (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : SimplexSpline.IsOffKnotLines K x) :
    normAreaSpline T (Quadrature.triPermEquiv T σ ∘ K) (Quadrature.triPermEquiv T σ x) =
      normAreaSpline T K x := by
  have h := SimplexSpline.areaSpline_affineEquiv (triAreaOf T) (Quadrature.triPermEquiv T σ) K x hx
  rwa [Quadrature.abs_det_triPermEquiv T σ, one_mul] at h

/-- Micchelli recurrence relation for `normAreaSpline`: if `∑ β = 1` and `∑ β_i K_i = x`, then
$N_K(x) = \sum_i \beta_i N_{K \setminus K_i}(x)$. -/
theorem normAreaSpline_recurrence (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    {K : Fin (d + 4) → EuclideanSpace ℝ (Fin 2)} (hK : SimplexSpline.hasPositiveArea K)
    (x : EuclideanSpace ℝ (Fin 2)) (β : Fin (d + 4) → ℝ)
    (hβ1 : ∑ i, β i = 1) (hβx : ∑ i, β i • K i = x) :
    normAreaSpline T K x =
      ∑ i : Fin (d + 4), β i * normAreaSpline T (K ∘ i.succAbove) x :=
  SimplexSpline.areaSpline_recurrence (triAreaOf T) hK x β hβ1 hβx

/-- Knot insertion formula for `normAreaSpline`: if `∑ γ = 1` and `∑ γ_i K_i = y`, then
$N_K(x) = \sum_i \gamma_i N_{K \cup \{y\} \setminus \{K_i\}}(x)$. -/
theorem normAreaSpline_knotInsertion (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) (y x : EuclideanSpace ℝ (Fin 2))
    (γ : Fin (d + 3) → ℝ) (hγ1 : ∑ i, γ i = 1) (hγy : ∑ i, γ i • K i = y) :
    normAreaSpline T K x =
      ∑ i : Fin (d + 3), γ i * normAreaSpline T (Function.update K i y) x := by
  simp only [normAreaSpline_def, SimplexSpline.areaSpline_def]
  rw [SimplexSpline.bivSpline_knotInsertion K y x γ hγ1 hγy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Directional derivative formula for `normAreaSpline`: if `∑ α = 0`, `∑ α_i K_i = u`, and `x`
lies off all knotlines of `K`, then
$\partial_u N_K(x) = (d + 1) \sum_i \alpha_i N_{K \setminus K_i}(x)$. -/
theorem hasDerivAt_normAreaSpline (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (K : Fin (d + 4) → EuclideanSpace ℝ (Fin 2)) (x u : EuclideanSpace ℝ (Fin 2))
    (α : Fin (d + 4) → ℝ) (hα0 : ∑ i, α i = 0) (hαu : ∑ i, α i • K i = u)
    (hx : SimplexSpline.IsOffKnotLines K x) :
    HasDerivAt (fun t : ℝ ↦ normAreaSpline T K (x + t • u))
      ((d + 1 : ℝ) * ∑ i : Fin (d + 4), α i * normAreaSpline T (K ∘ i.succAbove) x) 0 := by
  simp only [normAreaSpline_def, SimplexSpline.areaSpline_def]
  have hd := HasDerivAt.const_mul (triAreaOf T)
    (SimplexSpline.hasDerivAt_bivSpline K x u α hα0 hαu hx)
  convert hd using 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma affine_same_sign_on_convex {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : Convex ℝ U)
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hno : ∀ z ∈ U, ℓ z ≠ 0)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ U) (hy : y ∈ U) :
    0 < ℓ x ↔ 0 < ℓ y := by
  by_contra hiff
  have hmul : ℓ x * ℓ y < 0 := by
    rcases lt_or_gt_of_ne (hno x hx) with hx' | hx' <;>
      rcases lt_or_gt_of_ne (hno y hy) with hy' | hy'
    · exact absurd (iff_of_false hx'.not_gt hy'.not_gt) hiff
    · exact mul_neg_of_neg_of_pos hx' hy'
    · exact mul_neg_of_pos_of_neg hx' hy'
    · exact absurd (iff_of_true hx' hy') hiff
  have hne : ℓ x - ℓ y ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h] at hmul; linarith [mul_self_nonneg (ℓ y)]
  let t : ℝ := ℓ x / (ℓ x - ℓ y)
  have ht0 : 0 ≤ t := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact div_nonneg_of_nonpos (by nlinarith) hlt.le
    · exact div_nonneg (by nlinarith) hgt.le
  have ht1 : t ≤ 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (div_le_iff_of_neg hlt).mpr (by nlinarith)
    · exact (div_le_one hgt).mpr (by nlinarith)
  have hzU : (1 - t) • x + t • y ∈ U := hU hx hy (by linarith) ht0 (by ring)
  apply hno ((1 - t) • x + t • y) hzU
  have hseg : ℓ ((1 - t) • x + t • y) = (1 - t) * ℓ x + t * ℓ y := by
    have h1 := ℓ.map_vadd x (t • (y - x))
    have h2 : t • (y - x) +ᵥ x = (1 - t) • x + t • y := by
      rw [vadd_eq_add, smul_sub, sub_smul, one_smul]; abel
    have h3 : ℓ.linear (y - x) = ℓ y - ℓ x := by
      have := ℓ.map_vadd x (y - x); simp only [vadd_eq_add, sub_add_cancel] at this; linarith
    simp only [h2, vadd_eq_add, map_smul, smul_eq_mul, h3] at h1; linarith
  rw [hseg]; dsimp [t]; field_simp [hne]; ring

/-- **Global polynomiality of `bivSpline K` on any convex off-knotline set**: if `U ⊆ ℝ²` is convex
and every point of `U` lies off all knotlines of `K : Fin (d + 3) → ℝ²`, then `bivSpline K` agrees
on all of `U` with a polynomial in `MvPolynomial.restrictTotalDegree (Fin 2) ℝ d`. -/
theorem bivSpline_eq_polyEval2_on_convex_off_knotlines {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : Convex ℝ U) (hoff : ∀ x ∈ U, SimplexSpline.IsOffKnotLines K x) :
    ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      ∀ x ∈ U, SimplexSpline.bivSpline K x = SimplexSpline.polyEval2 P x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, Submodule.zero_mem _, fun _ hx ↦ hx.elim⟩
  induction d with
  | zero =>
    refine ⟨MvPolynomial.C (SimplexSpline.baseSpline K x₀),
      by rw [MvPolynomial.mem_restrictTotalDegree]; simp, fun x hx ↦ ?_⟩
    rw [SimplexSpline.bivSpline_zero, SimplexSpline.polyEval2_apply, MvPolynomial.eval_C,
      SimplexSpline.baseSpline_def, SimplexSpline.baseSpline_def]
    by_cases h0 : SimplexSpline.signedArea (K 0) (K 1) (K 2) = 0
    · simp [h0]
    have hhp : ∀ i j : Fin 3, K i ≠ K j →
        (SimplexSpline.halfPlanePos (K i) (K j) x ↔
          SimplexSpline.halfPlanePos (K i) (K j) x₀) := by
      intro i j hij
      have hne_x := hoff x hx i j hij
      have hne_0 := hoff x₀ hx₀ i j hij
      have h1 : SimplexSpline.halfPlanePos (K i) (K j) x ↔
          0 < SimplexSpline.signedArea (K i) (K j) x :=
        ⟨fun hp ↦ by
          rw [SimplexSpline.halfPlanePos_def] at hp
          rcases hp with hp | ⟨hp, -⟩ | ⟨hp, -, -⟩
          exacts [hp, absurd hp hne_x, absurd hp hne_x],
         fun hp ↦ by rw [SimplexSpline.halfPlanePos_def]; exact Or.inl hp⟩
      have h2 : SimplexSpline.halfPlanePos (K i) (K j) x₀ ↔
          0 < SimplexSpline.signedArea (K i) (K j) x₀ :=
        ⟨fun hp ↦ by
          rw [SimplexSpline.halfPlanePos_def] at hp
          rcases hp with hp | ⟨hp, -⟩ | ⟨hp, -, -⟩
          exacts [hp, absurd hp hne_0, absurd hp hne_0],
         fun hp ↦ by rw [SimplexSpline.halfPlanePos_def]; exact Or.inl hp⟩
      exact h1.trans <| (affine_same_sign_on_convex hU
        (ℓ := signedAreaAffine (K i) (K j)) (fun z hz ↦ hoff z hz i j hij) hx hx₀).trans h2.symm
    have h01 : K 0 ≠ K 1 := fun h ↦ h0 (by rw [h, SimplexSpline.signedArea_self_left])
    have h12 : K 1 ≠ K 2 := fun h ↦ h0 (by rw [h, SimplexSpline.signedArea_self_right])
    have h20 : K 2 ≠ K 0 := fun h ↦ h0 (by rw [h, SimplexSpline.signedArea_self_outer])
    have hmem : SimplexSpline.memHalfOpenTriangle (K 0) (K 1) (K 2) x ↔
        SimplexSpline.memHalfOpenTriangle (K 0) (K 1) (K 2) x₀ := by
      rw [SimplexSpline.memHalfOpenTriangle_def, SimplexSpline.memHalfOpenTriangle_def,
        hhp 0 1 h01, hhp 1 2 h12, hhp 2 0 h20,
        hhp 0 2 h20.symm, hhp 2 1 h12.symm, hhp 1 0 h01.symm]
    simp only [h0, ↓reduceIte]
    by_cases hm : SimplexSpline.memHalfOpenTriangle (K 0) (K 1) (K 2) x
    · have hm0 := hmem.mp hm
      simp only [hm, hm0, ↓reduceIte]
    · have hm0 := mt hmem.mpr hm
      simp only [hm, hm0, ↓reduceIte]
  | succ d ih =>
    by_cases hK : SimplexSpline.hasPositiveArea K
    · obtain ⟨a, b, c, hD⟩ := hK
      obtain ⟨Pa, hPa, ha⟩ := ih (K ∘ a.succAbove) fun z hz ↦ (hoff z hz).comp_succAbove a
      obtain ⟨Pb, hPb, hb⟩ := ih (K ∘ b.succAbove) fun z hz ↦ (hoff z hz).comp_succAbove b
      obtain ⟨Pc, hPc, hc⟩ := ih (K ∘ c.succAbove) fun z hz ↦ (hoff z hz).comp_succAbove c
      let Q : MvPolynomial (Fin 2) ℝ :=
        Pa * (MvPolynomial.C (SimplexSpline.signedArea (K a) (K b) (K c))⁻¹ *
          SimplexSpline.affineToMvPoly (signedAreaAffine (K b) (K c))) +
        Pb * (MvPolynomial.C (SimplexSpline.signedArea (K a) (K b) (K c))⁻¹ *
          SimplexSpline.affineToMvPoly (signedAreaAffine (K c) (K a))) +
        Pc * (MvPolynomial.C (SimplexSpline.signedArea (K a) (K b) (K c))⁻¹ *
          SimplexSpline.affineToMvPoly (signedAreaAffine (K a) (K b)))
      have hlin_deg (u v : EuclideanSpace ℝ (Fin 2)) :
          (MvPolynomial.C (SimplexSpline.signedArea (K a) (K b) (K c))⁻¹ *
            SimplexSpline.affineToMvPoly (signedAreaAffine u v)) ∈
            MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
        rw [MvPolynomial.mem_restrictTotalDegree]
        exact (MvPolynomial.totalDegree_mul _ _).trans <| by
          simpa [MvPolynomial.totalDegree_C] using
            SimplexSpline.totalDegree_affineToMvPoly_le (signedAreaAffine u v)
      have hmul_deg {P₁ P₂ : MvPolynomial (Fin 2) ℝ} {d₁ d₂ : ℕ}
          (h₁ : P₁ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d₁)
          (h₂ : P₂ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d₂) :
          P₁ * P₂ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d₁ + d₂) := by
        rw [MvPolynomial.mem_restrictTotalDegree] at h₁ h₂ ⊢
        exact (MvPolynomial.totalDegree_mul P₁ P₂).trans (Nat.add_le_add h₁ h₂)
      refine ⟨Q, Submodule.add_mem _ (Submodule.add_mem _
        (hmul_deg hPa (hlin_deg _ _)) (hmul_deg hPb (hlin_deg _ _)))
        (hmul_deg hPc (hlin_deg _ _)), fun x hx ↦ ?_⟩
      have hab : a ≠ b := fun e ↦ hD (by rw [e, SimplexSpline.signedArea_self_left])
      have hbc : b ≠ c := fun e ↦ hD (by rw [e, SimplexSpline.signedArea_self_right])
      have hac : a ≠ c := fun e ↦ hD (by rw [e, SimplexSpline.signedArea_self_outer])
      let β : Fin (d + 4) → ℝ := fun m ↦
        if m = a then SimplexSpline.signedArea x (K b) (K c) /
            SimplexSpline.signedArea (K a) (K b) (K c)
        else if m = b then SimplexSpline.signedArea (K a) x (K c) /
            SimplexSpline.signedArea (K a) (K b) (K c)
        else if m = c then SimplexSpline.signedArea (K a) (K b) x /
            SimplexSpline.signedArea (K a) (K b) (K c)
        else 0
      have hsum3 : ∀ {M : Type} [AddCommMonoid M] (f : Fin (d + 4) → M),
          (∀ m, m ∉ ({a, b, c} : Finset (Fin (d + 4))) → f m = 0) →
          ∑ m, f m = f a + f b + f c := fun f hf ↦ by
        rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset _)) (fun m _ hm ↦ hf m hm),
          Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
          Finset.sum_singleton, add_assoc]
      have hβ0 : ∀ m, m ∉ ({a, b, c} : Finset (Fin (d + 4))) → β m = 0 := fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [β, hm.1, hm.2.1, hm.2.2]
      rw [SimplexSpline.bivSpline_recurrence ⟨a, b, c, hD⟩ x β
          (by rw [hsum3 β hβ0]
              simpa [β, hab.symm, hac.symm, hbc.symm] using SimplexSpline.sum_signedArea_div hD x)
          (by rw [hsum3 (fun m ↦ β m • K m) (fun m hm ↦ by rw [hβ0 m hm, zero_smul])]
              simpa [β, hab.symm, hac.symm, hbc.symm] using
                (SimplexSpline.sum_signedArea_smul hD x).symm),
        hsum3 (fun m ↦ β m * SimplexSpline.bivSpline (K ∘ m.succAbove) x)
          (fun m hm ↦ by rw [hβ0 m hm, zero_mul])]
      simp only [β, ↓reduceIte, hab.symm, hac.symm, hbc.symm, ha x hx, hb x hx, hc x hx, Q,
        map_add, Pi.add_apply, SimplexSpline.polyEval2_mul, SimplexSpline.polyEval2_affineToMvPoly,
        signedAreaAffine_apply]
      have hC : SimplexSpline.polyEval2
          (MvPolynomial.C (SimplexSpline.signedArea (K a) (K b) (K c))⁻¹) x =
          (SimplexSpline.signedArea (K a) (K b) (K c))⁻¹ := by
        rw [SimplexSpline.polyEval2_apply, MvPolynomial.eval_C]
      rw [hC, (SimplexSpline.signedArea_cycle x (K b) (K c)).symm,
        show SimplexSpline.signedArea (K a) x (K c) = SimplexSpline.signedArea (K c) (K a) x by
          rw [SimplexSpline.signedArea_cycle, SimplexSpline.signedArea_cycle]]
      ring
    · exact ⟨0, Submodule.zero_mem _, fun x _ ↦ by
        rw [SimplexSpline.bivSpline_eq_zero_of_not_hasPositiveArea hK, map_zero, Pi.zero_apply]⟩

/-- Global polynomiality of `normAreaSpline T K` on any convex off-knotline set `U ⊆ ℝ²`. -/
theorem normAreaSpline_eq_polyEval2_on_convex_off_knotlines
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : Convex ℝ U) (hoff : ∀ x ∈ U, SimplexSpline.IsOffKnotLines K x) :
    ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      ∀ x ∈ U, normAreaSpline T K x = SimplexSpline.polyEval2 P x := by
  obtain ⟨P, hP, hPx⟩ := bivSpline_eq_polyEval2_on_convex_off_knotlines K hU hoff
  refine ⟨MvPolynomial.C (triAreaOf T) * P, ?_, fun x hx ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree] at hP ⊢
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa [MvPolynomial.totalDegree_C] using hP)
  · rw [normAreaSpline_def, SimplexSpline.areaSpline_def, hPx x hx, SimplexSpline.polyEval2_mul,
      SimplexSpline.polyEval2_apply, SimplexSpline.polyEval2_apply, MvPolynomial.eval_C]

end NormalizedSimplexSplines

end Papers.arxiv_2412_06678
