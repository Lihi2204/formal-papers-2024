module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Combinatorics.StructuralDecomposition.KPlanarDrawing
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for Cubic Bézier Graph Drawings

Defines planar cubic Bézier curves (`CubicBezier`), their Bernstein evaluation, derivatives,
degree elevation from quadratic Bézier curves, affine equivariance, convex hull containment,
regularity, bounded curvature (using `EuclideanGeometry.planarCurvature`), right-angle crossings,
and cubic Bézier graph drawings (`CubicBezierDrawing`) wired directly to canonical `PaperLib`
carriers `SimpleGraph.IsPlanarDrawing` and `SimpleGraph.IsKPlanarDrawing`.

Corresponds to the definitions in Section 1 and Section 2 of `arXiv:2410.12083` (`main.tex`).
-/

public section

open scoped Real InnerProductSpace EuclideanSpace
open EuclideanGeometry Set Filter Topology

namespace Papers.arxiv_2410_12083

/-! ### 1. Planar Points and Similarities -/

/-- Construct a point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl

@[simp]
theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

theorem mkPt_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem mkPt_eta (p : EuclideanSpace ℝ (Fin 2)) : mkPt (p 0) (p 1) = p :=
  mkPt_ext rfl rfl

theorem mkPt_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkPt x₁ y₁ + mkPt x₂ y₂ = mkPt (x₁ + x₂) (y₁ + y₂) :=
  mkPt_ext rfl rfl

theorem mkPt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkPt x₁ y₁ - mkPt x₂ y₂ = mkPt (x₁ - x₂) (y₁ - y₂) :=
  mkPt_ext rfl rfl

theorem mkPt_smul (c x y : ℝ) :
    c • mkPt x y = mkPt (c * x) (c * y) :=
  mkPt_ext rfl rfl

theorem planarCross_mkPt (x₁ y₁ x₂ y₂ : ℝ) :
    planarCross (mkPt x₁ y₁) (mkPt x₂ y₂) = x₁ * y₂ - y₁ * x₂ := by
  rw [planarCross_def]; rfl

theorem inner_mkPt (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪mkPt x₁ y₁, mkPt x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mkPt, mul_comm]

theorem norm_sq_mkPt (x y : ℝ) :
    ‖mkPt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkPt]; ring

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
@[expose] noncomputable def planarToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  invFun z := mkPt z.re z.im
  map_add' p q := by apply Complex.ext <;> simp
  map_smul' c p := by apply Complex.ext <;> simp
  left_inv p := by apply mkPt_ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' p := by
    change ‖(⟨p 0, p 1⟩ : ℂ)‖ = ‖p‖
    have hsq : ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← mkPt_eta p, norm_sq_mkPt]
      simp [sq]
    nlinarith [norm_nonneg (⟨p 0, p 1⟩ : ℂ), norm_nonneg p]

@[simp]
theorem planarToComplex_re (p : EuclideanSpace ℝ (Fin 2)) : (planarToComplex p).re = p 0 := rfl

@[simp]
theorem planarToComplex_im (p : EuclideanSpace ℝ (Fin 2)) : (planarToComplex p).im = p 1 := rfl

@[simp]
theorem planarToComplex_symm_zero (z : ℂ) : (planarToComplex.symm z) 0 = z.re := rfl

@[simp]
theorem planarToComplex_symm_one (z : ℂ) : (planarToComplex.symm z) 1 = z.im := rfl

/-- An affine similarity map on `EuclideanSpace ℝ (Fin 2)` given by translation `b`, scaling `s`,
and linear isometry `L`: `x ↦ b + s • L x`. -/
@[expose] noncomputable def similarityAffine (b : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := b + s • L x
  linear := s • L.toLinearMap
  map_vadd' p v := by
    change b + s • L (v + p) = s • L v + (b + s • L p)
    rw [map_add, smul_add]
    abel

@[simp]
theorem similarityAffine_apply (b : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    similarityAffine b s L x = b + s • L x := rfl

/-! ### 2. Cubic Bézier Curves -/

/-- A planar cubic Bézier curve defined by four control points `p0, p1, p2, p3` in `ℝ²`. -/
@[ext]
structure CubicBezier where
  /-- Starting endpoint `P₀`. -/
  p0 : EuclideanSpace ℝ (Fin 2)
  /-- First interior control point `P₁`. -/
  p1 : EuclideanSpace ℝ (Fin 2)
  /-- Second interior control point `P₂`. -/
  p2 : EuclideanSpace ℝ (Fin 2)
  /-- Ending endpoint `P₃`. -/
  p3 : EuclideanSpace ℝ (Fin 2)

namespace CubicBezier

/-- Bernstein evaluation of a cubic Bézier curve at parameter `t : ℝ`:
`f(t) = (1 - t)^3 P₀ + 3 (1 - t)^2 t P₁ + 3 (1 - t) t^2 P₂ + t^3 P₃`. -/
@[expose] noncomputable def eval (c : CubicBezier) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 - t) ^ 3) • c.p0 + (3 * (1 - t) ^ 2 * t) • c.p1 +
    (3 * (1 - t) * t ^ 2) • c.p2 + (t ^ 3) • c.p3

@[simp]
theorem eval_zero (c : CubicBezier) : c.eval 0 = c.p0 := by
  simp [eval]

@[simp]
theorem eval_one (c : CubicBezier) : c.eval 1 = c.p3 := by
  simp [eval]

theorem eval_coord_zero (c : CubicBezier) (t : ℝ) :
    c.eval t 0 = (1 - t) ^ 3 * c.p0 0 + 3 * (1 - t) ^ 2 * t * c.p1 0 +
      3 * (1 - t) * t ^ 2 * c.p2 0 + t ^ 3 * c.p3 0 := by
  simp [eval]

theorem eval_coord_one (c : CubicBezier) (t : ℝ) :
    c.eval t 1 = (1 - t) ^ 3 * c.p0 1 + 3 * (1 - t) ^ 2 * t * c.p1 1 +
      3 * (1 - t) * t ^ 2 * c.p2 1 + t ^ 3 * c.p3 1 := by
  simp [eval]

/-- Reversed cubic Bézier curve traversing the same trace from `p3` to `p0`. -/
@[expose, simps]
def reverse (c : CubicBezier) : CubicBezier where
  p0 := c.p3
  p1 := c.p2
  p2 := c.p1
  p3 := c.p0

@[simp]
theorem reverse_reverse (c : CubicBezier) : c.reverse.reverse = c := by
  ext <;> rfl

theorem eval_reverse (c : CubicBezier) (t : ℝ) :
    c.reverse.eval t = c.eval (1 - t) := by
  apply mkPt_ext <;> simp only [eval_coord_zero, eval_coord_one, reverse_p0, reverse_p1,
    reverse_p2, reverse_p3] <;> ring

/-- A straight line segment from `a` to `b` represented as a cubic Bézier curve with trisection
control points. -/
@[expose, simps]
noncomputable def line (a b : EuclideanSpace ℝ (Fin 2)) : CubicBezier where
  p0 := a
  p1 := ((2 : ℝ) / 3) • a + ((1 : ℝ) / 3) • b
  p2 := ((1 : ℝ) / 3) • a + ((2 : ℝ) / 3) • b
  p3 := b

theorem eval_line (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (line a b).eval t = (1 - t) • a + t • b := by
  apply mkPt_ext <;>
    simp only [eval_coord_zero, eval_coord_one, line_p0, line_p1, line_p2, line_p3,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem line_reverse (a b : EuclideanSpace ℝ (Fin 2)) :
    (line a b).reverse = line b a := by
  ext i <;> simp only [reverse, line, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Degree elevation of a quadratic Bézier curve `(q0, q1, q2)` to a cubic Bézier curve via de
Casteljau's identity (`main.tex` Section 2.1). -/
@[expose, simps]
noncomputable def ofQuadratic (q0 q1 q2 : EuclideanSpace ℝ (Fin 2)) : CubicBezier where
  p0 := q0
  p1 := ((1 : ℝ) / 3) • q0 + ((2 : ℝ) / 3) • q1
  p2 := ((2 : ℝ) / 3) • q1 + ((1 : ℝ) / 3) • q2
  p3 := q2

theorem eval_ofQuadratic (q0 q1 q2 : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (ofQuadratic q0 q1 q2).eval t =
      ((1 - t) ^ 2) • q0 + (2 * (1 - t) * t) • q1 + (t ^ 2) • q2 := by
  apply mkPt_ext <;>
    simp only [eval_coord_zero, eval_coord_one, ofQuadratic_p0, ofQuadratic_p1, ofQuadratic_p2,
      ofQuadratic_p3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem ofQuadratic_reverse (q0 q1 q2 : EuclideanSpace ℝ (Fin 2)) :
    (ofQuadratic q0 q1 q2).reverse = ofQuadratic q2 q1 q0 := by
  ext i <;> simp only [reverse, ofQuadratic, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Pointwise affine/convex combination `k • c₁ + (1 - k) • c₂` of two cubic Bézier curves. -/
@[expose, simps]
noncomputable def convexComb (k : ℝ) (c₁ c₂ : CubicBezier) : CubicBezier where
  p0 := k • c₁.p0 + (1 - k) • c₂.p0
  p1 := k • c₁.p1 + (1 - k) • c₂.p1
  p2 := k • c₁.p2 + (1 - k) • c₂.p2
  p3 := k • c₁.p3 + (1 - k) • c₂.p3

theorem eval_convexComb (k : ℝ) (c₁ c₂ : CubicBezier) (t : ℝ) :
    (convexComb k c₁ c₂).eval t = k • c₁.eval t + (1 - k) • c₂.eval t := by
  apply mkPt_ext <;>
    simp only [eval_coord_zero, eval_coord_one, convexComb_p0, convexComb_p1, convexComb_p2,
      convexComb_p3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Apply an affine map `Φ` to the four control points of a cubic Bézier curve. -/
@[expose, simps]
def mapAffine (Φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : CubicBezier) : CubicBezier where
  p0 := Φ c.p0
  p1 := Φ c.p1
  p2 := Φ c.p2
  p3 := Φ c.p3

/-- Affine equivariance of cubic Bézier curves (`main.tex` Section 2). -/
theorem eval_mapAffine (Φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : CubicBezier) (t : ℝ) :
    (c.mapAffine Φ).eval t = Φ (c.eval t) := by
  have hrew : ∀ (a b d e : EuclideanSpace ℝ (Fin 2)),
      ((1 - t) ^ 3) • a + (3 * (1 - t) ^ 2 * t) • b +
        (3 * (1 - t) * t ^ 2) • d + (t ^ 3) • e =
      ((3 * (1 - t) ^ 2 * t) • (b - a) + (3 * (1 - t) * t ^ 2) • (d - a) +
        (t ^ 3) • (e - a)) +ᵥ a := by
    intro a b d e
    apply mkPt_ext <;>
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [eval, eval, mapAffine_p0, mapAffine_p1, mapAffine_p2, mapAffine_p3,
    hrew (Φ c.p0) (Φ c.p1) (Φ c.p2) (Φ c.p3), hrew c.p0 c.p1 c.p2 c.p3,
    AffineMap.map_vadd]
  congr 1
  simp only [map_add, map_smul]
  have hlin : ∀ p q, Φ.linear (p - q) = Φ p - Φ q := fun p q ↦ by
    have h := Φ.map_vadd q (p - q)
    simp only [vadd_eq_add, sub_add_cancel] at h
    rw [h]; abel
  rw [hlin, hlin, hlin]

theorem mapAffine_reverse (Φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : CubicBezier) :
    (c.mapAffine Φ).reverse = c.reverse.mapAffine Φ := by
  ext <;> rfl

/-- **Convex hull property** of cubic Bézier curves: for `t ∈ [0, 1]`, `c.eval t` lies in the
convex hull of its four control points. -/
theorem eval_mem_convexHull (c : CubicBezier) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c.eval t ∈ convexHull ℝ ({c.p0, c.p1, c.p2, c.p3} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h0 : 0 ≤ t := ht.1
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  let w : Fin 4 → ℝ := ![(1 - t) ^ 3, 3 * (1 - t) ^ 2 * t, 3 * (1 - t) * t ^ 2, t ^ 3]
  let p : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![c.p0, c.p1, c.p2, c.p3]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> dsimp [w] <;> positivity
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
    rw [Fin.sum_univ_four]
    change (1 - t) ^ 3 + 3 * (1 - t) ^ 2 * t + 3 * (1 - t) * t ^ 2 + t ^ 3 = 1
    ring
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      p i ∈ ({c.p0, c.p1, c.p2, c.p3} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro i _
    fin_cases i <;> simp [p]
  have hmem := (convex_convexHull ℝ _).sum_mem hw0 hw1
    (fun i hi ↦ subset_convexHull ℝ _ (hp i hi))
  convert hmem using 1
  rw [Fin.sum_univ_four]
  rfl

/-- Explicit first derivative formula for a cubic Bézier curve. -/
@[expose] noncomputable def derivEval (c : CubicBezier) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (3 * (1 - t) ^ 2) • (c.p1 - c.p0) + (6 * (1 - t) * t) • (c.p2 - c.p1) +
    (3 * t ^ 2) • (c.p3 - c.p2)

/-- Explicit formula for `CubicBezier.derivEval`. -/
theorem derivEval_eq (c : CubicBezier) (t : ℝ) :
    c.derivEval t =
      (3 * (1 - t) ^ 2) • (c.p1 - c.p0) + (6 * (1 - t) * t) • (c.p2 - c.p1) +
        (3 * t ^ 2) • (c.p3 - c.p2) := rfl

/-- Explicit second derivative formula for a cubic Bézier curve. -/
@[expose] noncomputable def deriv2Eval (c : CubicBezier) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (6 * (1 - t)) • (c.p2 - (2 : ℝ) • c.p1 + c.p0) +
    (6 * t) • (c.p3 - (2 : ℝ) • c.p2 + c.p1)

/-- Explicit formula for `CubicBezier.deriv2Eval`. -/
theorem deriv2Eval_eq (c : CubicBezier) (t : ℝ) :
    c.deriv2Eval t =
      (6 * (1 - t)) • (c.p2 - (2 : ℝ) • c.p1 + c.p0) +
        (6 * t) • (c.p3 - (2 : ℝ) • c.p2 + c.p1) := rfl

private lemma hasDerivAt_coord_eval (c : CubicBezier) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ c.eval s i) (c.derivEval t i) t := by
  have hfun : (fun s ↦ c.eval s i) = fun s ↦
      (1 - s) ^ 3 * c.p0 i + 3 * (1 - s) ^ 2 * s * c.p1 i +
        3 * (1 - s) * s ^ 2 * c.p2 i + s ^ 3 * c.p3 i := by
    ext s; simp [eval]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have ht0 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3 * c.p0 i)
      (3 * (1 - t) ^ 2 * (-1) * c.p0 i) t :=
    (h1.pow 3).mul_const (c.p0 i)
  have ht1 : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s) ^ 2 * s * c.p1 i)
      (((3 * (2 * (1 - t) ^ 1 * (-1))) * t + (3 * (1 - t) ^ 2) * 1) * c.p1 i) t :=
    ((((h1.pow 2).const_mul 3).mul (hasDerivAt_id t)).mul_const (c.p1 i))
  have ht2 : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s) * s ^ 2 * c.p2 i)
      (((3 * (-1)) * t ^ 2 + (3 * (1 - t)) * (2 * t ^ 1)) * c.p2 i) t := by
    simpa using (((h1.const_mul 3).mul ((hasDerivAt_id t).pow 2)).mul_const (c.p2 i))
  have ht3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 * c.p3 i)
      ((3 * t ^ 2) * c.p3 i) t := by
    simpa using (((hasDerivAt_id t).pow 3).mul_const (c.p3 i))
  convert ((ht0.add ht1).add ht2).add ht3 using 1
  simp only [derivEval, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem hasDerivAt_eval (c : CubicBezier) (t : ℝ) :
    HasDerivAt c.eval (c.derivEval t) t := by
  have hfun : c.eval = fun s ↦
      c.eval s 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        c.eval s 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : c.derivEval t =
      c.derivEval t 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        c.derivEval t 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]
  exact ((hasDerivAt_coord_eval c 0 t).smul_const _).add
    ((hasDerivAt_coord_eval c 1 t).smul_const _)

theorem deriv_eval (c : CubicBezier) (t : ℝ) :
    deriv c.eval t = c.derivEval t :=
  (c.hasDerivAt_eval t).deriv

theorem deriv_eval_zero (c : CubicBezier) :
    deriv c.eval 0 = (3 : ℝ) • (c.p1 - c.p0) := by
  rw [deriv_eval]; simp [derivEval]

theorem deriv_eval_one (c : CubicBezier) :
    deriv c.eval 1 = (3 : ℝ) • (c.p3 - c.p2) := by
  rw [deriv_eval]; simp [derivEval]

theorem hasDerivAt_deriv_eval (c : CubicBezier) (t : ℝ) :
    HasDerivAt (deriv c.eval) (c.deriv2Eval t) t := by
  have hfun : deriv c.eval = c.derivEval := funext c.deriv_eval
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hd0 : HasDerivAt (fun s : ℝ ↦ 3 * (1 - s) ^ 2) (3 * (2 * (1 - t) ^ 1 * (-1))) t := by
    simpa using (h1.pow 2).const_mul 3
  have hd1 : HasDerivAt (fun s : ℝ ↦ 6 * (1 - s) * s)
      ((6 * (-1)) * t + 6 * (1 - t) * 1) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ 6 * (1 - s) * s)
        (6 * (-1) * t + 6 * (1 - t) * 1) t :=
      (h1.const_mul 6).mul (hasDerivAt_id t)
    exact hmul
  have hd2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * (2 * t ^ 1)) t := by
    have hpow : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (3 * (↑2 * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id t).pow 2).const_mul 3
    exact hpow.congr_deriv (by norm_num)
  have hsum := ((hd0.smul_const (c.p1 - c.p0)).add (hd1.smul_const (c.p2 - c.p1))).add
    (hd2.smul_const (c.p3 - c.p2))
  have hfn_eq : c.derivEval =
      fun y ↦ (3 * (1 - y) ^ 2) • (c.p1 - c.p0) + (6 * (1 - y) * y) • (c.p2 - c.p1) +
        (3 * y ^ 2) • (c.p3 - c.p2) := rfl
  rw [hfn_eq]
  refine hsum.congr_deriv ?_
  apply mkPt_ext <;>
    simp only [deriv2Eval, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem deriv_deriv_eval (c : CubicBezier) (t : ℝ) :
    deriv (deriv c.eval) t = c.deriv2Eval t :=
  (c.hasDerivAt_deriv_eval t).deriv

@[fun_prop]
theorem contDiff_eval (c : CubicBezier) : ContDiff ℝ (⊤ : ℕ∞) c.eval := by
  unfold eval
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ 1 - t) := contDiff_const.sub contDiff_id
  exact ((((h1.pow 3).smul contDiff_const).add
    (((contDiff_const.mul (h1.pow 2)).mul contDiff_id).smul contDiff_const)).add
    (((contDiff_const.mul h1).mul (contDiff_id.pow 2)).smul contDiff_const)).add
    ((contDiff_id.pow 3).smul contDiff_const)

@[fun_prop]
theorem continuous_eval (c : CubicBezier) : Continuous c.eval :=
  c.contDiff_eval.continuous

theorem deriv_eval_reverse (c : CubicBezier) (t : ℝ) :
    deriv c.reverse.eval t = -deriv c.eval (1 - t) := by
  rw [deriv_eval, deriv_eval]
  apply mkPt_ext <;>
    simp only [derivEval, reverse_p0, reverse_p1, reverse_p2, reverse_p3,
      PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- View a cubic Bézier curve on `[0, 1]` as a continuous topological `Path` in `ℂ` via
`planarToComplex`. -/
@[expose] noncomputable def toPath (c : CubicBezier) :
    _root_.Path (planarToComplex c.p0) (planarToComplex c.p3) where
  toFun s := planarToComplex (c.eval s)
  continuous_toFun :=
    planarToComplex.continuous.comp (c.continuous_eval.comp continuous_subtype_val)
  source' := by simp
  target' := by simp

@[simp]
theorem toPath_apply (c : CubicBezier) (s : unitInterval) :
    c.toPath s = planarToComplex (c.eval s) := rfl

theorem range_toPath (c : CubicBezier) :
    range c.toPath = planarToComplex '' (c.eval '' Icc (0 : ℝ) 1) := by
  ext z
  simp only [mem_range, mem_image, toPath_apply]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨c.eval s, ⟨s, s.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

theorem image_Ioo_toPath (c : CubicBezier) :
    c.toPath '' Ioo (0 : unitInterval) 1 = planarToComplex '' (c.eval '' Ioo (0 : ℝ) 1) := by
  ext z
  simp only [mem_image, toPath_apply, mem_Ioo]
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    exact ⟨c.eval s, ⟨s, ⟨h0, h1⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, ⟨h0, h1⟩, rfl⟩, rfl⟩
    exact ⟨⟨t, ⟨h0.le, h1.le⟩⟩, ⟨h0, h1⟩, rfl⟩

theorem range_toPath_reverse (c : CubicBezier) :
    range c.reverse.toPath = range c.toPath := by
  rw [range_toPath, range_toPath]
  congr 1
  ext p
  simp only [mem_image, mem_Icc, eval_reverse]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by rw [sub_sub_cancel]⟩

/-- A cubic Bézier curve is **regular** on `[0, 1]` if its velocity never vanishes on `[0, 1]`. -/
@[expose] def IsRegular (c : CubicBezier) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, deriv c.eval t ≠ 0

/-- A cubic Bézier curve is **simple** if `c.eval` is injective on `[0, 1]`. -/
@[expose] def IsSimple (c : CubicBezier) : Prop :=
  InjOn c.eval (Icc (0 : ℝ) 1)

theorem IsSimple.injective_toPath {c : CubicBezier} (hc : c.IsSimple) :
    Function.Injective c.toPath := by
  intro s₁ s₂ h
  have heq : c.eval s₁ = c.eval s₂ := planarToComplex.injective h
  exact Subtype.ext (hc s₁.2 s₂.2 heq)

theorem IsRegular.reverse {c : CubicBezier} (hc : c.IsRegular) : c.reverse.IsRegular := by
  intro t ht
  rw [deriv_eval_reverse, neg_ne_zero]
  exact hc (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem IsSimple.reverse {c : CubicBezier} (hc : c.IsSimple) : c.reverse.IsSimple := by
  intro t₁ ht₁ t₂ ht₂ h
  simp only [eval_reverse] at h
  have := hc ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
    ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ h
  linarith

theorem isRegular_line {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    (line a b).IsRegular := by
  intro t _
  have hd : deriv (line a b).eval t = b - a := by
    have hfun : (line a b).eval = fun s ↦ (1 - s) • a + s • b := funext (eval_line a b)
    rw [hfun]
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • a) ((-1 : ℝ) • a) t := hsub.smul_const a
    have h2 : HasDerivAt (fun s : ℝ ↦ s • b) ((1 : ℝ) • b) t := (hasDerivAt_id t).smul_const b
    have hsum : HasDerivAt (fun s : ℝ ↦ (1 - s) • a + s • b) ((-1 : ℝ) • a + (1 : ℝ) • b) t :=
      h1.add h2
    rw [hsum.deriv, neg_one_smul, one_smul, neg_add_eq_sub]
  rw [hd]
  exact sub_ne_zero.mpr hab.symm

theorem isSimple_line {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    (line a b).IsSimple := by
  intro t₁ _ t₂ _ h
  simp only [eval_line] at h
  have hsub : (t₁ - t₂) • (b - a) = 0 := by
    have : ((1 - t₁) • a + t₁ • b) - ((1 - t₂) • a + t₂ • b) = (t₁ - t₂) • (b - a) := by
      apply mkPt_ext <;>
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    rw [← this, h, sub_self]
  rcases smul_eq_zero.mp hsub with h0 | hba
  · linarith
  · exact absurd (sub_eq_zero.mp hba).symm hab

theorem planarCurvature_line_eval (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarCurvature (line a b).eval t = 0 := by
  have hfun : (line a b).eval = fun s ↦ a + s • (b - a) := funext fun s ↦ by
    rw [eval_line]
    apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [hfun]
  exact planarCurvature_line a (b - a) t

/-- Every regular cubic Bézier curve has uniformly bounded curvature on `[0, 1]`. -/
theorem IsRegular.exists_curvature_bound {c : CubicBezier} (hc : c.IsRegular) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0 : ℝ) 1, planarCurvature c.eval t ≤ K := by
  have hcont_d1 : Continuous (deriv c.eval) := by
    rw [show deriv c.eval = c.derivEval from funext c.deriv_eval]
    unfold derivEval
    have h1 : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
    fun_prop
  have hcont_d2 : Continuous (deriv (deriv c.eval)) := by
    rw [show deriv (deriv c.eval) = c.deriv2Eval from funext c.deriv_deriv_eval]
    unfold deriv2Eval
    have h1 : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
    fun_prop
  have hcont_cross :
      Continuous (fun t ↦ planarCross (deriv c.eval t) (deriv (deriv c.eval) t)) := by
    have heq : (fun t ↦ planarCross (deriv c.eval t) (deriv (deriv c.eval) t)) =
        fun t ↦ deriv c.eval t 0 * deriv (deriv c.eval) t 1 -
          deriv c.eval t 1 * deriv (deriv c.eval) t 0 :=
      funext fun t ↦ by rw [planarCross_def]
    rw [heq]
    exact (((PiLp.continuous_apply 2 _ 0).comp hcont_d1).mul
      ((PiLp.continuous_apply 2 _ 1).comp hcont_d2)).sub
      (((PiLp.continuous_apply 2 _ 1).comp hcont_d1).mul
      ((PiLp.continuous_apply 2 _ 0).comp hcont_d2))
  have hcont_κ : ContinuousOn (planarCurvature c.eval) (Icc 0 1) := by
    have heq : planarCurvature c.eval =
        fun t ↦ |planarCross (deriv c.eval t) (deriv (deriv c.eval) t) / ‖deriv c.eval t‖ ^ 3| :=
      funext fun t ↦ by rw [planarCurvature_def, planarSignedCurvature_def]
    rw [heq]
    refine ContinuousOn.abs (hcont_cross.continuousOn.div (hcont_d1.norm.pow 3).continuousOn ?_)
    intro t ht
    exact pow_ne_zero 3 (norm_ne_zero_iff.mpr (hc t ht))
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont_κ
  exact ⟨planarCurvature c.eval t₀, planarCurvature_nonneg c.eval t₀, fun t ht ↦ hmax ht⟩

/-- Two cubic Bézier curves cross at a right angle at parameters `(t₁, t₂)` if they meet there
with nonzero orthogonal tangent vectors. -/
@[expose] def CrossAtRightAngle (c₁ c₂ : CubicBezier) (t₁ t₂ : ℝ) : Prop :=
  c₁.eval t₁ = c₂.eval t₂ ∧
    deriv c₁.eval t₁ ≠ 0 ∧ deriv c₂.eval t₂ ≠ 0 ∧
    ⟪deriv c₁.eval t₁, deriv c₂.eval t₂⟫_ℝ = 0

theorem CrossAtRightAngle.symm {c₁ c₂ : CubicBezier} {t₁ t₂ : ℝ}
    (h : CrossAtRightAngle c₁ c₂ t₁ t₂) : CrossAtRightAngle c₂ c₁ t₂ t₁ :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by rw [real_inner_comm]; exact h.2.2.2⟩

theorem CrossAtRightAngle.reverse_left {c₁ c₂ : CubicBezier} {t₁ t₂ : ℝ}
    (h : CrossAtRightAngle c₁ c₂ t₁ t₂) : CrossAtRightAngle c₁.reverse c₂ (1 - t₁) t₂ := by
  refine ⟨by rw [eval_reverse, sub_sub_cancel]; exact h.1, ?_, h.2.2.1, ?_⟩
  · rw [deriv_eval_reverse, sub_sub_cancel, neg_ne_zero]; exact h.2.1
  · rw [deriv_eval_reverse, sub_sub_cancel, inner_neg_left, h.2.2.2, neg_zero]

theorem CrossAtRightAngle.reverse_right {c₁ c₂ : CubicBezier} {t₁ t₂ : ℝ}
    (h : CrossAtRightAngle c₁ c₂ t₁ t₂) : CrossAtRightAngle c₁ c₂.reverse t₁ (1 - t₂) :=
  (h.symm.reverse_left).symm

theorem deriv_mapSimilarity (b : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : CubicBezier) (t : ℝ) :
    deriv (c.mapAffine (similarityAffine b s L)).eval t = s • L (deriv c.eval t) := by
  rw [deriv_eval, deriv_eval]
  simp only [derivEval, mapAffine_p0, mapAffine_p1, mapAffine_p2, mapAffine_p3,
    similarityAffine_apply]
  have hsub : ∀ p q : EuclideanSpace ℝ (Fin 2),
      (b + s • L q) - (b + s • L p) = s • L (q - p) := fun p q ↦ by
    rw [map_sub, smul_sub]; abel
  rw [hsub, hsub, hsub, map_add, map_add, map_smul, map_smul, map_smul,
    smul_add, smul_add, smul_comm s, smul_comm s, smul_comm s]

theorem CrossAtRightAngle.mapSimilarity {c₁ c₂ : CubicBezier} {t₁ t₂ : ℝ}
    (h : CrossAtRightAngle c₁ c₂ t₁ t₂) (b : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ≠ 0)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    CrossAtRightAngle (c₁.mapAffine (similarityAffine b s L))
      (c₂.mapAffine (similarityAffine b s L)) t₁ t₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_mapAffine, eval_mapAffine, h.1]
  · rw [deriv_mapSimilarity]
    exact smul_ne_zero hs (fun h0 ↦ h.2.1 (L.injective (by simpa using h0)))
  · rw [deriv_mapSimilarity]
    exact smul_ne_zero hs (fun h0 ↦ h.2.2.1 (L.injective (by simpa using h0)))
  · rw [deriv_mapSimilarity, deriv_mapSimilarity, real_inner_smul_left, real_inner_smul_right,
      LinearIsometryEquiv.inner_map_map, h.2.2.2, mul_zero, mul_zero]

theorem IsRegular.mapSimilarity {c : CubicBezier} (hc : c.IsRegular)
    (b : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ≠ 0)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (c.mapAffine (similarityAffine b s L)).IsRegular := by
  intro t ht
  rw [deriv_mapSimilarity]
  exact smul_ne_zero hs (fun h0 ↦ hc t ht (L.injective (by simpa using h0)))

theorem IsSimple.mapSimilarity {c : CubicBezier} (hc : c.IsSimple)
    (b : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ≠ 0)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (c.mapAffine (similarityAffine b s L)).IsSimple := by
  intro t₁ ht₁ t₂ ht₂ h
  simp only [eval_mapAffine, similarityAffine_apply] at h
  have h1 : s • L (c.eval t₁) = s • L (c.eval t₂) := add_left_cancel h
  have h2 : L (c.eval t₁) = L (c.eval t₂) := smul_right_injective _ hs h1
  exact hc ht₁ ht₂ (L.injective h2)

/-- Any planar linear isometry preserves the absolute value of `planarCross`. -/
theorem abs_planarCross_linearIsometryEquiv
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    |planarCross (L u) (L v)| = |planarCross u v| := by
  have hlag : ∀ a b : EuclideanSpace ℝ (Fin 2),
      planarCross a b ^ 2 + ⟪a, b⟫_ℝ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    intro a b
    have hna : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
      rw [← mkPt_eta a, norm_sq_mkPt]; rfl
    have hnb : ‖b‖ ^ 2 = b 0 ^ 2 + b 1 ^ 2 := by
      rw [← mkPt_eta b, norm_sq_mkPt]; rfl
    have hin : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
      rw [← mkPt_eta a, ← mkPt_eta b, inner_mkPt]; rfl
    rw [planarCross_def, hna, hnb, hin]
    ring
  have hsq : planarCross (L u) (L v) ^ 2 = planarCross u v ^ 2 := by
    have h1 := hlag (L u) (L v)
    have h2 := hlag u v
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map] at h1
    linarith
  have hsq_abs : |planarCross (L u) (L v)| ^ 2 = |planarCross u v| ^ 2 := by
    rw [sq_abs, sq_abs, hsq]
  nlinarith [abs_nonneg (planarCross (L u) (L v)), abs_nonneg (planarCross u v)]

/-- Second derivative of a cubic Bézier curve transformed by a similarity. -/
theorem deriv_deriv_mapSimilarity (b : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : CubicBezier) (t : ℝ) :
    deriv (deriv (c.mapAffine (similarityAffine b s L)).eval) t =
      s • L (deriv (deriv c.eval) t) := by
  rw [deriv_deriv_eval, deriv_deriv_eval]
  simp only [deriv2Eval, mapAffine_p0, mapAffine_p1, mapAffine_p2, mapAffine_p3,
    similarityAffine_apply]
  have hcomb : ∀ p q r : EuclideanSpace ℝ (Fin 2),
      (b + s • L r) - (2 : ℝ) • (b + s • L q) + (b + s • L p) =
        s • L (r - (2 : ℝ) • q + p) := fun p q r ↦ by
    rw [map_add, map_sub, map_smul]
    apply mkPt_ext <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [hcomb, hcomb, smul_comm (6 * (1 - t)) s, smul_comm (6 * t) s, ← smul_add, ← map_smul,
    ← map_smul, ← map_add]

/-- Unsigned planar curvature scales by `|s|⁻¹` under any planar similarity `x ↦ b + s • L x`
with `s ≠ 0` (direct or orientation-reversing). -/
theorem planarCurvature_mapSimilarity (b : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s ≠ 0)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (c : CubicBezier) (t : ℝ) :
    planarCurvature (c.mapAffine (similarityAffine b s L)).eval t =
      planarCurvature c.eval t / |s| := by
  rw [planarCurvature_def, planarCurvature_def, planarSignedCurvature_def,
    planarSignedCurvature_def, deriv_mapSimilarity, deriv_deriv_mapSimilarity,
    planarCross_smul_left, planarCross_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, LinearIsometryEquiv.norm_map, abs_div, abs_div, abs_mul, abs_mul,
    abs_planarCross_linearIsometryEquiv, abs_mul, abs_pow, abs_abs, abs_pow, abs_norm]
  have habs : |s| ≠ 0 := abs_ne_zero.mpr hs
  by_cases hn : ‖deriv c.eval t‖ = 0
  · simp [hn]
  · field_simp [habs, hn]

/-- Reversing a cubic Bézier curve preserves unsigned curvature at reflected parameters. -/
theorem planarCurvature_reverse (c : CubicBezier) (t : ℝ) :
    planarCurvature c.reverse.eval t = planarCurvature c.eval (1 - t) := by
  have hd2 : deriv (deriv c.reverse.eval) t = deriv (deriv c.eval) (1 - t) := by
    rw [deriv_deriv_eval, deriv_deriv_eval]
    apply mkPt_ext <;>
      simp only [deriv2Eval, reverse_p0, reverse_p1, reverse_p2, reverse_p3,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hcr : planarCross (-deriv c.eval (1 - t)) (deriv (deriv c.eval) (1 - t)) =
      -planarCross (deriv c.eval (1 - t)) (deriv (deriv c.eval) (1 - t)) := by
    rw [planarCross_def, planarCross_def]; simp; ring
  rw [planarCurvature_def, planarCurvature_def, planarSignedCurvature_def,
    planarSignedCurvature_def, deriv_eval_reverse, hd2, hcr, norm_neg, neg_div, abs_neg]

end CubicBezier

/-! ### 3. Triangles and Strictly Convex Quadrilaterals -/

/-- A triangle `(a, b, c)` is non-degenerate when its signed area is nonzero. -/
@[expose] def IsNonDegenerateTriangle (a b c : EuclideanSpace ℝ (Fin 2)) : Prop :=
  planarCross (b - a) (c - a) ≠ 0

/-- Closed triangle `convexHull ℝ {a, b, c}`. -/
@[expose] def closedTriangle (a b c : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Characterization of `closedTriangle` as the convex hull of its three vertices. -/
theorem closedTriangle_eq_convexHull (a b c : EuclideanSpace ℝ (Fin 2)) :
    closedTriangle a b c = convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- A strictly convex quadrilateral `(a, b, c, d)` listed in counterclockwise order. -/
@[expose] def IsStrictConvexQuad (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < planarCross (b - a) (c - b) ∧
    0 < planarCross (c - b) (d - c) ∧
    0 < planarCross (d - c) (a - d) ∧
    0 < planarCross (a - d) (b - a)

/-- Closed quadrilateral `convexHull ℝ {a, b, c, d}`. -/
@[expose] def closedQuad (a b c d : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Characterization of `closedQuad` as the convex hull of its four vertices. -/
theorem closedQuad_eq_convexHull (a b c d : EuclideanSpace ℝ (Fin 2)) :
    closedQuad a b c d = convexHull ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-! ### 4. Cubic Bézier Graph Drawings -/

/-- A drawing of a simple graph `G` using a single cubic Bézier curve per edge. -/
structure CubicBezierDrawing {V : Type*} (G : SimpleGraph V) where
  /-- Positions of the vertices in `ℝ²`. -/
  pos : V → EuclideanSpace ℝ (Fin 2)
  /-- Cubic Bézier curve assigned to each directed adjacency. -/
  edgeCurve : ∀ ⦃u v : V⦄, G.Adj u v → CubicBezier
  /-- Starting control point matches the source vertex position. -/
  p0_eq : ∀ ⦃u v : V⦄ (h : G.Adj u v), (edgeCurve h).p0 = pos u
  /-- Ending control point matches the target vertex position. -/
  p3_eq : ∀ ⦃u v : V⦄ (h : G.Adj u v), (edgeCurve h).p3 = pos v
  /-- Reversing an edge reverses its Bézier curve. -/
  symm_curve : ∀ ⦃u v : V⦄ (h : G.Adj u v), edgeCurve h.symm = (edgeCurve h).reverse

namespace CubicBezierDrawing

variable {V : Type*} {G : SimpleGraph V}

/-- Topological path family in `ℂ` associated to a `CubicBezierDrawing`, bridging directly to
`SimpleGraph.IsPlanarDrawing` and `SimpleGraph.IsKPlanarDrawing`. -/
@[expose] noncomputable def toPath (D : CubicBezierDrawing G) ⦃u v : V⦄ (h : G.Adj u v) :
    _root_.Path (planarToComplex (D.pos u)) (planarToComplex (D.pos v)) :=
  (D.edgeCurve h).toPath.cast (by rw [D.p0_eq h]) (by rw [D.p3_eq h])

/-- The drawing is planar (no edge crossings, simple arcs, distinct vertices). -/
@[expose] def IsPlanar (D : CubicBezierDrawing G) : Prop :=
  G.IsPlanarDrawing (planarToComplex ∘ D.pos) D.toPath

/-- Characterization of `CubicBezierDrawing.IsPlanar` via `SimpleGraph.IsPlanarDrawing`. -/
theorem isPlanar_iff (D : CubicBezierDrawing G) :
    D.IsPlanar ↔ G.IsPlanarDrawing (planarToComplex ∘ D.pos) D.toPath := Iff.rfl

/-- The drawing is a 1-planar simple drawing (every edge crosses at most one other edge). -/
@[expose] def IsOnePlanar (D : CubicBezierDrawing G) : Prop :=
  G.IsKPlanarDrawing 1 (planarToComplex ∘ D.pos) D.toPath

/-- Characterization of `CubicBezierDrawing.IsOnePlanar` via `SimpleGraph.IsKPlanarDrawing`. -/
theorem isOnePlanar_iff (D : CubicBezierDrawing G) :
    D.IsOnePlanar ↔ G.IsKPlanarDrawing 1 (planarToComplex ∘ D.pos) D.toPath := Iff.rfl

/-- Every interior crossing between two distinct edges is a right-angle crossing (RAC). -/
@[expose] def IsRAC (D : CubicBezierDrawing G) : Prop :=
  ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
    s(u, v) ≠ s(u', v') →
    ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      (D.edgeCurve h).eval t₁ = (D.edgeCurve h').eval t₂ →
      CubicBezier.CrossAtRightAngle (D.edgeCurve h) (D.edgeCurve h') t₁ t₂

/-- Every edge curve in the drawing is regular (`deriv ≠ 0` on `[0, 1]`). -/
@[expose] def IsRegular (D : CubicBezierDrawing G) : Prop :=
  ∀ ⦃u v : V⦄ (h : G.Adj u v), (D.edgeCurve h).IsRegular

/-- All vertex coordinates are integers in `[0, W] × [0, H]`. -/
@[expose] def InIntegerGrid (D : CubicBezierDrawing G) (W H : ℕ) : Prop :=
  ∀ v : V, ∃ x y : ℕ, x ≤ W ∧ y ≤ H ∧ D.pos v = mkPt (x : ℝ) (y : ℝ)

/-- Every point on every edge curve has curvature at most `K`. -/
@[expose] def HasCurvatureBound (D : CubicBezierDrawing G) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ ⦃u v : V⦄ (h : G.Adj u v),
    ∀ t ∈ Icc (0 : ℝ) 1, planarCurvature (D.edgeCurve h).eval t ≤ K

/-- At every vertex `v`, the angle between the initial tangent vectors of any two distinct
incident edges is at least `c / deg(v)`. -/
@[expose] def HasAngularResolution [Fintype V] [DecidableRel G.Adj]
    (D : CubicBezierDrawing G) (c : ℝ) : Prop :=
  0 < c ∧ ∀ (v u₁ u₂ : V) (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂), u₁ ≠ u₂ →
    c / (G.degree v : ℝ) ≤
      InnerProductGeometry.angle (deriv (D.edgeCurve h₁).eval 0) (deriv (D.edgeCurve h₂).eval 0)

/-- Restrict a cubic Bézier drawing to a spanning subgraph `H ≤ G`. -/
@[expose, simps] def mono {H G : SimpleGraph V} (hle : H ≤ G)
    (D : CubicBezierDrawing G) : CubicBezierDrawing H where
  pos := D.pos
  edgeCurve _ _ h := D.edgeCurve (hle h)
  p0_eq _ _ h := D.p0_eq (hle h)
  p3_eq _ _ h := D.p3_eq (hle h)
  symm_curve _ _ h := D.symm_curve (hle h)

theorem IsPlanar.mono {H G : SimpleGraph V} (hle : H ≤ G)
    {D : CubicBezierDrawing G} (hD : D.IsPlanar) : (D.mono hle).IsPlanar :=
  SimpleGraph.IsPlanarDrawing.mono hle hD

theorem IsOnePlanar.mono [Finite V] {H G : SimpleGraph V} (hle : H ≤ G)
    {D : CubicBezierDrawing G} (hD : D.IsOnePlanar) : (D.mono hle).IsOnePlanar := by
  rw [IsOnePlanar, SimpleGraph.isKPlanarDrawing_iff] at hD ⊢
  refine ⟨hD.1.mono hle, fun e he ↦ ?_⟩
  have h1 : H.edgeCrossingCount (planarToComplex ∘ (D.mono hle).pos) (D.mono hle).toPath e ≤
      G.edgeCrossingCount (planarToComplex ∘ D.pos) D.toPath e := by
    rw [SimpleGraph.edgeCrossingCount_def, SimpleGraph.edgeCrossingCount_def]
    have hfin : {q : Sym2 (Sym2 V) × ℂ |
        (∃ u v u' v', ∃ (h : G.Adj u v) (h' : G.Adj u' v'),
          q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
          q.2 ∈ (D.toPath h '' Ioo (0 : unitInterval) 1) ∩
            (D.toPath h' '' Ioo (0 : unitInterval) 1)) ∧ e ∈ q.1}.Finite := by
      classical
      let F : V × V × V × V → Set (Sym2 (Sym2 V) × ℂ) := fun ⟨u, v, u', v'⟩ ↦
        if h : G.Adj u v ∧ G.Adj u' v' ∧ s(u, v) ≠ s(u', v') then
          Prod.mk s(s(u, v), s(u', v')) ''
            ((D.toPath h.1 '' Ioo (0 : unitInterval) 1) ∩
              (D.toPath h.2.1 '' Ioo (0 : unitInterval) 1))
        else ∅
      have hF_fin : ∀ x ∈ (Set.univ : Set (V × V × V × V)), (F x).Finite := by
        rintro ⟨u, v, u', v'⟩ _
        dsimp only [F]
        split_ifs with h
        · exact (hD.1.2.1 h.1 h.2.1 h.2.2).image _
        · exact Set.finite_empty
      refine ((Set.toFinite (Set.univ : Set (V × V × V × V))).biUnion hF_fin).subset ?_
      rintro ⟨p, z⟩ ⟨⟨u, v, u', v', h, h', rfl, hne, hz⟩, _⟩
      refine Set.mem_biUnion (Set.mem_univ (u, v, u', v')) ?_
      dsimp only [F]
      split_ifs with hcond
      · exact ⟨z, hz, rfl⟩
      · exact absurd ⟨h, h', hne⟩ hcond
    refine Set.ncard_le_ncard ?_ hfin
    rintro q ⟨⟨u, v, u', v', h, h', hq1, hne, hz⟩, heq⟩
    exact ⟨⟨u, v, u', v', hle h, hle h', hq1, hne, hz⟩, heq⟩
  exact h1.trans (hD.2 e (SimpleGraph.edgeSet_mono hle he))

theorem IsRAC.mono {H G : SimpleGraph V} (hle : H ≤ G)
    {D : CubicBezierDrawing G} (hD : D.IsRAC) : (D.mono hle).IsRAC :=
  fun _ _ _ _ h h' hne t₁ ht₁ t₂ ht₂ heq ↦ hD (hle h) (hle h') hne t₁ ht₁ t₂ ht₂ heq

theorem IsRegular.mono {H G : SimpleGraph V} (hle : H ≤ G)
    {D : CubicBezierDrawing G} (hD : D.IsRegular) : (D.mono hle).IsRegular :=
  fun _ _ h ↦ hD (hle h)

theorem InIntegerGrid.mono {H G : SimpleGraph V} (hle : H ≤ G) {W H_ : ℕ}
    {D : CubicBezierDrawing G} (hD : D.InIntegerGrid W H_) : (D.mono hle).InIntegerGrid W H_ :=
  hD

theorem HasCurvatureBound.mono {H G : SimpleGraph V} (hle : H ≤ G) {K : ℝ}
    {D : CubicBezierDrawing G} (hD : D.HasCurvatureBound K) : (D.mono hle).HasCurvatureBound K :=
  ⟨hD.1, fun _ _ h t ht ↦ hD.2 (hle h) t ht⟩

end CubicBezierDrawing

end Papers.arxiv_2410_12083
