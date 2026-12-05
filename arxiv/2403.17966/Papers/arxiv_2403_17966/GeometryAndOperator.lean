module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "A review of Pythagorean
   triples from both classical and modern viewpoints", arXiv:2403.17966 (v1),
   https://arxiv.org/abs/2403.17966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.PureState
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.PythagoreanTriples
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace

/-!
# Differential-Geometric, Trigonometric, $C^*$-Algebraic, and Semicircle Aspects

This module formalizes the geometric, trigonometric, operator-algebraic, and semicircle-bisection
topics in Taghavi's review of Pythagorean triples:

* **Unified constant-curvature Pythagorean theorem**: the geodesic disk-area law
  `A(z) = A(x) + A(y) - (K / (2π)) A(x) A(y)` across Euclidean (`K = 0`), spherical
  (`K = 1 / R^2 > 0`), and hyperbolic (`K = -1 / R^2 < 0`) geometries, together with concrete
  instantiations on `EuclideanSpace ℝ (Fin 2)`, the round 2-sphere `S²_R`, and the upper sheet of
  the Minkowski hyperboloid `ℍ²_R`.
* **Law of Cosines quadratic reformulation**: equivalence between `k * x * y = z ^ 2` and
  `cos θ = (k / 2) * ((x ^ 2 + y ^ 2 - z ^ 2) / z ^ 2)` for non-right angles, together with the
  right-angle counterexample `(3, 4, 5, π / 2, 1)`.
* **$C^*$-algebraic Pythagorean triples**: characterization of integer elements via pure states in
  `extremePoints ℝ (TauCeti.stateSpace A)`, recovery of classical integer Pythagorean triples for
  `A = ℂ`, nonexistence of non-scalar Pythagorean triples in `C(X, ℂ)` for compact Hausdorff
  connected `X`, and an explicit non-scalar triple in `ℂ × ℂ`.
* **Semicircle area bisection**: area decomposition of the semicircle on the hypotenuse of a right
  triangle, exact Mathematica formulas for the altitude cut (showing equality iff the legs are
  equal), and existence and uniqueness of the area-bisecting ray from the right-angle vertex.
-/

public section

namespace Papers.arxiv_2403_17966

open Set
open scoped ComplexOrder CStarAlgebra InnerProductSpace Real

/-! ### 1. Unified Pythagorean Theorem in Constant-Curvature Geometries -/

/-- Area of a geodesic disk of radius `r` in a two-dimensional space form of constant Gaussian
curvature `K`: `π r²` for `K = 0`, `(2π / K)(1 - cos(√K r))` for `K > 0`, and
`(2π / K)(1 - cosh(√(-K) r))` for `K < 0`. -/
noncomputable def diskAreaOfCurvature (K r : ℝ) : ℝ :=
  if K = 0 then Real.pi * r ^ 2
  else if 0 < K then (2 * Real.pi / K) * (1 - Real.cos (Real.sqrt K * r))
  else (2 * Real.pi / K) * (1 - Real.cosh (Real.sqrt (-K) * r))

/-- Definitional unfolding of `diskAreaOfCurvature`. -/
theorem diskAreaOfCurvature_def :
    diskAreaOfCurvature = fun K r : ℝ ↦
      if K = 0 then Real.pi * r ^ 2
      else if 0 < K then (2 * Real.pi / K) * (1 - Real.cos (Real.sqrt K * r))
      else (2 * Real.pi / K) * (1 - Real.cosh (Real.sqrt (-K) * r)) := by
  funext K r
  rw [diskAreaOfCurvature]

/-- Pointwise evaluation formula for `diskAreaOfCurvature`. -/
@[simp] theorem diskAreaOfCurvature_apply (K r : ℝ) :
    diskAreaOfCurvature K r =
      if K = 0 then Real.pi * r ^ 2
      else if 0 < K then (2 * Real.pi / K) * (1 - Real.cos (Real.sqrt K * r))
      else (2 * Real.pi / K) * (1 - Real.cosh (Real.sqrt (-K) * r)) := by
  rw [diskAreaOfCurvature]

/-- Right-triangle geodesic side-length relation in constant Gaussian curvature `K`:
`x² + y² = z²` when `K = 0`, `cos(√K z) = cos(√K x) cos(√K y)` when `K > 0`, and
`cosh(√(-K) z) = cosh(√(-K) x) cosh(√(-K) y)` when `K < 0`. -/
def IsRightTriangleSidesOfCurvature (K x y z : ℝ) : Prop :=
  if K = 0 then x ^ 2 + y ^ 2 = z ^ 2
  else if 0 < K then
    Real.cos (Real.sqrt K * z) = Real.cos (Real.sqrt K * x) * Real.cos (Real.sqrt K * y)
  else
    Real.cosh (Real.sqrt (-K) * z) = Real.cosh (Real.sqrt (-K) * x) * Real.cosh (Real.sqrt (-K) * y)

/-- Pointwise characterization of `IsRightTriangleSidesOfCurvature`. -/
@[simp] theorem isRightTriangleSidesOfCurvature_iff (K x y z : ℝ) :
    IsRightTriangleSidesOfCurvature K x y z ↔
      if K = 0 then x ^ 2 + y ^ 2 = z ^ 2
      else if 0 < K then
        Real.cos (Real.sqrt K * z) = Real.cos (Real.sqrt K * x) * Real.cos (Real.sqrt K * y)
      else
        Real.cosh (Real.sqrt (-K) * z) =
          Real.cosh (Real.sqrt (-K) * x) * Real.cosh (Real.sqrt (-K) * y) := Iff.rfl

/-- **Unified Pythagorean theorem in Euclidean, spherical, and hyperbolic geometry**:
for any right triangle with geodesic side lengths `x, y, z` (hypotenuse `z`) in constant curvature
`K`, the geodesic disk areas satisfy `A(z) = A(x) + A(y) - (K / (2π)) A(x) A(y)`. -/
theorem unified_pythagorean_theorem {K x y z : ℝ} (h : IsRightTriangleSidesOfCurvature K x y z) :
    diskAreaOfCurvature K z =
      diskAreaOfCurvature K x + diskAreaOfCurvature K y -
        (K / (2 * Real.pi)) * diskAreaOfCurvature K x * diskAreaOfCurvature K y := by
  unfold diskAreaOfCurvature IsRightTriangleSidesOfCurvature at *
  split_ifs at h ⊢ with hK0 hKpos
  · subst hK0
    simp only [zero_div, zero_mul, sub_zero]
    linear_combination Real.pi * h.symm
  · have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hK0, hpi]
    linarith [h]
  · have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hK0, hpi]
    linarith [h]

/-- In the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, orthogonal vectors `u` and `v` form a
right triangle with side lengths `‖u‖`, `‖v‖`, and `‖u + v‖` (`K = 0`). -/
theorem euclidean_right_triangle_sides {u v : EuclideanSpace ℝ (Fin 2)} (huv : inner ℝ u v = 0) :
    IsRightTriangleSidesOfCurvature 0 ‖u‖ ‖v‖ ‖u + v‖ := by
  simp only [IsRightTriangleSidesOfCurvature, ↓reduceIte]
  have hsq := norm_add_sq_real u v
  rw [huv, mul_zero, add_zero] at hsq
  linarith

/-- Euclidean instantiation of the unified disk-area Pythagorean law (`K = 0`). -/
theorem euclidean_right_triangle_area_law {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : inner ℝ u v = 0) :
    diskAreaOfCurvature 0 ‖u + v‖ =
      diskAreaOfCurvature 0 ‖u‖ + diskAreaOfCurvature 0 ‖v‖ -
        (0 / (2 * Real.pi)) * diskAreaOfCurvature 0 ‖u‖ * diskAreaOfCurvature 0 ‖v‖ :=
  unified_pythagorean_theorem (euclidean_right_triangle_sides huv)

private lemma inner_div_radius_sq_mem_Icc {R : ℝ} (hR : 0 < R)
    {P Q : EuclideanSpace ℝ (Fin 3)} (hP : ‖P‖ = R) (hQ : ‖Q‖ = R) :
    inner ℝ P Q / R ^ 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have habs : |inner ℝ P Q| ≤ R ^ 2 := by
    calc |inner ℝ P Q| ≤ ‖P‖ * ‖Q‖ := abs_real_inner_le_norm P Q
      _ = R ^ 2 := by rw [hP, hQ, sq]
  rw [abs_le] at habs
  exact ⟨(le_div_iff₀ hR2).mpr (by linarith [habs.1]), (div_le_iff₀ hR2).mpr (by linarith [habs.2])⟩

/-- **Spherical right-triangle side-length law**: on the round 2-sphere of radius `R > 0`
(curvature `K = 1 / R²`), three points `P, Q, S` with orthogonal spherical tangent projections at
`Q` (`⟪P, Q⟫ ⟪Q, S⟫ = R² ⟪P, S⟫`) have geodesic side lengths `x = R arccos(⟪P, Q⟫ / R²)`,
`y = R arccos(⟪Q, S⟫ / R²)`, and `z = R arccos(⟪P, S⟫ / R²)` satisfying
`cos(√K z) = cos(√K x) cos(√K y)`. -/
theorem spherical_right_triangle_sides {R : ℝ} (hR : 0 < R)
    {P Q S : {p : EuclideanSpace ℝ (Fin 3) // ‖p‖ = R}}
    (horth : inner ℝ P.1 Q.1 * inner ℝ Q.1 S.1 = R ^ 2 * inner ℝ P.1 S.1) :
    IsRightTriangleSidesOfCurvature (1 / R ^ 2)
      (R * Real.arccos (inner ℝ P.1 Q.1 / R ^ 2))
      (R * Real.arccos (inner ℝ Q.1 S.1 / R ^ 2))
      (R * Real.arccos (inner ℝ P.1 S.1 / R ^ 2)) := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hK : 0 < 1 / R ^ 2 := div_pos zero_lt_one hR2
  simp only [IsRightTriangleSidesOfCurvature, hK.ne', ↓reduceIte, hK]
  have hsqrt : Real.sqrt (1 / R ^ 2) = 1 / R := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hR.le, one_div]
  have hmul : ∀ t : ℝ, Real.sqrt (1 / R ^ 2) * (R * t) = t := fun t ↦ by
    rw [hsqrt, ← mul_assoc, one_div_mul_cancel hR.ne', one_mul]
  rw [hmul, hmul, hmul]
  have hPQ := inner_div_radius_sq_mem_Icc hR P.2 Q.2
  have hQS := inner_div_radius_sq_mem_Icc hR Q.2 S.2
  have hPS := inner_div_radius_sq_mem_Icc hR P.2 S.2
  rw [Real.cos_arccos hPS.1 hPS.2, Real.cos_arccos hPQ.1 hPQ.2, Real.cos_arccos hQS.1 hQS.2]
  field_simp [hR.ne']
  linarith [horth]

/-- Spherical instantiation of the unified disk-area Pythagorean law (`K = 1 / R² > 0`). -/
theorem spherical_right_triangle_area_law {R : ℝ} (hR : 0 < R)
    {P Q S : {p : EuclideanSpace ℝ (Fin 3) // ‖p‖ = R}}
    (horth : inner ℝ P.1 Q.1 * inner ℝ Q.1 S.1 = R ^ 2 * inner ℝ P.1 S.1) :
    let x := R * Real.arccos (inner ℝ P.1 Q.1 / R ^ 2)
    let y := R * Real.arccos (inner ℝ Q.1 S.1 / R ^ 2)
    let z := R * Real.arccos (inner ℝ P.1 S.1 / R ^ 2)
    diskAreaOfCurvature (1 / R ^ 2) z =
      diskAreaOfCurvature (1 / R ^ 2) x + diskAreaOfCurvature (1 / R ^ 2) y -
        ((1 / R ^ 2) / (2 * Real.pi)) *
          diskAreaOfCurvature (1 / R ^ 2) x * diskAreaOfCurvature (1 / R ^ 2) y :=
  unified_pythagorean_theorem (spherical_right_triangle_sides hR horth)

/-- Minkowski bilinear form `⟪u, v⟫_{1,2} = u₀ v₀ - u₁ v₁ - u₂ v₂` on `ℝ^{1,2}`. -/
def minkInner (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2

/-- Definitional unfolding of `minkInner`. -/
theorem minkInner_def :
    minkInner = fun u v : Fin 3 → ℝ ↦ u 0 * v 0 - u 1 * v 1 - u 2 * v 2 := by
  funext u v
  rw [minkInner]

/-- Pointwise evaluation formula for `minkInner`. -/
@[simp] theorem minkInner_apply (u v : Fin 3 → ℝ) :
    minkInner u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 := by
  rw [minkInner]

/-- **Hyperbolic right-triangle side-length law**: on the upper sheet of the Minkowski hyperboloid
`ℍ²_R` of curvature `K = -1 / R² < 0`, three points `P, Q, S` with `⟪P, Q⟫ ⟪Q, S⟫ = R² ⟪P, S⟫`
have hyperbolic geodesic side lengths `x = R arcosh(⟪P, Q⟫ / R²)`, `y = R arcosh(⟪Q, S⟫ / R²)`,
and `z = R arcosh(⟪P, S⟫ / R²)` satisfying `cosh(√(-K) z) = cosh(√(-K) x) cosh(√(-K) y)`. -/
theorem hyperbolic_right_triangle_sides {R : ℝ} (hR : 0 < R)
    {P Q S : {p : Fin 3 → ℝ // p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 = R ^ 2 ∧ 0 < p 0}}
    (horth : minkInner P.1 Q.1 * minkInner Q.1 S.1 = R ^ 2 * minkInner P.1 S.1)
    (hPQ : R ^ 2 ≤ minkInner P.1 Q.1) (hQS : R ^ 2 ≤ minkInner Q.1 S.1)
    (hPS : R ^ 2 ≤ minkInner P.1 S.1) :
    IsRightTriangleSidesOfCurvature (-(1 / R ^ 2))
      (R * Real.arcosh (minkInner P.1 Q.1 / R ^ 2))
      (R * Real.arcosh (minkInner Q.1 S.1 / R ^ 2))
      (R * Real.arcosh (minkInner P.1 S.1 / R ^ 2)) := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hKneg : -(1 / R ^ 2) < 0 := neg_lt_zero.mpr (div_pos zero_lt_one hR2)
  simp only [IsRightTriangleSidesOfCurvature, hKneg.ne, ↓reduceIte, not_lt_of_gt hKneg, neg_neg]
  have hsqrt : Real.sqrt (1 / R ^ 2) = 1 / R := by
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hR.le, one_div]
  have hmul : ∀ t : ℝ, Real.sqrt (1 / R ^ 2) * (R * t) = t := fun t ↦ by
    rw [hsqrt, ← mul_assoc, one_div_mul_cancel hR.ne', one_mul]
  rw [hmul, hmul, hmul]
  have h1PQ : 1 ≤ minkInner P.1 Q.1 / R ^ 2 := (one_le_div hR2).mpr hPQ
  have h1QS : 1 ≤ minkInner Q.1 S.1 / R ^ 2 := (one_le_div hR2).mpr hQS
  have h1PS : 1 ≤ minkInner P.1 S.1 / R ^ 2 := (one_le_div hR2).mpr hPS
  rw [Real.cosh_arcosh h1PS, Real.cosh_arcosh h1PQ, Real.cosh_arcosh h1QS]
  field_simp [hR.ne']
  linarith [horth]

/-- Hyperbolic instantiation of the unified disk-area Pythagorean law (`K = -1 / R² < 0`). -/
theorem hyperbolic_right_triangle_area_law {R : ℝ} (hR : 0 < R)
    {P Q S : {p : Fin 3 → ℝ // p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 = R ^ 2 ∧ 0 < p 0}}
    (horth : minkInner P.1 Q.1 * minkInner Q.1 S.1 = R ^ 2 * minkInner P.1 S.1)
    (hPQ : R ^ 2 ≤ minkInner P.1 Q.1) (hQS : R ^ 2 ≤ minkInner Q.1 S.1)
    (hPS : R ^ 2 ≤ minkInner P.1 S.1) :
    let x := R * Real.arcosh (minkInner P.1 Q.1 / R ^ 2)
    let y := R * Real.arcosh (minkInner Q.1 S.1 / R ^ 2)
    let z := R * Real.arcosh (minkInner P.1 S.1 / R ^ 2)
    diskAreaOfCurvature (-(1 / R ^ 2)) z =
      diskAreaOfCurvature (-(1 / R ^ 2)) x + diskAreaOfCurvature (-(1 / R ^ 2)) y -
        ((-(1 / R ^ 2)) / (2 * Real.pi)) *
          diskAreaOfCurvature (-(1 / R ^ 2)) x * diskAreaOfCurvature (-(1 / R ^ 2)) y :=
  unified_pythagorean_theorem (hyperbolic_right_triangle_sides hR horth hPQ hQS hPS)

/-! ### 2. Law of Cosines Reformulation of `k * x * y = z ^ 2` -/

/-- For a triangle with nonzero side lengths `(x, y, z)` and angle `θ` opposite `z` satisfying the
Law of Cosines `z² = x² + y² - 2xy cos θ`, the quadratic relation `kxy = z²` implies
`cos θ = (k / 2)((x² + y² - z²) / z²)`, and conversely whenever `cos θ ≠ 0`. -/
theorem law_of_cosines_kxy_eq_zsq {x y z θ k : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hcos : z ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * Real.cos θ) :
    (k * x * y = z ^ 2 →
      Real.cos θ = (k / 2) * ((x ^ 2 + y ^ 2 - z ^ 2) / z ^ 2)) ∧
    (Real.cos θ = (k / 2) * ((x ^ 2 + y ^ 2 - z ^ 2) / z ^ 2) → Real.cos θ ≠ 0 →
      k * x * y = z ^ 2) := by
  have hdiff : x ^ 2 + y ^ 2 - z ^ 2 = 2 * x * y * Real.cos θ := by linarith
  refine ⟨fun hk ↦ ?_, fun hformula hcos_ne ↦ ?_⟩
  · have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0, zero_mul, zero_mul] at hk
      exact pow_ne_zero 2 hz hk.symm
    rw [hdiff, ← hk]
    field_simp [hk_ne, hx, hy]
  · rw [hdiff] at hformula
    have hmul : Real.cos θ * (2 * z ^ 2) = Real.cos θ * (k * (2 * x * y)) := by
      calc Real.cos θ * (2 * z ^ 2)
        _ = ((k / 2) * (2 * x * y * Real.cos θ / z ^ 2)) * (2 * z ^ 2) := by
            conv_lhs => rw [hformula]
        _ = Real.cos θ * (k * (2 * x * y)) := by field_simp [hz]
    have h2 : 2 * z ^ 2 = k * (2 * x * y) := mul_left_cancel₀ hcos_ne hmul
    linarith

/-- At `(x, y, z, θ, k) = (3, 4, 5, π / 2, 1)`, the Law of Cosines holds and
`cos θ = (k / 2)((x² + y² - z²) / z²)` reduces to `0 = 0`, whereas `kxy = 12 ≠ 25 = z²`. -/
theorem law_of_cosines_kxy_counterexample_right_angle :
    (5 : ℝ) ^ 2 = 3 ^ 2 + 4 ^ 2 - 2 * 3 * 4 * Real.cos (Real.pi / 2) ∧
    Real.cos (Real.pi / 2) = (1 / 2 : ℝ) * ((3 ^ 2 + 4 ^ 2 - 5 ^ 2) / 5 ^ 2) ∧
    (1 : ℝ) * 3 * 4 ≠ 5 ^ 2 := by
  rw [Real.cos_pi_div_two]
  norm_num

/-! ### 3. Pythagorean Triples in $C^*$-Algebras -/

/-- An element `a` of a unital complex $C^*$-algebra `A` is an *integer element* if `a` is
self-adjoint and `φ a ∈ ℤ` for every pure state `φ ∈ extremePoints ℝ (TauCeti.stateSpace A)`. -/
def IsCStarInteger {A : Type*} [CStarAlgebra A] [PartialOrder A] (a : A) : Prop :=
  IsSelfAdjoint a ∧ ∀ φ ∈ extremePoints ℝ (TauCeti.stateSpace A), ∃ n : ℤ, φ a = n

/-- Pointwise characterization of `IsCStarInteger`. -/
@[simp] theorem isCStarInteger_iff {A : Type*} [CStarAlgebra A] [PartialOrder A] (a : A) :
    IsCStarInteger a ↔
      IsSelfAdjoint a ∧ ∀ φ ∈ extremePoints ℝ (TauCeti.stateSpace A), ∃ n : ℤ, φ a = n := Iff.rfl

/-- A triple `(a, b, c)` of (not necessarily commuting) elements of a unital complex $C^*$-algebra
`A` is a *$C^*$-Pythagorean triple* if `a, b, c` are integer elements and `a² + b² = c²`. -/
def IsCStarPythagoreanTriple {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (a b c : A) : Prop :=
  IsCStarInteger a ∧ IsCStarInteger b ∧ IsCStarInteger c ∧ a ^ 2 + b ^ 2 = c ^ 2

/-- Pointwise characterization of `IsCStarPythagoreanTriple`. -/
@[simp] theorem isCStarPythagoreanTriple_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (a b c : A) :
    IsCStarPythagoreanTriple a b c ↔
      IsCStarInteger a ∧ IsCStarInteger b ∧ IsCStarInteger c ∧ a ^ 2 + b ^ 2 = c ^ 2 := Iff.rfl

/-- A triple `(a, b, c)` in a unital complex algebra `A` is a *scalar triple* if each component is a
complex scalar multiple of the identity. -/
def IsScalarTriple {A : Type*} [CStarAlgebra A] (a b c : A) : Prop :=
  (∃ α : ℂ, a = algebraMap ℂ A α) ∧
  (∃ β : ℂ, b = algebraMap ℂ A β) ∧
  (∃ γ : ℂ, c = algebraMap ℂ A γ)

/-- Pointwise characterization of `IsScalarTriple`. -/
@[simp] theorem isScalarTriple_iff {A : Type*} [CStarAlgebra A] (a b c : A) :
    IsScalarTriple a b c ↔
      (∃ α : ℂ, a = algebraMap ℂ A α) ∧
      (∃ β : ℂ, b = algebraMap ℂ A β) ∧
      (∃ γ : ℂ, c = algebraMap ℂ A γ) := Iff.rfl

private lemma isCStarInteger_complex_iff (z : ℂ) :
    IsCStarInteger z ↔ ∃ n : ℤ, z = n := by
  let φ₀ : WeakDual ℂ ℂ := StrongDual.toWeakDual (ContinuousLinearMap.id ℂ ℂ)
  have hφ₀_mem : φ₀ ∈ extremePoints ℝ (TauCeti.stateSpace ℂ) := by
    rw [TauCeti.stateSpace_complex]
    exact ⟨Set.mem_singleton φ₀, fun _ hx _ hy _ ↦ hx⟩
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hz.2 φ₀ hφ₀_mem
    exact ⟨n, hn⟩
  · rintro ⟨n, rfl⟩
    refine ⟨?_, fun φ hφ ↦ ?_⟩
    · simp [IsSelfAdjoint]
    · rw [TauCeti.stateSpace_complex] at hφ
      have hφ_eq : φ = φ₀ := hφ.1
      subst hφ_eq
      exact ⟨n, rfl⟩

/-- For `A = ℂ`, `IsCStarPythagoreanTriple a b c` holds if and only if `(a, b, c)` comes from a
classical integer `PythagoreanTriple`. -/
theorem complex_cstar_pt_iff (a b c : ℂ) :
    IsCStarPythagoreanTriple a b c ↔
      ∃ x y z : ℤ, PythagoreanTriple x y z ∧ a = x ∧ b = y ∧ c = z := by
  refine ⟨fun ⟨ha, hb, hc, hpyth⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (isCStarInteger_complex_iff a).mp ha
    obtain ⟨y, rfl⟩ := (isCStarInteger_complex_iff b).mp hb
    obtain ⟨z, rfl⟩ := (isCStarInteger_complex_iff c).mp hc
    refine ⟨x, y, z, ?_, rfl, rfl, rfl⟩
    have hcast : ((x * x + y * y : ℤ) : ℂ) = ((z * z : ℤ) : ℂ) := by
      push_cast
      simpa only [sq] using hpyth
    exact Int.cast_injective hcast
  · rintro ⟨x, y, z, hpt, rfl, rfl, rfl⟩
    refine ⟨(isCStarInteger_complex_iff _).mpr ⟨x, rfl⟩,
      (isCStarInteger_complex_iff _).mpr ⟨y, rfl⟩,
      (isCStarInteger_complex_iff _).mpr ⟨z, rfl⟩, ?_⟩
    have hcast : ((x * x + y * y : ℤ) : ℂ) = ((z * z : ℤ) : ℂ) := congrArg Int.cast hpt
    push_cast at hcast
    simpa only [sq] using hcast

private noncomputable def evalWeakDual {X : Type*} [TopologicalSpace X] (x : X) :
    WeakDual ℂ C(X, ℂ) :=
  StrongDual.toWeakDual (ContinuousMap.evalCLM ℂ x)

private lemma evalWeakDual_apply {X : Type*} [TopologicalSpace X] (x : X) (f : C(X, ℂ)) :
    evalWeakDual x f = f x := rfl

private lemma evalWeakDual_mem_extremePoints {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (x : X) : evalWeakDual x ∈ extremePoints ℝ (TauCeti.stateSpace C(X, ℂ)) := by
  rw [TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace]
  refine ⟨fun h0 ↦ ?_, fun f g ↦ ?_⟩
  · have h1 := DFunLike.congr_fun h0 (1 : C(X, ℂ))
    change (1 : ℂ) = 0 at h1
    exact one_ne_zero h1
  · simp [evalWeakDual_apply]

/-- On a compact connected space `X`, every integer element of `C(X, ℂ)` is a constant
integer-valued function. -/
theorem isCStarInteger_continuousMap_const {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    {f : C(X, ℂ)} (hf : IsCStarInteger f) :
    ∃ n : ℤ, f = algebraMap ℂ C(X, ℂ) n := by
  let x₀ : X := Classical.arbitrary X
  obtain ⟨n₀, hn₀⟩ := hf.2 (evalWeakDual x₀) (evalWeakDual_mem_extremePoints x₀)
  rw [evalWeakDual_apply] at hn₀
  let S : Set X := {x : X | f x = (n₀ : ℂ)}
  have hS_ne : S.Nonempty := ⟨x₀, hn₀⟩
  have hS_closed : IsClosed S := isClosed_eq f.continuous continuous_const
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hx_eq : f x = (n₀ : ℂ) := hx
    have hx_ball : f x ∈ Metric.ball ((n₀ : ℂ)) 1 := by
      simp [hx_eq]
    refine Filter.mem_of_superset ((f.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ zero_lt_one))) fun y hy ↦ ?_
    obtain ⟨m, hm⟩ := hf.2 (evalWeakDual y) (evalWeakDual_mem_extremePoints y)
    rw [evalWeakDual_apply] at hm
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, hx_eq] at hy
    have hdist : ‖((m - n₀ : ℤ) : ℂ)‖ < 1 := by
      rw [Int.cast_sub, ← hm]
      exact hy
    rw [Complex.norm_intCast] at hdist
    have habs : |m - n₀| < 1 := by exact_mod_cast hdist
    have hdiff0 : m - n₀ = 0 := by
      have hb := abs_lt.mp habs
      omega
    change f y = (n₀ : ℂ)
    rw [hm, sub_eq_zero.mp hdiff0]
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  refine ⟨n₀, DFunLike.ext _ _ fun x ↦ ?_⟩
  have hxS : x ∈ S := hS_univ ▸ Set.mem_univ x
  exact hxS

/-- For any compact connected space `X` (in particular, any compact Hausdorff connected space),
`C(X, ℂ)` admits no non-scalar $C^*$-Pythagorean triples. -/
theorem connected_continuousMap_no_nonscalar_cstar_pt {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    {a b c : C(X, ℂ)} (hpt : IsCStarPythagoreanTriple a b c) :
    IsScalarTriple a b c := by
  obtain ⟨na, ha⟩ := isCStarInteger_continuousMap_const hpt.1
  obtain ⟨nb, hb⟩ := isCStarInteger_continuousMap_const hpt.2.1
  obtain ⟨nc, hc⟩ := isCStarInteger_continuousMap_const hpt.2.2.1
  exact ⟨⟨na, ha⟩, ⟨nb, hb⟩, ⟨nc, hc⟩⟩

private lemma isCStarInteger_prod_left (n : ℤ) :
    IsCStarInteger ((n : ℂ), (0 : ℂ)) := by
  refine ⟨?_, fun φ hφ ↦ ?_⟩
  · ext <;> simp
  · rw [TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace (A := ℂ × ℂ)] at hφ
    let χ : WeakDual.characterSpace ℂ (ℂ × ℂ) := ⟨φ, hφ⟩
    let e₁ : ℂ × ℂ := (1, 0)
    have hidem : e₁ * e₁ = e₁ := by ext <;> simp [e₁]
    have hmul : χ e₁ * χ e₁ = χ e₁ := by
      rw [← map_mul, hidem]
    have h01 : χ e₁ = 0 ∨ χ e₁ = 1 := by
      have hfac : χ e₁ * (χ e₁ - 1) = 0 := by linear_combination hmul
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hsmul : ((n : ℂ), (0 : ℂ)) = (n : ℂ) • e₁ := by ext <;> simp [e₁]
    have hval : φ ((n : ℂ), (0 : ℂ)) = (n : ℂ) * χ e₁ := by
      change χ ((n : ℂ), (0 : ℂ)) = (n : ℂ) * χ e₁
      rw [hsmul, map_smul, smul_eq_mul]
    rcases h01 with h0 | h1
    · exact ⟨0, by simp [hval, h0]⟩
    · exact ⟨n, by simp [hval, h1]⟩

/-- In the disconnected commutative $C^*$-algebra `ℂ × ℂ`, `((3, 0), (4, 0), (5, 0))` is a
non-scalar $C^*$-Pythagorean triple. -/
theorem nonscalar_cstar_pt_exists :
    IsCStarPythagoreanTriple ((3 : ℂ), (0 : ℂ)) ((4 : ℂ), (0 : ℂ)) ((5 : ℂ), (0 : ℂ)) ∧
    ¬ IsScalarTriple ((3 : ℂ), (0 : ℂ)) ((4 : ℂ), (0 : ℂ)) ((5 : ℂ), (0 : ℂ)) := by
  refine ⟨⟨isCStarInteger_prod_left 3, isCStarInteger_prod_left 4,
    isCStarInteger_prod_left 5, ?_⟩, ?_⟩
  · ext <;> norm_num
  · rintro ⟨⟨α, hα⟩, -, -⟩
    have h1 : (3 : ℂ) = α := congrArg Prod.fst hα
    have h2 : (0 : ℂ) = α := congrArg Prod.snd hα
    rw [← h1] at h2
    norm_num at h2

/-! ### 4. Semicircle Area Bisection on a Right Triangle -/

/-- Area of the semicircle built on the leg of length `b` between `(0, 0)` and `(0, b)`. -/
noncomputable def semicircleA_area (b : ℝ) : ℝ :=
  Real.pi * b ^ 2 / 8

/-- Definitional unfolding of `semicircleA_area`. -/
theorem semicircleA_area_def :
    semicircleA_area = fun b : ℝ ↦ Real.pi * b ^ 2 / 8 := by
  funext b
  rw [semicircleA_area]

/-- Pointwise evaluation formula for `semicircleA_area`. -/
@[simp] theorem semicircleA_area_apply (b : ℝ) :
    semicircleA_area b = Real.pi * b ^ 2 / 8 := by
  rw [semicircleA_area]

/-- Area of the semicircle built on the leg of length `a` between `(0, 0)` and `(a, 0)`. -/
noncomputable def semicircleB_area (a : ℝ) : ℝ :=
  Real.pi * a ^ 2 / 8

/-- Definitional unfolding of `semicircleB_area`. -/
theorem semicircleB_area_def :
    semicircleB_area = fun a : ℝ ↦ Real.pi * a ^ 2 / 8 := by
  funext a
  rw [semicircleB_area]

/-- Pointwise evaluation formula for `semicircleB_area`. -/
@[simp] theorem semicircleB_area_apply (a : ℝ) :
    semicircleB_area a = Real.pi * a ^ 2 / 8 := by
  rw [semicircleB_area]

/-- Area of the semicircle built on the hypotenuse of length `√(a² + b²)` between `(0, b)` and
`(a, 0)`. -/
noncomputable def semicircleC_area (a b : ℝ) : ℝ :=
  Real.pi * (a ^ 2 + b ^ 2) / 8

/-- Definitional unfolding of `semicircleC_area`. -/
theorem semicircleC_area_def :
    semicircleC_area = fun a b : ℝ ↦ Real.pi * (a ^ 2 + b ^ 2) / 8 := by
  funext a b
  rw [semicircleC_area]

/-- Pointwise evaluation formula for `semicircleC_area`. -/
@[simp] theorem semicircleC_area_apply (a b : ℝ) :
    semicircleC_area a b = Real.pi * (a ^ 2 + b ^ 2) / 8 := by
  rw [semicircleC_area]

/-- Pythagorean semicircle area identity: `Area(C) = Area(A) + Area(B)`. -/
theorem semicircleC_area_eq_add (a b : ℝ) :
    semicircleC_area a b = semicircleA_area b + semicircleB_area a := by
  unfold semicircleC_area semicircleA_area semicircleB_area
  ring

/-- Point `P(t) = (t * a, (1 - t) * b)` along the hypotenuse joining `(0, b)` (`t = 0`) to
`(a, 0)` (`t = 1`). -/
noncomputable def hypotenusePoint (a b t : ℝ) : ℝ × ℝ :=
  (t * a, (1 - t) * b)

/-- Definitional unfolding of `hypotenusePoint`. -/
theorem hypotenusePoint_def :
    hypotenusePoint = fun a b t : ℝ ↦ (t * a, (1 - t) * b) := by
  funext a b t
  rw [hypotenusePoint]

/-- Pointwise evaluation formula for `hypotenusePoint`. -/
@[simp] theorem hypotenusePoint_apply (a b t : ℝ) :
    hypotenusePoint a b t = (t * a, (1 - t) * b) := by
  rw [hypotenusePoint]

/-- Foot of the altitude from `(0, 0)` to the hypotenuse joining `(a, 0)` and `(0, b)`. -/
noncomputable def altitudeFoot (a b : ℝ) : ℝ × ℝ :=
  (a * b ^ 2 / (a ^ 2 + b ^ 2), a ^ 2 * b / (a ^ 2 + b ^ 2))

/-- Definitional unfolding of `altitudeFoot`. -/
theorem altitudeFoot_def :
    altitudeFoot = fun a b : ℝ ↦ (a * b ^ 2 / (a ^ 2 + b ^ 2), a ^ 2 * b / (a ^ 2 + b ^ 2)) := by
  funext a b
  rw [altitudeFoot]

/-- Pointwise evaluation formula for `altitudeFoot`. -/
@[simp] theorem altitudeFoot_apply (a b : ℝ) :
    altitudeFoot a b = (a * b ^ 2 / (a ^ 2 + b ^ 2), a ^ 2 * b / (a ^ 2 + b ^ 2)) := by
  rw [altitudeFoot]

/-- `hypotenusePoint a b (b ^ 2 / (a ^ 2 + b ^ 2))` equals `altitudeFoot a b`. -/
theorem hypotenusePoint_at_altitude {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    hypotenusePoint a b (b ^ 2 / (a ^ 2 + b ^ 2)) = altitudeFoot a b := by
  simp only [hypotenusePoint_apply, altitudeFoot_apply]
  ext
  · field_simp [hab]
  · field_simp [hab]
    ring

/-- Intersection `Q(t)` of the ray from `(0, 0)` through `hypotenusePoint a b t` with the circle
of diameter `√(a² + b²)` centered at `(a / 2, b / 2)`. -/
noncomputable def rayCircleHit (a b t : ℝ) : ℝ × ℝ :=
  let lam := (t * a ^ 2 + (1 - t) * b ^ 2) / (t ^ 2 * a ^ 2 + (1 - t) ^ 2 * b ^ 2)
  (lam * (t * a), lam * ((1 - t) * b))

/-- Definitional unfolding of `rayCircleHit`. -/
theorem rayCircleHit_def :
    rayCircleHit = fun a b t : ℝ ↦
      let lam := (t * a ^ 2 + (1 - t) * b ^ 2) / (t ^ 2 * a ^ 2 + (1 - t) ^ 2 * b ^ 2)
      (lam * (t * a), lam * ((1 - t) * b)) := by
  funext a b t
  rw [rayCircleHit]

/-- Pointwise evaluation formula for `rayCircleHit`. -/
@[simp] theorem rayCircleHit_apply (a b t : ℝ) :
    rayCircleHit a b t =
      let lam := (t * a ^ 2 + (1 - t) * b ^ 2) / (t ^ 2 * a ^ 2 + (1 - t) ^ 2 * b ^ 2)
      (lam * (t * a), lam * ((1 - t) * b)) := by
  rw [rayCircleHit]

/-- `rayCircleHit a b t` lies on the circle of diameter `√(a² + b²)` centered at
`(a / 2, b / 2)`. -/
theorem rayCircleHit_on_circle {a b t : ℝ} (hden : t ^ 2 * a ^ 2 + (1 - t) ^ 2 * b ^ 2 ≠ 0) :
    ((rayCircleHit a b t).1 - a / 2) ^ 2 + ((rayCircleHit a b t).2 - b / 2) ^ 2 =
      (a ^ 2 + b ^ 2) / 4 := by
  simp only [rayCircleHit_apply]
  field_simp [hden]
  ring

/-- Intersection of the altitude ray from `(0, 0)` with the semicircle built on the hypotenuse
joining `(a, 0)` and `(0, b)`. -/
noncomputable def altitudeCircleHit (a b : ℝ) : ℝ × ℝ :=
  (2 * a * b ^ 2 / (a ^ 2 + b ^ 2), 2 * a ^ 2 * b / (a ^ 2 + b ^ 2))

/-- Definitional unfolding of `altitudeCircleHit`. -/
theorem altitudeCircleHit_def :
    altitudeCircleHit =
      fun a b : ℝ ↦ (2 * a * b ^ 2 / (a ^ 2 + b ^ 2), 2 * a ^ 2 * b / (a ^ 2 + b ^ 2)) := by
  funext a b
  rw [altitudeCircleHit]

/-- Pointwise evaluation formula for `altitudeCircleHit`. -/
@[simp] theorem altitudeCircleHit_apply (a b : ℝ) :
    altitudeCircleHit a b =
      (2 * a * b ^ 2 / (a ^ 2 + b ^ 2), 2 * a ^ 2 * b / (a ^ 2 + b ^ 2)) := by
  rw [altitudeCircleHit]

/-- `altitudeCircleHit a b` lies on the circle of diameter `√(a² + b²)` centered at
`(a / 2, b / 2)`. -/
theorem altitudeCircleHit_on_circle {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    ((altitudeCircleHit a b).1 - a / 2) ^ 2 + ((altitudeCircleHit a b).2 - b / 2) ^ 2 =
      (a ^ 2 + b ^ 2) / 4 := by
  simp only [altitudeCircleHit_apply]
  field_simp [hab]
  ring

/-- `rayCircleHit a b (b ^ 2 / (a ^ 2 + b ^ 2))` equals `altitudeCircleHit a b`. -/
theorem rayCircleHit_at_altitude {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    rayCircleHit a b (b ^ 2 / (a ^ 2 + b ^ 2)) = altitudeCircleHit a b := by
  simp only [rayCircleHit_apply, altitudeCircleHit_apply]
  have hden : (b ^ 2 / (a ^ 2 + b ^ 2)) ^ 2 * a ^ 2 +
      (1 - b ^ 2 / (a ^ 2 + b ^ 2)) ^ 2 * b ^ 2 ≠ 0 := by
    have : (b ^ 2 / (a ^ 2 + b ^ 2)) ^ 2 * a ^ 2 +
        (1 - b ^ 2 / (a ^ 2 + b ^ 2)) ^ 2 * b ^ 2 = a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2) := by
      field_simp [hab]
      ring
    rw [this]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb)) hab
  ext <;> field_simp [hab, hden] <;> ring

/-- Area of the `(0, b)`-side semicircle region `C₁` (adjacent to semicircle `A`) cut off by the
altitude from `(0, 0)` to the hypotenuse. -/
noncomputable def altitudeCutAreaC1 (a b : ℝ) : ℝ :=
  ((a ^ 2 + b ^ 2) / 4) * Real.arctan (b / a) + a * b * (a ^ 2 - b ^ 2) / (4 * (a ^ 2 + b ^ 2))

/-- Definitional unfolding of `altitudeCutAreaC1`. -/
theorem altitudeCutAreaC1_def :
    altitudeCutAreaC1 = fun a b : ℝ ↦
      ((a ^ 2 + b ^ 2) / 4) * Real.arctan (b / a) +
        a * b * (a ^ 2 - b ^ 2) / (4 * (a ^ 2 + b ^ 2)) := by
  funext a b
  rw [altitudeCutAreaC1]

/-- Pointwise evaluation formula for `altitudeCutAreaC1`. -/
@[simp] theorem altitudeCutAreaC1_apply (a b : ℝ) :
    altitudeCutAreaC1 a b =
      ((a ^ 2 + b ^ 2) / 4) * Real.arctan (b / a) +
        a * b * (a ^ 2 - b ^ 2) / (4 * (a ^ 2 + b ^ 2)) := by
  rw [altitudeCutAreaC1]

/-- Decomposition of the `(0, b)`-side altitude region `C₁` into the circular sector of central
angle `t = 2 arctan(b / a)` from `(0, b)` to `altitudeCircleHit a b` and the signed triangle
with vertices `(a / 2, b / 2)`, `altitudeCircleHit a b`, and `altitudeFoot a b`. -/
theorem altitude_sector_triangle_identity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let t := 2 * Real.arctan (b / a)
    let S := (t / 8) * (a ^ 2 + b ^ 2)
    let w := a * b * |a ^ 2 - b ^ 2| / (4 * (a ^ 2 + b ^ 2))
    (b ≤ a → altitudeCutAreaC1 a b = S + w) ∧
    (a ≤ b → altitudeCutAreaC1 a b = S - w) := by
  dsimp only
  refine ⟨fun hba ↦ ?_, fun hab ↦ ?_⟩
  · have hnonneg : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
    rw [abs_of_nonneg hnonneg, altitudeCutAreaC1_apply]
    ring
  · have hnonpos : a ^ 2 - b ^ 2 ≤ 0 := by nlinarith
    rw [abs_of_nonpos hnonpos, altitudeCutAreaC1_apply]
    ring

/-- When `a = b > 0`, the altitude from `(0, 0)` bisects semicircle `C` into two regions of areas
equal to `semicircleA_area b` and `semicircleB_area a`. -/
theorem altitudeCutAreaC1_eq_semicircleA_of_eq {a b : ℝ} (hb : 0 < b) (hab : a = b) :
    altitudeCutAreaC1 a b = semicircleA_area b ∧
    semicircleC_area a b - altitudeCutAreaC1 a b = semicircleB_area a := by
  subst hab
  unfold altitudeCutAreaC1 semicircleA_area semicircleB_area semicircleC_area
  rw [div_self hb.ne', Real.arctan_one]
  constructor <;> ring

private noncomputable def altitudeGapAux (s : ℝ) : ℝ :=
  (1 + s ^ 2) * Real.arctan s + s * (1 - s ^ 2) / (1 + s ^ 2) - (Real.pi / 2) * s ^ 2

private noncomputable def altitudeGapAuxDeriv (s : ℝ) : ℝ :=
  2 * s * Real.arctan s - Real.pi * s + 2 * (1 - s ^ 2) / (1 + s ^ 2) ^ 2

private lemma altitudeGapAux_hasDerivAt (s : ℝ) :
    HasDerivAt altitudeGapAux (altitudeGapAuxDeriv s) s := by
  have h1 : 1 + s ^ 2 ≠ 0 := by positivity
  have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    convert (hasDerivAt_id' s).mul (hasDerivAt_id' s) using 1
    · ext t; simp [sq]
    · ring
  have hd_den : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
    convert (hasDerivAt_const s (1 : ℝ)).add hd_sq using 1
    ring
  have hd_atan : HasDerivAt Real.arctan (1 / (1 + s ^ 2)) s := by
    simpa using (hasDerivAt_id' s).arctan
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) * Real.arctan t)
      (2 * s * Real.arctan s + (1 + s ^ 2) * (1 / (1 + s ^ 2))) s :=
    hd_den.mul hd_atan
  have hd_num : HasDerivAt (fun t : ℝ ↦ t * (1 - t ^ 2))
      (1 * (1 - s ^ 2) + s * (0 - 2 * s)) s :=
    (hasDerivAt_id' s).mul ((hasDerivAt_const s (1 : ℝ)).sub hd_sq)
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * (1 - t ^ 2) / (1 + t ^ 2))
      (((1 * (1 - s ^ 2) + s * (0 - 2 * s)) * (1 + s ^ 2) -
        s * (1 - s ^ 2) * (2 * s)) / (1 + s ^ 2) ^ 2) s :=
    hd_num.div hd_den h1
  have hd3 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t ^ 2) ((Real.pi / 2) * (2 * s)) s :=
    hd_sq.const_mul (Real.pi / 2)
  have hfun : altitudeGapAux = fun t : ℝ ↦
      (1 + t ^ 2) * Real.arctan t + t * (1 - t ^ 2) / (1 + t ^ 2) - (Real.pi / 2) * t ^ 2 :=
    rfl
  rw [hfun]
  convert (hd1.add hd2).sub hd3 using 1
  dsimp [altitudeGapAuxDeriv]
  field_simp [h1]
  ring

private lemma altitudeGapAuxDeriv_hasDerivAt (s : ℝ) :
    HasDerivAt altitudeGapAuxDeriv
      (2 * Real.arctan s - Real.pi +
        (2 * s * (s ^ 2 - 1) * (s ^ 2 + 5)) / (1 + s ^ 2) ^ 3) s := by
  have h1 : 1 + s ^ 2 ≠ 0 := by positivity
  have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
    convert (hasDerivAt_id' s).mul (hasDerivAt_id' s) using 1
    · ext t; simp [sq]
    · ring
  have hd_den : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
    convert (hasDerivAt_const s (1 : ℝ)).add hd_sq using 1
    ring
  have hd_atan : HasDerivAt Real.arctan (1 / (1 + s ^ 2)) s := by
    simpa using (hasDerivAt_id' s).arctan
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.arctan t)
      ((2 * 1) * Real.arctan s + 2 * s * (1 / (1 + s ^ 2))) s :=
    ((hasDerivAt_id' s).const_mul 2).mul hd_atan
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) (Real.pi * 1) s :=
    (hasDerivAt_id' s).const_mul Real.pi
  have hd_num : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t ^ 2)) (2 * (0 - 2 * s)) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub hd_sq).const_mul 2
  have hd_den2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2)
      ((1 + s ^ 2) * (2 * s) + (1 + s ^ 2) * (2 * s)) s := by
    convert hd_den.mul hd_den using 1
    · ext t; simp [sq]
    · ring
  have hd3 : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2)
      ((2 * (0 - 2 * s) * (1 + s ^ 2) ^ 2 -
        2 * (1 - s ^ 2) * ((1 + s ^ 2) * (2 * s) + (1 + s ^ 2) * (2 * s))) /
        ((1 + s ^ 2) ^ 2) ^ 2) s :=
    hd_num.div hd_den2 (pow_ne_zero 2 h1)
  have hfun : altitudeGapAuxDeriv = fun t : ℝ ↦
      2 * t * Real.arctan t - Real.pi * t + 2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2 :=
    rfl
  rw [hfun]
  convert (hd1.sub hd2).add hd3 using 1
  field_simp [h1]
  ring

private lemma altitudeGapAux_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < altitudeGapAux s := by
  have hanti : StrictAntiOn altitudeGapAuxDeriv (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun x _ ↦ (altitudeGapAuxDeriv_hasDerivAt x).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(altitudeGapAuxDeriv_hasDerivAt x).deriv]
    have h1 : 2 * Real.arctan x - Real.pi < 0 := by
      linarith [Real.arctan_lt_pi_div_two x]
    have h2 : (2 * x * (x ^ 2 - 1) * (x ^ 2 + 5)) / (1 + x ^ 2) ^ 3 < 0 := by
      refine div_neg_of_neg_of_pos ?_ (by positivity)
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by positivity) (by nlinarith)) (by positivity)
    linarith
  have hcont : ContinuousOn altitudeGapAux (Set.Icc 0 1) := fun x _ ↦
    (altitudeGapAux_hasDerivAt x).continuousAt.continuousWithinAt
  have h0 : altitudeGapAux 0 = 0 := by
    simp [altitudeGapAux]
  have h1 : altitudeGapAux 1 = 0 := by
    simp [altitudeGapAux, Real.arctan_one]
    ring
  obtain ⟨c, hc, hc_zero⟩ := exists_hasDerivAt_eq_zero zero_lt_one hcont (h0.trans h1.symm)
    fun x _ ↦ altitudeGapAux_hasDerivAt x
  by_cases hsc : s ≤ c
  · have hmono : StrictMonoOn altitudeGapAux (Set.Icc 0 c) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 c)
        (fun x _ ↦ (altitudeGapAux_hasDerivAt x).continuousAt.continuousWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(altitudeGapAux_hasDerivAt x).deriv, ← hc_zero]
      exact hanti ⟨hx.1.le, hx.2.le.trans hc.2.le⟩ ⟨hc.1.le, hc.2.le⟩ hx.2
    have hlt := hmono ⟨le_rfl, hc.1.le⟩ ⟨hs0.le, hsc⟩ hs0
    rwa [h0] at hlt
  · push Not at hsc
    have hanti2 : StrictAntiOn altitudeGapAux (Set.Icc c 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc c 1)
        (fun x _ ↦ (altitudeGapAux_hasDerivAt x).continuousAt.continuousWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(altitudeGapAux_hasDerivAt x).deriv, ← hc_zero]
      exact hanti ⟨hc.1.le, hc.2.le⟩ ⟨hc.1.le.trans hx.1.le, hx.2.le⟩ hx.1
    have hlt := hanti2 ⟨hsc.le, hs1.le⟩ ⟨hc.2.le, le_rfl⟩ hs1
    rwa [h1] at hlt

/-- When `0 < b < a`, `altitudeCutAreaC1 a b` is strictly greater than `semicircleA_area b`, so
the altitude does not bisect semicircle `C` into `(A, B)`. -/
theorem altitudeCutAreaC1_gt_semicircleA_of_gt {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    semicircleA_area b < altitudeCutAreaC1 a b := by
  have ha : 0 < a := hb.trans hba
  have hab2 : 0 < a ^ 2 + b ^ 2 := by positivity
  let s : ℝ := b / a
  have hs_pos : 0 < s := div_pos hb ha
  have hs1 : s < 1 := (div_lt_one ha).mpr hba
  have haux : 0 < altitudeGapAux s := altitudeGapAux_pos hs_pos hs1
  have hmul : 0 < (a ^ 2 / 4) * altitudeGapAux s := mul_pos (by positivity) haux
  have heq : (a ^ 2 / 4) * altitudeGapAux s = altitudeCutAreaC1 a b - semicircleA_area b := by
    unfold altitudeGapAux altitudeCutAreaC1 semicircleA_area
    dsimp [s]
    field_simp [ha.ne', hab2.ne']
    ring
  linarith

/-- Central angle `θ(t) = 2 arctan((t * a) / ((1 - t) * b))` subtended at `(a / 2, b / 2)` by
the semicircular arc from `(0, b)` to `rayCircleHit a b t`. -/
noncomputable def rayCentralAngle (a b t : ℝ) : ℝ :=
  2 * Real.arctan ((t * a) / ((1 - t) * b))

/-- Pointwise evaluation formula for `rayCentralAngle`. -/
@[simp] theorem rayCentralAngle_apply (a b t : ℝ) :
    rayCentralAngle a b t = 2 * Real.arctan ((t * a) / ((1 - t) * b)) := by
  rw [rayCentralAngle]

/-- Area of the `(0, b)`-side semicircle region `C₁(t)` cut off by the ray from `(0, 0)` through
`hypotenusePoint a b t` (`t ∈ (0, 1)`), equal to the circular sector `(R² / 2) θ(t)` plus the
signed triangle `△((a / 2, b / 2), P(t), Q(t))` of signed area `(R² / 2) (1 - 2t) sin θ(t)`. -/
noncomputable def rayCutAreaC1 (a b t : ℝ) : ℝ :=
  ((a ^ 2 + b ^ 2) / 8) *
    (rayCentralAngle a b t + (1 - 2 * t) * Real.sin (rayCentralAngle a b t))

/-- Definitional unfolding of `rayCutAreaC1`. -/
theorem rayCutAreaC1_def :
    rayCutAreaC1 = fun a b t : ℝ ↦
      ((a ^ 2 + b ^ 2) / 8) *
        (rayCentralAngle a b t + (1 - 2 * t) * Real.sin (rayCentralAngle a b t)) := by
  funext a b t
  rw [rayCutAreaC1]

/-- Pointwise evaluation formula for `rayCutAreaC1`. -/
@[simp] theorem rayCutAreaC1_apply (a b t : ℝ) :
    rayCutAreaC1 a b t =
      ((a ^ 2 + b ^ 2) / 8) *
        (rayCentralAngle a b t + (1 - 2 * t) * Real.sin (rayCentralAngle a b t)) := by
  rw [rayCutAreaC1]

/-- At the altitude parameter `t = b ^ 2 / (a ^ 2 + b ^ 2)`, `rayCutAreaC1` coincides with
`altitudeCutAreaC1`. -/
theorem rayCutAreaC1_at_altitude {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rayCutAreaC1 a b (b ^ 2 / (a ^ 2 + b ^ 2)) = altitudeCutAreaC1 a b := by
  have hab2 : 0 < a ^ 2 + b ^ 2 := by positivity
  let t₀ : ℝ := b ^ 2 / (a ^ 2 + b ^ 2)
  have h1t : 1 - t₀ = a ^ 2 / (a ^ 2 + b ^ 2) := by
    dsimp [t₀]
    field_simp [hab2.ne']
    ring
  have hratio : (t₀ * a) / ((1 - t₀) * b) = b / a := by
    rw [h1t]
    dsimp [t₀]
    field_simp [ha.ne', hb.ne', hab2.ne']
  have hang : rayCentralAngle a b t₀ = 2 * Real.arctan (b / a) := by
    rw [rayCentralAngle_apply, hratio]
  have hsin : Real.sin (2 * Real.arctan (b / a)) = 2 * a * b / (a ^ 2 + b ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsqrt : Real.sqrt (1 + (b / a) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) / a := by
      have heq : 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by
        field_simp [ha.ne']
      rw [heq, Real.sqrt_div hab2.le, Real.sqrt_sq ha.le]
    rw [hsqrt]
    have hsq : Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2 :=
      Real.mul_self_sqrt hab2.le
    field_simp [ha.ne', hab2.ne']
    linarith [hsq]
  have h12t : 1 - 2 * t₀ = (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) := by
    dsimp [t₀]
    field_simp [hab2.ne']
    ring
  rw [rayCutAreaC1_apply, hang, hsin, h12t, altitudeCutAreaC1_apply]
  field_simp [hab2.ne']
  ring

private lemma rayCutAreaC1_hasDerivAt {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t < 1) :
    HasDerivAt (rayCutAreaC1 a b)
      (((a ^ 2 + b ^ 2) / 8) *
        (4 * a * b * ((1 - t) ^ 4 * b ^ 2 + t ^ 4 * a ^ 2) /
          ((1 - t) ^ 2 * b ^ 2 + t ^ 2 * a ^ 2) ^ 2)) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have hden1 : (1 - t) * b ≠ 0 := mul_ne_zero h1t.ne' hb.ne'
  let u : ℝ → ℝ := fun s ↦ (s * a) / ((1 - s) * b)
  have hu_deriv : HasDerivAt u (a / ((1 - t) ^ 2 * b)) t := by
    have hd_num : HasDerivAt (fun s : ℝ ↦ s * a) (1 * a) t := (hasDerivAt_id' t).mul_const a
    have hd_den : HasDerivAt (fun s : ℝ ↦ (1 - s) * b) ((0 - 1) * b) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const b
    convert hd_num.div hd_den hden1 using 1
    field_simp [h1t.ne', hb.ne']
    ring
  let θ : ℝ → ℝ := fun s ↦ 2 * Real.arctan (u s)
  have hθ_deriv : HasDerivAt θ (2 * a * b / ((1 - t) ^ 2 * b ^ 2 + t ^ 2 * a ^ 2)) t := by
    have h1u : 1 + (u t) ^ 2 ≠ 0 := by positivity
    have hd_atan : HasDerivAt (fun s : ℝ ↦ Real.arctan (u s))
        (1 / (1 + (u t) ^ 2) * (a / ((1 - t) ^ 2 * b))) t :=
      hu_deriv.arctan
    convert hd_atan.const_mul 2 using 1
    dsimp [u]
    field_simp [h1t.ne', hb.ne', h1u]
  have hsin_deriv : HasDerivAt (fun s : ℝ ↦ Real.sin (θ s))
      (Real.cos (θ t) * (2 * a * b / ((1 - t) ^ 2 * b ^ 2 + t ^ 2 * a ^ 2))) t :=
    hθ_deriv.sin
  have hlin_deriv : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2) using 1
    ring
  have hprod_deriv : HasDerivAt (fun s : ℝ ↦ (1 - 2 * s) * Real.sin (θ s))
      ((-2) * Real.sin (θ t) +
        (1 - 2 * t) * (Real.cos (θ t) * (2 * a * b / ((1 - t) ^ 2 * b ^ 2 + t ^ 2 * a ^ 2)))) t :=
    hlin_deriv.mul hsin_deriv
  have hsum_deriv := hθ_deriv.add hprod_deriv
  have hsin_val : Real.sin (θ t) =
      2 * t * (1 - t) * a * b / ((1 - t) ^ 2 * b ^ 2 + t ^ 2 * a ^ 2) := by
    dsimp [θ, u]
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hpos : 0 ≤ 1 + (t * a / ((1 - t) * b)) ^ 2 := by positivity
    have hmul_sq :
        (t * a / ((1 - t) * b) / Real.sqrt (1 + (t * a / ((1 - t) * b)) ^ 2)) *
          (1 / Real.sqrt (1 + (t * a / ((1 - t) * b)) ^ 2)) =
        (t * a / ((1 - t) * b)) / (1 + (t * a / ((1 - t) * b)) ^ 2) := by
      rw [div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt hpos]
    rw [mul_assoc, hmul_sq]
    have hD_ne : (1 - t) ^ 2 * b ^ 2 + t ^ 2 * a ^ 2 ≠ 0 := by positivity
    field_simp [h1t.ne', hb.ne', hD_ne]
  have hcos_val : Real.cos (θ t) =
      ((1 - t) ^ 2 * b ^ 2 - t ^ 2 * a ^ 2) / ((1 - t) ^ 2 * b ^ 2 + t ^ 2 * a ^ 2) := by
    dsimp [θ, u]
    rw [Real.cos_two_mul, Real.cos_arctan]
    have hsq : Real.sqrt (1 + (t * a / ((1 - t) * b)) ^ 2) ^ 2 =
        1 + (t * a / ((1 - t) * b)) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hD_ne : (1 - t) ^ 2 * b ^ 2 + t ^ 2 * a ^ 2 ≠ 0 := by positivity
    rw [div_pow, hsq]
    field_simp [h1t.ne', hb.ne', hD_ne]
    ring
  have hfun_eq : rayCutAreaC1 a b =
      fun s : ℝ ↦ ((a ^ 2 + b ^ 2) / 8) * (θ s + (1 - 2 * s) * Real.sin (θ s)) := by
    funext s
    rw [rayCutAreaC1_apply, rayCentralAngle_apply]
  rw [hfun_eq]
  convert hsum_deriv.const_mul ((a ^ 2 + b ^ 2) / 8) using 1
  rw [hsin_val, hcos_val]
  have hD_ne : (1 - t) ^ 2 * b ^ 2 + t ^ 2 * a ^ 2 ≠ 0 := by positivity
  field_simp [hD_ne]
  ring

private lemma rayCutAreaC1_strictMonoOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (rayCutAreaC1 a b) (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun t ht ↦ (rayCutAreaC1_hasDerivAt ha hb ht.2).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioo] at ht
  rw [(rayCutAreaC1_hasDerivAt ha hb ht.2).deriv]
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have ht0 : 0 < t := ht.1
  positivity

private lemma arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  let f : ℝ → ℝ := fun t ↦ t - Real.arctan t
  have hf : ∀ t : ℝ, HasDerivAt f (1 - 1 / (1 + t ^ 2)) t := by
    intro t
    have hd_atan : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := by
      simpa using (hasDerivAt_id' t).arctan
    exact (hasDerivAt_id' t).sub hd_atan
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hf t).deriv]
    have ht0 : 0 < t := ht
    have h1 : 0 < 1 + t ^ 2 := by positivity
    have hsub : 1 - 1 / (1 + t ^ 2) = t ^ 2 / (1 + t ^ 2) := by
      field_simp [h1.ne']
      ring
    rw [hsub]
    positivity
  have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp only [f, Real.arctan_zero, sub_zero] at hlt
  linarith

/-- **Existence and uniqueness of the area-bisecting hypotenuse point**: for any right triangle with
legs `0 < a` and `0 < b`, there exists a unique parameter `t ∈ (0, 1)` (identifying the unique
point `P = hypotenusePoint a b t = (t * a, (1 - t) * b)` on the open hypotenuse segment
`(0, b)`–`(a, 0)` whose ray from `(0, 0)` divides semicircle `C` into `C₁` and `C₂`) such that
`rayCutAreaC1 a b t = semicircleA_area b` and
`semicircleC_area a b - rayCutAreaC1 a b t = semicircleB_area a`. -/
theorem existsUnique_area_bisecting_hypotenuse_point {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃! t : ℝ, t ∈ Set.Ioo 0 1 ∧
      rayCutAreaC1 a b t = semicircleA_area b ∧
      semicircleC_area a b - rayCutAreaC1 a b t = semicircleB_area a := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hab2 : 0 < a ^ 2 + b ^ 2 := by positivity
  let eps : ℝ := Real.pi * a ^ 2 / (a ^ 2 + b ^ 2)
  have heps_pos : 0 < eps := div_pos (mul_pos Real.pi_pos ha2) hab2
  let u₀ : ℝ := 4 / eps + 4
  have hu₀_gt4 : 4 < u₀ := by
    dsimp [u₀]
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) heps_pos]
  have hu₀_pos : 0 < u₀ := by linarith
  let t₂ : ℝ := (u₀ * b) / (a + u₀ * b)
  have hden_t₂ : 0 < a + u₀ * b := by positivity
  have ht₂_pos : 0 < t₂ := div_pos (mul_pos hu₀_pos hb) hden_t₂
  have ht₂_lt1 : t₂ < 1 := by
    rw [div_lt_one hden_t₂]
    linarith
  have h1t₂ : 1 - t₂ = a / (a + u₀ * b) := by
    dsimp [t₂]
    field_simp [hden_t₂.ne']
    ring
  have hratio_t₂ : (t₂ * a) / ((1 - t₂) * b) = u₀ := by
    rw [h1t₂]
    dsimp [t₂]
    field_simp [ha.ne', hb.ne', hden_t₂.ne']
  have h0_eq : rayCutAreaC1 a b 0 = 0 := by
    simp [rayCutAreaC1_apply, rayCentralAngle_apply]
  have h0_lt : rayCutAreaC1 a b 0 < semicircleA_area b := by
    rw [h0_eq, semicircleA_area_apply]
    positivity [Real.pi_pos]
  have ht₂_gt : semicircleA_area b < rayCutAreaC1 a b t₂ := by
    have hatan_sum : Real.arctan u₀ + Real.arctan u₀⁻¹ = Real.pi / 2 := by
      rw [Real.arctan_inv_of_pos hu₀_pos]
      ring
    have hatan_inv : Real.arctan u₀⁻¹ < u₀⁻¹ :=
      arctan_lt_self_of_pos (inv_pos.mpr hu₀_pos)
    have hθ_gt : Real.pi - 2 / u₀ < rayCentralAngle a b t₂ := by
      rw [rayCentralAngle_apply, hratio_t₂]
      have hinv : 2 * u₀⁻¹ = 2 / u₀ := by ring
      linarith
    have hsin_eq : Real.sin (rayCentralAngle a b t₂) = 2 * u₀ / (1 + u₀ ^ 2) := by
      rw [rayCentralAngle_apply, hratio_t₂, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hpos : 0 ≤ 1 + u₀ ^ 2 := by positivity
      rw [mul_assoc, div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt hpos]
      ring
    have hsin_nonneg : 0 ≤ Real.sin (rayCentralAngle a b t₂) := by
      rw [hsin_eq]
      positivity
    have hsin_le : Real.sin (rayCentralAngle a b t₂) ≤ 2 / u₀ := by
      rw [hsin_eq, div_le_div_iff₀ (by positivity) hu₀_pos]
      nlinarith
    have hsin_ge : -(2 / u₀) ≤ (1 - 2 * t₂) * Real.sin (rayCentralAngle a b t₂) := by
      have habs1 : |1 - 2 * t₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : -1 ≤ 1 - 2 * t₂ := (abs_le.mp habs1).1
      nlinarith
    have h4u₀ : 4 / u₀ < eps := by
      rw [div_lt_iff₀ hu₀_pos]
      dsimp [u₀]
      have : eps * (4 / eps + 4) = 4 + 4 * eps := by field_simp [heps_pos.ne']
      linarith
    have hinner : Real.pi * b ^ 2 / (a ^ 2 + b ^ 2) <
        rayCentralAngle a b t₂ + (1 - 2 * t₂) * Real.sin (rayCentralAngle a b t₂) := by
      have hpi_split : Real.pi * b ^ 2 / (a ^ 2 + b ^ 2) = Real.pi - eps := by
        dsimp [eps]
        field_simp [hab2.ne']
        ring
      have hsum_u : 2 / u₀ + 2 / u₀ = 4 / u₀ := by ring
      linarith
    rw [rayCutAreaC1_apply, semicircleA_area_apply]
    have hmul_pos := mul_lt_mul_of_pos_left hinner (by positivity : (0 : ℝ) < (a ^ 2 + b ^ 2) / 8)
    have hlhs_eq : ((a ^ 2 + b ^ 2) / 8) * (Real.pi * b ^ 2 / (a ^ 2 + b ^ 2)) =
        Real.pi * b ^ 2 / 8 := by
      field_simp [hab2.ne']
    linarith
  have hcont : ContinuousOn (rayCutAreaC1 a b) (Set.Icc 0 t₂) := fun t ht ↦
    (rayCutAreaC1_hasDerivAt ha hb (lt_of_le_of_lt ht.2 ht₂_lt1)).continuousAt.continuousWithinAt
  obtain ⟨t₀, ht₀_Icc, ht₀_eq⟩ :=
    intermediate_value_Icc ht₂_pos.le hcont ⟨h0_lt.le, ht₂_gt.le⟩
  have ht₀_ne0 : t₀ ≠ 0 := by
    intro h0
    rw [h0] at ht₀_eq
    linarith
  have ht₀_Ioo : t₀ ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne ht₀_Icc.1 (Ne.symm ht₀_ne0), lt_of_le_of_lt ht₀_Icc.2 ht₂_lt1⟩
  refine ⟨t₀, ⟨ht₀_Ioo, ht₀_eq, ?_⟩, fun t ⟨ht_Ioo, hcut, _⟩ ↦ ?_⟩
  · rw [ht₀_eq, semicircleC_area_eq_add]
    ring
  · exact (rayCutAreaC1_strictMonoOn ha hb).injOn ht_Ioo ht₀_Ioo (hcut.trans ht₀_eq.symm)

end Papers.arxiv_2403_17966
