module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iñaki Garay, Etera R. Livine, "Geometric
   Formula for 2d Ising Zeros: Examples & Numerics", arXiv:2409.11109v2,
   https://arxiv.org/abs/2409.11109v2, DOI: https://doi.org/10.1016/j.geomphys.2024.105406.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Papers.arxiv_2409_11109.PolyhedralGeometry

import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Circle-Pattern Couplings, Triangle Half-Angle Tangents, and Inscribed Angles

This module develops the planar triangle half-angle tangent identities, discrete Regge action,
polyhedral and dihedral-sign-indexed geometric Ising couplings, and planar circle-pattern
inscribed-angle theorems for Iñaki Garay and Etera R. Livine, *Geometric Formula for 2d Ising
Zeros: Examples & Numerics* (`arXiv:2409.11109v2`).

For any non-collinear Euclidean triangle `ABC` in `ℝ³`, we prove the side-length formula for
`tan (∠ B A C / 2)` and the elementary symmetric half-tangent identity
`tan(φ₁/2) tan(φ₂/2) + tan(φ₂/2) tan(φ₃/2) + tan(φ₃/2) tan(φ₁/2) = 1`. Building on the signed
dihedral angles of `PolyhedralGeometry`, we define the discrete Regge action `reggeAction`, the
complex geometric Ising coupling `geometricCoupling`, the Boolean dihedral-sign-configured coupling
`signedGeometricCoupling` (satisfying global sign-flip complex conjugation), the 3D shared-edge
coupling `edgeGeometricCoupling` (reducing to `i * tan(∠ A C B / 2)` on a degenerate triangular
pancake), and the circumscribed-polygon `circlePatternCoupling`, proving triangulation independence
and central-angle equivalence on both major and minor arcs of planar circles.

All results in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2409_11109.angle_pos_of_not_collinear`,
  `Papers.arxiv_2409_11109.angle_lt_pi_of_not_collinear`,
  `Papers.arxiv_2409_11109.tan_half_angle_pos_of_not_collinear`,
  `Papers.arxiv_2409_11109.tan_half_angle_sq_eq_side_lengths`,
  `Papers.arxiv_2409_11109.tan_half_angle_eq_sqrt_side_lengths`,
  `Papers.arxiv_2409_11109.sum_tan_half_mul_eq_one`,
  `Papers.arxiv_2409_11109.sum_tan_half_triangle_angles_eq_one`: triangle half-angle tangent
  positivity, side-length law, and sum-of-half-tangents identity.
* `Papers.arxiv_2409_11109.reggeAction`, `Papers.arxiv_2409_11109.geometricCoupling`,
  `Papers.arxiv_2409_11109.signedGeometricCoupling`,
  `Papers.arxiv_2409_11109.edgeGeometricCoupling`,
  `Papers.arxiv_2409_11109.circlePatternCoupling`: Regge action and geometric Ising edge
  couplings, including `signedGeometricCoupling_not` and `edgeGeometricCoupling_pancake`.
* `Papers.arxiv_2409_11109.inscribed_angle_eq_half_central_of_le_pi`,
  `Papers.arxiv_2409_11109.inscribed_angle_eq_of_major_arc`,
  `Papers.arxiv_2409_11109.geometricCoupling_eq_circlePatternCoupling_of_major_arc`,
  `Papers.arxiv_2409_11109.inscribed_angle_eq_half_reflex_central_of_pi_le`,
  `Papers.arxiv_2409_11109.inscribed_angle_eq_of_minor_arc`,
  `Papers.arxiv_2409_11109.geometricCoupling_eq_circlePatternCoupling_of_minor_arc`: planar
  circle-pattern inscribed-angle independence on major and minor arcs.

## Source correspondence

In `IsingCheck-arxiv-vf.tex` (`arXiv:2409.11109v2`):
* Section I, equation (4) (`\label{eq_Ising_zeroes}`, lines 422–440):
  `Papers.arxiv_2409_11109.geometricCoupling`,
  `Papers.arxiv_2409_11109.edgeGeometricCoupling`,
  `Papers.arxiv_2409_11109.edgeGeometricCoupling_swap`,
  `Papers.arxiv_2409_11109.edgeGeometricCoupling_sq`.
* Section I, equation (5) (`\label{eqn:circlepattern}`, lines 520–558) and
  `\label{fig:unfolding2}`: `Papers.arxiv_2409_11109.circlePatternCoupling`,
  `Papers.arxiv_2409_11109.geometricCoupling_eq_circlePatternCoupling`,
  `Papers.arxiv_2409_11109.inscribed_angle_eq_half_central_of_le_pi`,
  `Papers.arxiv_2409_11109.inscribed_angle_eq_of_major_arc`,
  `Papers.arxiv_2409_11109.geometricCoupling_eq_circlePatternCoupling_of_major_arc`,
  `Papers.arxiv_2409_11109.inscribed_angle_eq_half_reflex_central_of_pi_le`,
  `Papers.arxiv_2409_11109.inscribed_angle_eq_of_minor_arc`,
  `Papers.arxiv_2409_11109.geometricCoupling_eq_circlePatternCoupling_of_minor_arc`.
* Section I.B (`\label{fig:Thetagraph}`, lines 804–842, pancake coupling and half-tangent law):
  `Papers.arxiv_2409_11109.sum_tan_half_mul_eq_one`,
  `Papers.arxiv_2409_11109.sum_tan_half_triangle_angles_eq_one`,
  `Papers.arxiv_2409_11109.edgeGeometricCoupling_pancake`.
* Section I.C (`\label{fig:halfangletan}`, lines 1126–1162, half-angle tangent side-length law):
  `Papers.arxiv_2409_11109.tan_half_angle_sq_eq_side_lengths`,
  `Papers.arxiv_2409_11109.tan_half_angle_eq_sqrt_side_lengths`.
* Section III.B (`\label{fig:cloud2}`, lines 1960–1986, Regge action):
  `Papers.arxiv_2409_11109.reggeAction`.
* Section III.C (lines 2041–2043, $2^E$ dihedral-angle sign configurations and global sign flip):
  `Papers.arxiv_2409_11109.signedGeometricCoupling`,
  `Papers.arxiv_2409_11109.signedGeometricCoupling_def`,
  `Papers.arxiv_2409_11109.signedGeometricCoupling_true`,
  `Papers.arxiv_2409_11109.signedGeometricCoupling_false`,
  `Papers.arxiv_2409_11109.signedGeometricCoupling_not`,
  `Papers.arxiv_2409_11109.edgeGeometricCoupling_eq_signedGeometricCoupling`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11109

open scoped EuclideanGeometry

/-! ### 1. Triangle half-angle tangent law and sum-of-half-tangents identity -/

private lemma not_collinear_perm_CAB {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ¬Collinear ℝ ({C, A, B} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hset : ({C, A, B} : Set (EuclideanSpace ℝ (Fin 3))) = {A, B, C} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [hset]

private lemma not_collinear_perm_BCA {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ¬Collinear ℝ ({B, C, A} : Set (EuclideanSpace ℝ (Fin 3))) :=
  not_collinear_perm_CAB (not_collinear_perm_CAB h)

/-- For three non-collinear points `A, B, C` in `ℝ³`, the interior angle `∠ B A C` at `A` is
strictly positive. -/
theorem angle_pos_of_not_collinear {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    0 < ∠ B A C := by
  rw [Set.insert_comm A B {C}] at h
  exact EuclideanGeometry.angle_pos_of_not_collinear h

/-- For three non-collinear points `A, B, C` in `ℝ³`, the interior angle `∠ B A C` at `A` is
strictly less than `π`. -/
theorem angle_lt_pi_of_not_collinear {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∠ B A C < Real.pi := by
  rw [Set.insert_comm A B {C}] at h
  exact EuclideanGeometry.angle_lt_pi_of_not_collinear h

/-- For three non-collinear points `A, B, C` in `ℝ³`, the half-angle tangent `tan (∠ B A C / 2)` is
strictly positive. -/
theorem tan_half_angle_pos_of_not_collinear {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    0 < Real.tan (∠ B A C / 2) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos (angle_pos_of_not_collinear h))
    (by linarith [angle_lt_pi_of_not_collinear h])

/-- Squared half-angle tangent formula for a non-collinear triangle `ABC` in terms of its three
side lengths `dist A B`, `dist A C`, and `dist B C`. -/
theorem tan_half_angle_sq_eq_side_lengths {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Real.tan (∠ B A C / 2) ^ 2 =
      (dist B C ^ 2 - (dist A B - dist A C) ^ 2) /
        ((dist A B + dist A C) ^ 2 - dist B C ^ 2) := by
  have hAB : A ≠ B := fun hEq ↦ h (by subst hEq; simpa using collinear_pair ℝ A C)
  have hAC : A ≠ C := fun hEq ↦
    not_collinear_perm_CAB h (by subst hEq; simpa using collinear_pair ℝ A B)
  have hdAB : 0 < dist A B := dist_pos.mpr hAB
  have hdAC : 0 < dist A C := dist_pos.mpr hAC
  have hlaw : dist B C ^ 2 =
      dist A B ^ 2 + dist A C ^ 2 - 2 * dist A B * dist A C * Real.cos (∠ B A C) := by
    have hlc := EuclideanGeometry.law_cos B A C
    rw [dist_comm B A, dist_comm C A] at hlc
    linarith [sq (dist B C), sq (dist A B), sq (dist A C)]
  have hcos2 : Real.cos (∠ B A C) = 2 * Real.cos (∠ B A C / 2) ^ 2 - 1 := by
    have hc := Real.cos_two_mul (∠ B A C / 2)
    rwa [mul_div_cancel₀ _ two_ne_zero] at hc
  have hnum : dist B C ^ 2 - (dist A B - dist A C) ^ 2 =
      4 * dist A B * dist A C * Real.sin (∠ B A C / 2) ^ 2 := by
    rw [hlaw, hcos2, Real.cos_sq']
    ring
  have hden : (dist A B + dist A C) ^ 2 - dist B C ^ 2 =
      4 * dist A B * dist A C * Real.cos (∠ B A C / 2) ^ 2 := by
    rw [hlaw, hcos2]
    ring
  rw [hnum, hden, Real.tan_eq_sin_div_cos, div_pow]
  have hc4 : 4 * dist A B * dist A C ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hc4]

/-- Positive square-root side-length formula for `tan (∠ B A C / 2)` in a non-collinear triangle
`ABC`. -/
theorem tan_half_angle_eq_sqrt_side_lengths {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Real.tan (∠ B A C / 2) =
      Real.sqrt ((dist B C ^ 2 - (dist A B - dist A C) ^ 2) /
        ((dist A B + dist A C) ^ 2 - dist B C ^ 2)) := by
  rw [← tan_half_angle_sq_eq_side_lengths h,
    Real.sqrt_sq (tan_half_angle_pos_of_not_collinear h).le]

/-- Factored Heron-type half-angle tangent squared formula matching Figure 9:
`tan²(∠ B A C / 2) = ((a + b - c)(a + c - b)) / ((b + c + a)(b + c - a))`,
where `a = dist B C`, `b = dist A B`, and `c = dist A C`. -/
theorem tan_half_angle_sq_eq_factored_side_lengths {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Real.tan (∠ B A C / 2) ^ 2 =
      ((dist B C + dist A B - dist A C) * (dist B C + dist A C - dist A B)) /
        ((dist A B + dist A C + dist B C) * (dist A B + dist A C - dist B C)) := by
  rw [tan_half_angle_sq_eq_side_lengths h]
  congr 1
  · ring
  · ring

/-- Algebraic law of half-tangents: when `φ₁ + φ₂ + φ₃ = π` and each `cos (φᵢ / 2)` is nonzero,
the elementary symmetric sum of products of `tan (φᵢ / 2)` equals `1`. -/
theorem sum_tan_half_mul_eq_one {φ₁ φ₂ φ₃ : ℝ} (hsum : φ₁ + φ₂ + φ₃ = Real.pi)
    (hc₁ : Real.cos (φ₁ / 2) ≠ 0) (hc₂ : Real.cos (φ₂ / 2) ≠ 0) (hc₃ : Real.cos (φ₃ / 2) ≠ 0) :
    Real.tan (φ₁ / 2) * Real.tan (φ₂ / 2) +
      Real.tan (φ₂ / 2) * Real.tan (φ₃ / 2) +
      Real.tan (φ₃ / 2) * Real.tan (φ₁ / 2) = 1 := by
  have hφ₃ : φ₃ / 2 = Real.pi / 2 - (φ₁ / 2 + φ₂ / 2) := by linarith
  have hsin₃ : Real.sin (φ₃ / 2) =
      Real.cos (φ₁ / 2) * Real.cos (φ₂ / 2) - Real.sin (φ₁ / 2) * Real.sin (φ₂ / 2) := by
    rw [hφ₃, Real.sin_pi_div_two_sub, Real.cos_add]
  have hcos₃ : Real.cos (φ₃ / 2) =
      Real.sin (φ₁ / 2) * Real.cos (φ₂ / 2) + Real.cos (φ₁ / 2) * Real.sin (φ₂ / 2) := by
    rw [hφ₃, Real.cos_pi_div_two_sub, Real.sin_add]
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp [hc₁, hc₂, hc₃]
  linear_combination Real.cos (φ₃ / 2) * hsin₃ - Real.sin (φ₃ / 2) * hcos₃

private lemma cos_half_angle_ne_zero {X Y Z : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Real.cos (∠ X Y Z / 2) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, EuclideanGeometry.angle_pos_of_not_collinear h],
      by linarith [EuclideanGeometry.angle_lt_pi_of_not_collinear h]⟩).ne'

/-- Geometric law of half-tangents for the three interior angles of a non-collinear triangle `ABC`
in `EuclideanSpace ℝ (Fin 3)`. -/
theorem sum_tan_half_triangle_angles_eq_one {A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    Real.tan (∠ C A B / 2) * Real.tan (∠ A B C / 2) +
      Real.tan (∠ A B C / 2) * Real.tan (∠ B C A / 2) +
      Real.tan (∠ B C A / 2) * Real.tan (∠ C A B / 2) = 1 := by
  have hBA : B ≠ A := by rintro rfl; exact h (by simpa using collinear_pair ℝ B C)
  have hsum : ∠ C A B + ∠ A B C + ∠ B C A = Real.pi := by
    linarith [EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hBA]
  exact sum_tan_half_mul_eq_one hsum (cos_half_angle_ne_zero (not_collinear_perm_CAB h))
    (cos_half_angle_ne_zero h) (cos_half_angle_ne_zero (not_collinear_perm_BCA h))

/-! ### 2. Regge action, geometric Ising couplings, and circle-pattern inscribed angles -/

/-- Discrete Regge action `∑ e, θ e * L e` weighting each edge length `L e` by its dihedral angle
`θ e`. -/
noncomputable def reggeAction {E : Type*} [Fintype E] (θ L : E → ℝ) : ℝ :=
  ∑ e : E, θ e * L e

/-- Definitional unfolding of `reggeAction`. -/
theorem reggeAction_def {E : Type*} [Fintype E] (θ L : E → ℝ) :
    reggeAction θ L = ∑ e : E, θ e * L e := by rfl

@[simp, grind =] theorem reggeAction_zero_left {E : Type*} [Fintype E] (L : E → ℝ) :
    reggeAction 0 L = 0 := by simp [reggeAction_def]

@[simp, grind =] theorem reggeAction_zero_right {E : Type*} [Fintype E] (θ : E → ℝ) :
    reggeAction θ 0 = 0 := by simp [reggeAction_def]

/-- Geometric Ising coupling `exp(i θ / 2) * √(tan(φs / 2) * tan(φt / 2))` associated to a
dihedral angle `θ` and the two opposite triangle angles `φs`, `φt`. -/
noncomputable def geometricCoupling (θ φs φt : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
    (Real.sqrt (Real.tan (φs / 2) * Real.tan (φt / 2)) : ℂ)

/-- Definitional unfolding of `geometricCoupling`. -/
theorem geometricCoupling_def (θ φs φt : ℝ) :
    geometricCoupling θ φs φt =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Real.sqrt (Real.tan (φs / 2) * Real.tan (φt / 2)) : ℂ) := by rfl

/-- Symmetry of `geometricCoupling` in the two opposite planar angles `φs` and `φt`. -/
theorem geometricCoupling_swap_angles (θ φs φt : ℝ) :
    geometricCoupling θ φt φs = geometricCoupling θ φs φt := by
  rw [geometricCoupling_def, geometricCoupling_def, mul_comm (Real.tan (φt / 2))]

/-- Square of `geometricCoupling θ φs φt` when `0 ≤ tan (φs / 2) * tan (φt / 2)`. -/
theorem geometricCoupling_sq {θ φs φt : ℝ}
    (h : 0 ≤ Real.tan (φs / 2) * Real.tan (φt / 2)) :
    geometricCoupling θ φs φt ^ 2 =
      Complex.exp (Complex.I * (θ : ℂ)) *
        ((Real.tan (φs / 2) * Real.tan (φt / 2) : ℝ) : ℂ) := by
  rw [geometricCoupling_def, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
    Real.sq_sqrt h]
  congr 2
  push_cast
  ring

/-- Negating the dihedral angle `θ` conjugates `geometricCoupling θ φs φt`. -/
theorem geometricCoupling_neg_theta (θ φs φt : ℝ) :
    geometricCoupling (-θ) φs φt = star (geometricCoupling θ φs φt) := by
  rw [geometricCoupling_def, geometricCoupling_def, star_mul', RCLike.star_def,
    ← Complex.exp_conj, Complex.conj_ofReal]
  congr 2
  push_cast
  simp [neg_div, map_ofNat]

/-- Geometric Ising coupling `geometricCoupling (if ε then θ else -θ) φs φt` with an explicit
Boolean dihedral sign `ε : Bool` (`true` for `+θ`, `false` for `-θ`). -/
noncomputable def signedGeometricCoupling (ε : Bool) (θ φs φt : ℝ) : ℂ :=
  geometricCoupling (if ε then θ else -θ) φs φt

/-- Definitional unfolding of `signedGeometricCoupling`. -/
theorem signedGeometricCoupling_def (ε : Bool) (θ φs φt : ℝ) :
    signedGeometricCoupling ε θ φs φt =
      geometricCoupling (if ε then θ else -θ) φs φt := by rfl

/-- Positive dihedral sign (`ε = true`) gives `geometricCoupling θ φs φt`. -/
@[simp, grind =]
theorem signedGeometricCoupling_true (θ φs φt : ℝ) :
    signedGeometricCoupling true θ φs φt = geometricCoupling θ φs φt := by
  simp [signedGeometricCoupling_def]

/-- Negative dihedral sign (`ε = false`) gives `geometricCoupling (-θ) φs φt`. -/
@[simp, grind =]
theorem signedGeometricCoupling_false (θ φs φt : ℝ) :
    signedGeometricCoupling false θ φs φt = geometricCoupling (-θ) φs φt := by
  simp [signedGeometricCoupling_def]

/-- Flipping the Boolean dihedral sign `!ε` conjugates `signedGeometricCoupling ε θ φs φt`. -/
@[simp, grind =]
theorem signedGeometricCoupling_not (ε : Bool) (θ φs φt : ℝ) :
    signedGeometricCoupling (!ε) θ φs φt = star (signedGeometricCoupling ε θ φs φt) := by
  cases ε <;> simp [geometricCoupling_neg_theta]

/-- Symmetry of `signedGeometricCoupling` in the two opposite planar angles `φs` and `φt`. -/
theorem signedGeometricCoupling_swap_angles (ε : Bool) (θ φs φt : ℝ) :
    signedGeometricCoupling ε θ φt φs = signedGeometricCoupling ε θ φs φt := by
  rw [signedGeometricCoupling_def, signedGeometricCoupling_def, geometricCoupling_swap_angles]

/-- Geometric Ising coupling across the shared edge `AB` of two adjacent oriented triangles
`(A, B, C)` and `(B, A, D)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def edgeGeometricCoupling (A B C D : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  geometricCoupling (signedDihedralAngle A B C D) (∠ A C B) (∠ B D A)

/-- Definitional unfolding of `edgeGeometricCoupling`. -/
theorem edgeGeometricCoupling_def (A B C D : EuclideanSpace ℝ (Fin 3)) :
    edgeGeometricCoupling A B C D =
      geometricCoupling (signedDihedralAngle A B C D) (∠ A C B) (∠ B D A) := by rfl

/-- When a Boolean sign `ε` records the convexity condition `0 ≤ dihedralTripleProduct A B C D`,
`edgeGeometricCoupling A B C D` equals `signedGeometricCoupling` at `unsignedDihedralAngle A B C D`.
-/
theorem edgeGeometricCoupling_eq_signedGeometricCoupling
    {A B C D : EuclideanSpace ℝ (Fin 3)} {ε : Bool}
    (hε : ε = true ↔ 0 ≤ dihedralTripleProduct A B C D) :
    edgeGeometricCoupling A B C D =
      signedGeometricCoupling ε (unsignedDihedralAngle A B C D) (∠ A C B) (∠ B D A) := by
  cases ε
  · simp only [Bool.false_eq_true, false_iff, not_le] at hε
    rw [signedGeometricCoupling_false, edgeGeometricCoupling_def, signedDihedralAngle_of_neg hε]
  · simp only [true_iff] at hε
    rw [signedGeometricCoupling_true, edgeGeometricCoupling_def,
      signedDihedralAngle_of_nonneg hε]

/-- `edgeGeometricCoupling` is invariant under reversing the orientation of the shared edge
`(A, B, C, D) ↦ (B, A, D, C)`. -/
theorem edgeGeometricCoupling_swap (A B C D : EuclideanSpace ℝ (Fin 3)) :
    edgeGeometricCoupling B A D C = edgeGeometricCoupling A B C D := by
  rw [edgeGeometricCoupling_def, signedDihedralAngle_swap, geometricCoupling_swap_angles,
    edgeGeometricCoupling_def]

/-- Squared edge geometric coupling for two non-collinear adjacent triangles `(A, B, C)` and
`(B, A, D)`. -/
theorem edgeGeometricCoupling_sq {A B C D : EuclideanSpace ℝ (Fin 3)}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3))))
    (hBAD : ¬Collinear ℝ ({B, A, D} : Set (EuclideanSpace ℝ (Fin 3)))) :
    edgeGeometricCoupling A B C D ^ 2 =
      Complex.exp (Complex.I * (signedDihedralAngle A B C D : ℂ)) *
        ((Real.tan (∠ A C B / 2) * Real.tan (∠ B D A / 2) : ℝ) : ℂ) := by
  rw [edgeGeometricCoupling_def]
  exact geometricCoupling_sq (mul_nonneg
    (tan_half_angle_pos_of_not_collinear (not_collinear_perm_CAB hABC)).le
    (tan_half_angle_pos_of_not_collinear (not_collinear_perm_CAB hBAD)).le)

/-- On a non-collinear triangular pancake (`D = C`), the geometric coupling reduces to
`i * tan (∠ A C B / 2)`. -/
theorem edgeGeometricCoupling_pancake {A B C : EuclideanSpace ℝ (Fin 3)}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3)))) :
    edgeGeometricCoupling A B C C = Complex.I * (Real.tan (∠ A C B / 2) : ℂ) := by
  have htan : 0 ≤ Real.tan (∠ A C B / 2) :=
    (tan_half_angle_pos_of_not_collinear (not_collinear_perm_CAB hABC)).le
  rw [edgeGeometricCoupling_def, signedDihedralAngle_pancake (triangleNormal_ne_zero_iff.mpr hABC),
    EuclideanGeometry.angle_comm B C A, geometricCoupling_def, Real.sqrt_mul_self htan]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  rw [hexp]

/-- Circle-pattern Ising coupling `exp(i θ / 2) * √(tan(ψs / 4) * tan(ψt / 4))` expressed in terms
of the central angles `ψs`, `ψt` of the circumscribed circles of two adjacent cyclic polygons. -/
noncomputable def circlePatternCoupling (θ ψs ψt : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
    (Real.sqrt (Real.tan (ψs / 4) * Real.tan (ψt / 4)) : ℂ)

/-- Definitional unfolding of `circlePatternCoupling`. -/
theorem circlePatternCoupling_def (θ ψs ψt : ℝ) :
    circlePatternCoupling θ ψs ψt =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Real.sqrt (Real.tan (ψs / 4) * Real.tan (ψt / 4)) : ℂ) := by rfl

/-- When the opposite inscribed angles satisfy `φs = ψs / 2` and `φt = ψt / 2`, `geometricCoupling`
coincides with `circlePatternCoupling`. -/
theorem geometricCoupling_eq_circlePatternCoupling {θ φs φt ψs ψt : ℝ}
    (hφs : φs = ψs / 2) (hφt : φt = ψt / 2) :
    geometricCoupling θ φs φt = circlePatternCoupling θ ψs ψt := by
  subst hφs hφt
  rw [geometricCoupling_def, circlePatternCoupling_def]
  congr 2
  ring_nf

section CirclePatternInscribedAngles

variable (V : Type*) {Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt]
  [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)]

/-- For a vertex `P` on the major arc of a planar circle `s` (`2 * ∠ A P B ≤ π`), the inscribed
angle `∠ A P B` equals half the central angle `∠ A s.center B`. -/
theorem inscribed_angle_eq_half_central_of_le_pi {s : EuclideanGeometry.Sphere Pt} {A B P : Pt}
    (hA : A ∈ s) (hP : P ∈ s) (hB : B ∈ s) (hPA : P ≠ A) (hPB : P ≠ B)
    (harc : 2 * ∠ A P B ≤ Real.pi) :
    ∠ A P B = ∠ A s.center B / 2 := by
  have h := s.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi hA hP hB hPA hPB harc
  linarith

/-- Triangulation independence on the major arc: any two vertices `P, Q ∈ s` subtending acute or
right inscribed angles (`2 * ∠ ≤ π`) over chord `AB` determine equal opposite triangle angles. -/
theorem inscribed_angle_eq_of_major_arc {s : EuclideanGeometry.Sphere Pt} {A B P Q : Pt}
    (hA : A ∈ s) (hB : B ∈ s) (hP : P ∈ s) (hQ : Q ∈ s)
    (hPA : P ≠ A) (hPB : P ≠ B) (hQA : Q ≠ A) (hQB : Q ≠ B)
    (hP_arc : 2 * ∠ A P B ≤ Real.pi) (hQ_arc : 2 * ∠ A Q B ≤ Real.pi) :
    ∠ A P B = ∠ A Q B := by
  rw [inscribed_angle_eq_half_central_of_le_pi V hA hP hB hPA hPB hP_arc,
    inscribed_angle_eq_half_central_of_le_pi V hA hQ hB hQA hQB hQ_arc]

/-- For a vertex `P` on the minor arc of a planar circle `s` (`π ≤ 2 * ∠ A P B`), the inscribed
angle `∠ A P B` equals half the reflex central angle `2 * π - ∠ A s.center B`. -/
theorem inscribed_angle_eq_half_reflex_central_of_pi_le {s : EuclideanGeometry.Sphere Pt}
    {A B P : Pt} (hA : A ∈ s) (hP : P ∈ s) (hB : B ∈ s) (hPA : P ≠ A) (hPB : P ≠ B)
    (harc : Real.pi ≤ 2 * ∠ A P B) :
    ∠ A P B = (2 * Real.pi - ∠ A s.center B) / 2 := by
  have h := s.angle_center_eq_two_pi_sub_two_mul_angle_of_pi_le_two_mul_angle hA hP hB hPA hPB harc
  linarith

/-- Triangulation independence on the minor arc: any two vertices `P, Q ∈ s` subtending obtuse or
right inscribed angles (`π ≤ 2 * ∠`) over chord `AB` determine equal opposite triangle angles. -/
theorem inscribed_angle_eq_of_minor_arc {s : EuclideanGeometry.Sphere Pt} {A B P Q : Pt}
    (hA : A ∈ s) (hB : B ∈ s) (hP : P ∈ s) (hQ : Q ∈ s)
    (hPA : P ≠ A) (hPB : P ≠ B) (hQA : Q ≠ A) (hQB : Q ≠ B)
    (hP_arc : Real.pi ≤ 2 * ∠ A P B) (hQ_arc : Real.pi ≤ 2 * ∠ A Q B) :
    ∠ A P B = ∠ A Q B := by
  rw [inscribed_angle_eq_half_reflex_central_of_pi_le V hA hP hB hPA hPB hP_arc,
    inscribed_angle_eq_half_reflex_central_of_pi_le V hA hQ hB hQA hQB hQ_arc]

end CirclePatternInscribedAngles

/-- Circle-pattern equivalence on major arcs: when the opposite triangulation vertices `P₁ ∈ s₁`
and `P₂ ∈ s₂` lie on the major arcs over the shared edge, `geometricCoupling` equals
`circlePatternCoupling` evaluated at the central angles `∠ A₁ s₁.center B₁` and
`∠ A₂ s₂.center B₂`. -/
theorem geometricCoupling_eq_circlePatternCoupling_of_major_arc
    (V₁ V₂ : Type*) {Pt₁ Pt₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [MetricSpace Pt₁] [NormedAddTorsor V₁ Pt₁]
    [Fact (Module.finrank ℝ V₁ = 2)]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace Pt₂] [NormedAddTorsor V₂ Pt₂]
    [Fact (Module.finrank ℝ V₂ = 2)]
    (θ : ℝ) {s₁ : EuclideanGeometry.Sphere Pt₁} {s₂ : EuclideanGeometry.Sphere Pt₂}
    {A₁ B₁ P₁ : Pt₁} {A₂ B₂ P₂ : Pt₂}
    (hA₁ : A₁ ∈ s₁) (hP₁ : P₁ ∈ s₁) (hB₁ : B₁ ∈ s₁) (hP₁A₁ : P₁ ≠ A₁) (hP₁B₁ : P₁ ≠ B₁)
    (harc₁ : 2 * ∠ A₁ P₁ B₁ ≤ Real.pi)
    (hA₂ : A₂ ∈ s₂) (hP₂ : P₂ ∈ s₂) (hB₂ : B₂ ∈ s₂) (hP₂A₂ : P₂ ≠ A₂) (hP₂B₂ : P₂ ≠ B₂)
    (harc₂ : 2 * ∠ A₂ P₂ B₂ ≤ Real.pi) :
    geometricCoupling θ (∠ A₁ P₁ B₁) (∠ A₂ P₂ B₂) =
      circlePatternCoupling θ (∠ A₁ s₁.center B₁) (∠ A₂ s₂.center B₂) :=
  geometricCoupling_eq_circlePatternCoupling
    (inscribed_angle_eq_half_central_of_le_pi V₁ hA₁ hP₁ hB₁ hP₁A₁ hP₁B₁ harc₁)
    (inscribed_angle_eq_half_central_of_le_pi V₂ hA₂ hP₂ hB₂ hP₂A₂ hP₂B₂ harc₂)

/-- Circle-pattern equivalence on minor arcs: when the opposite triangulation vertices `P₁ ∈ s₁`
and `P₂ ∈ s₂` lie on the minor arcs over the shared edge, `geometricCoupling` equals
`circlePatternCoupling` evaluated at the reflex central angles `2 * π - ∠ A₁ s₁.center B₁` and
`2 * π - ∠ A₂ s₂.center B₂`. -/
theorem geometricCoupling_eq_circlePatternCoupling_of_minor_arc
    (V₁ V₂ : Type*) {Pt₁ Pt₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [MetricSpace Pt₁] [NormedAddTorsor V₁ Pt₁]
    [Fact (Module.finrank ℝ V₁ = 2)]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace Pt₂] [NormedAddTorsor V₂ Pt₂]
    [Fact (Module.finrank ℝ V₂ = 2)]
    (θ : ℝ) {s₁ : EuclideanGeometry.Sphere Pt₁} {s₂ : EuclideanGeometry.Sphere Pt₂}
    {A₁ B₁ P₁ : Pt₁} {A₂ B₂ P₂ : Pt₂}
    (hA₁ : A₁ ∈ s₁) (hP₁ : P₁ ∈ s₁) (hB₁ : B₁ ∈ s₁) (hP₁A₁ : P₁ ≠ A₁) (hP₁B₁ : P₁ ≠ B₁)
    (harc₁ : Real.pi ≤ 2 * ∠ A₁ P₁ B₁)
    (hA₂ : A₂ ∈ s₂) (hP₂ : P₂ ∈ s₂) (hB₂ : B₂ ∈ s₂) (hP₂A₂ : P₂ ≠ A₂) (hP₂B₂ : P₂ ≠ B₂)
    (harc₂ : Real.pi ≤ 2 * ∠ A₂ P₂ B₂) :
    geometricCoupling θ (∠ A₁ P₁ B₁) (∠ A₂ P₂ B₂) =
      circlePatternCoupling θ (2 * Real.pi - ∠ A₁ s₁.center B₁)
        (2 * Real.pi - ∠ A₂ s₂.center B₂) :=
  geometricCoupling_eq_circlePatternCoupling
    (inscribed_angle_eq_half_reflex_central_of_pi_le V₁ hA₁ hP₁ hB₁ hP₁A₁ hP₁B₁ harc₁)
    (inscribed_angle_eq_half_reflex_central_of_pi_le V₂ hA₂ hP₂ hB₂ hP₂A₂ hP₂B₂ harc₂)

end Papers.arxiv_2409_11109
