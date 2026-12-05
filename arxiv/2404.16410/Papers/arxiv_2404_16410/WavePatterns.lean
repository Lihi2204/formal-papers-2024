module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samson Worku, Pratik Mullick, "Detecting
   self-organising patterns in crowd motion: Effect of optimisation algorithms",
   arXiv:2404.16410, https://arxiv.org/abs/2404.16410. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Planar Stripe Geometry and Wave Pattern Kernels

This module formalizes the planar stripe geometry, rotated stripe coordinate transformation,
two-dimensional sinusoidal wave kernel, and two-dimensional square-wave kernel used in pattern
matching for crossing pedestrian flows, under standard Lean axioms.

## Main declarations

- `degToRad`: Degree-to-radian conversion `d * π / 180` for crossing angles and stripe
  orientations (such as the bisector-normal orientation `90°`).
- `stripeTangent`, `stripeNormal`: Orthonormal unit tangent `(cos γ, sin γ)` and unit normal
  `(sin γ, -cos γ)` vectors along and perpendicular to stripes at angle `γ`.
- `rotatedStripeCoord`: Signed normal coordinate `X(x, y) = x sin γ - y cos γ = ⟪p, n_γ⟫`
  measuring displacement perpendicular to stripes at angle `γ`.
- `rotate2D`: Planar Euclidean rotation `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`
  and equivariance of `rotatedStripeCoord`, `sinusoidWave`, and `squareWave`.
- `sinusoidWave`: Two-dimensional sinusoidal wave `f(p; γ, λ, ψ) = sin(2π X(p) / λ + ψ)`,
  range bounds, periodicity along `stripeNormal`, invariance along `stripeTangent`, continuity,
  crest/trough characterizations, and minimum crest separation `|λ|`.
- `squareWave`: Two-dimensional square wave `f'(p; γ, λ, ψ) = sgn(f(p; γ, λ, ψ))`,
  trichotomy in `{-1, 0, 1}`, open-stripe interval characterizations for positive `λ`, and
  pointwise comparison theorems showing `f' ≥ f` on non-negative stripes and `-f' ≥ -f` on
  non-positive stripes (with strict improvement away from crests, troughs, and nodal lines).

## Source correspondence

Formalizes the geometric and analytic wave-kernel foundations from Sections 1 (Introduction),
2.2 (Pattern-matching technique: Equations (1) and (2)), and 2.3 (Pattern-Matching Technique 2.0:
Equation (4)) of Samson Worku and Pratik Mullick, "Detecting self-organising patterns in crowd
motion: Effect of optimisation algorithms" (`arXiv:2404.16410`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_16410

open Real InnerProductSpace

/-! ## Degree-to-Radian Conversion -/

/-- Convert an angle from degrees to radians via `d ↦ d * π / 180`. -/
noncomputable def degToRad (d : ℝ) : ℝ := d * π / 180

/-- Definitional unfolding of `degToRad`. -/
theorem degToRad_def (d : ℝ) : degToRad d = d * π / 180 := rfl

@[simp]
theorem degToRad_zero : degToRad 0 = 0 := by simp [degToRad]

@[simp]
theorem degToRad_thirty : degToRad 30 = π / 6 := by rw [degToRad]; ring

@[simp]
theorem degToRad_sixty : degToRad 60 = π / 3 := by rw [degToRad]; ring

@[simp]
theorem degToRad_ninety : degToRad 90 = π / 2 := by rw [degToRad]; ring

@[simp]
theorem degToRad_one_twenty : degToRad 120 = 2 * π / 3 := by rw [degToRad]; ring

@[simp]
theorem degToRad_one_fifty : degToRad 150 = 5 * π / 6 := by rw [degToRad]; ring

@[simp]
theorem degToRad_one_eighty : degToRad 180 = π := by rw [degToRad]; ring

/-- Positive degree angles convert to positive radian angles. -/
theorem degToRad_pos {d : ℝ} (hd : 0 < d) : 0 < degToRad d := by
  rw [degToRad]; positivity

/-- Non-negative degree angles convert to non-negative radian angles. -/
theorem degToRad_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ degToRad d := by
  rw [degToRad]; positivity

/-- Negative degree angles convert to negative radian angles. -/
theorem degToRad_neg {d : ℝ} (hd : d < 0) : degToRad d < 0 := by
  rw [degToRad]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd pi_pos) (by norm_num)

/-- Degree-to-radian conversion strictly preserves order. -/
theorem degToRad_lt_degToRad {d₁ d₂ : ℝ} : degToRad d₁ < degToRad d₂ ↔ d₁ < d₂ := by
  rw [degToRad, degToRad, div_lt_div_iff_of_pos_right (by norm_num), mul_lt_mul_iff_left₀ pi_pos]

/-- Degree-to-radian conversion preserves non-strict order. -/
theorem degToRad_le_degToRad {d₁ d₂ : ℝ} : degToRad d₁ ≤ degToRad d₂ ↔ d₁ ≤ d₂ := by
  rw [degToRad, degToRad, div_le_div_iff_of_pos_right (by norm_num), mul_le_mul_iff_left₀ pi_pos]

/-- Additivity of degree-to-radian conversion. -/
theorem degToRad_add (d₁ d₂ : ℝ) : degToRad (d₁ + d₂) = degToRad d₁ + degToRad d₂ := by
  rw [degToRad, degToRad, degToRad]; ring

/-- Subtractivity of degree-to-radian conversion. -/
theorem degToRad_sub (d₁ d₂ : ℝ) : degToRad (d₁ - d₂) = degToRad d₁ - degToRad d₂ := by
  rw [degToRad, degToRad, degToRad]; ring

/-! ## Planar Stripe Tangent and Normal Vectors -/

/-- Unit tangent vector `(cos γ, sin γ)` along stripes oriented at angle `γ` to the `x`-axis. -/
noncomputable def stripeTangent (γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[cos γ, sin γ]

/-- Unit normal vector `(sin γ, -cos γ)` perpendicular to stripes at angle `γ`. -/
noncomputable def stripeNormal (γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[sin γ, -cos γ]

/-- Definitional unfolding of `stripeTangent`. -/
theorem stripeTangent_def (γ : ℝ) : stripeTangent γ = !₂[cos γ, sin γ] := rfl

/-- Definitional unfolding of `stripeNormal`. -/
theorem stripeNormal_def (γ : ℝ) : stripeNormal γ = !₂[sin γ, -cos γ] := rfl

@[simp, grind =]
theorem stripeTangent_apply (γ : ℝ) (i : Fin 2) :
    stripeTangent γ i = ![cos γ, sin γ] i := rfl

@[simp, grind =]
theorem stripeNormal_apply (γ : ℝ) (i : Fin 2) :
    stripeNormal γ i = ![sin γ, -cos γ] i := rfl

/-- The squared Euclidean norm of `stripeTangent γ` is `1`. -/
theorem norm_sq_stripeTangent (γ : ℝ) : ‖stripeTangent γ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [stripeTangent_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact cos_sq_add_sin_sq γ

/-- `stripeTangent γ` is a unit vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_stripeTangent (γ : ℝ) : ‖stripeTangent γ‖ = 1 := by
  nlinarith [norm_nonneg (stripeTangent γ), norm_sq_stripeTangent γ]

/-- `stripeTangent γ` is never zero. -/
theorem stripeTangent_ne_zero (γ : ℝ) : stripeTangent γ ≠ 0 := by
  intro h
  have h1 := norm_stripeTangent γ
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- The squared Euclidean norm of `stripeNormal γ` is `1`. -/
theorem norm_sq_stripeNormal (γ : ℝ) : ‖stripeNormal γ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [stripeNormal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_sq]
  exact sin_sq_add_cos_sq γ

/-- `stripeNormal γ` is a unit vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_stripeNormal (γ : ℝ) : ‖stripeNormal γ‖ = 1 := by
  nlinarith [norm_nonneg (stripeNormal γ), norm_sq_stripeNormal γ]

/-- `stripeNormal γ` is never zero. -/
theorem stripeNormal_ne_zero (γ : ℝ) : stripeNormal γ ≠ 0 := by
  intro h
  have h1 := norm_stripeNormal γ
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- The stripe tangent and normal vectors are orthogonal. -/
theorem inner_stripeTangent_stripeNormal (γ : ℝ) :
    ⟪stripeTangent γ, stripeNormal γ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [stripeTangent_apply, stripeNormal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
  ring

/-- The stripe normal and tangent vectors are orthogonal. -/
theorem inner_stripeNormal_stripeTangent (γ : ℝ) :
    ⟪stripeNormal γ, stripeTangent γ⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_stripeTangent_stripeNormal γ

/-- `(stripeTangent γ, stripeNormal γ)` forms an orthonormal pair in `EuclideanSpace ℝ (Fin 2)`. -/
theorem orthonormal_stripeFrame (γ : ℝ) :
    Orthonormal ℝ ![stripeTangent γ, stripeNormal γ] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [norm_sq_stripeTangent]
  · simp [inner_stripeTangent_stripeNormal]
  · simp [inner_stripeNormal_stripeTangent]
  · simp [norm_sq_stripeNormal]

/-- At the bisector-normal angle `π / 2`, the stripe tangent aligns with the `y`-axis. -/
theorem stripeTangent_pi_div_two : stripeTangent (π / 2) = !₂[0, 1] := by
  ext i; fin_cases i <;> simp

/-- At the bisector-normal angle `π / 2`, the stripe normal aligns with the `x`-axis bisector. -/
theorem stripeNormal_pi_div_two : stripeNormal (π / 2) = !₂[1, 0] := by
  ext i; fin_cases i <;> simp

/-- Shifting the orientation angle by `π` reverses the stripe tangent vector. -/
theorem stripeTangent_add_pi (γ : ℝ) : stripeTangent (γ + π) = -stripeTangent γ := by
  ext i; fin_cases i <;> simp [cos_add_pi, sin_add_pi]

/-- Shifting the orientation angle by `π` reverses the stripe normal vector. -/
theorem stripeNormal_add_pi (γ : ℝ) : stripeNormal (γ + π) = -stripeNormal γ := by
  ext i; fin_cases i <;> simp [cos_add_pi, sin_add_pi]

/-! ## Rotated Stripe Coordinate -/

/-- Rotated stripe coordinate `X(p) = p₀ sin γ - p₁ cos γ` measuring displacement normal to
stripes at angle `γ`. -/
noncomputable def rotatedStripeCoord (γ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * sin γ - p 1 * cos γ

/-- Definitional unfolding of `rotatedStripeCoord`. -/
theorem rotatedStripeCoord_def (γ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord γ p = p 0 * sin γ - p 1 * cos γ := rfl

@[simp, grind =]
theorem rotatedStripeCoord_apply (γ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord γ p = p 0 * sin γ - p 1 * cos γ := rfl

/-- The rotated stripe coordinate equals the Euclidean inner product with `stripeNormal γ`. -/
theorem inner_stripeNormal_eq_rotatedStripeCoord (γ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, stripeNormal γ⟫_ℝ = rotatedStripeCoord γ p := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [stripeNormal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, rotatedStripeCoord_apply]
  ring

/-- Symmetric inner product identity `⟪stripeNormal γ, p⟫_ℝ = rotatedStripeCoord γ p`. -/
theorem inner_left_stripeNormal_eq_rotatedStripeCoord (γ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪stripeNormal γ, p⟫_ℝ = rotatedStripeCoord γ p := by
  rw [real_inner_comm]
  exact inner_stripeNormal_eq_rotatedStripeCoord γ p

/-- Inner product with the stripe tangent vector `stripeTangent γ`. -/
theorem inner_stripeTangent_eq (γ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, stripeTangent γ⟫_ℝ = p 0 * cos γ + p 1 * sin γ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [stripeTangent_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
  ring

/-- At `γ = π / 2` (stripes perpendicular to the `x`-axis bisector), `rotatedStripeCoord`
reduces to the `x`-coordinate `p 0`. -/
theorem rotatedStripeCoord_bisectorNormal (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord (π / 2) p = p 0 := by
  simp [rotatedStripeCoord]

/-- At `γ = degToRad 90`, `rotatedStripeCoord` reduces to the `x`-coordinate `p 0`. -/
theorem rotatedStripeCoord_bisectorNormal_deg (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord (degToRad 90) p = p 0 := by
  simp [rotatedStripeCoord]

/-- At `γ = 0` (stripes parallel to the `x`-axis), `rotatedStripeCoord` equals `-p 1`. -/
theorem rotatedStripeCoord_zero_angle (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord 0 p = -p 1 := by
  simp [rotatedStripeCoord]

/-- At `γ = π`, `rotatedStripeCoord` equals `p 1`. -/
theorem rotatedStripeCoord_pi_angle (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord π p = p 1 := by
  simp [rotatedStripeCoord]

/-- The rotated stripe coordinate vanishes at the origin. -/
theorem rotatedStripeCoord_zero_point (γ : ℝ) : rotatedStripeCoord γ 0 = 0 := by
  simp [rotatedStripeCoord]

/-- Additivity of `rotatedStripeCoord` in the planar position. -/
theorem rotatedStripeCoord_add (γ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord γ (p + q) = rotatedStripeCoord γ p + rotatedStripeCoord γ q := by
  simp only [rotatedStripeCoord_apply, PiLp.add_apply]; ring

/-- Subtractivity of `rotatedStripeCoord` in the planar position. -/
theorem rotatedStripeCoord_sub (γ : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord γ (p - q) = rotatedStripeCoord γ p - rotatedStripeCoord γ q := by
  simp only [rotatedStripeCoord_apply, PiLp.sub_apply]; ring

/-- Negation of `rotatedStripeCoord` under point reflection. -/
theorem rotatedStripeCoord_neg (γ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord γ (-p) = -rotatedStripeCoord γ p := by
  simp only [rotatedStripeCoord_apply, PiLp.neg_apply]; ring

/-- Homogeneity of `rotatedStripeCoord` under scalar dilation. -/
theorem rotatedStripeCoord_smul (γ c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord γ (c • p) = c * rotatedStripeCoord γ p := by
  simp only [rotatedStripeCoord_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The rotated stripe coordinate vanishes along `stripeTangent γ`. -/
theorem rotatedStripeCoord_stripeTangent (γ : ℝ) :
    rotatedStripeCoord γ (stripeTangent γ) = 0 := by
  simp only [rotatedStripeCoord_apply, stripeTangent_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The rotated stripe coordinate equals `1` on `stripeNormal γ`. -/
theorem rotatedStripeCoord_stripeNormal (γ : ℝ) :
    rotatedStripeCoord γ (stripeNormal γ) = 1 := by
  simp only [rotatedStripeCoord_apply, stripeNormal_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination sin_sq_add_cos_sq γ

/-- Translating along `stripeTangent γ` leaves `rotatedStripeCoord γ` invariant. -/
theorem rotatedStripeCoord_add_smul_stripeTangent (γ t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord γ (p + t • stripeTangent γ) = rotatedStripeCoord γ p := by
  rw [rotatedStripeCoord_add, rotatedStripeCoord_smul, rotatedStripeCoord_stripeTangent, mul_zero,
    add_zero]

/-- Translating by `s • stripeNormal γ` shifts `rotatedStripeCoord γ` by `s`. -/
theorem rotatedStripeCoord_add_smul_stripeNormal (γ s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord γ (p + s • stripeNormal γ) = rotatedStripeCoord γ p + s := by
  rw [rotatedStripeCoord_add, rotatedStripeCoord_smul, rotatedStripeCoord_stripeNormal, mul_one]

/-- Increasing the orientation angle by `π` negates `rotatedStripeCoord`. -/
theorem rotatedStripeCoord_add_pi (γ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord (γ + π) p = -rotatedStripeCoord γ p := by
  simp only [rotatedStripeCoord_apply, sin_add_pi, cos_add_pi]; ring

/-- Increasing the orientation angle by `2π` preserves `rotatedStripeCoord`. -/
theorem rotatedStripeCoord_add_two_pi (γ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord (γ + 2 * π) p = rotatedStripeCoord γ p := by
  simp only [rotatedStripeCoord_apply, sin_add_two_pi, cos_add_two_pi]

/-- `rotatedStripeCoord γ` is continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_rotatedStripeCoord (γ : ℝ) : Continuous (rotatedStripeCoord γ) := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := PiLp.continuous_apply 2 _ 1
  exact (h0.mul continuous_const).sub (h1.mul continuous_const)

/-! ## Planar Euclidean Rotation -/

/-- Planar counterclockwise Euclidean rotation by angle `θ` as a linear isometric equivalence
`EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rotate2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p 0 * cos θ - p 1 * sin θ, p 0 * sin θ + p 1 * cos θ]
  invFun p := !₂[p 0 * cos (-θ) - p 1 * sin (-θ), p 0 * sin (-θ) + p 1 * cos (-θ)]
  left_inv p := by
    ext i
    fin_cases i
    · change (p 0 * cos θ - p 1 * sin θ) * cos (-θ) -
        (p 0 * sin θ + p 1 * cos θ) * sin (-θ) = p 0
      rw [cos_neg, sin_neg]
      linear_combination p 0 * cos_sq_add_sin_sq θ
    · change (p 0 * cos θ - p 1 * sin θ) * sin (-θ) +
        (p 0 * sin θ + p 1 * cos θ) * cos (-θ) = p 1
      rw [cos_neg, sin_neg]
      linear_combination p 1 * cos_sq_add_sin_sq θ
  right_inv p := by
    ext i
    fin_cases i
    · change (p 0 * cos (-θ) - p 1 * sin (-θ)) * cos θ -
        (p 0 * sin (-θ) + p 1 * cos (-θ)) * sin θ = p 0
      rw [cos_neg, sin_neg]
      linear_combination p 0 * cos_sq_add_sin_sq θ
    · change (p 0 * cos (-θ) - p 1 * sin (-θ)) * sin θ +
        (p 0 * sin (-θ) + p 1 * cos (-θ)) * cos θ = p 1
      rw [cos_neg, sin_neg]
      linear_combination p 1 * cos_sq_add_sin_sq θ
  map_add' p q := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i
    fin_cases i <;> simp <;> ring
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change (p 0 * cos θ - p 1 * sin θ) ^ 2 + (p 0 * sin θ + p 1 * cos θ) ^ 2 =
      p 0 ^ 2 + p 1 ^ 2
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * cos_sq_add_sin_sq θ

/-- Definitional coordinate formula for `rotate2D θ p`. -/
theorem rotate2D_def (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotate2D θ p = !₂[p 0 * cos θ - p 1 * sin θ, p 0 * sin θ + p 1 * cos θ] := rfl

/-- Coordinate formula for `rotate2D θ p`. -/
theorem rotate2D_apply (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotate2D θ p = !₂[p 0 * cos θ - p 1 * sin θ, p 0 * sin θ + p 1 * cos θ] := rfl

@[simp, grind =]
theorem rotate2D_coord (θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    rotate2D θ p i = ![p 0 * cos θ - p 1 * sin θ, p 0 * sin θ + p 1 * cos θ] i := rfl

/-- Rotation by `0` is the identity linear isometry. -/
@[simp]
theorem rotate2D_zero :
    rotate2D 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext p i
  fin_cases i <;> simp

/-- Pointwise identity for `rotate2D 0`. -/
theorem rotate2D_zero_apply (p : EuclideanSpace ℝ (Fin 2)) : rotate2D 0 p = p := by
  simp

/-- Composition law `rotate2D (θ₁ + θ₂) p = rotate2D θ₁ (rotate2D θ₂ p)`. -/
theorem rotate2D_add (θ₁ θ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotate2D (θ₁ + θ₂) p = rotate2D θ₁ (rotate2D θ₂ p) := by
  ext i
  fin_cases i
  · change rotate2D (θ₁ + θ₂) p 0 = rotate2D θ₁ (rotate2D θ₂ p) 0
    simp only [rotate2D_coord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, cos_add, sin_add]
    ring1
  · change rotate2D (θ₁ + θ₂) p 1 = rotate2D θ₁ (rotate2D θ₂ p) 1
    simp only [rotate2D_coord, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, cos_add, sin_add]
    ring1

/-- Transitivity law `(rotate2D θ₁).trans (rotate2D θ₂) = rotate2D (θ₁ + θ₂)`. -/
theorem rotate2D_trans (θ₁ θ₂ : ℝ) :
    (rotate2D θ₁).trans (rotate2D θ₂) = rotate2D (θ₁ + θ₂) := by
  ext p
  rw [LinearIsometryEquiv.trans_apply, ← rotate2D_add θ₂ θ₁ p, add_comm θ₂ θ₁]

/-- The inverse of `rotate2D θ` is `rotate2D (-θ)`. -/
@[simp]
theorem rotate2D_symm (θ : ℝ) : (rotate2D θ).symm = rotate2D (-θ) := by
  ext p i
  fin_cases i <;> rfl

/-- Rotating `stripeTangent γ` by `θ` yields `stripeTangent (γ + θ)`. -/
theorem rotate2D_stripeTangent (θ γ : ℝ) :
    rotate2D θ (stripeTangent γ) = stripeTangent (γ + θ) := by
  ext i
  fin_cases i
  · change rotate2D θ (stripeTangent γ) 0 = stripeTangent (γ + θ) 0
    simp only [rotate2D_coord, stripeTangent_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, cos_add, sin_add]
  · change rotate2D θ (stripeTangent γ) 1 = stripeTangent (γ + θ) 1
    simp only [rotate2D_coord, stripeTangent_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, cos_add, sin_add]
    ring1

/-- Rotating `stripeNormal γ` by `θ` yields `stripeNormal (γ + θ)`. -/
theorem rotate2D_stripeNormal (θ γ : ℝ) :
    rotate2D θ (stripeNormal γ) = stripeNormal (γ + θ) := by
  ext i
  fin_cases i
  · change rotate2D θ (stripeNormal γ) 0 = stripeNormal (γ + θ) 0
    simp only [rotate2D_coord, stripeNormal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sin_add, cos_add]
    ring1
  · change rotate2D θ (stripeNormal γ) 1 = stripeNormal (γ + θ) 1
    simp only [rotate2D_coord, stripeNormal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sin_add, cos_add]
    ring1

/-- Rotational equivariance of `rotatedStripeCoord`: rotating both the coordinate `p` and the
stripe angle `γ` by `θ` preserves `rotatedStripeCoord`. -/
theorem rotatedStripeCoord_rotate2D (γ θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord (γ + θ) (rotate2D θ p) = rotatedStripeCoord γ p := by
  rw [← inner_stripeNormal_eq_rotatedStripeCoord, ← rotate2D_stripeNormal θ γ,
    LinearIsometryEquiv.inner_map_map, inner_stripeNormal_eq_rotatedStripeCoord]

/-- Evaluating `rotatedStripeCoord γ` on a rotated point `rotate2D θ p` shifts the stripe angle
to `γ - θ`. -/
theorem rotatedStripeCoord_rotate2D_sub (γ θ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rotatedStripeCoord γ (rotate2D θ p) = rotatedStripeCoord (γ - θ) p := by
  have h := rotatedStripeCoord_rotate2D (γ - θ) θ p
  rwa [sub_add_cancel] at h

/-! ## Two-Dimensional Sinusoidal Wave Kernel -/

/-- Two-dimensional sinusoidal wave `f(p; γ, λ, ψ) = sin(2π X(p) / λ + ψ)` used to fit
periodic parallel stripes of orientation `γ`, wavelength `λ`, and phase `ψ`. -/
noncomputable def sinusoidWave (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sin (2 * π * rotatedStripeCoord γ p / lam + ψ)

/-- Definitional unfolding of `sinusoidWave`. -/
theorem sinusoidWave_def (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ p = sin (2 * π * rotatedStripeCoord γ p / lam + ψ) := rfl

@[simp, grind =]
theorem sinusoidWave_apply (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ p = sin (2 * π * rotatedStripeCoord γ p / lam + ψ) := rfl

/-- Global lower bound `-1 ≤ sinusoidWave γ lam ψ p`. -/
theorem neg_one_le_sinusoidWave (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    -1 ≤ sinusoidWave γ lam ψ p :=
  neg_one_le_sin _

/-- Global upper bound `sinusoidWave γ lam ψ p ≤ 1`. -/
theorem sinusoidWave_le_one (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ p ≤ 1 :=
  sin_le_one _

/-- Global absolute-value bound `|sinusoidWave γ lam ψ p| ≤ 1`. -/
theorem abs_sinusoidWave_le_one (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    |sinusoidWave γ lam ψ p| ≤ 1 :=
  abs_sin_le_one _

/-- Range membership `sinusoidWave γ lam ψ p ∈ Set.Icc (-1) 1`. -/
theorem sinusoidWave_mem_Icc (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ p ∈ Set.Icc (-1) 1 :=
  ⟨neg_one_le_sinusoidWave γ lam ψ p, sinusoidWave_le_one γ lam ψ p⟩

/-- Rotational invariance of `sinusoidWave` under simultaneous rotation of `p` and `γ`. -/
theorem sinusoidWave_rotate2D (γ θ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave (γ + θ) lam ψ (rotate2D θ p) = sinusoidWave γ lam ψ p := by
  simp only [sinusoidWave_apply, rotatedStripeCoord_rotate2D]

/-- Translation invariance of `sinusoidWave` along the stripe tangent `stripeTangent γ`. -/
theorem sinusoidWave_add_smul_stripeTangent (γ lam ψ t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ (p + t • stripeTangent γ) = sinusoidWave γ lam ψ p := by
  simp only [sinusoidWave_apply, rotatedStripeCoord_add_smul_stripeTangent]

/-- Spatial periodicity of `sinusoidWave` by wavelength `lam` along `stripeNormal γ`. -/
theorem sinusoidWave_periodic_stripeNormal (γ lam ψ : ℝ) (hlam : lam ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ (p + lam • stripeNormal γ) = sinusoidWave γ lam ψ p := by
  simp only [sinusoidWave_apply, rotatedStripeCoord_add_smul_stripeNormal]
  have harg : 2 * π * (rotatedStripeCoord γ p + lam) / lam + ψ =
      (2 * π * rotatedStripeCoord γ p / lam + ψ) + 2 * π := by
    field_simp; ring
  rw [harg, sin_add_two_pi]

/-- Integer-multiple spatial periodicity of `sinusoidWave` along `stripeNormal γ`. -/
theorem sinusoidWave_periodic_int_stripeNormal (γ lam ψ : ℝ) (hlam : lam ≠ 0) (k : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ (p + (k * lam) • stripeNormal γ) = sinusoidWave γ lam ψ p := by
  simp only [sinusoidWave_apply, rotatedStripeCoord_add_smul_stripeNormal]
  have harg : 2 * π * (rotatedStripeCoord γ p + k * lam) / lam + ψ =
      (2 * π * rotatedStripeCoord γ p / lam + ψ) + k * (2 * π) := by
    field_simp; ring
  rw [harg, sin_add_int_mul_two_pi]

/-- Half-wavelength antiperiodicity of `sinusoidWave` along `stripeNormal γ`. -/
theorem sinusoidWave_halfPeriod_stripeNormal (γ lam ψ : ℝ) (hlam : lam ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ (p + (lam / 2) • stripeNormal γ) = -sinusoidWave γ lam ψ p := by
  simp only [sinusoidWave_apply, rotatedStripeCoord_add_smul_stripeNormal]
  have harg : 2 * π * (rotatedStripeCoord γ p + lam / 2) / lam + ψ =
      (2 * π * rotatedStripeCoord γ p / lam + ψ) + π := by
    field_simp; ring
  rw [harg, sin_add_pi]

/-- Shifting the phase `ψ` by `π` negates `sinusoidWave`. -/
theorem sinusoidWave_add_pi_phase (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam (ψ + π) p = -sinusoidWave γ lam ψ p := by
  simp only [sinusoidWave_apply, ← add_assoc, sin_add_pi]

/-- Shifting the phase `ψ` by `2π` leaves `sinusoidWave` unchanged. -/
theorem sinusoidWave_add_two_pi_phase (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam (ψ + 2 * π) p = sinusoidWave γ lam ψ p := by
  simp only [sinusoidWave_apply, ← add_assoc, sin_add_two_pi]

/-- Continuity of `sinusoidWave γ lam ψ` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_sinusoidWave (γ lam ψ : ℝ) : Continuous (sinusoidWave γ lam ψ) := by
  refine continuous_sin.comp (((continuous_const.mul (continuous_rotatedStripeCoord γ)).div_const
    lam).add continuous_const)

private theorem coord_eq_crest_iff {X lam ψ : ℝ} (hlam : lam ≠ 0) (k : ℤ) :
    π / 2 + k * (2 * π) = 2 * π * X / lam + ψ ↔
      X = lam * (1 / 4 - ψ / (2 * π) + k) := by
  have hpi : (2 * π) ≠ 0 := by positivity
  constructor
  · intro h; field_simp [hlam, hpi] at h ⊢; linarith
  · intro h; rw [h]; field_simp [hlam, hpi]; ring

private theorem coord_eq_trough_iff {X lam ψ : ℝ} (hlam : lam ≠ 0) (k : ℤ) :
    -(π / 2) + k * (2 * π) = 2 * π * X / lam + ψ ↔
      X = lam * (-1 / 4 - ψ / (2 * π) + k) := by
  have hpi : (2 * π) ≠ 0 := by positivity
  constructor
  · intro h; field_simp [hlam, hpi] at h ⊢; linarith
  · intro h; rw [h]; field_simp [hlam, hpi]; ring

/-- Exact characterization of the crests `sinusoidWave γ lam ψ p = 1` for nonzero `lam`. -/
theorem sinusoidWave_eq_one_iff (γ lam ψ : ℝ) (hlam : lam ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ p = 1 ↔
      ∃ k : ℤ, rotatedStripeCoord γ p = lam * (1 / 4 - ψ / (2 * π) + k) := by
  rw [sinusoidWave_apply, Real.sin_eq_one_iff]
  exact exists_congr fun k => coord_eq_crest_iff hlam k

/-- Exact characterization of the troughs `sinusoidWave γ lam ψ p = -1` for nonzero `lam`. -/
theorem sinusoidWave_eq_neg_one_iff (γ lam ψ : ℝ) (hlam : lam ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ p = -1 ↔
      ∃ k : ℤ, rotatedStripeCoord γ p = lam * (-1 / 4 - ψ / (2 * π) + k) := by
  rw [sinusoidWave_apply, Real.sin_eq_neg_one_iff]
  exact exists_congr fun k => coord_eq_trough_iff hlam k

/-- Exact characterization of the nodal lines `sinusoidWave γ lam ψ p = 0` for nonzero `lam`. -/
theorem sinusoidWave_eq_zero_iff (γ lam ψ : ℝ) (hlam : lam ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    sinusoidWave γ lam ψ p = 0 ↔
      ∃ k : ℤ, rotatedStripeCoord γ p = lam * ((k : ℝ) / 2 - ψ / (2 * π)) := by
  rw [sinusoidWave_apply, Real.sin_eq_zero_iff]
  have hpi : (2 * π) ≠ 0 := by positivity
  refine exists_congr fun k => ?_
  constructor
  · intro h; field_simp [hlam, hpi] at h ⊢; linarith
  · intro h; rw [h]; field_simp [hlam, hpi]; ring

private theorem not_close_of_diff_eq_mul_int {d lam : ℝ} (hpos : 0 < |d|) (hlt : |d| < |lam|)
    (m : ℤ) (hdiff : d = lam * (m : ℝ)) : False := by
  have hm : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, mul_zero] at hdiff
    rw [hdiff, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have hge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  have hge_lam : |lam| ≤ |d| := by
    rw [hdiff, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg lam) hge1
  linarith

/-- Two distinct points whose normal stripe separation is strictly less than `|lam|` cannot both
lie on crests of `sinusoidWave γ lam ψ`. -/
theorem sinusoidWave_ne_one_of_close (γ lam ψ : ℝ) (hlam : lam ≠ 0)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < |rotatedStripeCoord γ p₁ - rotatedStripeCoord γ p₂|)
    (hlt : |rotatedStripeCoord γ p₁ - rotatedStripeCoord γ p₂| < |lam|) :
    ¬(sinusoidWave γ lam ψ p₁ = 1 ∧ sinusoidWave γ lam ψ p₂ = 1) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨k₁, hk₁⟩ := (sinusoidWave_eq_one_iff γ lam ψ hlam p₁).mp h₁
  obtain ⟨k₂, hk₂⟩ := (sinusoidWave_eq_one_iff γ lam ψ hlam p₂).mp h₂
  refine not_close_of_diff_eq_mul_int hpos hlt (k₁ - k₂) ?_
  rw [hk₁, hk₂]; push_cast; ring

/-- Two distinct points whose normal stripe separation is strictly less than `|lam|` cannot both
lie on troughs of `sinusoidWave γ lam ψ`. -/
theorem sinusoidWave_ne_neg_one_of_close (γ lam ψ : ℝ) (hlam : lam ≠ 0)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < |rotatedStripeCoord γ p₁ - rotatedStripeCoord γ p₂|)
    (hlt : |rotatedStripeCoord γ p₁ - rotatedStripeCoord γ p₂| < |lam|) :
    ¬(sinusoidWave γ lam ψ p₁ = -1 ∧ sinusoidWave γ lam ψ p₂ = -1) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨k₁, hk₁⟩ := (sinusoidWave_eq_neg_one_iff γ lam ψ hlam p₁).mp h₁
  obtain ⟨k₂, hk₂⟩ := (sinusoidWave_eq_neg_one_iff γ lam ψ hlam p₂).mp h₂
  refine not_close_of_diff_eq_mul_int hpos hlt (k₁ - k₂) ?_
  rw [hk₁, hk₂]; push_cast; ring

/-- Any crest and trough of `sinusoidWave γ lam ψ` are separated along `stripeNormal γ` by at
least `|lam| / 2`. -/
theorem sinusoidWave_crest_trough_dist (γ lam ψ : ℝ) (hlam : lam ≠ 0)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : sinusoidWave γ lam ψ p₁ = 1) (h₂ : sinusoidWave γ lam ψ p₂ = -1) :
    |lam| / 2 ≤ |rotatedStripeCoord γ p₁ - rotatedStripeCoord γ p₂| := by
  obtain ⟨k₁, hk₁⟩ := (sinusoidWave_eq_one_iff γ lam ψ hlam p₁).mp h₁
  obtain ⟨k₂, hk₂⟩ := (sinusoidWave_eq_neg_one_iff γ lam ψ hlam p₂).mp h₂
  have hdiff : rotatedStripeCoord γ p₁ - rotatedStripeCoord γ p₂ =
      (lam / 2) * ((1 + 2 * (k₁ - k₂) : ℤ) : ℝ) := by
    rw [hk₁, hk₂]; push_cast; ring
  have hodd : (1 + 2 * (k₁ - k₂) : ℤ) ≠ 0 := by omega
  have hge1 : (1 : ℝ) ≤ |((1 + 2 * (k₁ - k₂) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hodd
  rw [hdiff, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact le_mul_of_one_le_right (div_nonneg (abs_nonneg lam) (by norm_num)) hge1

/-! ## Two-Dimensional Square-Wave Kernel -/

/-- Two-dimensional square wave `f'(p; γ, λ, ψ) = sgn(sin(2π X(p) / λ + ψ))` assigning `+1`
on positive stripes, `-1` on negative stripes, and `0` on nodal lines. -/
noncomputable def squareWave (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sign (sinusoidWave γ lam ψ p)

/-- Definitional unfolding of `squareWave`. -/
theorem squareWave_def (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p = Real.sign (sinusoidWave γ lam ψ p) := rfl

@[simp, grind =]
theorem squareWave_apply (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p = Real.sign (sinusoidWave γ lam ψ p) := rfl

/-- Every value of `squareWave` lies in `{-1, 0, 1}`. -/
theorem squareWave_mem_trichotomy (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p = -1 ∨ squareWave γ lam ψ p = 0 ∨ squareWave γ lam ψ p = 1 :=
  Real.sign_apply_eq (sinusoidWave γ lam ψ p)

/-- Away from nodal lines, `squareWave` takes values in `{-1, 1}`. -/
theorem squareWave_eq_neg_one_or_one_of_ne_zero (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2))
    (h : sinusoidWave γ lam ψ p ≠ 0) :
    squareWave γ lam ψ p = -1 ∨ squareWave γ lam ψ p = 1 :=
  Real.sign_apply_eq_of_ne_zero (sinusoidWave γ lam ψ p) h

/-- Global lower bound `-1 ≤ squareWave γ lam ψ p`. -/
theorem neg_one_le_squareWave (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    -1 ≤ squareWave γ lam ψ p := by
  obtain h | h | h := squareWave_mem_trichotomy γ lam ψ p <;> linarith

/-- Global upper bound `squareWave γ lam ψ p ≤ 1`. -/
theorem squareWave_le_one (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p ≤ 1 := by
  obtain h | h | h := squareWave_mem_trichotomy γ lam ψ p <;> linarith

/-- Global absolute-value bound `|squareWave γ lam ψ p| ≤ 1`. -/
theorem abs_squareWave_le_one (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    |squareWave γ lam ψ p| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_squareWave γ lam ψ p, squareWave_le_one γ lam ψ p⟩

/-- Range membership `squareWave γ lam ψ p ∈ Set.Icc (-1) 1`. -/
theorem squareWave_mem_Icc (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p ∈ Set.Icc (-1) 1 :=
  ⟨neg_one_le_squareWave γ lam ψ p, squareWave_le_one γ lam ψ p⟩

/-- `squareWave γ lam ψ p = 1` if and only if `0 < sinusoidWave γ lam ψ p`. -/
theorem squareWave_eq_one_iff (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p = 1 ↔ 0 < sinusoidWave γ lam ψ p := by
  constructor
  · intro h
    obtain hn | hz | hp := lt_trichotomy (sinusoidWave γ lam ψ p) 0
    · rw [squareWave_apply, Real.sign_of_neg hn] at h; linarith
    · rw [squareWave_apply, hz, Real.sign_zero] at h; linarith
    · exact hp
  · intro h; exact Real.sign_of_pos h

/-- `squareWave γ lam ψ p = -1` if and only if `sinusoidWave γ lam ψ p < 0`. -/
theorem squareWave_eq_neg_one_iff (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p = -1 ↔ sinusoidWave γ lam ψ p < 0 := by
  constructor
  · intro h
    obtain hn | hz | hp := lt_trichotomy (sinusoidWave γ lam ψ p) 0
    · exact hn
    · rw [squareWave_apply, hz, Real.sign_zero] at h; linarith
    · rw [squareWave_apply, Real.sign_of_pos hp] at h; linarith
  · intro h; exact Real.sign_of_neg h

/-- `squareWave γ lam ψ p = 0` if and only if `sinusoidWave γ lam ψ p = 0`. -/
theorem squareWave_eq_zero_iff (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p = 0 ↔ sinusoidWave γ lam ψ p = 0 :=
  Real.sign_eq_zero_iff

/-- Rotational invariance of `squareWave` under simultaneous rotation of `p` and `γ`. -/
theorem squareWave_rotate2D (γ θ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave (γ + θ) lam ψ (rotate2D θ p) = squareWave γ lam ψ p := by
  simp only [squareWave_apply, sinusoidWave_rotate2D]

/-- Translation invariance of `squareWave` along the stripe tangent `stripeTangent γ`. -/
theorem squareWave_add_smul_stripeTangent (γ lam ψ t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ (p + t • stripeTangent γ) = squareWave γ lam ψ p := by
  simp only [squareWave_apply, sinusoidWave_add_smul_stripeTangent]

/-- Spatial periodicity of `squareWave` by wavelength `lam` along `stripeNormal γ`. -/
theorem squareWave_periodic_stripeNormal (γ lam ψ : ℝ) (hlam : lam ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ (p + lam • stripeNormal γ) = squareWave γ lam ψ p := by
  simp only [squareWave_apply, sinusoidWave_periodic_stripeNormal γ lam ψ hlam p]

/-- Integer-multiple spatial periodicity of `squareWave` along `stripeNormal γ`. -/
theorem squareWave_periodic_int_stripeNormal (γ lam ψ : ℝ) (hlam : lam ≠ 0) (k : ℤ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ (p + (k * lam) • stripeNormal γ) = squareWave γ lam ψ p := by
  simp only [squareWave_apply, sinusoidWave_periodic_int_stripeNormal γ lam ψ hlam k p]

/-- Half-wavelength antiperiodicity of `squareWave` along `stripeNormal γ`. -/
theorem squareWave_halfPeriod_stripeNormal (γ lam ψ : ℝ) (hlam : lam ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ (p + (lam / 2) • stripeNormal γ) = -squareWave γ lam ψ p := by
  simp only [squareWave_apply, sinusoidWave_halfPeriod_stripeNormal γ lam ψ hlam p, Real.sign_neg]

/-- Shifting the phase `ψ` by `π` negates `squareWave`. -/
theorem squareWave_add_pi_phase (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam (ψ + π) p = -squareWave γ lam ψ p := by
  simp only [squareWave_apply, sinusoidWave_add_pi_phase, Real.sign_neg]

/-- Shifting the phase `ψ` by `2π` leaves `squareWave` unchanged. -/
theorem squareWave_add_two_pi_phase (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam (ψ + 2 * π) p = squareWave γ lam ψ p := by
  simp only [squareWave_apply, sinusoidWave_add_two_pi_phase]

private theorem sin_pos_iff_exists_int_Ioo {x : ℝ} :
    0 < sin x ↔ ∃ k : ℤ, x ∈ Set.Ioo ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + π) := by
  constructor
  · intro hx
    refine ⟨⌊x / (2 * π)⌋, ?_⟩
    have h2pi : 0 < 2 * π := by positivity
    have hfl : (⌊x / (2 * π)⌋ : ℝ) * (2 * π) ≤ x :=
      (le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * π)))
    have hlt : x < (⌊x / (2 * π)⌋ : ℝ) * (2 * π) + 2 * π := by
      have h' := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * π)))
      linarith
    set y := x - (⌊x / (2 * π)⌋ : ℝ) * (2 * π)
    have hy_nonneg : 0 ≤ y := sub_nonneg.mpr hfl
    have hsin_y : sin y = sin x := by
      have hx_eq : x = y + (⌊x / (2 * π)⌋ : ℝ) * (2 * π) := by ring
      rw [hx_eq, sin_add_int_mul_two_pi]
    have hy_ne0 : y ≠ 0 := by
      intro h0
      rw [h0, sin_zero] at hsin_y
      linarith
    have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg (Ne.symm hy_ne0)
    have hy_lt_pi : y < π := by
      by_contra hpi
      push Not at hpi
      have hsin_z : 0 ≤ sin (y - π) :=
        sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hpi) (by linarith)
      have hy_eq : y = (y - π) + π := by ring
      rw [hy_eq, sin_add_pi] at hsin_y
      linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨k, hk1, hk2⟩
    have hx_eq : x = (x - (k : ℝ) * (2 * π)) + (k : ℝ) * (2 * π) := by ring
    rw [hx_eq, sin_add_int_mul_two_pi]
    exact sin_pos_of_pos_of_lt_pi (sub_pos.mpr hk1) (by linarith)

private theorem sin_neg_iff_exists_int_Ioo {x : ℝ} :
    sin x < 0 ↔
      ∃ k : ℤ, x ∈ Set.Ioo ((k : ℝ) * (2 * π) + π) (((k + 1 : ℤ) : ℝ) * (2 * π)) := by
  have hneg : sin x < 0 ↔ 0 < sin (x - π) := by
    have hx : x = (x - π) + π := by ring
    conv_lhs => rw [hx, sin_add_pi]
    constructor <;> intro h <;> linarith
  rw [hneg, sin_pos_iff_exists_int_Ioo]
  refine exists_congr fun k => ?_
  simp only [Set.mem_Ioo, Int.cast_add, Int.cast_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem scaled_phase_mem_Ioo_iff {X lam ψ a b : ℝ} (hlam : 0 < lam) :
    2 * π * X / lam + ψ ∈ Set.Ioo (a * (2 * π)) (b * (2 * π)) ↔
      X ∈ Set.Ioo (lam * (a - ψ / (2 * π))) (lam * (b - ψ / (2 * π))) := by
  have h2pi : 0 < 2 * π := by positivity
  have hrate : 0 < 2 * π / lam := div_pos h2pi hlam
  have hlow_eq : (a * (2 * π) - ψ) / (2 * π / lam) = lam * (a - ψ / (2 * π)) := by
    field_simp
  have hhigh_eq : (b * (2 * π) - ψ) / (2 * π / lam) = lam * (b - ψ / (2 * π)) := by
    field_simp
  have hmul : 2 * π * X / lam = (2 * π / lam) * X := by ring
  simp only [Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor
  · rw [← hlow_eq, div_lt_iff₀' hrate]
    linarith [hmul]
  · rw [← hhigh_eq, lt_div_iff₀' hrate]
    linarith [hmul]
  · rw [← hlow_eq, div_lt_iff₀' hrate] at h1
    linarith [hmul]
  · rw [← hhigh_eq, lt_div_iff₀' hrate] at h2
    linarith [hmul]

/-- For `0 < lam`, `squareWave γ lam ψ p = 1` if and only if `rotatedStripeCoord γ p` lies in
one of the open positive stripes `(λ(k - ψ/(2π)), λ(k + 1/2 - ψ/(2π)))`. -/
theorem squareWave_eq_one_iff_exists_int_Ioo (γ lam ψ : ℝ) (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p = 1 ↔
      ∃ k : ℤ, rotatedStripeCoord γ p ∈
        Set.Ioo (lam * ((k : ℝ) - ψ / (2 * π))) (lam * ((k : ℝ) + 1 / 2 - ψ / (2 * π))) := by
  rw [squareWave_eq_one_iff, sinusoidWave_apply, sin_pos_iff_exists_int_Ioo]
  refine exists_congr fun k => ?_
  have htop : ((k : ℝ) + 1 / 2) * (2 * π) = (k : ℝ) * (2 * π) + π := by ring
  rw [← htop, scaled_phase_mem_Ioo_iff hlam]

/-- For `0 < lam`, `squareWave γ lam ψ p = -1` if and only if `rotatedStripeCoord γ p` lies in
one of the open negative stripes `(λ(k + 1/2 - ψ/(2π)), λ(k + 1 - ψ/(2π)))`. -/
theorem squareWave_eq_neg_one_iff_exists_int_Ioo (γ lam ψ : ℝ) (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p = -1 ↔
      ∃ k : ℤ, rotatedStripeCoord γ p ∈
        Set.Ioo (lam * ((k : ℝ) + 1 / 2 - ψ / (2 * π))) (lam * ((k : ℝ) + 1 - ψ / (2 * π))) := by
  rw [squareWave_eq_neg_one_iff, sinusoidWave_apply, sin_neg_iff_exists_int_Ioo]
  refine exists_congr fun k => ?_
  have hbot : ((k : ℝ) + 1 / 2) * (2 * π) = (k : ℝ) * (2 * π) + π := by ring
  have htop : ((k : ℝ) + 1) * (2 * π) = (((k + 1 : ℤ) : ℝ)) * (2 * π) := by
    push_cast; ring
  rw [← hbot, ← htop, scaled_phase_mem_Ioo_iff hlam]

/-- For `0 < lam`, `squareWave γ lam ψ p = 0` if and only if `rotatedStripeCoord γ p` lies on a
nodal line `λ(k / 2 - ψ/(2π))`. -/
theorem squareWave_eq_zero_iff_exists_int (γ lam ψ : ℝ) (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin 2)) :
    squareWave γ lam ψ p = 0 ↔
      ∃ k : ℤ, rotatedStripeCoord γ p = lam * ((k : ℝ) / 2 - ψ / (2 * π)) := by
  rw [squareWave_eq_zero_iff, sinusoidWave_eq_zero_iff γ lam ψ hlam.ne' p]

/-! ## Pointwise Comparison Between Sinusoidal and Square Waves -/

/-- On every non-negative stripe (`0 ≤ sinusoidWave γ lam ψ p`), the square wave dominates the
sinusoid pointwise: `sinusoidWave γ lam ψ p ≤ squareWave γ lam ψ p`. -/
theorem sinusoidWave_le_squareWave_of_nonneg {γ lam ψ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h : 0 ≤ sinusoidWave γ lam ψ p) :
    sinusoidWave γ lam ψ p ≤ squareWave γ lam ψ p := by
  obtain h0 | hpos := eq_or_lt_of_le h
  · rw [← h0, squareWave_apply, ← h0, Real.sign_zero]
  · rw [(squareWave_eq_one_iff γ lam ψ p).mpr hpos]
    exact sinusoidWave_le_one γ lam ψ p

/-- Strictly inside the positive range `sinusoidWave γ lam ψ p ∈ Set.Ioo 0 1`, the square wave
strictly dominates the sinusoid: `sinusoidWave γ lam ψ p < squareWave γ lam ψ p`. -/
theorem sinusoidWave_lt_squareWave_of_Ioo {γ lam ψ : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (h : sinusoidWave γ lam ψ p ∈ Set.Ioo 0 1) :
    sinusoidWave γ lam ψ p < squareWave γ lam ψ p := by
  rw [(squareWave_eq_one_iff γ lam ψ p).mpr h.1]
  exact h.2

/-- On every non-positive stripe (`sinusoidWave γ lam ψ p ≤ 0`), the negated square wave
dominates the negated sinusoid pointwise: `-sinusoidWave γ lam ψ p ≤ -squareWave γ lam ψ p`. -/
theorem neg_sinusoidWave_le_neg_squareWave_of_nonpos {γ lam ψ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (h : sinusoidWave γ lam ψ p ≤ 0) :
    -sinusoidWave γ lam ψ p ≤ -squareWave γ lam ψ p := by
  obtain hneg | h0 := lt_or_eq_of_le h
  · rw [(squareWave_eq_neg_one_iff γ lam ψ p).mpr hneg]
    linarith [neg_one_le_sinusoidWave γ lam ψ p]
  · rw [h0, squareWave_apply, h0, Real.sign_zero]

/-- Strictly inside the negative range `sinusoidWave γ lam ψ p ∈ Set.Ioo (-1) 0`, the negated
square wave strictly dominates the negated sinusoid:
`-sinusoidWave γ lam ψ p < -squareWave γ lam ψ p`. -/
theorem neg_sinusoidWave_lt_neg_squareWave_of_Ioo {γ lam ψ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (h : sinusoidWave γ lam ψ p ∈ Set.Ioo (-1) 0) :
    -sinusoidWave γ lam ψ p < -squareWave γ lam ψ p := by
  rw [(squareWave_eq_neg_one_iff γ lam ψ p).mpr h.2]
  linarith [h.1]

/-- Strictly inside the negative range `sinusoidWave γ lam ψ p ∈ Set.Ioo (-1) 0`, the square
wave is strictly less than the sinusoid: `squareWave γ lam ψ p < sinusoidWave γ lam ψ p`. -/
theorem squareWave_lt_sinusoidWave_of_Ioo_neg {γ lam ψ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (h : sinusoidWave γ lam ψ p ∈ Set.Ioo (-1) 0) :
    squareWave γ lam ψ p < sinusoidWave γ lam ψ p := by
  rw [(squareWave_eq_neg_one_iff γ lam ψ p).mpr h.2]
  exact h.1

/-- Globally across the entire plane, `|sinusoidWave γ lam ψ p| ≤ |squareWave γ lam ψ p|`. -/
theorem abs_sinusoidWave_le_abs_squareWave (γ lam ψ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    |sinusoidWave γ lam ψ p| ≤ |squareWave γ lam ψ p| := by
  obtain hn | hz | hp := lt_trichotomy (sinusoidWave γ lam ψ p) 0
  · rw [(squareWave_eq_neg_one_iff γ lam ψ p).mpr hn, abs_neg, abs_one]
    exact abs_sinusoidWave_le_one γ lam ψ p
  · rw [hz, squareWave_apply, hz, Real.sign_zero]
  · rw [(squareWave_eq_one_iff γ lam ψ p).mpr hp, abs_one]
    exact abs_sinusoidWave_le_one γ lam ψ p

/-- Spatial open-stripe strict improvement on a positive stripe: for `0 < lam`, any point in
the open positive stripe `(λ(k - ψ/(2π)), λ(k + 1/2 - ψ/(2π)))` away from the crest
`λ(k + 1/4 - ψ/(2π))` satisfies `sinusoidWave γ lam ψ p < squareWave γ lam ψ p`. -/
theorem sinusoidWave_lt_squareWave_of_stripe_Ioo {γ lam ψ : ℝ} (hlam : 0 < lam)
    {p : EuclideanSpace ℝ (Fin 2)} {k : ℤ}
    (hmem : rotatedStripeCoord γ p ∈
      Set.Ioo (lam * ((k : ℝ) - ψ / (2 * π))) (lam * ((k : ℝ) + 1 / 2 - ψ / (2 * π))))
    (hne : rotatedStripeCoord γ p ≠ lam * ((k : ℝ) + 1 / 4 - ψ / (2 * π))) :
    sinusoidWave γ lam ψ p < squareWave γ lam ψ p := by
  have hsq : squareWave γ lam ψ p = 1 :=
    (squareWave_eq_one_iff_exists_int_Ioo γ lam ψ hlam p).mpr ⟨k, hmem⟩
  have hpos : 0 < sinusoidWave γ lam ψ p := (squareWave_eq_one_iff γ lam ψ p).mp hsq
  have hne1 : sinusoidWave γ lam ψ p ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := (sinusoidWave_eq_one_iff γ lam ψ hlam.ne' p).mp h1
    rw [hm] at hmem
    have hlow : (k : ℝ) - ψ / (2 * π) < 1 / 4 - ψ / (2 * π) + (m : ℝ) :=
      (mul_lt_mul_iff_right₀ hlam).mp hmem.1
    have hhigh : 1 / 4 - ψ / (2 * π) + (m : ℝ) < (k : ℝ) + 1 / 2 - ψ / (2 * π) :=
      (mul_lt_mul_iff_right₀ hlam).mp hmem.2
    have hmk : m = k := by
      by_contra hne_mk
      rcases lt_or_gt_of_ne hne_mk with hlt_mk | hgt_mk
      · have hle : ((m : ℤ) : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        push_cast at hle
        linarith
      · have hle : ((k + 1 : ℤ) : ℝ) ≤ ((m : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        push_cast at hle
        linarith
    apply hne
    rw [hm, hmk]
    ring
  exact sinusoidWave_lt_squareWave_of_Ioo
    ⟨hpos, lt_of_le_of_ne (sinusoidWave_le_one γ lam ψ p) hne1⟩

/-- Spatial open-stripe strict improvement on a negative stripe: for `0 < lam`, any point in
the open negative stripe `(λ(k + 1/2 - ψ/(2π)), λ(k + 1 - ψ/(2π)))` away from the trough
`λ(k + 3/4 - ψ/(2π))` satisfies `-sinusoidWave γ lam ψ p < -squareWave γ lam ψ p`. -/
theorem neg_sinusoidWave_lt_neg_squareWave_of_stripe_Ioo {γ lam ψ : ℝ} (hlam : 0 < lam)
    {p : EuclideanSpace ℝ (Fin 2)} {k : ℤ}
    (hmem : rotatedStripeCoord γ p ∈
      Set.Ioo (lam * ((k : ℝ) + 1 / 2 - ψ / (2 * π))) (lam * ((k : ℝ) + 1 - ψ / (2 * π))))
    (hne : rotatedStripeCoord γ p ≠ lam * ((k : ℝ) + 3 / 4 - ψ / (2 * π))) :
    -sinusoidWave γ lam ψ p < -squareWave γ lam ψ p := by
  have hsq : squareWave γ lam ψ p = -1 :=
    (squareWave_eq_neg_one_iff_exists_int_Ioo γ lam ψ hlam p).mpr ⟨k, hmem⟩
  have hneg : sinusoidWave γ lam ψ p < 0 := (squareWave_eq_neg_one_iff γ lam ψ p).mp hsq
  have hne_neg1 : sinusoidWave γ lam ψ p ≠ -1 := by
    intro h1
    obtain ⟨m, hm⟩ := (sinusoidWave_eq_neg_one_iff γ lam ψ hlam.ne' p).mp h1
    rw [hm] at hmem
    have hlow : (k : ℝ) + 1 / 2 - ψ / (2 * π) < -1 / 4 - ψ / (2 * π) + (m : ℝ) :=
      (mul_lt_mul_iff_right₀ hlam).mp hmem.1
    have hhigh : -1 / 4 - ψ / (2 * π) + (m : ℝ) < (k : ℝ) + 1 - ψ / (2 * π) :=
      (mul_lt_mul_iff_right₀ hlam).mp hmem.2
    have hmk : m = k + 1 := by
      by_contra hne_mk
      rcases lt_or_gt_of_ne hne_mk with hlt_mk | hgt_mk
      · have hle : ((m : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        linarith
      · have hle : ((k + 2 : ℤ) : ℝ) ≤ ((m : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        push_cast at hle
        linarith
    apply hne
    rw [hm, hmk, Int.cast_add, Int.cast_one]
    ring
  exact neg_sinusoidWave_lt_neg_squareWave_of_Ioo
    ⟨lt_of_le_of_ne (neg_one_le_sinusoidWave γ lam ψ p) (Ne.symm hne_neg1), hneg⟩

/-! ## Concrete Bisector-Normal Benchmark Witnesses -/

/-- At bisector-normal orientation `γ = 90°`, wavelength `λ = 2`, and phase `ψ = 0`, any
point along the line `x = 1/2` achieves the ideal crest value `1` for both `sinusoidWave` and
`squareWave`. -/
theorem bisectorNormal_crest_witness (y : ℝ) :
    sinusoidWave (degToRad 90) 2 0 !₂[1 / 2, y] = 1 ∧
      squareWave (degToRad 90) 2 0 !₂[1 / 2, y] = 1 := by
  have hsin : sinusoidWave (degToRad 90) 2 0 !₂[1 / 2, y] = 1 := by
    rw [sinusoidWave_eq_one_iff _ _ _ (by norm_num)]
    refine ⟨0, ?_⟩
    rw [rotatedStripeCoord_bisectorNormal_deg]
    change (1 / 2 : ℝ) = _
    norm_num
  exact ⟨hsin, (squareWave_eq_one_iff _ _ _ _).mpr (by linarith)⟩

/-- At bisector-normal orientation `γ = 90°`, wavelength `λ = 2`, and phase `ψ = 0`, an
off-crest point `(1/4, y)` inside the positive stripe `(0, 1)` has strictly larger
`squareWave` value than `sinusoidWave` value. -/
theorem bisectorNormal_strict_improvement_witness (y : ℝ) :
    sinusoidWave (degToRad 90) 2 0 !₂[1 / 4, y] <
      squareWave (degToRad 90) 2 0 !₂[1 / 4, y] := by
  refine sinusoidWave_lt_squareWave_of_stripe_Ioo (by norm_num : (0 : ℝ) < 2) (k := 0) ?_ ?_
  · rw [rotatedStripeCoord_bisectorNormal_deg]
    change (1 / 4 : ℝ) ∈ Set.Ioo _ _
    simp only [Set.mem_Ioo, Int.cast_zero]
    norm_num
  · rw [rotatedStripeCoord_bisectorNormal_deg]
    change (1 / 4 : ℝ) ≠ _
    norm_num

end Papers.arxiv_2404_16410
