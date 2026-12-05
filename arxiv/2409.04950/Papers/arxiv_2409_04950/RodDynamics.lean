module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Brown, Shawn D. Ryan,
   Mykhailo Potomkin, "Boundary accumulations of active rods in microchannels with elliptical
   cross-section", arXiv:2409.04950 (v1), https://arxiv.org/abs/2409.04950v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Active Rod Dynamics, Wall Torque, and Slender-Body Equivalence

This module formalizes the three-dimensional active rod mechanics in bulk flow and at a confining
wall, together with the anisotropic slender-body drag equivalence, under standard Lean axioms.

## Main declarations

- `orientationVec`, `azimuthVec`, `polarVec`: spherical orthonormal frame `(p, e_φ, e_θ)` in
  `EuclideanSpace ℝ (Fin 3)`, `orthonormal_orientationFrame`, basis expansion
  `orientationBasis_expansion`, and time derivative identity `hasDerivAt_orientationVec`.
- `orthProj`, `orthProjMatrix`, `cross3`: orthogonal projection `I - p pᵀ`, 3D cross product,
  and BAC-CAB double cross-product identities `cross3_cross3_self_eq_neg_orthProj` and
  `cross3_cross3_self_of_orth`.
- `relVelocity`, `integral_relVelocity`, `integral_smul_cross3_relVelocity`: linearized relative
  fluid velocity along the rod segment `[-ℓ/2, ℓ/2]` and its exact force and torque integrals.
- `bulkForceBalance_iff`, `bulkTorqueBalance_iff`, `polarAngle_rate_eq`,
  `azimuthAngle_sin_rate_eq`, `azimuthAngle_rate_eq`: equivalence between the bulk force and
  torque balance equations and the translational and orientational ODEs in Cartesian and spherical
  coordinates.
- `constrainedVelocity`, `wallTorqueTerm`, `wallReactionForce_of_nonPenetration`,
  `wallReactionForce_noSlip`, `wallCenterVelocity_noSlip`, `wallTorqueBalance_iff`: boundary
  non-penetration velocity projection, normal wall reaction force, and wall-torque ODE derivation.
- `slenderBodyDragMatrix`, `slenderBodyDragInv`, `slenderBody_wallReactionForce`,
  `slenderBody_viscousTorque_eq`, `slenderBody_wallTorqueBalance_iff`: anisotropic slender-body
  drag tensor `M_η`, its explicit inverse, and equivalence of the slender-body wall-torque
  equation to the isotropic torque equation with `η = η_perp`.

## Source correspondence

- `main.tex` (`arXiv:2409.04950v1`): Section 2
  (`\eqref{eqn:def_of_p}`, `\eqref{eqn:approx}`, `\eqref{eqn:fb}`, `\eqref{eqn:tb}`,
  `\eqref{eqn:system}`, `\eqref{eqn:angles}`, `\eqref{eqn:constraint}`,
  `\eqref{eqn:wall-torque}`) and Supplementary Information Section 2
  (`\eqref{eqn:force}`–`\eqref{eqn_for_p}`, Remark 1
  `\eqref{slender-body-theory-expression}`–`\eqref{slender-body-theory-expression-torque}`).

## Formalization Notes

- In Supplementary Information Remark 1 (`main.tex` line 613), `M_η p = η_perp p` omits the rod
  length factor `ℓ` (immediately restored as `η_perp * ℓ` on line 616); see
  `slenderBodyDragMatrix_mulVec_self` and `slenderBodyDragMatrix_mulVec_self_ne_without_length`.
-/

namespace Papers.arxiv_2409_04950

open scoped RealInnerProductSpace

public section

private lemma euclid3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma euclid3_inner_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring

/-! ### Spherical Orthonormal Frame `(p, e_φ, e_θ)` -/

/-- Unit orientation vector `p(θ, φ) = (cos φ sin θ, sin φ sin θ, cos θ)` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def orientationVec (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ]

theorem orientationVec_def (θ φ : ℝ) :
    orientationVec θ φ = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] := by rfl

@[simp]
theorem orientationVec_apply (θ φ : ℝ) (i : Fin 3) :
    orientationVec θ φ i =
      (![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] : Fin 3 → ℝ) i := by rfl

private lemma orientationVec_zero (θ φ : ℝ) : orientationVec θ φ 0 = Real.cos φ * Real.sin θ := rfl
private lemma orientationVec_one (θ φ : ℝ) : orientationVec θ φ 1 = Real.sin φ * Real.sin θ := rfl
private lemma orientationVec_two (θ φ : ℝ) : orientationVec θ φ 2 = Real.cos θ := rfl

/-- Azimuthal unit basis vector `e_φ(φ) = (-sin φ, cos φ, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def azimuthVec (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-Real.sin φ, Real.cos φ, 0]

theorem azimuthVec_def (φ : ℝ) :
    azimuthVec φ = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![-Real.sin φ, Real.cos φ, 0] := by rfl

@[simp]
theorem azimuthVec_apply (φ : ℝ) (i : Fin 3) :
    azimuthVec φ i = (![-Real.sin φ, Real.cos φ, 0] : Fin 3 → ℝ) i := by rfl

private lemma azimuthVec_zero (φ : ℝ) : azimuthVec φ 0 = -Real.sin φ := rfl
private lemma azimuthVec_one (φ : ℝ) : azimuthVec φ 1 = Real.cos φ := rfl
private lemma azimuthVec_two (φ : ℝ) : azimuthVec φ 2 = 0 := rfl

/-- Polar unit basis vector `e_θ(θ, φ) = (cos φ cos θ, sin φ cos θ, -sin θ)` in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def polarVec (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![Real.cos φ * Real.cos θ, Real.sin φ * Real.cos θ, -Real.sin θ]

theorem polarVec_def (θ φ : ℝ) :
    polarVec θ φ = (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![Real.cos φ * Real.cos θ, Real.sin φ * Real.cos θ, -Real.sin θ] := by rfl

@[simp]
theorem polarVec_apply (θ φ : ℝ) (i : Fin 3) :
    polarVec θ φ i =
      (![Real.cos φ * Real.cos θ, Real.sin φ * Real.cos θ, -Real.sin θ] : Fin 3 → ℝ) i := by rfl

private lemma polarVec_zero (θ φ : ℝ) : polarVec θ φ 0 = Real.cos φ * Real.cos θ := rfl
private lemma polarVec_one (θ φ : ℝ) : polarVec θ φ 1 = Real.sin φ * Real.cos θ := rfl
private lemma polarVec_two (θ φ : ℝ) : polarVec θ φ 2 = -Real.sin θ := rfl

/-- Self inner product of `orientationVec θ φ` is `1`. -/
theorem inner_orientationVec_self (θ φ : ℝ) : ⟪orientationVec θ φ, orientationVec θ φ⟫ = 1 := by
  rw [euclid3_inner_eq, orientationVec_zero, orientationVec_one, orientationVec_two]
  linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq θ

/-- `orientationVec θ φ` has Euclidean norm `1`. -/
theorem norm_orientationVec (θ φ : ℝ) : ‖orientationVec θ φ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_orientationVec_self, Real.sqrt_one]

/-- Self inner product of `azimuthVec φ` is `1`. -/
theorem inner_azimuthVec_self (φ : ℝ) : ⟪azimuthVec φ, azimuthVec φ⟫ = 1 := by
  rw [euclid3_inner_eq, azimuthVec_zero, azimuthVec_one, azimuthVec_two]
  linear_combination Real.sin_sq_add_cos_sq φ

/-- `azimuthVec φ` has Euclidean norm `1`. -/
theorem norm_azimuthVec (φ : ℝ) : ‖azimuthVec φ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_azimuthVec_self, Real.sqrt_one]

/-- Self inner product of `polarVec θ φ` is `1`. -/
theorem inner_polarVec_self (θ φ : ℝ) : ⟪polarVec θ φ, polarVec θ φ⟫ = 1 := by
  rw [euclid3_inner_eq, polarVec_zero, polarVec_one, polarVec_two]
  linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.cos_sq_add_sin_sq θ

/-- `polarVec θ φ` has Euclidean norm `1`. -/
theorem norm_polarVec (θ φ : ℝ) : ‖polarVec θ φ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_polarVec_self, Real.sqrt_one]

/-- `orientationVec θ φ` and `azimuthVec φ` are orthogonal. -/
theorem inner_orientationVec_azimuthVec (θ φ : ℝ) :
    ⟪orientationVec θ φ, azimuthVec φ⟫ = 0 := by
  rw [euclid3_inner_eq, orientationVec_zero, orientationVec_one, orientationVec_two,
    azimuthVec_zero, azimuthVec_one, azimuthVec_two]; ring

/-- `orientationVec θ φ` and `polarVec θ φ` are orthogonal. -/
theorem inner_orientationVec_polarVec (θ φ : ℝ) : ⟪orientationVec θ φ, polarVec θ φ⟫ = 0 := by
  rw [euclid3_inner_eq, orientationVec_zero, orientationVec_one, orientationVec_two,
    polarVec_zero, polarVec_one, polarVec_two]
  linear_combination Real.sin θ * Real.cos θ * Real.cos_sq_add_sin_sq φ

/-- `azimuthVec φ` and `polarVec θ φ` are orthogonal. -/
theorem inner_azimuthVec_polarVec (θ φ : ℝ) : ⟪azimuthVec φ, polarVec θ φ⟫ = 0 := by
  rw [euclid3_inner_eq, azimuthVec_zero, azimuthVec_one, azimuthVec_two,
    polarVec_zero, polarVec_one, polarVec_two]; ring

/-- The spherical triple `(orientationVec θ φ, azimuthVec φ, polarVec θ φ)` is orthonormal. -/
theorem orthonormal_orientationFrame (θ φ : ℝ) :
    Orthonormal ℝ ![orientationVec θ φ, azimuthVec φ, polarVec θ φ] := by
  have h10 : ⟪azimuthVec φ, orientationVec θ φ⟫ = 0 := by
    rw [real_inner_comm, inner_orientationVec_azimuthVec]
  have h20 : ⟪polarVec θ φ, orientationVec θ φ⟫ = 0 := by
    rw [real_inner_comm, inner_orientationVec_polarVec]
  have h21 : ⟪polarVec θ φ, azimuthVec φ⟫ = 0 := by
    rw [real_inner_comm, inner_azimuthVec_polarVec]
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [norm_orientationVec, norm_azimuthVec, norm_polarVec,
      inner_orientationVec_azimuthVec, inner_orientationVec_polarVec,
      inner_azimuthVec_polarVec, h10, h20, h21]

/-- Any vector `v ∈ EuclideanSpace ℝ (Fin 3)` expands in the orthonormal spherical frame
`(orientationVec θ φ, azimuthVec φ, polarVec θ φ)`. -/
theorem orientationBasis_expansion (θ φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    v = ⟪v, orientationVec θ φ⟫ • orientationVec θ φ +
      ⟪v, azimuthVec φ⟫ • azimuthVec φ + ⟪v, polarVec θ φ⟫ • polarVec θ φ := by
  have hφ := Real.cos_sq_add_sin_sq φ; have hθ := Real.sin_sq_add_cos_sq θ
  apply euclid3_ext <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid3_inner_eq,
      orientationVec_zero, orientationVec_one, orientationVec_two,
      azimuthVec_zero, azimuthVec_one, azimuthVec_two, polarVec_zero, polarVec_one, polarVec_two]
  · linear_combination -v 0 * Real.cos φ ^ 2 * hθ - v 0 * hφ - v 1 * Real.cos φ * Real.sin φ * hθ
  · linear_combination -v 1 * Real.sin φ ^ 2 * hθ - v 1 * hφ - v 0 * Real.cos φ * Real.sin φ * hθ
  · linear_combination -v 2 * hθ

/-- Time derivative of the spherical orientation vector `p(t) = orientationVec (θ t) (φ t)`:
`ṗ = φ̇ sin θ e_φ + θ̇ e_θ`. -/
theorem hasDerivAt_orientationVec {θ φ : ℝ → ℝ} {θ' φ' t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ orientationVec (θ s) (φ s))
      ((φ' * Real.sin (θ t)) • azimuthVec (φ t) + θ' • polarVec (θ t) (φ t)) t := by
  let f : ℝ → Fin 3 → ℝ := fun s ↦
    ![Real.cos (φ s) * Real.sin (θ s), Real.sin (φ s) * Real.sin (θ s), Real.cos (θ s)]
  let f' : Fin 3 → ℝ :=
    ![(-Real.sin (φ t) * φ') * Real.sin (θ t) + Real.cos (φ t) * (Real.cos (θ t) * θ'),
      Real.cos (φ t) * φ' * Real.sin (θ t) + Real.sin (φ t) * (Real.cos (θ t) * θ'),
      -Real.sin (θ t) * θ']
  have hf : HasDerivAt f f' t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact HasDerivAt.mul hφ.cos hθ.sin
    · exact HasDerivAt.mul hφ.sin hθ.sin
    · exact hθ.cos
  have hcomp :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
  have heq : (EuclideanSpace.equiv (Fin 3) ℝ).symm f' =
      (φ' * Real.sin (θ t)) • azimuthVec (φ t) + θ' • polarVec (θ t) (φ t) := by
    apply euclid3_ext
    · change f' 0 = (φ' * Real.sin (θ t)) * azimuthVec (φ t) 0 + θ' * polarVec (θ t) (φ t) 0
      rw [show f' 0 = (-Real.sin (φ t) * φ') * Real.sin (θ t) +
        Real.cos (φ t) * (Real.cos (θ t) * θ') from rfl, azimuthVec_zero, polarVec_zero]; ring
    · change f' 1 = (φ' * Real.sin (θ t)) * azimuthVec (φ t) 1 + θ' * polarVec (θ t) (φ t) 1
      rw [show f' 1 = Real.cos (φ t) * φ' * Real.sin (θ t) +
        Real.sin (φ t) * (Real.cos (θ t) * θ') from rfl, azimuthVec_one, polarVec_one]; ring
    · change f' 2 = (φ' * Real.sin (θ t)) * azimuthVec (φ t) 2 + θ' * polarVec (θ t) (φ t) 2
      rw [show f' 2 = -Real.sin (θ t) * θ' from rfl, azimuthVec_two, polarVec_two]; ring
  have hfun : (fun s ↦ orientationVec (θ s) (φ s)) =
      fun s ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm (f s) :=
    funext fun s ↦ orientationVec_def (θ s) (φ s)
  rw [hfun, ← heq]; exact hcomp

/-! ### Orthogonal Projection and 3D Cross Product (BAC-CAB) -/

/-- Orthogonal projection `(I - p pᵀ) v = v - ⟪p, v⟫ p` onto the plane orthogonal to `p`. -/
noncomputable def orthProj (p v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v - ⟪p, v⟫ • p

theorem orthProj_def (p v : EuclideanSpace ℝ (Fin 3)) : orthProj p v = v - ⟪p, v⟫ • p := by rfl

@[simp]
theorem orthProj_apply (p v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    orthProj p v i = v i - ⟪p, v⟫ * p i := by rfl

/-- If `⟪p, v⟫ = 0`, then `orthProj p v = v`. -/
theorem orthProj_of_inner_eq_zero {p v : EuclideanSpace ℝ (Fin 3)} (h : ⟪p, v⟫ = 0) :
    orthProj p v = v := by rw [orthProj_def, h, zero_smul, sub_zero]

/-- `orthProj p` is linear in scalar multiplication on its second argument. -/
theorem orthProj_smul (p : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    orthProj p (c • v) = c • orthProj p v := by
  rw [orthProj_def, orthProj_def, inner_smul_right, smul_sub, smul_smul]

/-- If `‖p‖ = 1`, then `orthProj p p = 0`. -/
theorem orthProj_self_of_norm_eq_one {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    orthProj p p = 0 := by
  rw [orthProj_def, real_inner_self_eq_norm_sq, hp, one_pow, one_smul, sub_self]

/-- `orthProj p v` is orthogonal to `p` whenever `‖p‖ = 1`. -/
theorem inner_self_orthProj {p v : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    ⟪p, orthProj p v⟫ = 0 := by
  rw [orthProj_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp,
    one_pow, mul_one, sub_self]

/-- Matrix representation `I - p pᵀ` of `orthProj p`. -/
noncomputable def orthProjMatrix (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ)

theorem orthProjMatrix_def (p : EuclideanSpace ℝ (Fin 3)) :
    orthProjMatrix p =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ) := by rfl

@[simp]
theorem orthProjMatrix_apply (p : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    orthProjMatrix p i j = (if i = j then 1 else 0) - p i * p j := by
  simp [orthProjMatrix_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Multiplication by `orthProjMatrix p` agrees coordinatewise with `orthProj p`. -/
theorem mulVec_orthProjMatrix (p v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.mulVec (orthProjMatrix p) (v : Fin 3 → ℝ) = (orthProj p v : Fin 3 → ℝ) := by
  ext i; simp only [Matrix.mulVec, dotProduct, orthProjMatrix_apply, orthProj_apply,
    euclid3_inner_eq, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

/-- Three-dimensional Euclidean cross product `u × v` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ))

theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) := by rfl

@[simp]
theorem cross3_apply (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    cross3 u v i = crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) i := by rfl

private lemma ofLp_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    (cross3 u v : Fin 3 → ℝ) = crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) := by
  ext i; exact cross3_apply u v i

@[simp]
theorem cross3_self (p : EuclideanSpace ℝ (Fin 3)) : cross3 p p = 0 := by ext i; simp [cross3_apply]

@[simp]
theorem cross3_zero (p : EuclideanSpace ℝ (Fin 3)) : cross3 p 0 = 0 := by ext i; simp [cross3_apply]

/-- Scalar multiplication in the second argument of `cross3`. -/
theorem cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by ext i; simp [cross3_apply, map_smul]

/-- Subtraction in the second argument of `cross3`. -/
theorem cross3_sub_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v - w) = cross3 u v - cross3 u w := by ext i; simp [cross3_apply, map_sub]

/-- Addition in the second argument of `cross3`. -/
theorem cross3_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v + w) = cross3 u v + cross3 u w := by ext i; simp [cross3_apply, map_add]

/-- Negation in the second argument of `cross3`. -/
theorem cross3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (-v) = -cross3 u v := by ext i; simp [cross3_apply, map_neg]

/-- `cross3 p` is invariant under orthogonal projection `orthProj p` in its second argument. -/
theorem cross3_orthProj_right (p v : EuclideanSpace ℝ (Fin 3)) :
    cross3 p (orthProj p v) = cross3 p v := by
  rw [orthProj_def, cross3_sub_right, cross3_smul_right, cross3_self, smul_zero, sub_zero]

/-- BAC-CAB vector triple product identity: `p × (u × v) = ⟪p, v⟫ u - ⟪p, u⟫ v`. -/
theorem cross3_cross3_eq_inner_smul_sub (p u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 p (cross3 u v) = ⟪p, v⟫ • u - ⟪p, u⟫ • v := by
  ext i
  have h := congrFun
    (cross_cross_eq_smul_sub_smul' (p : Fin 3 → ℝ) (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) i
  rw [cross3_apply, ofLp_cross3]
  simpa [euclid3_inner_eq, dotProduct, Fin.sum_univ_three, mul_comm] using h

/-- Double cross product with a unit vector `p`: `p × (p × v) = -(I - p pᵀ) v`. -/
theorem cross3_cross3_self_eq_neg_orthProj {p v : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    cross3 p (cross3 p v) = -orthProj p v := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  rw [cross3_cross3_eq_inner_smul_sub, hpp, one_smul, orthProj_def, neg_sub]

/-- For a unit vector `p` and `τ` orthogonal to `p`, `p × (p × τ) = -τ`. -/
theorem cross3_cross3_self_of_orth {p τ : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) (hτ : ⟪p, τ⟫ = 0) : cross3 p (cross3 p τ) = -τ := by
  rw [cross3_cross3_self_eq_neg_orthProj hp, orthProj_of_inner_eq_zero hτ]

private lemma torque_cross3_eq_zero_iff {c : ℝ} (hc : c ≠ 0)
    {p pDot w q : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hpDot : ⟪p, pDot⟫ = 0) :
    (0 : EuclideanSpace ℝ (Fin 3)) = -c • cross3 p (pDot - w) + cross3 p q ↔
      pDot = orthProj p w + c⁻¹ • orthProj p q := by
  constructor
  · intro h
    have hcross := congrArg (cross3 p) h
    simp only [cross3_zero, cross3_add_right, cross3_smul_right,
      cross3_cross3_self_eq_neg_orthProj hp] at hcross
    have hpw : orthProj p (pDot - w) = pDot - orthProj p w := by
      rw [orthProj_def, orthProj_def, inner_sub_right, hpDot, zero_sub, neg_smul]; abel
    rw [hpw] at hcross; ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hcross
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul] at hi ⊢
    have hlin : c * (pDot i - (orthProj p w) i) = (orthProj p q) i := by linarith
    have hdiv : pDot i - (orthProj p w) i = c⁻¹ * (orthProj p q) i := by
      rw [← hlin, inv_mul_cancel_left₀ hc]
    linarith
  · intro hp_eq
    have hsub : pDot - w = -(⟪p, w⟫ • p) + c⁻¹ • orthProj p q := by
      ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hp_eq
      simp only [orthProj_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul] at hi ⊢; linarith
    rw [hsub, cross3_add_right, cross3_neg_right, cross3_smul_right, cross3_self,
      smul_zero, neg_zero, zero_add, cross3_smul_right, cross3_orthProj_right,
      smul_smul, neg_mul, mul_inv_cancel₀ hc, neg_one_smul, neg_add_cancel]

/-! ### Segment Relative Velocity and Exact Integrals over `[-ℓ/2, ℓ/2]` -/

/-- Linearized relative velocity `V(s) = ṙ - u + s (ṗ - (∇ u) p)` along a rod with orientation `p`
parameterized by `s ∈ [-ℓ/2, ℓ/2]`. -/
noncomputable def relVelocity (p rDot u pDot : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  rDot - u + s • (pDot - gradU p)

theorem relVelocity_def (p rDot u pDot : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    relVelocity p rDot u pDot gradU s = rDot - u + s • (pDot - gradU p) := by rfl

@[simp]
theorem relVelocity_apply (p rDot u pDot : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (s : ℝ) (i : Fin 3) :
    relVelocity p rDot u pDot gradU s i = rDot i - u i + s * (pDot i - gradU p i) := by rfl

private lemma intervalIntegral_id_symm (ℓ : ℝ) : ∫ s in (-ℓ / 2)..(ℓ / 2), s = 0 := by
  rw [integral_id]; ring

private lemma intervalIntegral_sq_symm (ℓ : ℝ) : ∫ s in (-ℓ / 2)..(ℓ / 2), s ^ 2 = ℓ ^ 3 / 12 := by
  have h := integral_pow (a := -ℓ / 2) (b := ℓ / 2) 2
  simpa [show (2 : ℕ) + 1 = 3 by norm_num] using h.trans (by ring)

/-- Exact integral of the linearized relative velocity over `[-ℓ/2, ℓ/2]`:
`∫_{-ℓ/2}^{ℓ/2} V(s) ds = ℓ (ṙ - u)`. -/
theorem integral_relVelocity (p rDot u pDot : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ℓ : ℝ) :
    ∫ s in (-ℓ / 2)..(ℓ / 2), relVelocity p rDot u pDot gradU s = ℓ • (rDot - u) := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ rDot - u) MeasureTheory.volume (-ℓ / 2) (ℓ / 2) :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun s : ℝ ↦ s • (pDot - gradU p))
      MeasureTheory.volume (-ℓ / 2) (ℓ / 2) :=
    (continuous_id.smul continuous_const).intervalIntegrable _ _
  simp only [relVelocity_def]
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const, intervalIntegral_id_symm, zero_smul, add_zero,
    show ℓ / 2 - -ℓ / 2 = ℓ by ring]

/-- Exact torque moment integral over `[-ℓ/2, ℓ/2]`:
`∫_{-ℓ/2}^{ℓ/2} s (p × V(s)) ds = (ℓ^3 / 12) (p × (ṗ - (∇ u) p))`. -/
theorem integral_smul_cross3_relVelocity (p rDot u pDot : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (ℓ : ℝ) :
    ∫ s in (-ℓ / 2)..(ℓ / 2), s • cross3 p (relVelocity p rDot u pDot gradU s) =
      (ℓ ^ 3 / 12) • cross3 p (pDot - gradU p) := by
  have hcongr : (fun s : ℝ ↦ s • cross3 p (relVelocity p rDot u pDot gradU s)) =
      fun s : ℝ ↦ s • cross3 p (rDot - u) + (s ^ 2) • cross3 p (pDot - gradU p) := by
    funext s; rw [relVelocity_def, cross3_add_right, cross3_smul_right, smul_add, smul_smul, ← sq]
  have h1 : IntervalIntegrable (fun s : ℝ ↦ s • cross3 p (rDot - u))
      MeasureTheory.volume (-ℓ / 2) (ℓ / 2) :=
    (continuous_id.smul continuous_const).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (s ^ 2) • cross3 p (pDot - gradU p))
      MeasureTheory.volume (-ℓ / 2) (ℓ / 2) :=
    ((continuous_pow 2).smul continuous_const).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, intervalIntegral_id_symm, intervalIntegral_sq_symm,
    zero_smul, zero_add]

/-! ### Bulk Force and Torque Balance Equivalence and Orientation Angle ODEs -/

/-- Equivalence between the bulk force balance `0 = -η ∫_{-ℓ/2}^{ℓ/2} V(s) ds + F_prop p` and
`ṙ = u + (F_prop / (η ℓ)) p` for `η ≠ 0`, `ℓ ≠ 0`. -/
theorem bulkForceBalance_iff {η ℓ F_prop : ℝ} (hη : η ≠ 0) (hℓ : ℓ ≠ 0)
    (p rDot u pDot : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (0 : EuclideanSpace ℝ (Fin 3)) =
        -η • (∫ s in (-ℓ / 2)..(ℓ / 2), relVelocity p rDot u pDot gradU s) + F_prop • p ↔
      rDot = u + (F_prop / (η * ℓ)) • p := by
  rw [integral_relVelocity]; have hηℓ : η * ℓ ≠ 0 := mul_ne_zero hη hℓ
  constructor
  · intro h; ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at hi ⊢
    have hdiv : rDot i - u i = (F_prop / (η * ℓ)) * p i := by
      rw [div_mul_eq_mul_div, eq_div_iff hηℓ]; linarith
    linarith
  · intro hr; ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hr
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at hi ⊢
    rw [show rDot i - u i = F_prop / (η * ℓ) * p i by linarith]
    field_simp [hη, hℓ]; ring

private lemma effRotDiff_sqrt_eq {η ℓ D_rot : ℝ} (hη : 0 < η) (hℓ : 0 < ℓ) :
    (η * (ℓ ^ 3 / 12))⁻¹ * Real.sqrt (2 * D_rot) =
      Real.sqrt (2 * (144 * D_rot / (ℓ ^ 6 * η ^ 2))) := by
  have hpos : 0 ≤ (η * (ℓ ^ 3 / 12))⁻¹ := by positivity
  rw [← Real.sqrt_sq hpos, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; field_simp [hη.ne', hℓ.ne']; ring

/-- Equivalence between the bulk torque balance
`0 = -η ∫_{-ℓ/2}^{ℓ/2} s (p × V(s)) ds + p × √(2 D_rot) Ẇ` and the orientation ODE
`ṗ = (I - p pᵀ)(∇ u) p + √(2 D̂_rot) Ẇ` where `D̂_rot = 144 D_rot / (ℓ^6 η^2)`. -/
theorem bulkTorqueBalance_iff {η ℓ D_rot : ℝ} (hη : 0 < η) (hℓ : 0 < ℓ)
    {p pDot WDot : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) (hpDot : ⟪p, pDot⟫ = 0) (hWDot : ⟪p, WDot⟫ = 0)
    (rDot u : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (0 : EuclideanSpace ℝ (Fin 3)) =
        -η • (∫ s in (-ℓ / 2)..(ℓ / 2), s • cross3 p (relVelocity p rDot u pDot gradU s)) +
          cross3 p (Real.sqrt (2 * D_rot) • WDot) ↔
      pDot = orthProj p (gradU p) + Real.sqrt (2 * (144 * D_rot / (ℓ ^ 6 * η ^ 2))) • WDot := by
  have hc_ne : η * (ℓ ^ 3 / 12) ≠ 0 := by positivity
  rw [integral_smul_cross3_relVelocity, smul_smul, neg_mul,
    torque_cross3_eq_zero_iff hc_ne hp hpDot, orthProj_smul,
    orthProj_of_inner_eq_zero hWDot, smul_smul, effRotDiff_sqrt_eq hη hℓ]

/-- Polar angle rate equation `θ̇ = (∇ u) p · e_θ + √(2 D̂_rot) Ẇ_θ` obtained by projecting
`ṗ = (I - p pᵀ)(∇ u) p + √(2 D̂_rot) Ẇ` onto `e_θ`. -/
theorem polarAngle_rate_eq (θ φ θDot φDot D_hat WDot_φ WDot_θ : ℝ)
    (pDot : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hpDot_frame : pDot = (φDot * Real.sin θ) • azimuthVec φ + θDot • polarVec θ φ)
    (hpDot_ode : pDot = orthProj (orientationVec θ φ) (gradU (orientationVec θ φ)) +
      Real.sqrt (2 * D_hat) • (WDot_φ • azimuthVec φ + WDot_θ • polarVec θ φ)) :
    θDot = ⟪gradU (orientationVec θ φ), polarVec θ φ⟫ + Real.sqrt (2 * D_hat) * WDot_θ := by
  have hinner := congrArg (fun v ↦ ⟪v, polarVec θ φ⟫) (hpDot_frame.symm.trans hpDot_ode)
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_azimuthVec_polarVec, mul_zero, zero_add, inner_polarVec_self, mul_one,
    orthProj_def, inner_sub_left, inner_orientationVec_polarVec, sub_zero] at hinner
  exact hinner

/-- Azimuthal angle rate equation `sin θ φ̇ = (∇ u) p · e_φ + √(2 D̂_rot) Ẇ_φ` obtained by
projecting `ṗ = (I - p pᵀ)(∇ u) p + √(2 D̂_rot) Ẇ` onto `e_φ`. -/
theorem azimuthAngle_sin_rate_eq (θ φ θDot φDot D_hat WDot_φ WDot_θ : ℝ)
    (pDot : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hpDot_frame : pDot = (φDot * Real.sin θ) • azimuthVec φ + θDot • polarVec θ φ)
    (hpDot_ode : pDot = orthProj (orientationVec θ φ) (gradU (orientationVec θ φ)) +
      Real.sqrt (2 * D_hat) • (WDot_φ • azimuthVec φ + WDot_θ • polarVec θ φ)) :
    Real.sin θ * φDot =
      ⟪gradU (orientationVec θ φ), azimuthVec φ⟫ + Real.sqrt (2 * D_hat) * WDot_φ := by
  have hpa : ⟪polarVec θ φ, azimuthVec φ⟫ = 0 := by
    rw [real_inner_comm, inner_azimuthVec_polarVec]
  have hinner := congrArg (fun v ↦ ⟪v, azimuthVec φ⟫) (hpDot_frame.symm.trans hpDot_ode)
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_azimuthVec_self, mul_one, hpa, mul_zero, add_zero,
    orthProj_def, inner_sub_left, inner_orientationVec_azimuthVec, sub_zero] at hinner
  linarith [show φDot * Real.sin θ = Real.sin θ * φDot by ring]

/-- Divided azimuthal angle rate equation `φ̇ = (sin θ)⁻¹ ((∇ u) p · e_φ + √(2 D̂_rot) Ẇ_φ)`
away from the poles `sin θ ≠ 0`. -/
theorem azimuthAngle_rate_eq {θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (φ θDot φDot D_hat WDot_φ WDot_θ : ℝ)
    (pDot : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hpDot_frame : pDot = (φDot * Real.sin θ) • azimuthVec φ + θDot • polarVec θ φ)
    (hpDot_ode : pDot = orthProj (orientationVec θ φ) (gradU (orientationVec θ φ)) +
      Real.sqrt (2 * D_hat) • (WDot_φ • azimuthVec φ + WDot_θ • polarVec θ φ)) :
    φDot = (Real.sin θ)⁻¹ *
      (⟪gradU (orientationVec θ φ), azimuthVec φ⟫ + Real.sqrt (2 * D_hat) * WDot_φ) := by
  rw [← azimuthAngle_sin_rate_eq θ φ θDot φDot D_hat WDot_φ WDot_θ pDot gradU
    hpDot_frame hpDot_ode, inv_mul_cancel_left₀ hsin]

/-! ### Wall Reaction Force and Wall Torque Derivation -/

/-- Confinement-projected translational velocity `(I - q n nᵀ) v = v - (q ⟪n, v⟫) n` with bulk/wall
indicator `q`. -/
noncomputable def constrainedVelocity (q : ℝ) (n v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  v - (q * ⟪n, v⟫) • n

theorem constrainedVelocity_def (q : ℝ) (n v : EuclideanSpace ℝ (Fin 3)) :
    constrainedVelocity q n v = v - (q * ⟪n, v⟫) • n := by rfl

@[simp]
theorem constrainedVelocity_apply (q : ℝ) (n v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    constrainedVelocity q n v i = v i - q * ⟪n, v⟫ * n i := by rfl

/-- In the bulk (`q = 0`), `constrainedVelocity` leaves the velocity unchanged. -/
@[simp]
theorem constrainedVelocity_zero (n v : EuclideanSpace ℝ (Fin 3)) :
    constrainedVelocity 0 n v = v := by rw [constrainedVelocity_def, zero_mul, zero_smul, sub_zero]

/-- At the wall (`q = 1`), `constrainedVelocity` equals the tangential projection `orthProj n v`. -/
@[simp]
theorem constrainedVelocity_one (n v : EuclideanSpace ℝ (Fin 3)) :
    constrainedVelocity 1 n v = orthProj n v := by
  rw [constrainedVelocity_def, one_mul, orthProj_def]

/-- At the wall (`q = 1`) with unit outward normal `‖n‖ = 1`, `constrainedVelocity 1 n v` satisfies
the non-penetration constraint `⟪constrainedVelocity 1 n v, n⟫ = 0`. -/
theorem inner_constrainedVelocity_one_normal {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) : ⟪constrainedVelocity 1 n v, n⟫ = 0 := by
  rw [constrainedVelocity_one, real_inner_comm, inner_self_orthProj hn]

/-- Wall-induced angular velocity term `-q 𝒯 (6 v_prop / ℓ) ⟪n, p⟫ (I - p pᵀ) n`. -/
noncomputable def wallTorqueTerm (q T_wall v_prop ℓ : ℝ)
    (n p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -((q * T_wall * (6 * v_prop / ℓ) * ⟪n, p⟫) • orthProj p n)

theorem wallTorqueTerm_def (q T_wall v_prop ℓ : ℝ) (n p : EuclideanSpace ℝ (Fin 3)) :
    wallTorqueTerm q T_wall v_prop ℓ n p =
      -((q * T_wall * (6 * v_prop / ℓ) * ⟪n, p⟫) • orthProj p n) := by rfl

@[simp]
theorem wallTorqueTerm_apply (q T_wall v_prop ℓ : ℝ)
    (n p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    wallTorqueTerm q T_wall v_prop ℓ n p i =
      -(q * T_wall * (6 * v_prop / ℓ) * ⟪n, p⟫ * orthProj p n i) := by rfl

/-- Normal wall reaction force `F_wall = -(η ℓ ⟪n, u⟫ + F_prop ⟪n, p⟫) n` uniquely determined by
the wall force balance `0 = -η ∫_{-ℓ/2}^{ℓ/2} V(s) ds + F_prop p + F_wall` together with the
non-penetration condition `⟪ṙ, n⟫ = 0` for a unit outward normal `‖n‖ = 1`. -/
theorem wallReactionForce_of_nonPenetration {η ℓ F_prop c : ℝ}
    {n p rDot u pDot F_wall : EuclideanSpace ℝ (Fin 3)}
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (hF_normal : F_wall = c • n) (hnonpen : ⟪rDot, n⟫ = 0)
    (hfb : (0 : EuclideanSpace ℝ (Fin 3)) =
      -η • (∫ s in (-ℓ / 2)..(ℓ / 2), relVelocity p rDot u pDot gradU s) +
        F_prop • p + F_wall) :
    F_wall = -(η * ℓ * ⟪n, u⟫ + F_prop * ⟪n, p⟫) • n := by
  rw [integral_relVelocity] at hfb
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hbal : (η * ℓ) • rDot = (η * ℓ) • u + F_prop • p + F_wall := by
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hfb
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at hi ⊢; linarith
  have hdot := congrArg (fun v ↦ ⟪v, n⟫) hbal
  rw [inner_smul_left, RCLike.conj_to_real, hnonpen, mul_zero, hF_normal] at hdot
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hnn, mul_one] at hdot
  have hun : ⟪u, n⟫ = ⟪n, u⟫ := real_inner_comm n u
  have hpn : ⟪p, n⟫ = ⟪n, p⟫ := real_inner_comm n p
  rw [hun, hpn] at hdot
  rw [hF_normal, show c = -(η * ℓ * ⟪n, u⟫ + F_prop * ⟪n, p⟫) by linarith, neg_smul]

/-- Under no-slip `u = 0`, the wall reaction force simplifies to `F_wall = -(F_prop ⟪n, p⟫) n`. -/
theorem wallReactionForce_noSlip {η ℓ F_prop c : ℝ}
    {n p rDot pDot F_wall : EuclideanSpace ℝ (Fin 3)}
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (hF_normal : F_wall = c • n) (hnonpen : ⟪rDot, n⟫ = 0)
    (hfb : (0 : EuclideanSpace ℝ (Fin 3)) =
      -η • (∫ s in (-ℓ / 2)..(ℓ / 2), relVelocity p rDot 0 pDot gradU s) +
        F_prop • p + F_wall) :
    F_wall = -(F_prop * ⟪n, p⟫) • n := by
  simpa using wallReactionForce_of_nonPenetration gradU hn hF_normal hnonpen hfb

/-- Under no-slip `u = 0` and normal wall reaction `F_wall = -(F_prop ⟪n, p⟫) n`, the center
velocity at the wall is `ṙ = (F_prop / (η ℓ)) (I - n nᵀ) p`. -/
theorem wallCenterVelocity_noSlip {η ℓ F_prop : ℝ} (hη : η ≠ 0) (hℓ : ℓ ≠ 0)
    {n p rDot pDot F_wall : EuclideanSpace ℝ (Fin 3)}
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hF_wall : F_wall = -(F_prop * ⟪n, p⟫) • n)
    (hfb : (0 : EuclideanSpace ℝ (Fin 3)) =
      -η • (∫ s in (-ℓ / 2)..(ℓ / 2), relVelocity p rDot 0 pDot gradU s) +
        F_prop • p + F_wall) :
    rDot = (F_prop / (η * ℓ)) • orthProj n p := by
  rw [integral_relVelocity, hF_wall] at hfb
  have hηℓ : η * ℓ ≠ 0 := mul_ne_zero hη hℓ
  have h1 : (η * ℓ) • rDot = F_prop • orthProj n p := by
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hfb
    simp only [orthProj_apply, PiLp.zero_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at hi ⊢; linarith
  rw [← one_smul ℝ rDot, ← inv_mul_cancel₀ hηℓ, mul_smul, h1, smul_smul, div_eq_inv_mul]

/-- Equivalence between the wall torque balance
`0 = -η ∫_{-ℓ/2}^{ℓ/2} s (p × V(s)) ds + (ℓ / 2) (p × F_wall)` with
`F_wall = -(F_prop ⟪n, p⟫) n` and the wall orientation ODE
`ṗ = (I - p pᵀ)(∇ u) p - (6 (F_prop / (η ℓ)) / ℓ) ⟪n, p⟫ (I - p pᵀ) n`. -/
theorem wallTorqueBalance_iff {η ℓ F_prop : ℝ} (hη : 0 < η) (hℓ : 0 < ℓ)
    {n p rDot u pDot F_wall : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) (hpDot : ⟪p, pDot⟫ = 0) (hF_wall : F_wall = -(F_prop * ⟪n, p⟫) • n)
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (0 : EuclideanSpace ℝ (Fin 3)) =
        -η • (∫ s in (-ℓ / 2)..(ℓ / 2), s • cross3 p (relVelocity p rDot u pDot gradU s)) +
          (ℓ / 2) • cross3 p F_wall ↔
      pDot = orthProj p (gradU p) - ((6 * (F_prop / (η * ℓ)) / ℓ) * ⟪n, p⟫) • orthProj p n := by
  have hc_ne : η * (ℓ ^ 3 / 12) ≠ 0 := by positivity
  have hcoef : (η * (ℓ ^ 3 / 12))⁻¹ * ((ℓ / 2) * -(F_prop * ⟪n, p⟫)) =
      -((6 * (F_prop / (η * ℓ)) / ℓ) * ⟪n, p⟫) := by field_simp [hη.ne', hℓ.ne']; ring
  have hw_cross : (ℓ / 2) • cross3 p F_wall = cross3 p (((ℓ / 2) * -(F_prop * ⟪n, p⟫)) • n) := by
    rw [hF_wall, ← cross3_smul_right, smul_smul]
  rw [integral_smul_cross3_relVelocity, hw_cross, smul_smul, neg_mul,
    torque_cross3_eq_zero_iff hc_ne hp hpDot,
    orthProj_smul, smul_smul, hcoef, neg_smul, sub_eq_add_neg]

/-! ### Supplementary Information Remark 1: Anisotropic Slender-Body Drag -/

/-- Slender-body anisotropic drag matrix `M_η = η_perp ℓ (p pᵀ) + η_par ℓ (I - p pᵀ)`. -/
noncomputable def slenderBodyDragMatrix (η_perp η_par ℓ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (η_perp * ℓ) • Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ) +
    (η_par * ℓ) • orthProjMatrix p

theorem slenderBodyDragMatrix_def (η_perp η_par ℓ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    slenderBodyDragMatrix η_perp η_par ℓ p =
      (η_perp * ℓ) • Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ) +
        (η_par * ℓ) • orthProjMatrix p := by rfl

@[simp]
theorem slenderBodyDragMatrix_apply (η_perp η_par ℓ : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    slenderBodyDragMatrix η_perp η_par ℓ p i j =
      (η_perp * ℓ) * (p i * p j) + (η_par * ℓ) * ((if i = j then 1 else 0) - p i * p j) := by
  simp [slenderBodyDragMatrix_def, Matrix.vecMulVec_apply, orthProjMatrix_apply]

/-- Explicit inverse `M_η⁻¹ = (η_perp ℓ)⁻¹ (p pᵀ) + (η_par ℓ)⁻¹ (I - p pᵀ)` of `M_η`. -/
noncomputable def slenderBodyDragInv (η_perp η_par ℓ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (η_perp * ℓ)⁻¹ • Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ) +
    (η_par * ℓ)⁻¹ • orthProjMatrix p

theorem slenderBodyDragInv_def (η_perp η_par ℓ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    slenderBodyDragInv η_perp η_par ℓ p =
      (η_perp * ℓ)⁻¹ • Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ) +
        (η_par * ℓ)⁻¹ • orthProjMatrix p := by rfl

@[simp]
theorem slenderBodyDragInv_apply (η_perp η_par ℓ : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    slenderBodyDragInv η_perp η_par ℓ p i j =
      (η_perp * ℓ)⁻¹ * (p i * p j) + (η_par * ℓ)⁻¹ * ((if i = j then 1 else 0) - p i * p j) := by
  simp [slenderBodyDragInv_def, Matrix.vecMulVec_apply, orthProjMatrix_apply]

private lemma vecMulVec_self_mul_self {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ) *
        Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ) =
      Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ) := by
  have hpp : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 = 1 := by
    rw [← euclid3_inner_eq, real_inner_self_eq_norm_sq, hp, one_pow]
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three]
  linear_combination (p i * p j) * hpp

private lemma vecMulVec_mul_orthProjMatrix {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ) * orthProjMatrix p = 0 := by
  rw [orthProjMatrix_def, mul_sub, mul_one, vecMulVec_self_mul_self hp, sub_self]

private lemma orthProjMatrix_mul_vecMulVec {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    orthProjMatrix p * Matrix.vecMulVec (p : Fin 3 → ℝ) (p : Fin 3 → ℝ) = 0 := by
  rw [orthProjMatrix_def, sub_mul, one_mul, vecMulVec_self_mul_self hp, sub_self]

private lemma orthProjMatrix_mul_self {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    orthProjMatrix p * orthProjMatrix p = orthProjMatrix p := by
  nth_rw 1 [orthProjMatrix_def]
  rw [sub_mul, one_mul, orthProjMatrix_def, mul_sub, mul_one,
    vecMulVec_self_mul_self hp, sub_self, sub_zero]

/-- Right inverse identity `M_η * M_η⁻¹ = I` for `‖p‖ = 1` and nonzero `η_perp, η_par, ℓ`. -/
theorem slenderBodyDragMatrix_mul_inv {η_perp η_par ℓ : ℝ}
    (hperp : η_perp ≠ 0) (hpar : η_par ≠ 0) (hℓ : ℓ ≠ 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    slenderBodyDragMatrix η_perp η_par ℓ p * slenderBodyDragInv η_perp η_par ℓ p = 1 := by
  rw [slenderBodyDragMatrix_def, slenderBodyDragInv_def, add_mul, mul_add, mul_add,
    smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    vecMulVec_self_mul_self hp, vecMulVec_mul_orthProjMatrix hp,
    orthProjMatrix_mul_vecMulVec hp, orthProjMatrix_mul_self hp,
    smul_zero, smul_zero, add_zero, zero_add,
    mul_inv_cancel₀ (mul_ne_zero hperp hℓ), mul_inv_cancel₀ (mul_ne_zero hpar hℓ),
    one_smul, one_smul, orthProjMatrix_def, add_sub_cancel]

/-- Left inverse identity `M_η⁻¹ * M_η = I` for `‖p‖ = 1` and nonzero `η_perp, η_par, ℓ`. -/
theorem slenderBodyDragInv_mul_matrix {η_perp η_par ℓ : ℝ}
    (hperp : η_perp ≠ 0) (hpar : η_par ≠ 0) (hℓ : ℓ ≠ 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    slenderBodyDragInv η_perp η_par ℓ p * slenderBodyDragMatrix η_perp η_par ℓ p = 1 := by
  rw [slenderBodyDragInv_def, slenderBodyDragMatrix_def, add_mul, mul_add, mul_add,
    smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    vecMulVec_self_mul_self hp, vecMulVec_mul_orthProjMatrix hp,
    orthProjMatrix_mul_vecMulVec hp, orthProjMatrix_mul_self hp,
    smul_zero, smul_zero, add_zero, zero_add,
    inv_mul_cancel₀ (mul_ne_zero hperp hℓ), inv_mul_cancel₀ (mul_ne_zero hpar hℓ),
    one_smul, one_smul, orthProjMatrix_def, add_sub_cancel]

/-- Eigenvalue action `M_η p = (η_perp ℓ) p` along the unit rod orientation `p`. -/
theorem slenderBodyDragMatrix_mulVec_self (η_perp η_par ℓ : ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    Matrix.mulVec (slenderBodyDragMatrix η_perp η_par ℓ p) (p : Fin 3 → ℝ) =
      (η_perp * ℓ) • (p : Fin 3 → ℝ) := by
  have hpp : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 = 1 := by
    rw [← euclid3_inner_eq, real_inner_self_eq_norm_sq, hp, one_pow]
  ext i; simp only [Matrix.mulVec, dotProduct, slenderBodyDragMatrix_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> simp <;> linear_combination (η_perp - η_par) * ℓ * p _ * hpp

/-- Concrete counterexample showing that the length factor `ℓ` in `M_η p = (η_perp ℓ) p` cannot be
omitted when `ℓ ≠ 1` (e.g., `p = orientationVec 0 0`, `η_perp = 1`, `η_par = 2`, `ℓ = 2`). -/
theorem slenderBodyDragMatrix_mulVec_self_ne_without_length :
    Matrix.mulVec (slenderBodyDragMatrix 1 2 2 (orientationVec 0 0))
        (orientationVec 0 0 : Fin 3 → ℝ) ≠
      (1 : ℝ) • (orientationVec 0 0 : Fin 3 → ℝ) := by
  intro h; have h2 := congrFun h 2; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2

/-- Inverse eigenvalue action `M_η⁻¹ p = (η_perp ℓ)⁻¹ p` along the unit rod orientation `p`. -/
theorem slenderBodyDragInv_mulVec_self (η_perp η_par ℓ : ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    Matrix.mulVec (slenderBodyDragInv η_perp η_par ℓ p) (p : Fin 3 → ℝ) =
      (η_perp * ℓ)⁻¹ • (p : Fin 3 → ℝ) := by
  have hpp : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 = 1 := by
    rw [← euclid3_inner_eq, real_inner_self_eq_norm_sq, hp, one_pow]
  ext i; simp only [Matrix.mulVec, dotProduct, slenderBodyDragInv_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_three]
  fin_cases i <;> simp <;> linear_combination ((η_perp * ℓ)⁻¹ - (η_par * ℓ)⁻¹) * p _ * hpp

/-- Transverse projection identity `(I - p pᵀ) M_η = (η_par ℓ) (I - p pᵀ)`. -/
theorem orthProjMatrix_mul_slenderBodyDragMatrix (η_perp η_par ℓ : ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    orthProjMatrix p * slenderBodyDragMatrix η_perp η_par ℓ p =
      (η_par * ℓ) • orthProjMatrix p := by
  rw [slenderBodyDragMatrix_def, mul_add, mul_smul_comm, mul_smul_comm,
    orthProjMatrix_mul_vecMulVec hp, orthProjMatrix_mul_self hp, smul_zero, zero_add]

/-- Anisotropic wall reaction force `F_wall = -(F_prop / (η_perp ℓ)) ⟪n, p⟫ M_η n` under no-slip
`u = 0` and non-penetration `⟪ṙ, n⟫ = 0`. -/
theorem slenderBody_wallReactionForce {η_perp η_par ℓ F_prop c : ℝ}
    (hperp : η_perp ≠ 0) (hpar : η_par ≠ 0) (hℓ : ℓ ≠ 0)
    {n p rDot F_wall : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hnonpen : ⟪rDot, n⟫ = 0)
    (hF_ansatz : (F_wall : Fin 3 → ℝ) =
      c • Matrix.mulVec (slenderBodyDragMatrix η_perp η_par ℓ p) (n : Fin 3 → ℝ))
    (hr : rDot = (F_prop / (η_perp * ℓ)) • p + (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (Matrix.mulVec (slenderBodyDragInv η_perp η_par ℓ p) (F_wall : Fin 3 → ℝ))) :
    (F_wall : Fin 3 → ℝ) = -((F_prop / (η_perp * ℓ)) * ⟪n, p⟫) •
      Matrix.mulVec (slenderBodyDragMatrix η_perp η_par ℓ p) (n : Fin 3 → ℝ) := by
  have hinv_F : Matrix.mulVec (slenderBodyDragInv η_perp η_par ℓ p) (F_wall : Fin 3 → ℝ) =
      c • (n : Fin 3 → ℝ) := by
    rw [hF_ansatz, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      slenderBodyDragInv_mul_matrix hperp hpar hℓ hp, Matrix.one_mulVec]
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hr_simp : rDot = (F_prop / (η_perp * ℓ)) • p + c • n := by
    ext i; simpa [hr] using congrFun hinv_F i
  have hdot := congrArg (fun v ↦ ⟪v, n⟫) hr_simp
  rw [hnonpen] at hdot
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hnn, mul_one] at hdot
  have hc : c = -((F_prop / (η_perp * ℓ)) * ⟪n, p⟫) := by rw [real_inner_comm] at hdot; linarith
  rw [hF_ansatz, hc, neg_smul]

/-- Anisotropic slender-body viscous torque identity: the parallel drag component vanishes under
`p × ·`, reducing the viscous torque to `-η_par ∫_{-ℓ/2}^{ℓ/2} s (p × V(s)) ds`. -/
theorem slenderBody_viscousTorque_eq (η_perp η_par ℓ : ℝ)
    (p rDot u pDot : EuclideanSpace ℝ (Fin 3))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    -η_perp • (∫ s in (-ℓ / 2)..(ℓ / 2),
          s • cross3 p (relVelocity p rDot u pDot gradU s -
            orthProj p (relVelocity p rDot u pDot gradU s))) -
        η_par • (∫ s in (-ℓ / 2)..(ℓ / 2),
          s • cross3 p (orthProj p (relVelocity p rDot u pDot gradU s))) =
      -η_par • (∫ s in (-ℓ / 2)..(ℓ / 2), s • cross3 p (relVelocity p rDot u pDot gradU s)) := by
  have hpar_zero : (fun s : ℝ ↦ s • cross3 p (relVelocity p rDot u pDot gradU s -
      orthProj p (relVelocity p rDot u pDot gradU s))) =
        fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 3)) := by
    funext s; rw [cross3_sub_right, cross3_orthProj_right, sub_self, smul_zero]
  have horth_eq : (fun s : ℝ ↦ s • cross3 p (orthProj p (relVelocity p rDot u pDot gradU s))) =
      fun s : ℝ ↦ s • cross3 p (relVelocity p rDot u pDot gradU s) := by
    funext s; rw [cross3_orthProj_right]
  rw [hpar_zero, horth_eq, intervalIntegral.integral_zero, smul_zero, zero_sub, neg_smul]

/-- Exact equivalence of the slender-body wall torque balance (with anisotropic drag `M_η`) to the
isotropic wall-torque orientation equation with `η = η_perp`. -/
theorem slenderBody_wallTorqueBalance_iff {η_perp η_par ℓ F_prop : ℝ}
    (hperp : 0 < η_perp) (hpar : 0 < η_par) (hℓ : 0 < ℓ)
    {n p rDot u pDot F_wall : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) (hpDot : ⟪p, pDot⟫ = 0)
    (hF_wall : (F_wall : Fin 3 → ℝ) = -((F_prop / (η_perp * ℓ)) * ⟪n, p⟫) •
      Matrix.mulVec (slenderBodyDragMatrix η_perp η_par ℓ p) (n : Fin 3 → ℝ))
    (gradU : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (0 : EuclideanSpace ℝ (Fin 3)) =
        -η_par • (∫ s in (-ℓ / 2)..(ℓ / 2), s • cross3 p (relVelocity p rDot u pDot gradU s)) +
          (ℓ / 2) • cross3 p F_wall ↔
      pDot = orthProj p (gradU p) -
        ((6 * (F_prop / (η_perp * ℓ)) / ℓ) * ⟪n, p⟫) • orthProj p n := by
  have horth_F : orthProj p F_wall =
      -((F_prop / (η_perp * ℓ)) * ⟪n, p⟫ * (η_par * ℓ)) • orthProj p n := by
    ext i; have h1 := congrFun (mulVec_orthProjMatrix p F_wall) i
    rw [hF_wall, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      orthProjMatrix_mul_slenderBodyDragMatrix η_perp η_par ℓ hp,
      Matrix.smul_mulVec, mulVec_orthProjMatrix] at h1
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using h1.symm
  have hcross_F : cross3 p F_wall =
      cross3 p ((-((F_prop / (η_perp * ℓ)) * ⟪n, p⟫ * (η_par * ℓ))) • n) := by
    rw [← cross3_orthProj_right p F_wall, horth_F, cross3_smul_right,
      cross3_orthProj_right, ← cross3_smul_right]
  have hc_ne : η_par * (ℓ ^ 3 / 12) ≠ 0 := by positivity
  have hcoef : (η_par * (ℓ ^ 3 / 12))⁻¹ *
      ((ℓ / 2) * -((F_prop / (η_perp * ℓ)) * ⟪n, p⟫ * (η_par * ℓ))) =
        -((6 * (F_prop / (η_perp * ℓ)) / ℓ) * ⟪n, p⟫) := by
    field_simp [hperp.ne', hpar.ne', hℓ.ne']; ring
  have hw_cross : (ℓ / 2) • cross3 p F_wall =
      cross3 p (((ℓ / 2) * -((F_prop / (η_perp * ℓ)) * ⟪n, p⟫ * (η_par * ℓ))) • n) := by
    rw [hcross_F, ← cross3_smul_right, smul_smul]
  rw [integral_smul_cross3_relVelocity, hw_cross, smul_smul, neg_mul,
    torque_cross3_eq_zero_iff hc_ne hp hpDot,
    orthProj_smul, smul_smul, hcoef, neg_smul, sub_eq_add_neg]

end

end Papers.arxiv_2409_04950
