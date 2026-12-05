module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Heydarnia, Jolan Wauters, Tom Lefebvre,
   Guillaume Crevecoeur, "Optimal Path Planning of Airborne Wind Energy Systems with a Flexible
   Tether", arXiv:2407.14258, https://arxiv.org/abs/2407.14258. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models, statements, and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Airborne Wind Energy System Frame Kinematics and Coordinate Jacobians

This module formalizes the kinematic parameterization of reference frames, Euler-angle attitude
kinematics, and spherical-coordinate position and velocity kinematics on genuine
`Matrix.specialOrthogonalGroup (Fin 3) ℝ` ($\mathrm{SO}(3)$) and `EuclideanSpace ℝ (Fin 3)`
($\mathbb{R}^3$) carriers:

1. **Elementary rotations and $\mathrm{SO}(3)$ action**: `Papers.arxiv_2407_14258.rotX`,
`Papers.arxiv_2407_14258.rotY`, `Papers.arxiv_2407_14258.rotZ`
   (with matrix realizations `Papers.arxiv_2407_14258.rotXMat`,
   `Papers.arxiv_2407_14258.rotYMat`, `Papers.arxiv_2407_14258.rotZMat`), one-parameter
   subgroup laws (`_zero`, `_add`, `_neg`), the orientation-preserving linear isometry action
   `Papers.arxiv_2407_14258.so3LinearIsometryEquiv`, and the Lie-algebra hat isomorphism
   `Papers.arxiv_2407_14258.so3Hat` satisfying
   skew-symmetry, cross-product action `so3Hat ω *ᵥ v = ω × v`, and conjugation equivariance.
2. **Differential kinematics of elementary rotations**: entrywise `HasDerivAt` and matrix
   derivative identities $\frac{d}{dt} R_a(q(t)) = q'(t) R_a(q(t)) \widehat{e_a}$ for
   $a \in \{x, y, z\}$.
3. **Reference frames**: body-to-inertial ($\mathcal{B} \to \mathcal{O}$) attitude
   `Papers.arxiv_2407_14258.attitudeOB`, wind-to-inertial ($\mathcal{W} \to \mathcal{O}$) frame
   `Papers.arxiv_2407_14258.windFrameOW`
   (aligning the wind $x$-axis at azimuth $\zeta$ and pointing the wind $z$-axis upward opposite
   the inertial downward $z$-axis), and tether-to-wind ($\mathcal{T} \to \mathcal{W}$) frame
   `Papers.arxiv_2407_14258.tetherFrameWT` (whose local $z$-axis equals
   `-Papers.arxiv_2407_14258.sphericalDir lam η`, pointing from the
   aircraft toward the origin).
4. **Euler body-rate Jacobian and discrepancy note**: exact geometric Jacobian
   `Papers.arxiv_2407_14258.eulerBodyJacobian` satisfying $\dot{R} = R \widehat{J(\theta,
   \psi)\dot{q}_a}$ and
   $\det J = \cos\theta$, alongside the literally printed Jacobian
   `Papers.arxiv_2407_14258.printedEulerJacobian`
   and counterexamples at $(\theta, \psi) = (\pi/2, \pi/4)$.
5. **Spherical position and velocity Jacobian**: aircraft position
`Papers.arxiv_2407_14258.sphericalPosW`, literal
   spherical velocity Jacobian `Papers.arxiv_2407_14258.sphericalVelocityJacobian` (for $(\dot{r},
   \dot{\lambda},
   \dot{\eta})$) and coordinate-ordered Jacobian
   `Papers.arxiv_2407_14258.sphericalVelocityJacobianOrdered` (for
   $(\dot{\lambda}, \dot{\eta}, \dot{r})$), determinant $r^2 \cos\eta$, speed-squared identity,
   and counterexample to applying the literal matrix to $(\dot{\lambda}, \dot{\eta}, \dot{r})$.

## Main declarations

- `Papers.arxiv_2407_14258.rotXMat`, `Papers.arxiv_2407_14258.rotYMat`,
  `Papers.arxiv_2407_14258.rotZMat`, `Papers.arxiv_2407_14258.rotX`,
  `Papers.arxiv_2407_14258.rotY`, `Papers.arxiv_2407_14258.rotZ`:
  elementary coordinate-axis rotations in $\mathrm{SO}(3)$ with one-parameter group laws.
- `Papers.arxiv_2407_14258.so3LinearIsometryEquiv`, `Papers.arxiv_2407_14258.so3Hat`,
  `Papers.arxiv_2407_14258.so3Hat_mulVec_eq_cross3`,
  `Papers.arxiv_2407_14258.so3Hat_conj`: Euclidean isometry action and $\mathfrak{so}(3)$ hat
  isomorphism.
- `Papers.arxiv_2407_14258.hasDerivAt_rotXMat_apply`,
  `Papers.arxiv_2407_14258.hasDerivAt_rotYMat_apply`,
  `Papers.arxiv_2407_14258.hasDerivAt_rotZMat_apply`: entrywise derivatives of elementary rotation
  matrices.
- `Papers.arxiv_2407_14258.attitudeOB`, `Papers.arxiv_2407_14258.windFrameOW`,
  `Papers.arxiv_2407_14258.inv_windFrameOW_eq_self`, `Papers.arxiv_2407_14258.tetherFrameWT`,
  `Papers.arxiv_2407_14258.sphericalDir`: body, wind, and tether reference frames and unit radial
  direction vector.
- `Papers.arxiv_2407_14258.eulerBodyJacobian`,
  `Papers.arxiv_2407_14258.hasDerivAt_attitudeOB_eq_mul_so3Hat`,
  `Papers.arxiv_2407_14258.det_eulerBodyJacobian`,
  `Papers.arxiv_2407_14258.printedEulerJacobian`: exact and printed Euler Jacobians.
- `Papers.arxiv_2407_14258.sphericalPosW`, `Papers.arxiv_2407_14258.sphericalVelocityJacobian`,
  `Papers.arxiv_2407_14258.sphericalVelocityJacobianOrdered`,
  `Papers.arxiv_2407_14258.hasDerivAt_sphericalPosW`,
  `Papers.arxiv_2407_14258.hasDerivAt_sphericalPosW_ordered`: spherical kinematics and Jacobians.

## Source correspondence

- `clean_main.tex` lines 70–75 (Eq. (1)): `Papers.arxiv_2407_14258.attitudeOB`.
- `clean_main.tex` lines 76–85 (`\label{eq:euler}`, Eq. (2)):
  `Papers.arxiv_2407_14258.eulerBodyJacobian`,
  `Papers.arxiv_2407_14258.hasDerivAt_attitudeOB_eq_mul_so3Hat`,
  `Papers.arxiv_2407_14258.printedEulerJacobian`.
- `clean_main.tex` lines 87–90 (Eq. (3)): `Papers.arxiv_2407_14258.windFrameOW`,
  `Papers.arxiv_2407_14258.windFrameOW_basis_zero`,
  `Papers.arxiv_2407_14258.windFrameOW_basis_two`.
- `clean_main.tex` lines 92–95 (Eq. (4)): `Papers.arxiv_2407_14258.tetherFrameWT`,
  `Papers.arxiv_2407_14258.sphericalDir`,
  `Papers.arxiv_2407_14258.tetherFrameWT_col_two_eq_neg_sphericalDir`.
- `clean_main.tex` lines 92, 97–105 (`\label{eq:position}`, Eq. (5)):
  `Papers.arxiv_2407_14258.sphericalPosW`,
  `Papers.arxiv_2407_14258.sphericalVelocityJacobian`,
  `Papers.arxiv_2407_14258.sphericalVelocityJacobianOrdered`,
  `Papers.arxiv_2407_14258.hasDerivAt_sphericalPosW`,
  `Papers.arxiv_2407_14258.hasDerivAt_sphericalPosW_ordered`.

## Formalization Notes

1. In `clean_main.tex` lines 79–83 (`\label{eq:euler}`, Eq. (2)), the first column of the
   Euler-angle body angular-velocity Jacobian is printed as $(c_\theta c_\psi, -s_\psi,
   s_\theta c_\psi)^\top$ rather than $(c_\theta c_\psi, -c_\theta s_\psi, s_\theta)^\top$.
   Consequently its first two columns are not orthogonal for $\theta = \pi/2, \psi = \pi/4$,
   its determinant evaluates to $1/2 \neq 0$ at the $\theta = \pi/2$ gimbal-lock singularity,
   and it disagrees with $\dot{R} = R \widehat{\omega}$
   (`Papers.arxiv_2407_14258.printedEulerJacobian_col_not_orthogonal`,
   `Papers.arxiv_2407_14258.det_printedEulerJacobian_gimbal_lock_ne_zero`,
   `Papers.arxiv_2407_14258.not_hasDerivAt_attitudeOB_printedEulerJacobian`).
2. In `clean_main.tex` line 92, $\mathbf{q}_{\mathrm{s}}$ is ordered as
   $(\lambda, \eta, r)^\top$, whereas lines 100–104 (`\label{eq:position}`, Eq. (5)) write the
   Jacobian columns in $(r, \lambda, \eta)$ order
   (`Papers.arxiv_2407_14258.not_hasDerivAt_sphericalPosW_literal_order`).
-/

@[expose] public section

open Matrix WithLp
open scoped EuclideanSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2407_14258

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section SO3AndElementaryRotations

private lemma hasDerivAt_euclidean_iff {f : ℝ → ℝ³} {f' : ℝ³} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ (f s).ofLp i) (f'.ofLp i) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun i ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.toSpanSingleton ℝ (f'.ofLp i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

private lemma hasDerivAt_matrix_mul_entry {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' B' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hA : ∀ i j : Fin 3, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j : Fin 3, HasDerivAt (fun s ↦ B s i j) (B' i j) t)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  have hmul : (fun s ↦ (A s * B s) i j) =
      fun s ↦ A s i 0 * B s 0 j + A s i 1 * B s 1 j + A s i 2 * B s 2 j := by
    ext s
    simp [Matrix.mul_apply, Fin.sum_univ_three, add_assoc]
  rw [hmul]
  have hd := (((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))).add
    ((hA i 2).mul (hB 2 j))
  refine hd.congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma so3_mem_of_entries {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : M * Mᵀ = 1) (hdet : M.det = 1) :
    M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr horth, hdet⟩

/-- Coercing the inverse of an element of `SO(3)` to a `3 × 3` real matrix gives the
transpose of the underlying matrix. -/
@[simp]
theorem coe_inv_so3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ :=
  rfl

/-- Elementary `3 × 3` rotation matrix about the $x$-axis by angle `φ`. -/
noncomputable def rotXMat (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 1 then Real.cos φ else if j = 2 then -Real.sin φ else 0)
    else (if j = 1 then Real.sin φ else if j = 2 then Real.cos φ else 0)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rotXMat`. -/
theorem rotXMat_def (φ : ℝ) :
    rotXMat φ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 1 then Real.cos φ else if j = 2 then -Real.sin φ else 0)
      else (if j = 1 then Real.sin φ else if j = 2 then Real.cos φ else 0) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2407_14258.rotXMat`. -/
@[simp]
theorem rotXMat_apply (φ : ℝ) (i j : Fin 3) :
    rotXMat φ i j =
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 1 then Real.cos φ else if j = 2 then -Real.sin φ else 0)
      else (if j = 1 then Real.sin φ else if j = 2 then Real.cos φ else 0) :=
  rfl

/-- `Papers.arxiv_2407_14258.rotXMat φ` lies in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotXMat_mem_specialOrthogonalGroup (φ : ℝ) :
    rotXMat φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine so3_mem_of_entries ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination Real.cos_sq_add_sin_sq φ
    · ring
    · ring
    · linear_combination Real.sin_sq_add_cos_sq φ
  · rw [Matrix.det_fin_three]
    simp only [rotXMat_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul,
      sub_zero, add_zero]
    linear_combination Real.cos_sq_add_sin_sq φ

/-- Elementary `3 × 3` rotation matrix about the $y$-axis by angle `θ`. -/
noncomputable def rotYMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else if j = 2 then Real.sin θ else 0)
    else if i = 1 then (if j = 1 then 1 else 0)
    else (if j = 0 then -Real.sin θ else if j = 2 then Real.cos θ else 0)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rotYMat`. -/
theorem rotYMat_def (θ : ℝ) :
    rotYMat θ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos θ else if j = 2 then Real.sin θ else 0)
      else if i = 1 then (if j = 1 then 1 else 0)
      else (if j = 0 then -Real.sin θ else if j = 2 then Real.cos θ else 0) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2407_14258.rotYMat`. -/
@[simp]
theorem rotYMat_apply (θ : ℝ) (i j : Fin 3) :
    rotYMat θ i j =
      if i = 0 then (if j = 0 then Real.cos θ else if j = 2 then Real.sin θ else 0)
      else if i = 1 then (if j = 1 then 1 else 0)
      else (if j = 0 then -Real.sin θ else if j = 2 then Real.cos θ else 0) :=
  rfl

/-- `Papers.arxiv_2407_14258.rotYMat θ` lies in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotYMat_mem_specialOrthogonalGroup (θ : ℝ) :
    rotYMat θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine so3_mem_of_entries ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination Real.cos_sq_add_sin_sq θ
    · ring
    · ring
    · linear_combination Real.sin_sq_add_cos_sq θ
  · rw [Matrix.det_fin_three]
    simp only [rotYMat_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      zero_mul, sub_zero, add_zero]
    linear_combination Real.cos_sq_add_sin_sq θ

/-- Elementary `3 × 3` rotation matrix about the $z$-axis by angle `ψ`. -/
noncomputable def rotZMat (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos ψ else if j = 1 then -Real.sin ψ else 0)
    else if i = 1 then (if j = 0 then Real.sin ψ else if j = 1 then Real.cos ψ else 0)
    else (if j = 2 then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rotZMat`. -/
theorem rotZMat_def (ψ : ℝ) :
    rotZMat ψ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos ψ else if j = 1 then -Real.sin ψ else 0)
      else if i = 1 then (if j = 0 then Real.sin ψ else if j = 1 then Real.cos ψ else 0)
      else (if j = 2 then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2407_14258.rotZMat`. -/
@[simp]
theorem rotZMat_apply (ψ : ℝ) (i j : Fin 3) :
    rotZMat ψ i j =
      if i = 0 then (if j = 0 then Real.cos ψ else if j = 1 then -Real.sin ψ else 0)
      else if i = 1 then (if j = 0 then Real.sin ψ else if j = 1 then Real.cos ψ else 0)
      else (if j = 2 then 1 else 0) :=
  rfl

/-- `Papers.arxiv_2407_14258.rotZMat ψ` lies in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotZMat_mem_specialOrthogonalGroup (ψ : ℝ) :
    rotZMat ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine so3_mem_of_entries ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination Real.cos_sq_add_sin_sq ψ
    · ring
    · ring
    · linear_combination Real.sin_sq_add_cos_sq ψ
  · rw [Matrix.det_fin_three]
    simp only [rotZMat_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      zero_mul, sub_zero, add_zero]
    linear_combination Real.cos_sq_add_sin_sq ψ

/-- Elementary rotation about the $x$-axis as an element of `SO(3)`. -/
noncomputable def rotX (φ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotXMat φ, rotXMat_mem_specialOrthogonalGroup φ⟩

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rotX`. -/
theorem rotX_def (φ : ℝ) :
    rotX φ = ⟨rotXMat φ, rotXMat_mem_specialOrthogonalGroup φ⟩ :=
  rfl

/-- Underlying `3 × 3` matrix of `Papers.arxiv_2407_14258.rotX φ`. -/
@[simp]
theorem coe_rotX (φ : ℝ) : (rotX φ : Matrix (Fin 3) (Fin 3) ℝ) = rotXMat φ :=
  rfl

/-- Zero-angle $x$-rotation is the identity element of `SO(3)`. -/
@[simp]
theorem rotX_zero : rotX 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Angle addition law for $x$-axis rotations in `SO(3)`. -/
theorem rotX_add (a b : ℝ) : rotX (a + b) = rotX a * rotX b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- Negating the angle of an $x$-axis rotation yields its group inverse in `SO(3)`. -/
@[simp]
theorem rotX_neg (a : ℝ) : rotX (-a) = (rotX a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rotX_add, neg_add_cancel, rotX_zero]

/-- Elementary rotation about the $y$-axis as an element of `SO(3)`. -/
noncomputable def rotY (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotYMat θ, rotYMat_mem_specialOrthogonalGroup θ⟩

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rotY`. -/
theorem rotY_def (θ : ℝ) :
    rotY θ = ⟨rotYMat θ, rotYMat_mem_specialOrthogonalGroup θ⟩ :=
  rfl

/-- Underlying `3 × 3` matrix of `Papers.arxiv_2407_14258.rotY θ`. -/
@[simp]
theorem coe_rotY (θ : ℝ) : (rotY θ : Matrix (Fin 3) (Fin 3) ℝ) = rotYMat θ :=
  rfl

/-- Zero-angle $y$-rotation is the identity element of `SO(3)`. -/
@[simp]
theorem rotY_zero : rotY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Angle addition law for $y$-axis rotations in `SO(3)`. -/
theorem rotY_add (a b : ℝ) : rotY (a + b) = rotY a * rotY b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- Negating the angle of a $y$-axis rotation yields its group inverse in `SO(3)`. -/
@[simp]
theorem rotY_neg (a : ℝ) : rotY (-a) = (rotY a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rotY_add, neg_add_cancel, rotY_zero]

/-- Elementary rotation about the $z$-axis as an element of `SO(3)`. -/
noncomputable def rotZ (ψ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotZMat ψ, rotZMat_mem_specialOrthogonalGroup ψ⟩

/-- Definitional unfolding of `Papers.arxiv_2407_14258.rotZ`. -/
theorem rotZ_def (ψ : ℝ) :
    rotZ ψ = ⟨rotZMat ψ, rotZMat_mem_specialOrthogonalGroup ψ⟩ :=
  rfl

/-- Underlying `3 × 3` matrix of `Papers.arxiv_2407_14258.rotZ ψ`. -/
@[simp]
theorem coe_rotZ (ψ : ℝ) : (rotZ ψ : Matrix (Fin 3) (Fin 3) ℝ) = rotZMat ψ :=
  rfl

/-- Zero-angle $z$-rotation is the identity element of `SO(3)`. -/
@[simp]
theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Angle addition law for $z$-axis rotations in `SO(3)`. -/
theorem rotZ_add (a b : ℝ) : rotZ (a + b) = rotZ a * rotZ b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- Negating the angle of a $z$-axis rotation yields its group inverse in `SO(3)`. -/
@[simp]
theorem rotZ_neg (a : ℝ) : rotZ (-a) = (rotZ a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rotZ_add, neg_add_cancel, rotZ_zero]

end SO3AndElementaryRotations

section SO3ActionAndLieAlgebra

/-- Orientation-preserving linear isometry equivalence of `EuclideanSpace ℝ (Fin 3)` induced
by an element of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
noncomputable def so3LinearIsometryEquiv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun v := toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp)
  invFun v := toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ v.ofLp)
  left_inv v := by
    ext i
    have h : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
      (mem_orthogonalGroup_iff' _ _).mp R.2.1
    simp [Matrix.mulVec_mulVec, h]
  right_inv v := by
    ext i
    have h : (R : Matrix (Fin 3) (Fin 3) ℝ) * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
      (mem_orthogonalGroup_iff _ _).mp R.2.1
    simp [Matrix.mulVec_mulVec, h]
  map_add' u v := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c v := by
    ext i
    simp [Matrix.mulVec_smul]
  norm_map' v := by
    have hsq : ‖toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have h1 : (∑ i : Fin 3, ((toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) : ℝ³) i) ^ 2) =
          ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) ⬝ᵥ
            ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) := by
        simp [dotProduct, sq]
      have h2 : (∑ i : Fin 3, (v i) ^ 2) = v.ofLp ⬝ᵥ v.ofLp := by
        simp [dotProduct, sq]
      have hR : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        (mem_orthogonalGroup_iff' _ _).mp R.2.1
      rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hR,
        one_mulVec]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Definitional unfolding of `Papers.arxiv_2407_14258.so3LinearIsometryEquiv`. -/
theorem so3LinearIsometryEquiv_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ⇑(so3LinearIsometryEquiv R) =
      fun v : ℝ³ ↦ toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) :=
  rfl

/-- Action of `Papers.arxiv_2407_14258.so3LinearIsometryEquiv R` on a Euclidean vector `v`. -/
@[simp]
theorem so3LinearIsometryEquiv_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : ℝ³) :
    so3LinearIsometryEquiv R v = toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) :=
  rfl

/-- Inverse action of `Papers.arxiv_2407_14258.so3LinearIsometryEquiv R` on a Euclidean vector
`v`. -/
@[simp]
theorem so3LinearIsometryEquiv_symm_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : ℝ³) :
    (so3LinearIsometryEquiv R).symm v = toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ v.ofLp) :=
  rfl

/-- `Papers.arxiv_2407_14258.so3LinearIsometryEquiv` maps the identity matrix in `SO(3)` to the
identity
isometry. -/
@[simp]
theorem so3LinearIsometryEquiv_one : so3LinearIsometryEquiv 1 = 1 := by
  ext v i
  simp

/-- `Papers.arxiv_2407_14258.so3LinearIsometryEquiv` preserves multiplication in `SO(3)`. -/
theorem so3LinearIsometryEquiv_mul (R S : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3LinearIsometryEquiv (R * S) = so3LinearIsometryEquiv R * so3LinearIsometryEquiv S := by
  ext v i
  simp [Matrix.mulVec_mulVec]

/-- Applied form of multiplicativity for `Papers.arxiv_2407_14258.so3LinearIsometryEquiv`. -/
theorem so3LinearIsometryEquiv_mul_apply (R S : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : ℝ³) :
    so3LinearIsometryEquiv (R * S) v =
      so3LinearIsometryEquiv R (so3LinearIsometryEquiv S v) := by
  rw [so3LinearIsometryEquiv_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- `Papers.arxiv_2407_14258.so3LinearIsometryEquiv` preserves group inverses in `SO(3)`. -/
@[simp]
theorem so3LinearIsometryEquiv_inv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3LinearIsometryEquiv R⁻¹ = (so3LinearIsometryEquiv R)⁻¹ := by
  ext v i
  simp [LinearIsometryEquiv.coe_inv]

/-- Every rotation in `SO(3)` preserves the Euclidean $3$-space cross product. -/
theorem so3LinearIsometryEquiv_cross3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : ℝ³) :
    so3LinearIsometryEquiv R (InnerProductGeometry.cross3 u v) =
      InnerProductGeometry.cross3 (so3LinearIsometryEquiv R u) (so3LinearIsometryEquiv R v) := by
  refine ext_inner_left ℝ fun w ↦ ?_
  have htriple : ∀ a b c : ℝ³,
      InnerProductGeometry.tripleProduct3 (so3LinearIsometryEquiv R a)
        (so3LinearIsometryEquiv R b) (so3LinearIsometryEquiv R c) =
        InnerProductGeometry.tripleProduct3 a b c := by
    intro a b c
    rw [InnerProductGeometry.tripleProduct3_def, InnerProductGeometry.tripleProduct3_def,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, dotProduct_comm _ (so3LinearIsometryEquiv R a).ofLp,
      dotProduct_comm _ a.ofLp]
    simp only [InnerProductGeometry.ofLp_cross3, so3LinearIsometryEquiv_apply, ofLp_toLp,
      triple_product_eq_det]
    have hmat : Matrix.of ![((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ a.ofLp),
        ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ b.ofLp),
        ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ c.ofLp)] =
        Matrix.of ![a.ofLp, b.ofLp, c.ofLp] * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
      ext i j
      fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    change Matrix.det (Matrix.of ![((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ a.ofLp),
        ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ b.ofLp),
        ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ c.ofLp)]) =
      Matrix.det (Matrix.of ![a.ofLp, b.ofLp, c.ofLp])
    rw [hmat, det_mul, det_transpose, (mem_specialOrthogonalGroup_iff.mp R.2).2, mul_one]
  have hw := htriple ((so3LinearIsometryEquiv R).symm w) u v
  rw [LinearIsometryEquiv.apply_symm_apply] at hw
  have hlhs : ⟪w, so3LinearIsometryEquiv R (InnerProductGeometry.cross3 u v)⟫ =
      InnerProductGeometry.tripleProduct3 ((so3LinearIsometryEquiv R).symm w) u v := by
    conv_lhs => rw [← (so3LinearIsometryEquiv R).apply_symm_apply w,
      LinearIsometryEquiv.inner_map_map]
    rw [← InnerProductGeometry.tripleProduct3_def]
  rw [hlhs, ← hw, InnerProductGeometry.tripleProduct3_def]

/-- The Lie-algebra hat linear map $\widehat{\cdot} : \mathbb{R}^3 \to \mathfrak{so}(3)$,
sending $\omega$ to the skew-symmetric matrix such that $\widehat{\omega} v = \omega \times v$. -/
def so3Hat : ℝ³ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun ω := Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then -ω.ofLp 2 else if j = 2 then ω.ofLp 1 else 0)
    else if i = 1 then (if j = 0 then ω.ofLp 2 else if j = 2 then -ω.ofLp 0 else 0)
    else (if j = 0 then -ω.ofLp 1 else if j = 1 then ω.ofLp 0 else 0)
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c ω := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Definitional unfolding of `Papers.arxiv_2407_14258.so3Hat`. -/
theorem so3Hat_def (ω : ℝ³) :
    so3Hat ω = Matrix.of fun i j ↦
      if i = 0 then (if j = 1 then -ω.ofLp 2 else if j = 2 then ω.ofLp 1 else 0)
      else if i = 1 then (if j = 0 then ω.ofLp 2 else if j = 2 then -ω.ofLp 0 else 0)
      else (if j = 0 then -ω.ofLp 1 else if j = 1 then ω.ofLp 0 else 0) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2407_14258.so3Hat`. -/
@[simp]
theorem so3Hat_apply (ω : ℝ³) (i j : Fin 3) :
    so3Hat ω i j =
      if i = 0 then (if j = 1 then -ω.ofLp 2 else if j = 2 then ω.ofLp 1 else 0)
      else if i = 1 then (if j = 0 then ω.ofLp 2 else if j = 2 then -ω.ofLp 0 else 0)
      else (if j = 0 then -ω.ofLp 1 else if j = 1 then ω.ofLp 0 else 0) :=
  rfl

/-- `Papers.arxiv_2407_14258.so3Hat ω` is skew-symmetric: $(\widehat{\omega})^\top =
-\widehat{\omega}$. -/
@[simp]
theorem so3Hat_transpose (ω : ℝ³) : (so3Hat ω)ᵀ = -so3Hat ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Skew-symmetry sum identity for `Papers.arxiv_2407_14258.so3Hat`:
$(\widehat{\omega})^\top + \widehat{\omega} = 0$. -/
theorem so3Hat_transpose_add_self (ω : ℝ³) : (so3Hat ω)ᵀ + so3Hat ω = 0 := by
  rw [so3Hat_transpose, neg_add_cancel]

/-- Matrix-vector multiplication by `Papers.arxiv_2407_14258.so3Hat ω` computes the Euclidean
cross product
$\omega \times v$. -/
theorem so3Hat_mulVec_eq_cross3 (ω v : ℝ³) :
    so3Hat ω *ᵥ v.ofLp = (InnerProductGeometry.cross3 ω v).ofLp := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, InnerProductGeometry.cross3_apply_zero]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, InnerProductGeometry.cross3_apply_one]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, InnerProductGeometry.cross3_apply_two]
    ring

/-- `Papers.arxiv_2407_14258.so3Hat` is injective. -/
theorem so3Hat_injective : Function.Injective so3Hat := by
  intro u v huv
  ext i
  fin_cases i
  · have h := congrFun (congrFun huv 2) 1
    simpa using h
  · have h := congrFun (congrFun huv 0) 2
    simpa using h
  · have h := congrFun (congrFun huv 1) 0
    simpa using h

/-- Conjugation equivariance of `Papers.arxiv_2407_14258.so3Hat` under `SO(3)`:
$R \widehat{\omega} R^\top = \widehat{R \omega}$. -/
theorem so3Hat_conj (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ω : ℝ³) :
    (R : Matrix (Fin 3) (Fin 3) ℝ) * so3Hat ω * (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      so3Hat (so3LinearIsometryEquiv R ω) := by
  refine Matrix.ext fun i j ↦ ?_
  have hvec : (((R : Matrix (Fin 3) (Fin 3) ℝ) * so3Hat ω *
      (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) *ᵥ (EuclideanSpace.basisFun (Fin 3) ℝ j).ofLp) i =
      (so3Hat (so3LinearIsometryEquiv R ω) *ᵥ
        (EuclideanSpace.basisFun (Fin 3) ℝ j).ofLp) i := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
        (EuclideanSpace.basisFun (Fin 3) ℝ j).ofLp =
        ((so3LinearIsometryEquiv R).symm (EuclideanSpace.basisFun (Fin 3) ℝ j)).ofLp := by
      simp
    rw [h1, so3Hat_mulVec_eq_cross3]
    have h2 : (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (InnerProductGeometry.cross3 ω
          ((so3LinearIsometryEquiv R).symm (EuclideanSpace.basisFun (Fin 3) ℝ j))).ofLp =
        (so3LinearIsometryEquiv R (InnerProductGeometry.cross3 ω
          ((so3LinearIsometryEquiv R).symm (EuclideanSpace.basisFun (Fin 3) ℝ j)))).ofLp := by
      simp
    rw [h2, so3LinearIsometryEquiv_cross3, LinearIsometryEquiv.apply_symm_apply,
      ← so3Hat_mulVec_eq_cross3]
  simpa [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply] using hvec

/-- Transpose conjugation equivariance of `Papers.arxiv_2407_14258.so3Hat`:
$R^\top \widehat{\omega} R = \widehat{R^\top \omega}$. -/
theorem so3Hat_conj_transpose (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (ω : ℝ³) :
    (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * so3Hat ω * (R : Matrix (Fin 3) (Fin 3) ℝ) =
      so3Hat ((so3LinearIsometryEquiv R).symm ω) := by
  have h := so3Hat_conj R⁻¹ ω
  simpa using h

end SO3ActionAndLieAlgebra

section ElementaryRotationDerivatives

/-- Entrywise derivative of `Papers.arxiv_2407_14258.rotXMat (q s)`:
$\frac{d}{ds} R_x(q(s)) = q'(t) R_x(q(t)) \widehat{e_0}$. -/
theorem hasDerivAt_rotXMat_apply {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivAt q q' t)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ rotXMat (q s) i j)
      ((q' • (rotXMat (q t) * so3Hat (EuclideanSpace.basisFun (Fin 3) ℝ 0))) i j) t := by
  have hc := hq.cos
  have hs := hq.sin
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, rotXMat_apply, ↓reduceIte,
      one_ne_zero, zero_ne_one, Fin.reduceEq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_three, so3Hat_apply, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.single_apply]
  · simpa using hasDerivAt_const t (1 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hc.congr_deriv (by ring)
  · simpa using hs.fun_neg.congr_deriv (by ring)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hs.congr_deriv (by ring)
  · simpa using hc.congr_deriv (by ring)

/-- Matrix derivative identity for `Papers.arxiv_2407_14258.rotX`:
$\frac{d}{ds} R_x(q(s))\big|_{s=t} = q'(t) R_x(q(t)) \widehat{e_0}$. -/
theorem deriv_rotXMat_eq {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivAt q q' t) :
    Matrix.of (fun i j ↦ deriv (fun s ↦ (rotX (q s) : Matrix (Fin 3) (Fin 3) ℝ) i j) t) =
      q' • ((rotX (q t) : Matrix (Fin 3) (Fin 3) ℝ) *
        so3Hat (EuclideanSpace.basisFun (Fin 3) ℝ 0)) := by
  ext i j
  exact (hasDerivAt_rotXMat_apply hq i j).deriv

/-- Entrywise derivative of `Papers.arxiv_2407_14258.rotYMat (q s)`:
$\frac{d}{ds} R_y(q(s)) = q'(t) R_y(q(t)) \widehat{e_1}$. -/
theorem hasDerivAt_rotYMat_apply {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivAt q q' t)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ rotYMat (q s) i j)
      ((q' • (rotYMat (q t) * so3Hat (EuclideanSpace.basisFun (Fin 3) ℝ 1))) i j) t := by
  have hc := hq.cos
  have hs := hq.sin
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, rotYMat_apply, ↓reduceIte,
      one_ne_zero, zero_ne_one, Fin.reduceEq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_three, so3Hat_apply, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.single_apply]
  · simpa using hc.congr_deriv (by ring)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hs.congr_deriv (by ring)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (1 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hs.fun_neg.congr_deriv (by ring)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hc.congr_deriv (by ring)

/-- Matrix derivative identity for `Papers.arxiv_2407_14258.rotY`:
$\frac{d}{ds} R_y(q(s))\big|_{s=t} = q'(t) R_y(q(t)) \widehat{e_1}$. -/
theorem deriv_rotYMat_eq {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivAt q q' t) :
    Matrix.of (fun i j ↦ deriv (fun s ↦ (rotY (q s) : Matrix (Fin 3) (Fin 3) ℝ) i j) t) =
      q' • ((rotY (q t) : Matrix (Fin 3) (Fin 3) ℝ) *
        so3Hat (EuclideanSpace.basisFun (Fin 3) ℝ 1)) := by
  ext i j
  exact (hasDerivAt_rotYMat_apply hq i j).deriv

/-- Entrywise derivative of `Papers.arxiv_2407_14258.rotZMat (q s)`:
$\frac{d}{ds} R_z(q(s)) = q'(t) R_z(q(t)) \widehat{e_2}$. -/
theorem hasDerivAt_rotZMat_apply {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivAt q q' t)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ rotZMat (q s) i j)
      ((q' • (rotZMat (q t) * so3Hat (EuclideanSpace.basisFun (Fin 3) ℝ 2))) i j) t := by
  have hc := hq.cos
  have hs := hq.sin
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, rotZMat_apply, ↓reduceIte,
      one_ne_zero, zero_ne_one, Fin.reduceEq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_three, so3Hat_apply, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.single_apply]
  · simpa using hc.congr_deriv (by ring)
  · simpa using hs.fun_neg.congr_deriv (by ring)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hs.congr_deriv (by ring)
  · simpa using hc.congr_deriv (by ring)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (1 : ℝ)

/-- Matrix derivative identity for `Papers.arxiv_2407_14258.rotZ`:
$\frac{d}{ds} R_z(q(s))\big|_{s=t} = q'(t) R_z(q(t)) \widehat{e_2}$. -/
theorem deriv_rotZMat_eq {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivAt q q' t) :
    Matrix.of (fun i j ↦ deriv (fun s ↦ (rotZ (q s) : Matrix (Fin 3) (Fin 3) ℝ) i j) t) =
      q' • ((rotZ (q t) : Matrix (Fin 3) (Fin 3) ℝ) *
        so3Hat (EuclideanSpace.basisFun (Fin 3) ℝ 2)) := by
  ext i j
  exact (hasDerivAt_rotZMat_apply hq i j).deriv

end ElementaryRotationDerivatives

section ReferenceFrames

/-- Body-to-inertial ($\mathcal{B} \to \mathcal{O}$) aircraft attitude rotation matrix
$\mathrm{R}_{\mathcal{O}}^{\mathcal{B}} = R_x(\phi) R_y(\theta) R_z(\psi) \in \mathrm{SO}(3)$
parameterized by Euler angles $(\phi, \theta, \psi)$ ($\mathbf{v}^{\mathcal{O}} =
\mathrm{R}_{\mathcal{O}}^{\mathcal{B}} \mathbf{v}^{\mathcal{B}}$; its inverse maps
$\mathcal{O} \to \mathcal{B}$). -/
noncomputable def attitudeOB (φ θ ψ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotX φ * rotY θ * rotZ ψ

/-- Definitional unfolding of `Papers.arxiv_2407_14258.attitudeOB`. -/
theorem attitudeOB_def (φ θ ψ : ℝ) :
    attitudeOB φ θ ψ = rotX φ * rotY θ * rotZ ψ :=
  rfl

/-- Underlying `3 × 3` matrix of `Papers.arxiv_2407_14258.attitudeOB φ θ ψ`. -/
@[simp]
theorem coe_attitudeOB (φ θ ψ : ℝ) :
    (attitudeOB φ θ ψ : Matrix (Fin 3) (Fin 3) ℝ) = rotXMat φ * rotYMat θ * rotZMat ψ :=
  rfl

/-- Wind-to-inertial ($\mathcal{W} \to \mathcal{O}$) reference frame rotation matrix
$\mathrm{R}_{\mathcal{O}}^{\mathcal{W}} = R_z(\zeta) R_x(\pi) \in \mathrm{SO}(3)$ for
wind-direction azimuth $\zeta$. -/
noncomputable def windFrameOW (ζ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotZ ζ * rotX Real.pi

/-- Definitional unfolding of `Papers.arxiv_2407_14258.windFrameOW`. -/
theorem windFrameOW_def (ζ : ℝ) :
    windFrameOW ζ = rotZ ζ * rotX Real.pi :=
  rfl

/-- Underlying `3 × 3` matrix of `Papers.arxiv_2407_14258.windFrameOW ζ`. -/
@[simp]
theorem coe_windFrameOW (ζ : ℝ) :
    (windFrameOW ζ : Matrix (Fin 3) (Fin 3) ℝ) = rotZMat ζ * rotXMat Real.pi :=
  rfl

/-- `Papers.arxiv_2407_14258.windFrameOW ζ` is involutive in `SO(3)`, so `(windFrameOW ζ)⁻¹ =
windFrameOW ζ`. -/
@[simp]
theorem inv_windFrameOW_eq_self (ζ : ℝ) : (windFrameOW ζ)⁻¹ = windFrameOW ζ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_inv_so3, Matrix.mul_apply, Fin.sum_univ_three]

/-- The wind frame $x$-axis points in direction $(\cos\zeta, \sin\zeta, 0)^\top$ at angle
$\zeta$ from the inertial $x$-axis. -/
theorem windFrameOW_basis_zero (ζ : ℝ) :
    so3LinearIsometryEquiv (windFrameOW ζ) (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      toLp 2 ![Real.cos ζ, Real.sin ζ, 0] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mul_apply, EuclideanSpace.basisFun_apply]

/-- The wind frame $z$-axis points upward ($-e_2$), opposite to the downward inertial
$z$-axis $e_2$. -/
theorem windFrameOW_basis_two (ζ : ℝ) :
    so3LinearIsometryEquiv (windFrameOW ζ) (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      -EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, EuclideanSpace.basisFun_apply]

/-- Tether reference frame relative to the wind frame:
$\mathrm{R}_{\mathcal{W}}^{\mathcal{T}} =
R_z(\lambda) R_y(-\eta) R_y(-\pi/2) \in \mathrm{SO}(3)$. -/
noncomputable def tetherFrameWT (lam η : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotZ lam * rotY (-η) * rotY (-(Real.pi / 2))

/-- Definitional unfolding of `Papers.arxiv_2407_14258.tetherFrameWT`. -/
theorem tetherFrameWT_def (lam η : ℝ) :
    tetherFrameWT lam η = rotZ lam * rotY (-η) * rotY (-(Real.pi / 2)) :=
  rfl

/-- Underlying `3 × 3` matrix of `Papers.arxiv_2407_14258.tetherFrameWT lam η`. -/
@[simp]
theorem coe_tetherFrameWT (lam η : ℝ) :
    (tetherFrameWT lam η : Matrix (Fin 3) (Fin 3) ℝ) =
      rotZMat lam * rotYMat (-η) * rotYMat (-(Real.pi / 2)) :=
  rfl

/-- Simplified product form of `Papers.arxiv_2407_14258.tetherFrameWT` combining the two $y$-axis
rotations. -/
theorem tetherFrameWT_eq_rotZ_mul_rotY (lam η : ℝ) :
    tetherFrameWT lam η = rotZ lam * rotY (-(η + Real.pi / 2)) := by
  rw [tetherFrameWT_def, mul_assoc, ← rotY_add, neg_add_rev, add_comm (-η)]

/-- Unit radial direction vector $(\cos\lambda \cos\eta, \sin\lambda \cos\eta, \sin\eta)^\top$
in the wind frame for azimuth $\lambda$ and polar elevation $\eta$. -/
noncomputable def sphericalDir (lam η : ℝ) : ℝ³ :=
  toLp 2 ![Real.cos lam * Real.cos η, Real.sin lam * Real.cos η, Real.sin η]

/-- Definitional unfolding of `Papers.arxiv_2407_14258.sphericalDir`. -/
theorem sphericalDir_def (lam η : ℝ) :
    sphericalDir lam η =
      toLp 2 ![Real.cos lam * Real.cos η, Real.sin lam * Real.cos η, Real.sin η] :=
  rfl

/-- Underlying coordinate vector of `Papers.arxiv_2407_14258.sphericalDir`. -/
theorem ofLp_sphericalDir (lam η : ℝ) :
    (sphericalDir lam η).ofLp =
      ![Real.cos lam * Real.cos η, Real.sin lam * Real.cos η, Real.sin η] :=
  rfl

/-- Zeroth coordinate of `Papers.arxiv_2407_14258.sphericalDir`. -/
@[simp]
theorem sphericalDir_apply_zero (lam η : ℝ) :
    (sphericalDir lam η).ofLp 0 = Real.cos lam * Real.cos η :=
  rfl

/-- First coordinate of `Papers.arxiv_2407_14258.sphericalDir`. -/
@[simp]
theorem sphericalDir_apply_one (lam η : ℝ) :
    (sphericalDir lam η).ofLp 1 = Real.sin lam * Real.cos η :=
  rfl

/-- Second coordinate of `Papers.arxiv_2407_14258.sphericalDir`. -/
@[simp]
theorem sphericalDir_apply_two (lam η : ℝ) :
    (sphericalDir lam η).ofLp 2 = Real.sin η :=
  rfl

/-- `Papers.arxiv_2407_14258.sphericalDir lam η` is a unit vector in `EuclideanSpace ℝ (Fin 3)`.
-/
@[simp]
theorem norm_sphericalDir_eq_one (lam η : ℝ) : ‖sphericalDir lam η‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow]
  change (sphericalDir lam η).ofLp 0 ^ 2 + (sphericalDir lam η).ofLp 1 ^ 2 +
      (sphericalDir lam η).ofLp 2 ^ 2 = 1
  simp only [sphericalDir_apply_zero, sphericalDir_apply_one, sphericalDir_apply_two]
  have h1 : (Real.cos lam * Real.cos η) ^ 2 + (Real.sin lam * Real.cos η) ^ 2 =
      Real.cos η ^ 2 := by
    linear_combination Real.cos η ^ 2 * Real.cos_sq_add_sin_sq lam
  linear_combination h1 + Real.cos_sq_add_sin_sq η

/-- The local $z$-axis (third column) of `Papers.arxiv_2407_14258.tetherFrameWT lam η` equals
`-Papers.arxiv_2407_14258.sphericalDir lam η`, pointing from the aircraft toward the origin. -/
theorem tetherFrameWT_col_two_eq_neg_sphericalDir (lam η : ℝ) :
    toLp 2 ((tetherFrameWT lam η : Matrix (Fin 3) (Fin 3) ℝ).col 2) = -sphericalDir lam η := by
  rw [tetherFrameWT_eq_rotZ_mul_rotY]
  ext i
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Action of `Papers.arxiv_2407_14258.tetherFrameWT lam η` on the third standard basis vector
$e_2$ equals
`-Papers.arxiv_2407_14258.sphericalDir lam η`. -/
theorem tetherFrameWT_basis_two (lam η : ℝ) :
    so3LinearIsometryEquiv (tetherFrameWT lam η) (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      -sphericalDir lam η := by
  rw [← tetherFrameWT_col_two_eq_neg_sphericalDir lam η]
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

end ReferenceFrames

section EulerBodyJacobianAndErratumOne

/-- Exact geometric Euler-angle Jacobian mapping $(\dot{\phi}, \dot{\theta}, \dot{\psi})^\top$
to body angular velocity $\omega^{\mathcal{B}}$ satisfying
$\dot{R} = R \widehat{\omega^{\mathcal{B}}}$ for $R = R_x(\phi) R_y(\theta) R_z(\psi)$. -/
noncomputable def eulerBodyJacobian (θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then Real.cos θ * Real.cos ψ else if j = 1 then Real.sin ψ else 0)
    else if i = 1 then
      (if j = 0 then -(Real.cos θ * Real.sin ψ) else if j = 1 then Real.cos ψ else 0)
    else
      (if j = 0 then Real.sin θ else if j = 2 then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.eulerBodyJacobian`. -/
theorem eulerBodyJacobian_def (θ ψ : ℝ) :
    eulerBodyJacobian θ ψ = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then Real.cos θ * Real.cos ψ else if j = 1 then Real.sin ψ else 0)
      else if i = 1 then
        (if j = 0 then -(Real.cos θ * Real.sin ψ) else if j = 1 then Real.cos ψ else 0)
      else
        (if j = 0 then Real.sin θ else if j = 2 then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2407_14258.eulerBodyJacobian`. -/
@[simp]
theorem eulerBodyJacobian_apply (θ ψ : ℝ) (i j : Fin 3) :
    eulerBodyJacobian θ ψ i j =
      if i = 0 then
        (if j = 0 then Real.cos θ * Real.cos ψ else if j = 1 then Real.sin ψ else 0)
      else if i = 1 then
        (if j = 0 then -(Real.cos θ * Real.sin ψ) else if j = 1 then Real.cos ψ else 0)
      else
        (if j = 0 then Real.sin θ else if j = 2 then 1 else 0) :=
  rfl

/-- Entrywise time derivative of `Papers.arxiv_2407_14258.attitudeOB (φ s) (θ s) (ψ s)` equals
$R(t) \widehat{J(\theta(t), \psi(t)) (\phi', \theta', \psi')^\top}$. -/
theorem hasDerivAt_attitudeOB_eq_mul_so3Hat {φ θ ψ : ℝ → ℝ} {φ' θ' ψ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ (attitudeOB (φ s) (θ s) (ψ s) : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (((attitudeOB (φ t) (θ t) (ψ t) : Matrix (Fin 3) (Fin 3) ℝ) *
        so3Hat (toLp 2 (eulerBodyJacobian (θ t) (ψ t) *ᵥ ![φ', θ', ψ']))) i j) t := by
  have hxy : ∀ a b : Fin 3,
      HasDerivAt (fun s ↦ (rotXMat (φ s) * rotYMat (θ s)) a b)
        ((φ' • (rotXMat (φ t) * so3Hat (EuclideanSpace.basisFun (Fin 3) ℝ 0)) * rotYMat (θ t) +
          rotXMat (φ t) * (θ' • (rotYMat (θ t) *
            so3Hat (EuclideanSpace.basisFun (Fin 3) ℝ 1)))) a b) t :=
    fun a b ↦ hasDerivAt_matrix_mul_entry (hasDerivAt_rotXMat_apply hφ)
      (hasDerivAt_rotYMat_apply hθ) a b
  have hxyz := hasDerivAt_matrix_mul_entry hxy (hasDerivAt_rotZMat_apply hψ) i j
  have hfn : (fun s ↦ (rotXMat (φ s) * rotYMat (θ s) * rotZMat (ψ s)) i j) =
      (fun s ↦ (attitudeOB (φ s) (θ s) (ψ s) : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    ext s
    simp
  rw [hfn] at hxyz
  refine hxyz.congr_deriv ?_
  set Rx : Matrix (Fin 3) (Fin 3) ℝ := rotXMat (φ t)
  set Ry : Matrix (Fin 3) (Fin 3) ℝ := rotYMat (θ t)
  set Rz : Matrix (Fin 3) (Fin 3) ℝ := rotZMat (ψ t)
  set e₀ : ℝ³ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  set e₁ : ℝ³ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  set e₂ : ℝ³ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hRyRz_orth : (rotY (θ t) * rotZ (ψ t) : Matrix (Fin 3) (Fin 3) ℝ) *
      (rotY (θ t) * rotZ (ψ t) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff _ _).mp (rotY (θ t) * rotZ (ψ t)).2.1
  have hRz_orth : (rotZ (ψ t) : Matrix (Fin 3) (Fin 3) ℝ) *
      (rotZ (ψ t) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff _ _).mp (rotZ (ψ t)).2.1
  have h0 : so3Hat e₀ * (Ry * Rz) =
      (Ry * Rz) * so3Hat ((so3LinearIsometryEquiv (rotY (θ t) * rotZ (ψ t))).symm e₀) := by
    rw [← so3Hat_conj_transpose (rotY (θ t) * rotZ (ψ t)) e₀]
    change so3Hat e₀ * (Ry * Rz) = (Ry * Rz) * ((Ry * Rz)ᵀ * so3Hat e₀ * (Ry * Rz))
    rw [← Matrix.mul_assoc (Ry * Rz), ← Matrix.mul_assoc (Ry * Rz)]
    have h1 : (Ry * Rz) * (Ry * Rz)ᵀ = 1 := by simpa using hRyRz_orth
    rw [h1, Matrix.one_mul]
  have h1 : so3Hat e₁ * Rz = Rz * so3Hat ((so3LinearIsometryEquiv (rotZ (ψ t))).symm e₁) := by
    rw [← so3Hat_conj_transpose (rotZ (ψ t)) e₁]
    change so3Hat e₁ * Rz = Rz * (Rzᵀ * so3Hat e₁ * Rz)
    rw [← Matrix.mul_assoc Rz, ← Matrix.mul_assoc Rz]
    have h2 : Rz * Rzᵀ = 1 := by simpa using hRz_orth
    rw [h2, Matrix.one_mul]
  have hv0 : (so3LinearIsometryEquiv (rotY (θ t) * rotZ (ψ t))).symm e₀ =
      toLp 2 ![Real.cos (θ t) * Real.cos (ψ t), -(Real.cos (θ t) * Real.sin (ψ t)),
        Real.sin (θ t)] := by
    ext k
    fin_cases k <;>
      simp [e₀, Matrix.mul_apply, Fin.sum_univ_three, EuclideanSpace.basisFun_apply] <;> ring
  have hv1 : (so3LinearIsometryEquiv (rotZ (ψ t))).symm e₁ =
      toLp 2 ![Real.sin (ψ t), Real.cos (ψ t), 0] := by
    ext k
    fin_cases k <;> simp [e₁, EuclideanSpace.basisFun_apply]
  have hω : φ' • (so3LinearIsometryEquiv (rotY (θ t) * rotZ (ψ t))).symm e₀ +
      θ' • (so3LinearIsometryEquiv (rotZ (ψ t))).symm e₁ + ψ' • e₂ =
      toLp 2 (eulerBodyJacobian (θ t) (ψ t) *ᵥ ![φ', θ', ψ']) := by
    rw [hv0, hv1]
    ext k
    fin_cases k <;>
      simp [e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        EuclideanSpace.basisFun_apply] <;> ring
  have hmat :
      ((φ' • (Rx * so3Hat e₀)) * Ry + Rx * (θ' • (Ry * so3Hat e₁))) * Rz +
        Rx * Ry * (ψ' • (Rz * so3Hat e₂)) =
      Rx * Ry * Rz * so3Hat (toLp 2 (eulerBodyJacobian (θ t) (ψ t) *ᵥ ![φ', θ', ψ'])) := by
    rw [← hω, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    rw [h0, h1]
    simp only [Matrix.mul_assoc]
  rw [hmat, coe_attitudeOB]

/-- Determinant of the exact Euler body-rate Jacobian: $\det J(\theta, \psi) = \cos\theta$. -/
theorem det_eulerBodyJacobian (θ ψ : ℝ) : (eulerBodyJacobian θ ψ).det = Real.cos θ := by
  rw [Matrix.det_fin_three]
  simp only [eulerBodyJacobian_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    zero_mul, sub_zero, add_zero]
  linear_combination Real.cos θ * Real.cos_sq_add_sin_sq ψ

/-- The first two columns of `Papers.arxiv_2407_14258.eulerBodyJacobian` are orthogonal. -/
theorem dotProduct_col_eulerBodyJacobian (θ ψ : ℝ) :
    (eulerBodyJacobian θ ψ).col 0 ⬝ᵥ (eulerBodyJacobian θ ψ).col 1 = 0 := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- `Papers.arxiv_2407_14258.eulerBodyJacobian θ ψ` is invertible if and only if $\cos\theta \neq
0$
(away from gimbal lock). -/
theorem isUnit_eulerBodyJacobian_iff (θ ψ : ℝ) :
    IsUnit (eulerBodyJacobian θ ψ) ↔ Real.cos θ ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_eulerBodyJacobian, isUnit_iff_ne_zero]

/-- Candidate Euler-angle Jacobian matrix with first column
$(c_\theta c_\psi, -s_\psi, s_\theta c_\psi)^\top$, contrasted with the exact body-rate
Jacobian `Papers.arxiv_2407_14258.eulerBodyJacobian`. -/
noncomputable def printedEulerJacobian (θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then Real.cos θ * Real.cos ψ else if j = 1 then Real.sin ψ else 0)
    else if i = 1 then
      (if j = 0 then -Real.sin ψ else if j = 1 then Real.cos ψ else 0)
    else
      (if j = 0 then Real.sin θ * Real.cos ψ else if j = 2 then 1 else 0)

/-- Definitional unfolding of `Papers.arxiv_2407_14258.printedEulerJacobian`. -/
theorem printedEulerJacobian_def (θ ψ : ℝ) :
    printedEulerJacobian θ ψ = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then Real.cos θ * Real.cos ψ else if j = 1 then Real.sin ψ else 0)
      else if i = 1 then
        (if j = 0 then -Real.sin ψ else if j = 1 then Real.cos ψ else 0)
      else
        (if j = 0 then Real.sin θ * Real.cos ψ else if j = 2 then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2407_14258.printedEulerJacobian`. -/
@[simp]
theorem printedEulerJacobian_apply (θ ψ : ℝ) (i j : Fin 3) :
    printedEulerJacobian θ ψ i j =
      if i = 0 then
        (if j = 0 then Real.cos θ * Real.cos ψ else if j = 1 then Real.sin ψ else 0)
      else if i = 1 then
        (if j = 0 then -Real.sin ψ else if j = 1 then Real.cos ψ else 0)
      else
        (if j = 0 then Real.sin θ * Real.cos ψ else if j = 2 then 1 else 0) :=
  rfl

/-- Determinant of the literally printed Euler Jacobian:
$\det J_{\mathrm{printed}}(\theta, \psi) = \cos\theta \cos^2\psi + \sin^2\psi$. -/
theorem det_printedEulerJacobian (θ ψ : ℝ) :
    (printedEulerJacobian θ ψ).det = Real.cos θ * Real.cos ψ ^ 2 + Real.sin ψ ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [printedEulerJacobian_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    zero_mul, sub_zero, add_zero]
  ring

/-- Inner product of the first two columns of `Papers.arxiv_2407_14258.printedEulerJacobian`:
$\sin\psi \cos\psi (\cos\theta - 1)$. -/
theorem dotProduct_col_printedEulerJacobian (θ ψ : ℝ) :
    (printedEulerJacobian θ ψ).col 0 ⬝ᵥ (printedEulerJacobian θ ψ).col 1 =
      Real.sin ψ * Real.cos ψ * (Real.cos θ - 1) := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- At $(\theta, \psi) = (\pi/2, \pi/4)$, the first two columns of
`Papers.arxiv_2407_14258.printedEulerJacobian`
have dot product $-1/2 \neq 0$, so they are not orthogonal. -/
theorem printedEulerJacobian_col_not_orthogonal :
    (printedEulerJacobian (Real.pi / 2) (Real.pi / 4)).col 0 ⬝ᵥ
      (printedEulerJacobian (Real.pi / 2) (Real.pi / 4)).col 1 = -(1 / 2) ∧
    (printedEulerJacobian (Real.pi / 2) (Real.pi / 4)).col 0 ⬝ᵥ
      (printedEulerJacobian (Real.pi / 2) (Real.pi / 4)).col 1 ≠ 0 := by
  rw [dotProduct_col_printedEulerJacobian, Real.cos_pi_div_two, Real.sin_pi_div_four,
    Real.cos_pi_div_four]
  have hval : √2 / 2 * (√2 / 2) * (0 - 1) = -(1 / 2) := by
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(1 / 4 : ℝ) * hsq
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- At the gimbal-lock angle $\theta = \pi/2$ and $\psi = \pi/4$,
`Papers.arxiv_2407_14258.printedEulerJacobian`
has nonzero determinant $1/2 \neq 0$, whereas `Papers.arxiv_2407_14258.eulerBodyJacobian` is
singular. -/
theorem det_printedEulerJacobian_gimbal_lock_ne_zero :
    (printedEulerJacobian (Real.pi / 2) (Real.pi / 4)).det = 1 / 2 ∧
    (printedEulerJacobian (Real.pi / 2) (Real.pi / 4)).det ≠ 0 ∧
    ¬ IsUnit (eulerBodyJacobian (Real.pi / 2) (Real.pi / 4)) := by
  rw [det_printedEulerJacobian, Real.cos_pi_div_two, Real.sin_pi_div_four,
    isUnit_eulerBodyJacobian_iff, Real.cos_pi_div_two]
  have hval : 0 * Real.cos (Real.pi / 4) ^ 2 + (√2 / 2) ^ 2 = 1 / 2 := by
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hsq
  exact ⟨hval, by rw [hval]; norm_num, by simp⟩

/-- At $(\theta, \psi) = (\pi/2, \pi/4)$ on $\dot{q}_a = (1, 0, 0)^\top$,
`Papers.arxiv_2407_14258.printedEulerJacobian` disagrees with
`Papers.arxiv_2407_14258.eulerBodyJacobian`. -/
theorem printedEulerJacobian_ne_eulerBodyJacobian_mulVec :
    printedEulerJacobian (Real.pi / 2) (Real.pi / 4) *ᵥ ![1, 0, 0] ≠
      eulerBodyJacobian (Real.pi / 2) (Real.pi / 4) *ᵥ ![1, 0, 0] := by
  intro h
  have h2 := congrFun h 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.sin_pi_div_two,
    Real.cos_pi_div_four] at h2
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- At $\theta = \pi/2, \psi = \pi/4$ with $\phi(s) = s$, the matrix time derivative of
`Papers.arxiv_2407_14258.attitudeOB` does not match
`Papers.arxiv_2407_14258.printedEulerJacobian`. -/
theorem not_hasDerivAt_attitudeOB_printedEulerJacobian :
    ¬ ∀ i j : Fin 3,
      HasDerivAt
        (fun s ↦ (attitudeOB s (Real.pi / 2) (Real.pi / 4) : Matrix (Fin 3) (Fin 3) ℝ) i j)
        (((attitudeOB 0 (Real.pi / 2) (Real.pi / 4) : Matrix (Fin 3) (Fin 3) ℝ) *
          so3Hat (toLp 2 (printedEulerJacobian (Real.pi / 2) (Real.pi / 4) *ᵥ ![1, 0, 0]))) i j)
        0 := by
  intro hprint
  have hexact : ∀ i j : Fin 3,
      HasDerivAt
        (fun s ↦ (attitudeOB s (Real.pi / 2) (Real.pi / 4) : Matrix (Fin 3) (Fin 3) ℝ) i j)
        (((attitudeOB 0 (Real.pi / 2) (Real.pi / 4) : Matrix (Fin 3) (Fin 3) ℝ) *
          so3Hat (toLp 2 (eulerBodyJacobian (Real.pi / 2) (Real.pi / 4) *ᵥ ![1, 0, 0]))) i j)
        0 :=
    hasDerivAt_attitudeOB_eq_mul_so3Hat (hasDerivAt_id 0) (hasDerivAt_const 0 (Real.pi / 2))
      (hasDerivAt_const 0 (Real.pi / 4))
  set R : Matrix (Fin 3) (Fin 3) ℝ :=
    (attitudeOB 0 (Real.pi / 2) (Real.pi / 4) : Matrix (Fin 3) (Fin 3) ℝ)
  have hmat :
      R * so3Hat (toLp 2 (printedEulerJacobian (Real.pi / 2) (Real.pi / 4) *ᵥ ![1, 0, 0])) =
        R * so3Hat (toLp 2 (eulerBodyJacobian (Real.pi / 2) (Real.pi / 4) *ᵥ ![1, 0, 0])) :=
    Matrix.ext fun i j ↦ (hprint i j).unique (hexact i j)
  have hR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' _ _).mp
    (attitudeOB 0 (Real.pi / 2) (Real.pi / 4)).2.1
  have hhat :
      so3Hat (toLp 2 (printedEulerJacobian (Real.pi / 2) (Real.pi / 4) *ᵥ ![1, 0, 0])) =
        so3Hat (toLp 2 (eulerBodyJacobian (Real.pi / 2) (Real.pi / 4) *ᵥ ![1, 0, 0])) := by
    have hmul := congrArg (Rᵀ * ·) hmat
    simpa [← Matrix.mul_assoc, hR] using hmul
  have hvec := (toLp_injective 2).eq_iff.mp (so3Hat_injective hhat)
  exact printedEulerJacobian_ne_eulerBodyJacobian_mulVec hvec

end EulerBodyJacobianAndErratumOne

section SphericalKinematicsAndErratumTwo

/-- Aircraft position vector $\mathbf{p}_{\mathrm{aircraft}}^{\mathcal{W}} =
r \hat{u}(\lambda, \eta)$ in the wind reference frame. -/
noncomputable def sphericalPosW (lam η r : ℝ) : ℝ³ :=
  r • sphericalDir lam η

/-- Definitional unfolding of `Papers.arxiv_2407_14258.sphericalPosW`. -/
theorem sphericalPosW_def (lam η r : ℝ) :
    sphericalPosW lam η r = r • sphericalDir lam η :=
  rfl

/-- Underlying coordinate vector of `Papers.arxiv_2407_14258.sphericalPosW`. -/
theorem ofLp_sphericalPosW (lam η r : ℝ) :
    (sphericalPosW lam η r).ofLp =
      r • ![Real.cos lam * Real.cos η, Real.sin lam * Real.cos η, Real.sin η] :=
  rfl

/-- Zeroth coordinate of `Papers.arxiv_2407_14258.sphericalPosW`. -/
@[simp]
theorem sphericalPosW_apply_zero (lam η r : ℝ) :
    (sphericalPosW lam η r).ofLp 0 = r * (Real.cos lam * Real.cos η) :=
  rfl

/-- First coordinate of `Papers.arxiv_2407_14258.sphericalPosW`. -/
@[simp]
theorem sphericalPosW_apply_one (lam η r : ℝ) :
    (sphericalPosW lam η r).ofLp 1 = r * (Real.sin lam * Real.cos η) :=
  rfl

/-- Second coordinate of `Papers.arxiv_2407_14258.sphericalPosW`. -/
@[simp]
theorem sphericalPosW_apply_two (lam η r : ℝ) :
    (sphericalPosW lam η r).ofLp 2 = r * Real.sin η :=
  rfl

/-- Euclidean norm of `Papers.arxiv_2407_14258.sphericalPosW lam η r` equals `|r|`. -/
@[simp]
theorem norm_sphericalPosW (lam η r : ℝ) : ‖sphericalPosW lam η r‖ = |r| := by
  rw [sphericalPosW_def, norm_smul, norm_sphericalDir_eq_one, mul_one, Real.norm_eq_abs]

/-- Spherical-coordinate velocity Jacobian matrix with columns ordered for the coordinate
velocities $(\dot{r}, \dot{\lambda}, \dot{\eta})^\top$. -/
noncomputable def sphericalVelocityJacobian (lam η r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then Real.cos lam * Real.cos η
      else if j = 1 then -(Real.sin lam * Real.cos η * r)
      else -(Real.cos lam * Real.sin η * r)
    else if i = 1 then
      if j = 0 then Real.sin lam * Real.cos η
      else if j = 1 then Real.cos lam * Real.cos η * r
      else -(Real.sin lam * Real.sin η * r)
    else
      if j = 0 then Real.sin η
      else if j = 1 then 0
      else Real.cos η * r

/-- Definitional unfolding of `Papers.arxiv_2407_14258.sphericalVelocityJacobian`. -/
theorem sphericalVelocityJacobian_def (lam η r : ℝ) :
    sphericalVelocityJacobian lam η r = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then Real.cos lam * Real.cos η
        else if j = 1 then -(Real.sin lam * Real.cos η * r)
        else -(Real.cos lam * Real.sin η * r)
      else if i = 1 then
        if j = 0 then Real.sin lam * Real.cos η
        else if j = 1 then Real.cos lam * Real.cos η * r
        else -(Real.sin lam * Real.sin η * r)
      else
        if j = 0 then Real.sin η
        else if j = 1 then 0
        else Real.cos η * r :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2407_14258.sphericalVelocityJacobian`. -/
@[simp]
theorem sphericalVelocityJacobian_apply (lam η r : ℝ) (i j : Fin 3) :
    sphericalVelocityJacobian lam η r i j =
      if i = 0 then
        if j = 0 then Real.cos lam * Real.cos η
        else if j = 1 then -(Real.sin lam * Real.cos η * r)
        else -(Real.cos lam * Real.sin η * r)
      else if i = 1 then
        if j = 0 then Real.sin lam * Real.cos η
        else if j = 1 then Real.cos lam * Real.cos η * r
        else -(Real.sin lam * Real.sin η * r)
      else
        if j = 0 then Real.sin η
        else if j = 1 then 0
        else Real.cos η * r :=
  rfl

/-- Repaired spherical-coordinate velocity Jacobian ordered for $\mathbf{q}_{\mathrm{s}} =
(\lambda, \eta, r)^\top$, with columns ordered for $(\dot{\lambda}, \dot{\eta}, \dot{r})^\top$. -/
noncomputable def sphericalVelocityJacobianOrdered (lam η r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then -(Real.sin lam * Real.cos η * r)
      else if j = 1 then -(Real.cos lam * Real.sin η * r)
      else Real.cos lam * Real.cos η
    else if i = 1 then
      if j = 0 then Real.cos lam * Real.cos η * r
      else if j = 1 then -(Real.sin lam * Real.sin η * r)
      else Real.sin lam * Real.cos η
    else
      if j = 0 then 0
      else if j = 1 then Real.cos η * r
      else Real.sin η

/-- Definitional unfolding of `Papers.arxiv_2407_14258.sphericalVelocityJacobianOrdered`. -/
theorem sphericalVelocityJacobianOrdered_def (lam η r : ℝ) :
    sphericalVelocityJacobianOrdered lam η r = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then -(Real.sin lam * Real.cos η * r)
        else if j = 1 then -(Real.cos lam * Real.sin η * r)
        else Real.cos lam * Real.cos η
      else if i = 1 then
        if j = 0 then Real.cos lam * Real.cos η * r
        else if j = 1 then -(Real.sin lam * Real.sin η * r)
        else Real.sin lam * Real.cos η
      else
        if j = 0 then 0
        else if j = 1 then Real.cos η * r
        else Real.sin η :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2407_14258.sphericalVelocityJacobianOrdered`. -/
@[simp]
theorem sphericalVelocityJacobianOrdered_apply (lam η r : ℝ) (i j : Fin 3) :
    sphericalVelocityJacobianOrdered lam η r i j =
      if i = 0 then
        if j = 0 then -(Real.sin lam * Real.cos η * r)
        else if j = 1 then -(Real.cos lam * Real.sin η * r)
        else Real.cos lam * Real.cos η
      else if i = 1 then
        if j = 0 then Real.cos lam * Real.cos η * r
        else if j = 1 then -(Real.sin lam * Real.sin η * r)
        else Real.sin lam * Real.cos η
      else
        if j = 0 then 0
        else if j = 1 then Real.cos η * r
        else Real.sin η :=
  rfl

/-- Linear velocity of `Papers.arxiv_2407_14258.sphericalPosW` expressed via
`Papers.arxiv_2407_14258.sphericalVelocityJacobian`
acting on $(\dot{r}, \dot{\lambda}, \dot{\eta})^\top$. -/
theorem hasDerivAt_sphericalPosW {lam η r : ℝ → ℝ} {lam' η' r' t : ℝ}
    (hlam : HasDerivAt lam lam' t) (hη : HasDerivAt η η' t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun s ↦ sphericalPosW (lam s) (η s) (r s))
      (toLp 2 (sphericalVelocityJacobian (lam t) (η t) (r t) *ᵥ ![r', lam', η'])) t := by
  refine hasDerivAt_euclidean_iff.mpr fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sphericalPosW_apply_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sphericalVelocityJacobian_apply, ↓reduceIte, Fin.reduceEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine (hr.mul (hlam.cos.mul hη.cos)).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    ring
  · simp only [Fin.mk_one, Fin.isValue, sphericalPosW_apply_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sphericalVelocityJacobian_apply, one_ne_zero, ↓reduceIte, Fin.reduceEq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine (hr.mul (hlam.sin.mul hη.cos)).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, sphericalPosW_apply_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sphericalVelocityJacobian_apply, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact (hr.mul hη.sin).congr_deriv (by ring)

/-- Linear velocity of `Papers.arxiv_2407_14258.sphericalPosW` expressed via
`Papers.arxiv_2407_14258.sphericalVelocityJacobianOrdered`
acting on $(\dot{\lambda}, \dot{\eta}, \dot{r})^\top$. -/
theorem hasDerivAt_sphericalPosW_ordered {lam η r : ℝ → ℝ} {lam' η' r' t : ℝ}
    (hlam : HasDerivAt lam lam' t) (hη : HasDerivAt η η' t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun s ↦ sphericalPosW (lam s) (η s) (r s))
      (toLp 2 (sphericalVelocityJacobianOrdered (lam t) (η t) (r t) *ᵥ ![lam', η', r'])) t := by
  have hmul : sphericalVelocityJacobianOrdered (lam t) (η t) (r t) *ᵥ ![lam', η', r'] =
      sphericalVelocityJacobian (lam t) (η t) (r t) *ᵥ ![r', lam', η'] := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [hmul]
  exact hasDerivAt_sphericalPosW hlam hη hr

/-- Determinant of `Papers.arxiv_2407_14258.sphericalVelocityJacobian`: $\det J_s = r^2 \cos\eta$.
-/
theorem det_sphericalVelocityJacobian (lam η r : ℝ) :
    (sphericalVelocityJacobian lam η r).det = r ^ 2 * Real.cos η := by
  rw [Matrix.det_fin_three]
  simp only [sphericalVelocityJacobian_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, add_zero]
  have h1 : Real.cos lam ^ 2 + Real.sin lam ^ 2 = 1 := Real.cos_sq_add_sin_sq lam
  have h2 : Real.cos η ^ 2 + Real.sin η ^ 2 = 1 := Real.cos_sq_add_sin_sq η
  linear_combination (r ^ 2 * Real.cos η * Real.sin η ^ 2) * h1 +
    (r ^ 2 * Real.cos η * Real.cos η ^ 2) * h1 + (r ^ 2 * Real.cos η) * h2

/-- Determinant of `Papers.arxiv_2407_14258.sphericalVelocityJacobianOrdered`:
$\det J_s^{\mathrm{ord}} = r^2 \cos\eta$. -/
theorem det_sphericalVelocityJacobianOrdered (lam η r : ℝ) :
    (sphericalVelocityJacobianOrdered lam η r).det = r ^ 2 * Real.cos η := by
  rw [Matrix.det_fin_three]
  simp only [sphericalVelocityJacobianOrdered_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, sub_zero]
  have h1 : Real.cos lam ^ 2 + Real.sin lam ^ 2 = 1 := Real.cos_sq_add_sin_sq lam
  have h2 : Real.cos η ^ 2 + Real.sin η ^ 2 = 1 := Real.cos_sq_add_sin_sq η
  linear_combination (r ^ 2 * Real.cos η ^ 3) * h1 +
    (r ^ 2 * Real.cos η * Real.sin η ^ 2) * h1 + (r ^ 2 * Real.cos η) * h2

/-- `Papers.arxiv_2407_14258.sphericalVelocityJacobian lam η r` is invertible if and only if $r
\neq 0$ and
$\cos\eta \neq 0$. -/
theorem isUnit_sphericalVelocityJacobian_iff (lam η r : ℝ) :
    IsUnit (sphericalVelocityJacobian lam η r) ↔ r ≠ 0 ∧ Real.cos η ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_sphericalVelocityJacobian, isUnit_iff_ne_zero,
    mul_ne_zero_iff, pow_ne_zero_iff (by norm_num)]

/-- `Papers.arxiv_2407_14258.sphericalVelocityJacobianOrdered lam η r` is invertible if and only
if $r \neq 0$ and
$\cos\eta \neq 0$. -/
theorem isUnit_sphericalVelocityJacobianOrdered_iff (lam η r : ℝ) :
    IsUnit (sphericalVelocityJacobianOrdered lam η r) ↔ r ≠ 0 ∧ Real.cos η ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_sphericalVelocityJacobianOrdered, isUnit_iff_ne_zero,
    mul_ne_zero_iff, pow_ne_zero_iff (by norm_num)]

/-- Squared Euclidean speed identity in spherical coordinates:
$\|J_s (\dot{r}, \dot{\lambda}, \dot{\eta})^\top\|^2 =
\dot{r}^2 + r^2 \cos^2\eta\,\dot{\lambda}^2 + r^2 \dot{\eta}^2$. -/
theorem normSq_sphericalVelocityJacobian_mulVec (lam η r r' lam' η' : ℝ) :
    ‖toLp 2 (sphericalVelocityJacobian lam η r *ᵥ ![r', lam', η'])‖ ^ 2 =
      r' ^ 2 + r ^ 2 * Real.cos η ^ 2 * lam' ^ 2 + r ^ 2 * η' ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    sphericalVelocityJacobian_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : Real.cos lam ^ 2 + Real.sin lam ^ 2 = 1 := Real.cos_sq_add_sin_sq lam
  have h2 : Real.cos η ^ 2 + Real.sin η ^ 2 = 1 := Real.cos_sq_add_sin_sq η
  linear_combination (r' ^ 2 * Real.cos η ^ 2) * h1 +
    (r ^ 2 * Real.cos η ^ 2 * lam' ^ 2) * h1 + (r ^ 2 * Real.sin η ^ 2 * η' ^ 2) * h1 +
    (r' ^ 2) * h2 + (r ^ 2 * η' ^ 2) * h2 -
    2 * r' * r * Real.cos η * Real.sin η * η' * h1

/-- Squared Euclidean speed identity for
`Papers.arxiv_2407_14258.sphericalVelocityJacobianOrdered` acting on
$(\dot{\lambda}, \dot{\eta}, \dot{r})^\top$. -/
theorem normSq_sphericalVelocityJacobianOrdered_mulVec (lam η r lam' η' r' : ℝ) :
    ‖toLp 2 (sphericalVelocityJacobianOrdered lam η r *ᵥ ![lam', η', r'])‖ ^ 2 =
      r' ^ 2 + r ^ 2 * Real.cos η ^ 2 * lam' ^ 2 + r ^ 2 * η' ^ 2 := by
  have hmul : sphericalVelocityJacobianOrdered lam η r *ᵥ ![lam', η', r'] =
      sphericalVelocityJacobian lam η r *ᵥ ![r', lam', η'] := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  rw [hmul]
  exact normSq_sphericalVelocityJacobian_mulVec lam η r r' lam' η'

/-- Counterexample showing that applying the literal matrix
`Papers.arxiv_2407_14258.sphericalVelocityJacobian`
to $\dot{\mathbf{q}}_{\mathrm{s}} = (\dot{\lambda}, \dot{\eta}, \dot{r})^\top$ in the
$(\lambda, \eta, r)$ coordinate order fails for $\lambda = 0, \eta = 0, r(t) = 1 + t$. -/
theorem not_hasDerivAt_sphericalPosW_literal_order :
    ¬ HasDerivAt (fun t : ℝ ↦ sphericalPosW 0 0 (1 + t))
      (toLp 2 (sphericalVelocityJacobian 0 0 1 *ᵥ ![0, 0, 1])) 0 := by
  intro h
  have h0 := (hasDerivAt_euclidean_iff.mp h) 0
  have htrue : HasDerivAt (fun t : ℝ ↦ (sphericalPosW 0 0 (1 + t)).ofLp 0) 1 0 := by
    simp only [sphericalPosW_apply_zero, Real.cos_zero, mul_one]
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
  have heq := h0.unique htrue
  simp [Matrix.mulVec, dotProduct] at heq

end SphericalKinematicsAndErratumTwo

end Papers.arxiv_2407_14258

end
