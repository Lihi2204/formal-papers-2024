module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho, "Time
   Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint",
   arXiv:2408.09246v1, https://arxiv.org/abs/2408.09246v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_09246.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Section 2.1 and Section 2.2: Attitude and Error Quaternion Kinematics (arXiv:2408.09246v1)

Formalization of Sections 2.1 and 2.2 of Seungyeop Han, Byeong-Un Jo, and Koki Ho,
*Time Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint*
(`arXiv:2408.09246v1`), under standard Lean axioms:

- Euclidean 3-vector norm and unit vector identities (`vecNorm`, `unitVec`, Eq. 15).
- Shuster (JPL) quaternion algebra on `ℍ[ℝ]`, unit quaternion properties (`jplMul_normSq`,
  `normSq_jplMul_eq_one`, `normSq_star_eq_one`), and attitude kinematics (Section 2.1, Eqs. 1–3, 5).
- Error quaternion kinematics derivation (Section 2.2, Eqs. 6–7).
- Instantaneous eigen-axis and attitude error angle representation and time derivative
  (Section 2.2, Eqs. 8–10).
- Eigen-axis time derivative calculus and algebraic chain (Section 2.2, Eq. 11), counterexample to
  the literal line 178 projection formula, sharp orthogonal-projection repair, and Remarks 1 and 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09246

open Matrix Real
open scoped Quaternion

/-! ## Component Helpers for 3D Geometric Vectors -/

private theorem vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private theorem dotProduct_three (u v : Vec3) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

@[simp]
private theorem cross_zero (u v : Vec3) : (u ⨯₃ v) 0 = u 1 * v 2 - u 2 * v 1 := rfl

@[simp]
private theorem cross_one (u v : Vec3) : (u ⨯₃ v) 1 = u 2 * v 0 - u 0 * v 2 := rfl

@[simp]
private theorem cross_two (u v : Vec3) : (u ⨯₃ v) 2 = u 0 * v 1 - u 1 * v 0 := rfl

private theorem cross_dot_right (u v : Vec3) : (u ⨯₃ v) ⬝ᵥ v = 0 := by
  rw [dotProduct_three, cross_zero, cross_one, cross_two]
  ring

private def vecOfQuatCLM : ℍ[ℝ] →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := Quaternion.vecOfQuat
      map_add' := Quaternion.vecOfQuat_add
      map_smul' := Quaternion.vecOfQuat_smul }

/-! ## Euclidean Vector Norm and Unit Vector Foundational Lemmas (Notation & Eq. 15) -/

/-- The self dot product $\mathbf{v} \cdot \mathbf{v}$ of any 3D real vector is nonnegative. -/
theorem dotProduct_self_nonneg (v : Vec3) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The Euclidean norm $\|\mathbf{v}\|_2 = \sqrt{\mathbf{v} \cdot \mathbf{v}}$ is nonnegative. -/
theorem vecNorm_nonneg (v : Vec3) : 0 ≤ vecNorm v := by
  rw [vecNorm_def]
  exact Real.sqrt_nonneg _

/-- Squared Euclidean norm identity $\|\mathbf{v}\|_2^2 = \mathbf{v} \cdot \mathbf{v}$. -/
theorem vecNorm_sq (v : Vec3) : vecNorm v ^ 2 = v ⬝ᵥ v := by
  rw [vecNorm_def, Real.sq_sqrt (dotProduct_self_nonneg v)]

/-- The self dot product $\mathbf{v} \cdot \mathbf{v}$ vanishes if and only if $\mathbf{v} = 0$. -/
theorem dotProduct_self_eq_zero_iff (v : Vec3) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [dotProduct_three] at h
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact vec3_ext h0 h1 h2
  · rintro rfl
    simp

/-- The Euclidean norm $\|\mathbf{v}\|_2$ vanishes if and only if $\mathbf{v} = 0$. -/
theorem vecNorm_eq_zero_iff (v : Vec3) : vecNorm v = 0 ↔ v = 0 := by
  rw [vecNorm_def, Real.sqrt_eq_zero (dotProduct_self_nonneg v), dotProduct_self_eq_zero_iff]

/-- The Euclidean norm of the zero vector is zero. -/
theorem vecNorm_zero : vecNorm 0 = 0 :=
  (vecNorm_eq_zero_iff 0).mpr rfl

/-- The Euclidean norm $\|\mathbf{v}\|_2$ is strictly positive if and only if
$\mathbf{v} \neq 0$. -/
theorem vecNorm_pos_iff (v : Vec3) : 0 < vecNorm v ↔ v ≠ 0 := by
  constructor
  · intro h hv
    rw [hv, vecNorm_zero] at h
    exact lt_irrefl (0 : ℝ) h
  · intro hv
    exact lt_of_le_of_ne (vecNorm_nonneg v)
      (Ne.symm ((vecNorm_eq_zero_iff v).not.mpr hv))

/-- The zero-guarded unit vector of $0$ is $0$, Eq. (15). -/
@[simp]
theorem unitVec_zero : unitVec 0 = 0 := by
  simp [unitVec_def]

/-- For $\|\mathbf{v}\|_2 > 0$, `unitVec v` equals $\|\mathbf{v}\|_2^{-1} \mathbf{v}$, Eq. (15). -/
theorem unitVec_of_pos {v : Vec3} (hv : 0 < vecNorm v) :
    unitVec v = (vecNorm v)⁻¹ • v := by
  rw [unitVec_def, ite_eq_left_iff.mpr (fun h => (h hv).elim)]

/-- For $\|\mathbf{v}\|_2 > 0$, $\hat{\mathbf{v}} \cdot \hat{\mathbf{v}} = 1$. -/
theorem unitVec_dot_self {v : Vec3} (hv : 0 < vecNorm v) :
    unitVec v ⬝ᵥ unitVec v = 1 := by
  rw [unitVec_of_pos hv, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← vecNorm_sq]
  have hne : vecNorm v ≠ 0 := ne_of_gt hv
  field_simp [hne]

/-- For $\|\mathbf{v}\|_2 > 0$, $\|\hat{\mathbf{v}}\|_2 = 1$. -/
theorem vecNorm_unitVec {v : Vec3} (hv : 0 < vecNorm v) :
    vecNorm (unitVec v) = 1 := by
  rw [vecNorm_def, unitVec_dot_self hv, Real.sqrt_one]

/-- For every $\mathbf{v} \in \mathbb{R}^3$,
$\mathbf{v} \cdot \hat{\mathbf{v}} = \|\mathbf{v}\|_2$. -/
theorem dot_unitVec_self (v : Vec3) : v ⬝ᵥ unitVec v = vecNorm v := by
  by_cases hv : 0 < vecNorm v
  · rw [unitVec_of_pos hv, dotProduct_smul, smul_eq_mul, ← vecNorm_sq]
    have hne : vecNorm v ≠ 0 := ne_of_gt hv
    field_simp [hne]
  · have hz : vecNorm v = 0 := le_antisymm (not_lt.mp hv) (vecNorm_nonneg v)
    have hv0 : v = 0 := (vecNorm_eq_zero_iff v).mp hz
    subst hv0
    simp

/-! ## Section 2.1: Shuster Quaternion Algebra and Attitude Kinematics (Eqs. 1–3, 5) -/

/-- Vector part of Shuster (JPL) quaternion multiplication $\bar{\mathbf{p}} \otimes
\bar{\mathbf{q}} = \bar{\mathbf{q}} \bar{\mathbf{p}}$, Eq. (3)
(`AAStemplatev2_0_6.tex:91-96`):
$\mathrm{vec}(\bar{\mathbf{p}} \otimes \bar{\mathbf{q}}) = p \mathbf{q} + q \mathbf{p} -
\mathbf{p} \times \mathbf{q}$. -/
theorem jplMul_vec (p q : ℍ[ℝ]) :
    Quaternion.vecOfQuat (jplMul p q) =
      p.re • Quaternion.vecOfQuat q + q.re • Quaternion.vecOfQuat p -
        Quaternion.vecOfQuat p ⨯₃ Quaternion.vecOfQuat q := by
  apply vec3_ext <;>
    (simp [jplMul_def, Quaternion.vecOfQuat_apply_zero, Quaternion.vecOfQuat_apply_one,
      Quaternion.vecOfQuat_apply_two]; ring)

/-- Scalar part of Shuster (JPL) quaternion multiplication $\bar{\mathbf{p}} \otimes
\bar{\mathbf{q}} = \bar{\mathbf{q}} \bar{\mathbf{p}}$, Eq. (3)
(`AAStemplatev2_0_6.tex:91-96`):
$(\bar{\mathbf{p}} \otimes \bar{\mathbf{q}}).\mathrm{re} = p q - \mathbf{p} \cdot \mathbf{q}$. -/
theorem jplMul_scalar (p q : ℍ[ℝ]) :
    (jplMul p q).re = p.re * q.re - Quaternion.vecOfQuat p ⬝ᵥ Quaternion.vecOfQuat q := by
  simp [jplMul_def, dotProduct_three, Quaternion.vecOfQuat_apply_zero,
    Quaternion.vecOfQuat_apply_one, Quaternion.vecOfQuat_apply_two]
  ring

/-- Shuster quaternion multiplication preserves the squared Euclidean norm:
$\|\bar{\mathbf{p}} \otimes \bar{\mathbf{q}}\|^2 = \|\bar{\mathbf{p}}\|^2 \|\bar{\mathbf{q}}\|^2$,
Eqs. (1) and (3). -/
theorem jplMul_normSq (p q : ℍ[ℝ]) :
    Quaternion.normSq (jplMul p q) = Quaternion.normSq p * Quaternion.normSq q := by
  rw [jplMul_def, map_mul, mul_comm]

/-- The product $\bar{\mathbf{p}} \otimes \bar{\mathbf{q}}$ of two unit quaternions is a unit
quaternion. -/
theorem normSq_jplMul_eq_one {p q : ℍ[ℝ]}
    (hp : Quaternion.normSq p = 1) (hq : Quaternion.normSq q = 1) :
    Quaternion.normSq (jplMul p q) = 1 := by
  rw [jplMul_normSq, hp, hq, mul_one]

/-- Quaternion conjugation $\bar{\mathbf{q}}^{-1}$ preserves the unit-norm condition. -/
theorem normSq_star_eq_one {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    Quaternion.normSq (star q) = 1 := by
  rw [Quaternion.normSq_star, hq]

/-- Associativity of Shuster quaternion multiplication, Eq. (3). -/
theorem jplMul_assoc (p q r : ℍ[ℝ]) :
    jplMul (jplMul p q) r = jplMul p (jplMul q r) := by
  simp [jplMul_def, mul_assoc]

/-- Anti-homomorphism property of quaternion conjugation:
$(\bar{\mathbf{p}} \otimes \bar{\mathbf{q}})^{-1} =
\bar{\mathbf{q}}^{-1} \otimes \bar{\mathbf{p}}^{-1}$. -/
theorem star_jplMul (p q : ℍ[ℝ]) :
    star (jplMul p q) = jplMul (star q) (star p) := by
  simp [jplMul_def, star_mul]

/-- Right inverse identity $\bar{\mathbf{q}} \otimes \bar{\mathbf{q}}^{-1} =
\|\bar{\mathbf{q}}\|^2$. -/
theorem jplMul_star_self (q : ℍ[ℝ]) :
    jplMul q (star q) = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) := by
  rw [jplMul_def, Quaternion.star_mul_self]

/-- Left inverse identity $\bar{\mathbf{q}}^{-1} \otimes \bar{\mathbf{q}} =
\|\bar{\mathbf{q}}\|^2$. -/
theorem star_jplMul_self (q : ℍ[ℝ]) :
    jplMul (star q) q = ((Quaternion.normSq q : ℝ) : ℍ[ℝ]) := by
  rw [jplMul_def, Quaternion.self_mul_star]

/-- For a unit quaternion $\bar{\mathbf{q}}$,
$\bar{\mathbf{q}} \otimes \bar{\mathbf{q}}^{-1} = 1$. -/
theorem jplMul_star_of_normSq_eq_one {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    jplMul q (star q) = 1 := by
  rw [jplMul_star_self, hq, Quaternion.coe_one]

/-- For a unit quaternion $\bar{\mathbf{q}}$,
$\bar{\mathbf{q}}^{-1} \otimes \bar{\mathbf{q}} = 1$. -/
theorem star_jplMul_of_normSq_eq_one {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    jplMul (star q) q = 1 := by
  rw [star_jplMul_self, hq, Quaternion.coe_one]

/-- Right multiplication by the identity quaternion $1$. -/
theorem jplMul_one (q : ℍ[ℝ]) : jplMul q 1 = q := by
  simp [jplMul_def]

/-- Left multiplication by the identity quaternion $1$. -/
theorem one_jplMul (q : ℍ[ℝ]) : jplMul 1 q = q := by
  simp [jplMul_def]

/-- Explicit vector part of the attitude quaternion kinematics Eq. (2):
$\dot{\mathbf{q}} = \frac{1}{2}(q \boldsymbol{\omega} - \boldsymbol{\omega} \times \mathbf{q})$
(`AAStemplatev2_0_6.tex:83-89`). -/
theorem quatKinematics_vec_eq (ω : Vec3) (q : ℍ[ℝ]) :
    Quaternion.vecOfQuat (quatKinematics ω q) =
      (1 / 2 : ℝ) • (q.re • ω - ω ⨯₃ Quaternion.vecOfQuat q) := by
  rw [quatKinematics_def, Quaternion.vecOfQuat_smul, jplMul_vec,
    Quaternion.pureOfVec_re, Quaternion.vecOfQuat_pureOfVec, zero_smul, zero_add]

/-- Explicit scalar part of the attitude quaternion kinematics Eq. (2):
$\dot{q} = -\frac{1}{2}(\boldsymbol{\omega} \cdot \mathbf{q})$ (`AAStemplatev2_0_6.tex:83-89`). -/
theorem quatKinematics_scalar_eq (ω : Vec3) (q : ℍ[ℝ]) :
    (quatKinematics ω q).re = -(1 / 2 : ℝ) * (ω ⬝ᵥ Quaternion.vecOfQuat q) := by
  rw [quatKinematics_def, Quaternion.re_smul, jplMul_scalar,
    Quaternion.pureOfVec_re, Quaternion.vecOfQuat_pureOfVec]
  simp only [smul_eq_mul, zero_mul, zero_sub]
  ring

/-- Orthogonality of the attitude kinematics derivative $\dot{\bar{\mathbf{q}}}$ to the quaternion
state $\bar{\mathbf{q}}$ ($\mathbf{q} \cdot \dot{\mathbf{q}} + q \dot{q} = 0$), ensuring unit-norm
preservation along Eqs. (2) and (5). -/
theorem quatKinematics_orthog (ω : Vec3) (q : ℍ[ℝ]) :
    Quaternion.vecOfQuat q ⬝ᵥ Quaternion.vecOfQuat (quatKinematics ω q) +
      q.re * (quatKinematics ω q).re = 0 := by
  rw [quatKinematics_vec_eq, quatKinematics_scalar_eq]
  simp only [dotProduct_three, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    cross_zero, cross_one, cross_two]
  ring

/-! ## Section 2.2: Error Quaternion Kinematics (Eqs. 6–7) -/

/-- The error quaternion $\bar{\mathbf{q}}_e = \bar{\mathbf{q}}_{\mathcal{D}} \otimes
\bar{\mathbf{q}}_{\mathcal{B}}^{-1}$ of two unit quaternions is a unit quaternion, Eq. (6). -/
theorem normSq_errorQuat_eq_one {qD qB : ℍ[ℝ]}
    (hD : Quaternion.normSq qD = 1) (hB : Quaternion.normSq qB = 1) :
    Quaternion.normSq (errorQuat qD qB) = 1 := by
  rw [errorQuat_def]
  exact normSq_jplMul_eq_one hD (normSq_star_eq_one hB)

/-- When $\bar{\mathbf{q}}_{\mathcal{D}} = \bar{\mathbf{q}}_{\mathcal{B}}$ has unit norm, the error
quaternion is the identity quaternion $1$, Eq. (6). -/
theorem errorQuat_self {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    errorQuat q q = 1 := by
  rw [errorQuat_def, jplMul_star_of_normSq_eq_one hq]

/-- Derivative of the inverse quaternion $\dot{\bar{\mathbf{q}}}_{\mathcal{B}}^{-1} =
-\frac{1}{2} \bar{\mathbf{q}}_{\mathcal{B}}^{-1} \otimes
\bar{\boldsymbol{\omega}}_{\mathcal{B}}^{\mathcal{B}}$ used in Eq. (7)
(`AAStemplatev2_0_6.tex:131-135`). -/
theorem star_quatKinematics (ωBB : Vec3) (qB : ℍ[ℝ]) :
    star (quatKinematics ωBB qB) =
      -(1 / 2 : ℝ) • jplMul (star qB) (Quaternion.pureOfVec ωBB) := by
  rw [quatKinematics_def, jplMul_def, jplMul_def, Quaternion.star_smul, star_mul,
    Quaternion.star_pureOfVec, neg_mul, smul_neg, neg_smul]

/-- First two steps of Eq. (7) (`\label{eq:error_kinematics}`, `AAStemplatev2_0_6.tex:130-137`):
$\dot{\bar{\mathbf{q}}}_{\mathcal{D}} \otimes \bar{\mathbf{q}}_{\mathcal{B}}^{-1} +
\bar{\mathbf{q}}_{\mathcal{D}} \otimes \dot{\bar{\mathbf{q}}}_{\mathcal{B}}^{-1} =
\frac{1}{2} \bar{\boldsymbol{\omega}}_{\mathcal{D}}^{\mathcal{D}} \otimes \bar{\mathbf{q}}_e -
\frac{1}{2} \bar{\mathbf{q}}_e \otimes \bar{\boldsymbol{\omega}}_{\mathcal{B}}^{\mathcal{B}}$. -/
theorem errorQuat_deriv_step1 (ωDD ωBB : Vec3) (qD qB : ℍ[ℝ]) :
    jplMul (quatKinematics ωDD qD) (star qB) + jplMul qD (star (quatKinematics ωBB qB)) =
      (1 / 2 : ℝ) • jplMul (Quaternion.pureOfVec ωDD) (errorQuat qD qB) -
        (1 / 2 : ℝ) • jplMul (errorQuat qD qB) (Quaternion.pureOfVec ωBB) := by
  rw [star_quatKinematics, quatKinematics_def, errorQuat_def]
  simp only [jplMul_def, mul_smul_comm, neg_smul, neg_mul, smul_mul_assoc, mul_assoc,
    sub_eq_add_neg]

/-- Frame transformation identity in Eq. (7) (`AAStemplatev2_0_6.tex:136-139`): for a unit error
quaternion $\bar{\mathbf{q}}_e$,
$(\bar{\mathbf{q}}_e \otimes \bar{\boldsymbol{\omega}}_{\mathcal{B}}^{\mathcal{B}} \otimes
\bar{\mathbf{q}}_e^{-1}) \otimes \bar{\mathbf{q}}_e =
\bar{\mathbf{q}}_e \otimes \bar{\boldsymbol{\omega}}_{\mathcal{B}}^{\mathcal{B}}$. -/
theorem jplMul_conj_cancel_right {qe : ℍ[ℝ]} (hqe : Quaternion.normSq qe = 1) (p : ℍ[ℝ]) :
    jplMul (jplMul (jplMul qe p) (star qe)) qe = jplMul qe p := by
  rw [jplMul_assoc (jplMul qe p) (star qe) qe, star_jplMul_of_normSq_eq_one hqe, jplMul_one]

/-- Complete derivation of Eq. (7) (`\label{eq:error_kinematics}`, `AAStemplatev2_0_6.tex:130-141`):
when $\bar{\boldsymbol{\omega}}_{\mathcal{B}}^{\mathcal{D}} = \bar{\mathbf{q}}_e \otimes
\bar{\boldsymbol{\omega}}_{\mathcal{B}}^{\mathcal{B}} \otimes \bar{\mathbf{q}}_e^{-1}$ for unit
$\bar{\mathbf{q}}_e = \bar{\mathbf{q}}_{\mathcal{D}} \otimes \bar{\mathbf{q}}_{\mathcal{B}}^{-1}$,
the error quaternion time derivative satisfies
$\dot{\bar{\mathbf{q}}}_e = \frac{1}{2} \bar{\boldsymbol{\omega}}_e^{\mathcal{D}} \otimes
\bar{\mathbf{q}}_e$. -/
theorem errorQuat_kinematics_eq (ωDD ωBB ωBD : Vec3) (qD qB : ℍ[ℝ])
    (hD : Quaternion.normSq qD = 1) (hB : Quaternion.normSq qB = 1)
    (hFrame : Quaternion.pureOfVec ωBD =
      jplMul (jplMul (errorQuat qD qB) (Quaternion.pureOfVec ωBB)) (star (errorQuat qD qB))) :
    jplMul (quatKinematics ωDD qD) (star qB) + jplMul qD (star (quatKinematics ωBB qB)) =
      quatKinematics (errorRate ωDD ωBD) (errorQuat qD qB) := by
  have hqe : Quaternion.normSq (errorQuat qD qB) = 1 := normSq_errorQuat_eq_one hD hB
  have hCancel :
      jplMul (Quaternion.pureOfVec ωBD) (errorQuat qD qB) =
        jplMul (errorQuat qD qB) (Quaternion.pureOfVec ωBB) := by
    rw [hFrame, jplMul_conj_cancel_right hqe]
  rw [errorQuat_deriv_step1, ← hCancel, quatKinematics_def, errorRate_def,
    sub_eq_add_neg ωDD ωBD, Quaternion.pureOfVec_add, Quaternion.pureOfVec_neg]
  simp only [jplMul_def, mul_add, mul_neg, smul_add, smul_neg, sub_eq_add_neg]

/-! ## Section 2.2: Eigen-Axis and Attitude Error Angle (Eqs. 8–10) -/

/-- When $\|\mathbf{q}_e\|_2 > 0$, the instantaneous eigen-axis $\hat{\mathbf{e}} =
\mathbf{q}_e / \|\mathbf{q}_e\|_2$ coincides with `unitVec (Quaternion.vecOfQuat qe)`, Eq. (8). -/
theorem eigenAxis_eq_unitVec {qe : ℍ[ℝ]} (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe)) :
    eigenAxis qe = unitVec (Quaternion.vecOfQuat qe) := by
  rw [eigenAxis_def, unitVec_of_pos hpos]

/-- When $\|\mathbf{q}_e\|_2 > 0$, $\hat{\mathbf{e}} \cdot \hat{\mathbf{e}} = 1$, Eq. (8). -/
theorem eigenAxis_dot_self {qe : ℍ[ℝ]} (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe)) :
    eigenAxis qe ⬝ᵥ eigenAxis qe = 1 := by
  rw [eigenAxis_eq_unitVec hpos]
  exact unitVec_dot_self hpos

/-- When $\|\mathbf{q}_e\|_2 > 0$, $\|\hat{\mathbf{e}}\|_2 = 1$, Eq. (8). -/
theorem vecNorm_eigenAxis {qe : ℍ[ℝ]} (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe)) :
    vecNorm (eigenAxis qe) = 1 := by
  rw [eigenAxis_eq_unitVec hpos]
  exact vecNorm_unitVec hpos

/-- Decomposition of the squared quaternion norm into scalar and vector parts:
$\|\bar{\mathbf{q}}\|^2 = q^2 + \mathbf{q} \cdot \mathbf{q}$, Eq. (1). -/
theorem normSq_eq_re_sq_add_dotProduct (q : ℍ[ℝ]) :
    Quaternion.normSq q = q.re ^ 2 + Quaternion.vecOfQuat q ⬝ᵥ Quaternion.vecOfQuat q := by
  rw [Quaternion.normSq_def', dotProduct_three, Quaternion.vecOfQuat_apply_zero,
    Quaternion.vecOfQuat_apply_one, Quaternion.vecOfQuat_apply_two]
  ring

/-- For a unit quaternion $\bar{\mathbf{q}}_e$,
$\|\mathbf{q}_e\|_2 = \sqrt{1 - q_e^2}$, Eq. (1). -/
theorem vecNorm_eq_sqrt_one_sub_re_sq {qe : ℍ[ℝ]} (hu : Quaternion.normSq qe = 1) :
    vecNorm (Quaternion.vecOfQuat qe) = Real.sqrt (1 - qe.re ^ 2) := by
  rw [vecNorm_def]
  have h : Quaternion.vecOfQuat qe ⬝ᵥ Quaternion.vecOfQuat qe = 1 - qe.re ^ 2 := by
    have hu' := normSq_eq_re_sq_add_dotProduct qe
    linarith
  rw [h]

/-- For a unit quaternion $\bar{\mathbf{q}}_e$, $-1 \le q_e$ and $q_e \le 1$. -/
theorem re_bounds_of_normSq_eq_one {qe : ℍ[ℝ]} (hu : Quaternion.normSq qe = 1) :
    -1 ≤ qe.re ∧ qe.re ≤ 1 := by
  have hu' := normSq_eq_re_sq_add_dotProduct qe
  have hsq : qe.re ^ 2 ≤ 1 := by linarith [dotProduct_self_nonneg (Quaternion.vecOfQuat qe)]
  exact abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; simpa using Real.sqrt_le_sqrt hsq)

/-- Cosine of half the error angle: $\cos(\theta_e / 2) = q_e$, Eqs. (8)–(9). -/
theorem cos_half_errorAngle (qe : ℍ[ℝ]) (hq0 : -1 ≤ qe.re) (hq1 : qe.re ≤ 1) :
    Real.cos (errorAngle qe / 2) = qe.re := by
  rw [errorAngle_def, mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.cos_arccos hq0 hq1

/-- Sine of half the error angle: $\sin(\theta_e / 2) = \|\mathbf{q}_e\|_2$, Eqs. (8)–(9). -/
theorem sin_half_errorAngle_eq_vecNorm {qe : ℍ[ℝ]} (hu : Quaternion.normSq qe = 1) :
    Real.sin (errorAngle qe / 2) = vecNorm (Quaternion.vecOfQuat qe) := by
  rw [errorAngle_def, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos,
    vecNorm_eq_sqrt_one_sub_re_sq hu]

/-- Axis-angle reconstruction identity Eq. (9) (`AAStemplatev2_0_6.tex:148-156`):
for a unit quaternion $\bar{\mathbf{q}}_e$ with $\|\mathbf{q}_e\|_2 > 0$,
`Quaternion.axisAngle (errorAngle qe) (eigenAxis qe) = qe`. -/
theorem axisAngle_errorAngle_eigenAxis {qe : ℍ[ℝ]}
    (hu : Quaternion.normSq qe = 1) (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe)) :
    Quaternion.axisAngle (errorAngle qe) (eigenAxis qe) = qe := by
  obtain ⟨hq0, hq1⟩ := re_bounds_of_normSq_eq_one hu
  have hne : vecNorm (Quaternion.vecOfQuat qe) ≠ 0 := ne_of_gt hpos
  ext
  · rw [Quaternion.axisAngle_re, cos_half_errorAngle qe hq0 hq1]
  all_goals
    simp only [Quaternion.axisAngle_imI, Quaternion.axisAngle_imJ, Quaternion.axisAngle_imK,
      sin_half_errorAngle_eq_vecNorm hu, eigenAxis_def, Pi.smul_apply, smul_eq_mul,
      Quaternion.vecOfQuat_apply_zero, Quaternion.vecOfQuat_apply_one,
      Quaternion.vecOfQuat_apply_two]
    field_simp [hne]

/-- Algebraic chain of Eq. (10) (`\label{eq:errorangle_dot}`, `AAStemplatev2_0_6.tex:158-161`):
$-\frac{2}{\sqrt{1 - q_e^2}} \dot{q}_e =
\boldsymbol{\omega}_e \cdot \frac{\mathbf{q}_e}{\|\mathbf{q}_e\|_2} =
\boldsymbol{\omega}_e \cdot \hat{\mathbf{e}}$. -/
theorem errorAngleDot_eq_neg_two_div_sqrt {qe : ℍ[ℝ]}
    (hu : Quaternion.normSq qe = 1) (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe)) (ωe : Vec3) :
    -(2 / Real.sqrt (1 - qe.re ^ 2)) * (quatKinematics ωe qe).re =
        ωe ⬝ᵥ ((vecNorm (Quaternion.vecOfQuat qe))⁻¹ • Quaternion.vecOfQuat qe) ∧
      ωe ⬝ᵥ ((vecNorm (Quaternion.vecOfQuat qe))⁻¹ • Quaternion.vecOfQuat qe) =
        errorAngleDot ωe (eigenAxis qe) := by
  constructor
  · rw [← vecNorm_eq_sqrt_one_sub_re_sq hu, quatKinematics_scalar_eq,
      dotProduct_smul, smul_eq_mul]
    have hne : vecNorm (Quaternion.vecOfQuat qe) ≠ 0 := ne_of_gt hpos
    field_simp [hne]
  · rw [errorAngleDot_def, eigenAxis_def]

/-- Calculus derivation of Eq. (10) (`\label{eq:errorangle_dot}`, `AAStemplatev2_0_6.tex:158-161`):
if the scalar part $q_e(t)$ has derivative $\dot{q}_e$ at $t$ with $-1 < q_e(t) < 1$, then
$\theta_e(t) = 2 \arccos(q_e(t))$ has derivative
$\dot{\theta}_e = -\frac{2}{\sqrt{1 - q_e(t)^2}} \dot{q}_e$ at $t$. -/
theorem hasDerivAt_errorAngle {qe : ℝ → ℝ} {qeDot t : ℝ}
    (h1 : -1 < qe t) (h2 : qe t < 1) (hd : HasDerivAt qe qeDot t) :
    HasDerivAt (fun s => 2 * Real.arccos (qe s))
      (-(2 / Real.sqrt (1 - qe t ^ 2)) * qeDot) t := by
  have harc : HasDerivAt (fun s => Real.arccos (qe s))
      (-(1 / Real.sqrt (1 - qe t ^ 2)) * qeDot) t :=
    (Real.hasDerivAt_arccos (ne_of_gt h1) (ne_of_lt h2)).comp t hd
  convert harc.const_mul 2 using 1
  ring

/-! ## Section 2.2: Eigen-Axis Time Derivative & Case-1 Repair (Eq. 11, Remarks 1–2) -/

/-- Calculus derivation of Eq. (11) line 1 (`\label{eq:eigenaxis_dot}`,
`AAStemplatev2_0_6.tex:165-170`): if $\mathbf{v}(t) \in \mathbb{R}^3$ has derivative
$\dot{\mathbf{v}}$ at $t$ and $\|\mathbf{v}(t)\|_2 > 0$, then the unit direction
$\hat{\mathbf{v}}(\tau) = \|\mathbf{v}(\tau)\|_2^{-1} \mathbf{v}(\tau)$ has derivative
`eigenAxisDotQuotient (v t) vDot` at $t$. -/
theorem hasDerivAt_eigenAxis {v : ℝ → Vec3} {vDot : Vec3} {t : ℝ}
    (hv : HasDerivAt v vDot t) (hpos : 0 < vecNorm (v t)) :
    HasDerivAt (fun τ => (vecNorm (v τ))⁻¹ • v τ)
      (eigenAxisDotQuotient (v t) vDot) t := by
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun τ => v τ i) (vDot i) t := hasDerivAt_pi.mp hv
  have hsq : ∀ i : Fin 3,
      HasDerivAt (fun τ => v τ i * v τ i) (2 * (v t i * vDot i)) t := fun i => by
    convert (hcomp i).mul (hcomp i) using 1; ring
  have hdot : HasDerivAt (fun τ => v τ ⬝ᵥ v τ) (2 * (v t ⬝ᵥ vDot)) t := by
    convert ((hsq 0).add (hsq 1)).add (hsq 2) using 1
    · exact funext fun τ => dotProduct_three (v τ) (v τ)
    · rw [dotProduct_three]; ring
  have hnorm_ne : vecNorm (v t) ≠ 0 := ne_of_gt hpos
  have hdot_ne : v t ⬝ᵥ v t ≠ 0 := by rw [← vecNorm_sq]; exact pow_ne_zero 2 hnorm_ne
  have hnorm : HasDerivAt (fun τ => vecNorm (v τ)) ((v t ⬝ᵥ vDot) / vecNorm (v t)) t := by
    convert hdot.sqrt hdot_ne using 1
    · exact funext fun τ => vecNorm_def (v τ)
    · rw [← vecNorm_def]; field_simp [hnorm_ne]
  have hinv : HasDerivAt (fun τ => (vecNorm (v τ))⁻¹)
      (-((v t ⬝ᵥ vDot) / vecNorm (v t)) / vecNorm (v t) ^ 2) t := hnorm.inv hnorm_ne
  rw [hasDerivAt_pi]
  intro i
  convert hinv.mul (hcomp i) using 1
  rw [eigenAxisDotQuotient_def, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ← vecNorm_sq]
  field_simp [hnorm_ne]; ring

/-- Quaternion corollary of Eq. (11) line 1 (`\label{eq:eigenaxis_dot}`,
`AAStemplatev2_0_6.tex:165-170`): if $\bar{\mathbf{q}}_e(t) \in \mathbb{H}$ has derivative
$\dot{\bar{\mathbf{q}}}_e$ at $t$ and $\|\mathbf{q}_e(t)\|_2 > 0$, then the instantaneous
eigen-axis $\hat{\mathbf{e}}(\tau) = \mathbf{q}_e(\tau) / \|\mathbf{q}_e(\tau)\|_2$ has derivative
`eigenAxisDotQuotient (Quaternion.vecOfQuat (qe t)) (Quaternion.vecOfQuat qeDot)` at $t$. -/
theorem hasDerivAt_eigenAxis_quat {qe : ℝ → ℍ[ℝ]} {qeDot : ℍ[ℝ]} {t : ℝ}
    (hqe : HasDerivAt qe qeDot t)
    (hpos : 0 < vecNorm (Quaternion.vecOfQuat (qe t))) :
    HasDerivAt (fun τ => eigenAxis (qe τ))
      (eigenAxisDotQuotient (Quaternion.vecOfQuat (qe t)) (Quaternion.vecOfQuat qeDot)) t := by
  have hv : HasDerivAt (fun τ => Quaternion.vecOfQuat (qe τ)) (Quaternion.vecOfQuat qeDot) t :=
    vecOfQuatCLM.hasFDerivAt.comp_hasDerivAt t hqe
  simpa only [eigenAxis_def] using hasDerivAt_eigenAxis hv hpos

/-- Vector triple product identity
$\mathbf{a} \times (\mathbf{b} \times \mathbf{c}) =
(\mathbf{a} \cdot \mathbf{c})\mathbf{b} - (\mathbf{a} \cdot \mathbf{b})\mathbf{c}$
explicitly cited on line 178 (`AAStemplatev2_0_6.tex:178`). -/
theorem vector_triple_product (a b c : Vec3) :
    a ⨯₃ (b ⨯₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  apply vec3_ext <;> (simp [dotProduct_three]; ring)

/-- First step of Eq. (11) (`\label{eq:eigenaxis_dot}`, `AAStemplatev2_0_6.tex:165-172`):
the quotient-rule expression for $\dot{\hat{\mathbf{e}}}$ equals the vector triple product form
$\frac{1}{\|\mathbf{q}_e\|^3} \mathbf{q}_e \times (\dot{\mathbf{q}}_e \times \mathbf{q}_e)$. -/
theorem eigenAxisDotQuotient_eq_eigenAxisDotTriple (qeVec qeVecDot : Vec3) :
    eigenAxisDotQuotient qeVec qeVecDot = eigenAxisDotTriple qeVec qeVecDot := by
  rw [eigenAxisDotQuotient_def, eigenAxisDotTriple_def,
    vector_triple_product qeVec qeVecDot qeVec]

/-- Second step of Eq. (11) (`\label{eq:eigenaxis_dot}`, `AAStemplatev2_0_6.tex:172-173`):
in frame $\mathcal{B}$, $\dot{\bar{\mathbf{q}}}_e = \frac{1}{2} \bar{\mathbf{q}}_e \otimes
\bar{\boldsymbol{\omega}}_e^{\mathcal{B}}$ has vector part
$\dot{\mathbf{q}}_e = \frac{1}{2}(q_e \boldsymbol{\omega}_e^{\mathcal{B}} +
\boldsymbol{\omega}_e^{\mathcal{B}} \times \mathbf{q}_e)$, and substituting this into
`eigenAxisDotTriple` yields `eigenAxisDotExpanded`. -/
theorem eigenAxisDotTriple_eq_eigenAxisDotExpanded (qe : ℍ[ℝ]) (ωeB : Vec3) :
    eigenAxisDotTriple (Quaternion.vecOfQuat qe)
        ((1 / 2 : ℝ) • Quaternion.vecOfQuat (jplMul qe (Quaternion.pureOfVec ωeB))) =
      eigenAxisDotExpanded qe ωeB := by
  rw [eigenAxisDotTriple_def, eigenAxisDotExpanded_def, jplMul_vec,
    Quaternion.pureOfVec_re, Quaternion.vecOfQuat_pureOfVec]
  apply vec3_ext <;> (simp [dotProduct_three]; ring)

/-- Second step of Eq. (11) expressed via `quatKinematics ωeD qe` under the frame transformation
$\bar{\boldsymbol{\omega}}_e^{\mathcal{D}} \otimes \bar{\mathbf{q}}_e =
\bar{\mathbf{q}}_e \otimes \bar{\boldsymbol{\omega}}_e^{\mathcal{B}}$ from Eq. (7)
(`AAStemplatev2_0_6.tex:138-140,172-173`). -/
theorem eigenAxisDotTriple_quatKinematics_eq_eigenAxisDotExpanded
    (qe : ℍ[ℝ]) (ωeD ωeB : Vec3)
    (hFrame : jplMul (Quaternion.pureOfVec ωeD) qe = jplMul qe (Quaternion.pureOfVec ωeB)) :
    eigenAxisDotTriple (Quaternion.vecOfQuat qe)
        (Quaternion.vecOfQuat (quatKinematics ωeD qe)) =
      eigenAxisDotExpanded qe ωeB := by
  rw [quatKinematics_def, Quaternion.vecOfQuat_smul, hFrame]
  exact eigenAxisDotTriple_eq_eigenAxisDotExpanded qe ωeB

/-- For any unit vector $\hat{\mathbf{e}}$ ($\hat{\mathbf{e}} \cdot \hat{\mathbf{e}} = 1$), the
true perpendicular component $\boldsymbol{\omega}_{e_\perp} = \boldsymbol{\omega}_e -
(\hat{\mathbf{e}} \cdot \boldsymbol{\omega}_e)\hat{\mathbf{e}}$ is orthogonal to
$\hat{\mathbf{e}}$, Eq. (11). -/
theorem errorRatePerp_dot_eigenAxis {eHat : Vec3} (he : eHat ⬝ᵥ eHat = 1) (ωe : Vec3) :
    errorRatePerp ωe eHat ⬝ᵥ eHat = 0 := by
  rw [errorRatePerp_def, sub_dotProduct, smul_dotProduct, smul_eq_mul, he, mul_one,
    dotProduct_comm eHat ωe, sub_self]

/-- Helper expanding the outer cross product in `eigenAxisDotExpanded` via the vector triple
product identity. -/
private theorem cross_eigenAxisDotExpanded_inner (qe : ℍ[ℝ]) (ωe : Vec3) :
    let v := Quaternion.vecOfQuat qe
    v ⨯₃ (qe.re • (ωe ⨯₃ v) - (v ⬝ᵥ v) • ωe + (ωe ⬝ᵥ v) • v) =
      (qe.re * (v ⬝ᵥ v)) • ωe -
        (qe.re * (v ⬝ᵥ ωe)) • v +
        (v ⬝ᵥ v) • (ωe ⨯₃ v) := by
  apply vec3_ext <;> (simp [dotProduct_three]; ring)

/-- Third step of Eq. (11) (`\label{eq:eigenaxis_dot}`, `AAStemplatev2_0_6.tex:173-174`):
with the true orthogonal projection $\boldsymbol{\omega}_{e_\perp} = \boldsymbol{\omega}_e -
(\hat{\mathbf{e}} \cdot \boldsymbol{\omega}_e)\hat{\mathbf{e}}$, the third line of Eq. (11) equals
the fourth line $\frac{1}{2}\left(\frac{q_e}{\|\mathbf{q}_e\|}\boldsymbol{\omega}_{e_\perp} +
\boldsymbol{\omega}_{e_\perp} \times \hat{\mathbf{e}}\right)$. -/
theorem eigenAxisDotExpanded_eq_eigenAxisDot {qe : ℍ[ℝ]}
    (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe)) (ωe : Vec3) :
    eigenAxisDotExpanded qe ωe =
      eigenAxisDot qe (errorRatePerp ωe (eigenAxis qe)) := by
  have hne : vecNorm (Quaternion.vecOfQuat qe) ≠ 0 := ne_of_gt hpos
  rw [eigenAxisDotExpanded_def]
  dsimp only
  rw [cross_eigenAxisDotExpanded_inner, ← vecNorm_sq,
    eigenAxisDot_def, errorRatePerp_def, eigenAxis_def, smul_dotProduct, smul_eq_mul]
  apply vec3_ext <;>
    (simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
      cross_zero, cross_one, cross_two]; field_simp [hne]; ring)

/-- Complete four-line chain of Eq. (11) (`\label{eq:eigenaxis_dot}`,
`AAStemplatev2_0_6.tex:165-175`): for $\|\mathbf{q}_e\|_2 > 0$ and
$\dot{\mathbf{q}}_e = \frac{1}{2}\mathrm{vec}(\bar{\mathbf{q}}_e \otimes
\bar{\boldsymbol{\omega}}_e^{\mathcal{B}})$, all four lines of Eq. (11) are equal. -/
theorem eigenAxisDotQuotient_eq_eigenAxisDot {qe : ℍ[ℝ]}
    (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe)) (ωeB : Vec3) :
    eigenAxisDotQuotient (Quaternion.vecOfQuat qe)
        ((1 / 2 : ℝ) • Quaternion.vecOfQuat (jplMul qe (Quaternion.pureOfVec ωeB))) =
      eigenAxisDot qe (errorRatePerp ωeB (eigenAxis qe)) := by
  rw [eigenAxisDotQuotient_eq_eigenAxisDotTriple,
    eigenAxisDotTriple_eq_eigenAxisDotExpanded,
    eigenAxisDotExpanded_eq_eigenAxisDot hpos]

/-- The eigen-axis derivative $\dot{\hat{\mathbf{e}}}$ is orthogonal to the unit eigen-axis
$\hat{\mathbf{e}}$ ($\dot{\hat{\mathbf{e}}} \cdot \hat{\mathbf{e}} = 0$). -/
theorem eigenAxisDot_orthog_eigenAxis {qe : ℍ[ℝ]}
    (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe)) (ωe : Vec3) :
    eigenAxisDot qe (errorRatePerp ωe (eigenAxis qe)) ⬝ᵥ eigenAxis qe = 0 := by
  have he : eigenAxis qe ⬝ᵥ eigenAxis qe = 1 := eigenAxis_dot_self hpos
  have hperp : errorRatePerp ωe (eigenAxis qe) ⬝ᵥ eigenAxis qe = 0 :=
    errorRatePerp_dot_eigenAxis he ωe
  have hcross : (errorRatePerp ωe (eigenAxis qe) ⨯₃ eigenAxis qe) ⬝ᵥ eigenAxis qe = 0 :=
    cross_dot_right _ _
  rw [eigenAxisDot_def, smul_dotProduct, add_dotProduct, smul_dotProduct, hperp, hcross,
    smul_zero, add_zero, smul_zero]

/-- Counterexample to the literal display formula
$\boldsymbol{\omega}_{e_\perp}^{\text{paper}} = \boldsymbol{\omega}_e -
(\hat{\mathbf{e}} \cdot \boldsymbol{\omega}_e)\boldsymbol{\omega}_e$ printed on line 178
(`AAStemplatev2_0_6.tex:177-178`): there exist a unit error quaternion $\bar{\mathbf{q}}_e$ with
$\|\mathbf{q}_e\|_2 > 0$ and an angular velocity error $\boldsymbol{\omega}_e$ such that
$\boldsymbol{\omega}_{e_\perp}^{\text{paper}} \cdot \hat{\mathbf{e}} \neq 0$ and the fourth line of
Eq. (11) evaluated with $\boldsymbol{\omega}_{e_\perp}^{\text{paper}}$ does not equal the third line
of Eq. (11). -/
theorem errorRatePerpPaper_not_orthogonal_counterexample :
    ∃ (qe : ℍ[ℝ]) (ωe : Vec3),
      Quaternion.normSq qe = 1 ∧ 0 < vecNorm (Quaternion.vecOfQuat qe) ∧
      errorRatePerpPaper ωe (eigenAxis qe) ⬝ᵥ eigenAxis qe ≠ 0 ∧
      eigenAxisDotExpanded qe ωe ≠
        eigenAxisDot qe (errorRatePerpPaper ωe (eigenAxis qe)) := by
  let qe : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let ωe : Vec3 := ![2, 1, 0]
  have hvec : Quaternion.vecOfQuat qe = ![1, 0, 0] := by
    rw [Quaternion.vecOfQuat_def]
  have hnorm : vecNorm (Quaternion.vecOfQuat qe) = 1 := by
    rw [hvec, vecNorm_def, dotProduct_three]
    simp
  refine ⟨qe, ωe, ?_, ?_, ?_, ?_⟩
  · rw [Quaternion.normSq_def']
    simp [qe]
  · linarith
  · rw [errorRatePerpPaper_def, eigenAxis_def, hnorm, hvec, dotProduct_three, dotProduct_three]
    simp [ωe]
    norm_num
  · intro hEq
    have h2 := congrFun hEq 2
    rw [eigenAxisDotExpanded_def, eigenAxisDot_def, errorRatePerpPaper_def,
      eigenAxis_def] at h2
    dsimp only at h2
    rw [hnorm, hvec, dotProduct_three, dotProduct_three] at h2
    simp [qe, ωe] at h2
    linarith

/-- Remark 1 (`AAStemplatev2_0_6.tex:180`): for a unit error quaternion with
$\|\mathbf{q}_e\|_2 > 0$, we have $\sin(\theta_e / 2) > 0$ and the scalar factor
$\frac{q_e}{\|\mathbf{q}_e\|_2}$ multiplying $\boldsymbol{\omega}_{e_\perp}$ in Eq. (11) equals
$\cot(\theta_e / 2) = \frac{\cos(\theta_e / 2)}{\sin(\theta_e / 2)}$. -/
theorem remark_1_cot_scaling {qe : ℍ[ℝ]}
    (hu : Quaternion.normSq qe = 1) (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe)) :
    0 < Real.sin (errorAngle qe / 2) ∧
      qe.re / vecNorm (Quaternion.vecOfQuat qe) =
        Real.cos (errorAngle qe / 2) / Real.sin (errorAngle qe / 2) := by
  obtain ⟨hq0, hq1⟩ := re_bounds_of_normSq_eq_one hu
  rw [cos_half_errorAngle qe hq0 hq1, sin_half_errorAngle_eq_vecNorm hu]
  exact ⟨hpos, rfl⟩

/-- Remark 1 (`AAStemplatev2_0_6.tex:180`): as $\theta_e \to 0^+$, the scaling factor
$\cot(\theta_e / 2) = \frac{\cos(\theta_e / 2)}{\sin(\theta_e / 2)}$ in Eq. (11) diverges to
$+\infty$. -/
theorem remark_1_cot_tendsto_atTop :
    Filter.Tendsto (fun θ => Real.cos (θ / 2) / Real.sin (θ / 2))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hhalf : Filter.Tendsto (fun θ : ℝ => θ / 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Filter.Tendsto (fun θ : ℝ => θ / 2) (nhds (0 : ℝ)) (nhds (0 / 2 : ℝ)) :=
      (continuous_id.div_const 2).continuousAt
    rw [zero_div] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hcos : Filter.Tendsto (fun θ : ℝ => Real.cos (θ / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    by simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hhalf
  have hsin_nhds :
      Filter.Tendsto (fun θ : ℝ => Real.sin (θ / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    by simpa [Function.comp_def, Real.sin_zero] using (Real.continuous_sin.tendsto 0).comp hhalf
  have hsin_pos : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < Real.sin (θ / 2) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * Real.pi)] with θ hθ
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hsin_gt : Filter.Tendsto (fun θ : ℝ => Real.sin (θ / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsin_nhds hsin_pos
  simpa [div_eq_mul_inv] using hcos.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hsin_gt)

/-- Remark 2 (`AAStemplatev2_0_6.tex:182-183`): when the off-axis error rate vanishes
($\boldsymbol{\omega}_{e_\perp} = 0$), the eigen-axis derivative vanishes
($\dot{\hat{\mathbf{e}}} = 0$) even if the total error angular velocity is nonzero
($\boldsymbol{\omega}_e \neq 0$), corresponding to pure single-axis rotational motion along
$\hat{\mathbf{e}}$. -/
theorem remark_2_pure_single_axis {qe : ℍ[ℝ]}
    (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe))
    {ωe : Vec3} (hperp : errorRatePerp ωe (eigenAxis qe) = 0) :
    eigenAxisDot qe (errorRatePerp ωe (eigenAxis qe)) = 0 ∧
      eigenAxisDotExpanded qe ωe = 0 := by
  have h1 : eigenAxisDot qe (errorRatePerp ωe (eigenAxis qe)) = 0 := by
    rw [hperp, eigenAxisDot_def]
    ext i
    match i with | 0 | 1 | 2 => simp
  refine ⟨h1, ?_⟩
  rw [eigenAxisDotExpanded_eq_eigenAxisDot hpos, h1]

/-- Non-vacuous witness for Remark 2 (`AAStemplatev2_0_6.tex:182-183`): any nonzero scalar multiple
$\boldsymbol{\omega}_e = c \hat{\mathbf{e}}$ ($c \neq 0$) along the eigen-axis satisfies
$\boldsymbol{\omega}_e \neq 0$, $\boldsymbol{\omega}_{e_\perp} = 0$, and
$\dot{\hat{\mathbf{e}}} = 0$. -/
theorem remark_2_axial_rate_vanishes {qe : ℍ[ℝ]}
    (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe)) {c : ℝ} (hc : c ≠ 0) :
    c • eigenAxis qe ≠ 0 ∧
      errorRatePerp (c • eigenAxis qe) (eigenAxis qe) = 0 ∧
      eigenAxisDotExpanded qe (c • eigenAxis qe) = 0 := by
  have he : eigenAxis qe ⬝ᵥ eigenAxis qe = 1 := eigenAxis_dot_self hpos
  have hperp : errorRatePerp (c • eigenAxis qe) (eigenAxis qe) = 0 := by
    rw [errorRatePerp_def, dotProduct_smul, smul_eq_mul, he, mul_one, sub_self]
  refine ⟨?_, hperp, (remark_2_pure_single_axis hpos hperp).2⟩
  intro hzero
  have hnorm : vecNorm (c • eigenAxis qe) = 0 := (vecNorm_eq_zero_iff _).mpr hzero
  have hdot : (c • eigenAxis qe) ⬝ᵥ (c • eigenAxis qe) = c ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, he]
    ring
  have hsq : c ^ 2 = 0 := by
    rw [← hdot, ← vecNorm_sq, hnorm]
    ring
  exact hc (sq_eq_zero_iff.mp hsq)

end Papers.arxiv_2408_09246
