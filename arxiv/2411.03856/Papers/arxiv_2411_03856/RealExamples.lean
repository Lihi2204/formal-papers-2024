module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Flaut, Andreea Baias, "Remarks
   regarding some special matrices", arXiv:2411.03856, https://arxiv.org/abs/2411.03856v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03856.RealKPotent

/-!
# Worked Real Quaternion $k$-Potent and Nilpotent Matrix Examples (Examples 7 and 9)

This module formalizes Examples 7 and 9 of Cristina Flaut and Andreea Baias,
*Remarks regarding some special matrices*, `arXiv:2411.03856v1`, Section 3 (`main.tex:526-594`,
`main.tex:606-755`):

* **Example 7** (`main.tex:526-594`, over the real division quaternion algebra $\mathbb{H}(-1,-1)$):
  - Part i): $7$-potent quaternion $x = \frac{1}{2}(1 + f_1 + f_2 + f_3)$ and $7$-potent matrices
    $\varphi(x), \rho(x)$ (`example7_i_claims`).
  - Part ii): $4$-potent quaternion $x = \frac{1}{2}(-1 + f_1 - f_2 + f_3)$ and $4$-potent matrices
    $\varphi(x), \rho(x)$ (`example7_ii_claims`).
  - Part iii): $5$-potent quaternion $x = \frac{1}{2}(f_1 - f_2 + \sqrt{2} f_3)$ and $5$-potent
    matrices $\varphi(x), \rho(x)$ (`example7_iii_claims`).
* **Example 9** (`main.tex:606-755`, over real split quaternion algebras):
  - Part i) in $\mathbb{H}(1,1)$ (`main.tex:608-668`): idempotent $q$ and matrices $\varphi(q),
    \rho(q)$; tripotent $w$ and matrices $\varphi(w), \rho(w)$; index-$2$ nilpotent $z$ and
    matrices $\varphi(z), \rho(z)$ (`example9_i_claims`).
  - Part ii) in $\mathbb{H}(2,3)$ (`main.tex:670-754`): idempotent $q_1, q_3$ and tripotent
    $q_2, q_4$ together with idempotence/tripotence of all eight explicit $4 \times 4$ matrices
    $\varphi(q_i), \rho(q_i)$ (`example9_ii_claims`; note `main.tex:697,704` prints the matrix
    labels for $q_2$ as $\varphi(q_1), \rho(q_1)$).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_03856

open Matrix
open scoped Quaternion

private theorem vec4_0 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (0 : Fin 4) = v0 := rfl
private theorem vec4_1 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (1 : Fin 4) = v1 := rfl
private theorem vec4_2 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (2 : Fin 4) = v2 := rfl
private theorem vec4_3 {α : Type*} (v0 v1 v2 v3 : α) :
    ![v0, v1, v2, v3] (3 : Fin 4) = v3 := rfl

/-! ### 1. Example 7: real division quaternion $k$-potent examples (`main.tex:526-594`) -/

section Example7

/-- Pure imaginary unit $\theta = (f_1 + f_2 + f_3)/\sqrt{3} \in \mathbb{H}(-1,-1)$ in
Example 7 i) (`main.tex:528`). -/
noncomputable def example7_i_theta : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)] :=
  ⟨0, 1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3⟩

/-- Quaternion $x = \frac{1}{2} + \frac{1}{2} f_1 + \frac{1}{2} f_2 + \frac{1}{2} f_3 \in
\mathbb{H}(-1,-1)$ in Example 7 i) (`main.tex:526-527`). -/
noncomputable def example7_i_x : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)] :=
  ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

/-- Complete formalization of Example 7 i) (`main.tex:526-548`): $\theta^2 = -1$,
$x = \cos(\pi/3) + \theta \sin(\pi/3)$, $\mathbf{n}(x) = 1$, $x^6 = 1$, $x^7 = x$, $x$ is a
$7$-potent element, and the explicit $4 \times 4$ matrices $\varphi(x)$ and $\rho(x)$ are
$7$-potent matrices. -/
theorem example7_i_claims :
    example7_i_theta ^ 2 = -1 ∧
    example7_i_x =
      Real.cos (Real.pi / 3) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) +
        Real.sin (Real.pi / 3) • example7_i_theta ∧
    quatNorm (-1) (-1) example7_i_x = 1 ∧
    example7_i_x ^ 6 = 1 ∧
    example7_i_x ^ 7 = example7_i_x ∧
    IsKPotent example7_i_x 7 ∧
    quatLeftRepr (-1) (-1) example7_i_x =
      Matrix.of ![![1 / 2, -1 / 2, -1 / 2, -1 / 2],
        ![1 / 2, 1 / 2, -1 / 2, 1 / 2],
        ![1 / 2, 1 / 2, 1 / 2, -1 / 2],
        ![1 / 2, -1 / 2, 1 / 2, 1 / 2]] ∧
    quatRightRepr (-1) (-1) example7_i_x =
      Matrix.of ![![1 / 2, -1 / 2, -1 / 2, -1 / 2],
        ![1 / 2, 1 / 2, 1 / 2, -1 / 2],
        ![1 / 2, -1 / 2, 1 / 2, 1 / 2],
        ![1 / 2, 1 / 2, -1 / 2, 1 / 2]] ∧
    IsKPotent (quatLeftRepr (-1) (-1) example7_i_x) 7 ∧
    IsKPotent (quatRightRepr (-1) (-1) example7_i_x) 7 := by
  have hsqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h3_inv : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, hsqrt3_sq, one_div]
  have hmul : (2 : ℝ)⁻¹ = Real.sqrt 3 / 2 * (Real.sqrt 3)⁻¹ := by
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hsqrt3_ne, one_div]
  have htheta : example7_i_theta ^ 2 = -1 := by
    rw [sq]
    ext <;> simp [example7_i_theta]
    linarith
  have hpolar :
      example7_i_x =
        Real.cos (Real.pi / 3) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) +
          Real.sin (Real.pi / 3) • example7_i_theta := by
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext <;> simp [example7_i_x, example7_i_theta, ← hmul]
  have hnorm : quatNorm (-1) (-1) example7_i_x = 1 := by
    simp [quatNorm_apply, example7_i_x]
    norm_num
  have hpow6 : example7_i_x ^ 6 = 1 := by
    ext <;> norm_num [pow_succ, pow_zero, example7_i_x]
  have hpow7 : example7_i_x ^ 7 = example7_i_x := by
    have h7 : (7 : ℕ) = 6 + 1 := rfl
    rw [h7, pow_succ, hpow6, one_mul]
  have hkpot : IsKPotent example7_i_x 7 := by
    rw [isKPotent_iff, unitalMulPow_eq_pow]
    refine ⟨by decide, hpow7, fun m hm1 hm2 h ↦ ?_⟩
    rw [unitalMulPow_eq_pow] at h
    interval_cases m
    · have hre := congrArg QuaternionAlgebra.re h
      norm_num [pow_succ, pow_zero, example7_i_x] at hre
    · have hre := congrArg QuaternionAlgebra.re h
      norm_num [pow_succ, pow_zero, example7_i_x] at hre
    · have hre := congrArg QuaternionAlgebra.re h
      norm_num [pow_succ, pow_zero, example7_i_x] at hre
    · have him := congrArg QuaternionAlgebra.imI h
      norm_num [pow_succ, pow_zero, example7_i_x] at him
    · have hre := congrArg QuaternionAlgebra.re h
      norm_num [pow_succ, pow_zero, example7_i_x] at hre
  have hleft :
      quatLeftRepr (-1) (-1) example7_i_x =
        Matrix.of ![![1 / 2, -1 / 2, -1 / 2, -1 / 2],
          ![1 / 2, 1 / 2, -1 / 2, 1 / 2],
          ![1 / 2, 1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, -1 / 2, 1 / 2, 1 / 2]] := by
    rw [quatLeftRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example7_i_x, vec4_0, vec4_1, vec4_2, vec4_3]) <;> norm_num
  have hright :
      quatRightRepr (-1) (-1) example7_i_x =
        Matrix.of ![![1 / 2, -1 / 2, -1 / 2, -1 / 2],
          ![1 / 2, 1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, -1 / 2, 1 / 2, 1 / 2],
          ![1 / 2, 1 / 2, -1 / 2, 1 / 2]] := by
    rw [quatRightRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example7_i_x, vec4_0, vec4_1, vec4_2, vec4_3]) <;> norm_num
  exact ⟨htheta, hpolar, hnorm, hpow6, hpow7, hkpot, hleft, hright,
    (isKPotent_quatLeftRepr_iff (-1 : ℝ) (-1 : ℝ) example7_i_x 7).mpr hkpot,
    (isKPotent_quatRightRepr_iff (-1 : ℝ) (-1 : ℝ) example7_i_x 7).mpr hkpot⟩

/-- Pure imaginary unit $\theta = (f_1 - f_2 + f_3)/\sqrt{3} \in \mathbb{H}(-1,-1)$ in
Example 7 ii) (`main.tex:550-551`). -/
noncomputable def example7_ii_theta : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)] :=
  ⟨0, 1 / Real.sqrt 3, -1 / Real.sqrt 3, 1 / Real.sqrt 3⟩

/-- Quaternion $x = -\frac{1}{2} + \frac{1}{2} f_1 - \frac{1}{2} f_2 + \frac{1}{2} f_3 \in
\mathbb{H}(-1,-1)$ in Example 7 ii) (`main.tex:549-550`). -/
noncomputable def example7_ii_x : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)] :=
  ⟨-1 / 2, 1 / 2, -1 / 2, 1 / 2⟩

/-- Complete formalization of Example 7 ii) (`main.tex:549-572`): $\theta^2 = -1$,
$x = \cos(2\pi/3) + \theta \sin(2\pi/3)$, $\mathbf{n}(x) = 1$, $x^3 = 1$, $x^4 = x$, $x$ is a
$4$-potent element, and the explicit $4 \times 4$ matrices $\varphi(x)$ and $\rho(x)$ are
$4$-potent matrices. -/
theorem example7_ii_claims :
    example7_ii_theta ^ 2 = -1 ∧
    example7_ii_x =
      Real.cos (2 * Real.pi / 3) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) +
        Real.sin (2 * Real.pi / 3) • example7_ii_theta ∧
    quatNorm (-1) (-1) example7_ii_x = 1 ∧
    example7_ii_x ^ 3 = 1 ∧
    example7_ii_x ^ 4 = example7_ii_x ∧
    IsKPotent example7_ii_x 4 ∧
    quatLeftRepr (-1) (-1) example7_ii_x =
      Matrix.of ![![-1 / 2, -1 / 2, 1 / 2, -1 / 2],
        ![1 / 2, -1 / 2, -1 / 2, -1 / 2],
        ![-1 / 2, 1 / 2, -1 / 2, -1 / 2],
        ![1 / 2, 1 / 2, 1 / 2, -1 / 2]] ∧
    quatRightRepr (-1) (-1) example7_ii_x =
      Matrix.of ![![-1 / 2, -1 / 2, 1 / 2, -1 / 2],
        ![1 / 2, -1 / 2, 1 / 2, 1 / 2],
        ![-1 / 2, -1 / 2, -1 / 2, 1 / 2],
        ![1 / 2, -1 / 2, -1 / 2, -1 / 2]] ∧
    IsKPotent (quatLeftRepr (-1) (-1) example7_ii_x) 4 ∧
    IsKPotent (quatRightRepr (-1) (-1) example7_ii_x) 4 := by
  have hsqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h3_inv : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, hsqrt3_sq, one_div]
  have hmul : (2 : ℝ)⁻¹ = Real.sqrt 3 / 2 * (Real.sqrt 3)⁻¹ := by
    rw [div_mul_eq_mul_div, mul_inv_cancel₀ hsqrt3_ne, one_div]
  have htheta : example7_ii_theta ^ 2 = -1 := by
    rw [sq]
    ext <;> simp [example7_ii_theta, neg_div]
    linarith
  have hangle : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have hpolar :
      example7_ii_x =
        Real.cos (2 * Real.pi / 3) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) +
          Real.sin (2 * Real.pi / 3) • example7_ii_theta := by
    rw [hangle, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext <;> simp [example7_ii_x, example7_ii_theta, neg_div, ← hmul]
  have hnorm : quatNorm (-1) (-1) example7_ii_x = 1 := by
    simp [quatNorm_apply, example7_ii_x]
    norm_num
  have hpow3 : example7_ii_x ^ 3 = 1 := by
    ext <;> norm_num [pow_succ, pow_zero, example7_ii_x]
  have hpow4 : example7_ii_x ^ 4 = example7_ii_x := by
    have h4 : (4 : ℕ) = 3 + 1 := rfl
    rw [h4, pow_succ, hpow3, one_mul]
  have hkpot : IsKPotent example7_ii_x 4 := by
    rw [isKPotent_iff, unitalMulPow_eq_pow]
    refine ⟨by decide, hpow4, fun m hm1 hm2 h ↦ ?_⟩
    rw [unitalMulPow_eq_pow] at h
    interval_cases m
    · have him := congrArg QuaternionAlgebra.imI h
      norm_num [pow_succ, pow_zero, example7_ii_x] at him
    · have hre := congrArg QuaternionAlgebra.re h
      norm_num [pow_succ, pow_zero, example7_ii_x] at hre
  have hleft :
      quatLeftRepr (-1) (-1) example7_ii_x =
        Matrix.of ![![-1 / 2, -1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, -1 / 2, -1 / 2, -1 / 2],
          ![-1 / 2, 1 / 2, -1 / 2, -1 / 2],
          ![1 / 2, 1 / 2, 1 / 2, -1 / 2]] := by
    rw [quatLeftRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example7_ii_x, vec4_0, vec4_1, vec4_2, vec4_3]) <;> norm_num
  have hright :
      quatRightRepr (-1) (-1) example7_ii_x =
        Matrix.of ![![-1 / 2, -1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, -1 / 2, 1 / 2, 1 / 2],
          ![-1 / 2, -1 / 2, -1 / 2, 1 / 2],
          ![1 / 2, -1 / 2, -1 / 2, -1 / 2]] := by
    rw [quatRightRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example7_ii_x, vec4_0, vec4_1, vec4_2, vec4_3]) <;> norm_num
  exact ⟨htheta, hpolar, hnorm, hpow3, hpow4, hkpot, hleft, hright,
    (isKPotent_quatLeftRepr_iff (-1 : ℝ) (-1 : ℝ) example7_ii_x 4).mpr hkpot,
    (isKPotent_quatRightRepr_iff (-1 : ℝ) (-1 : ℝ) example7_ii_x 4).mpr hkpot⟩

/-- Pure imaginary unit $\theta = (f_1 - f_2 + \sqrt{2} f_3)/2 \in \mathbb{H}(-1,-1)$ in
Example 7 iii) (`main.tex:574-575`). -/
noncomputable def example7_iii_theta : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)] :=
  ⟨0, 1 / 2, -1 / 2, Real.sqrt 2 / 2⟩

/-- Quaternion $x = \frac{1}{2} f_1 - \frac{1}{2} f_2 + \frac{\sqrt{2}}{2} f_3 \in
\mathbb{H}(-1,-1)$ in Example 7 iii) (`main.tex:573-574`). -/
noncomputable def example7_iii_x : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)] :=
  example7_iii_theta

/-- Complete formalization of Example 7 iii) (`main.tex:573-594`): $\theta^2 = -1$,
$x = \cos(\pi/2) + \theta \sin(\pi/2)$, $\mathbf{n}(x) = 1$, $x^4 = 1$, $x^5 = x$, $x$ is a
$5$-potent element, and the explicit $4 \times 4$ matrices $\varphi(x)$ and $\rho(x)$ are
$5$-potent matrices. -/
theorem example7_iii_claims :
    example7_iii_theta ^ 2 = -1 ∧
    example7_iii_x =
      Real.cos (Real.pi / 2) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) +
        Real.sin (Real.pi / 2) • example7_iii_theta ∧
    quatNorm (-1) (-1) example7_iii_x = 1 ∧
    example7_iii_x ^ 4 = 1 ∧
    example7_iii_x ^ 5 = example7_iii_x ∧
    IsKPotent example7_iii_x 5 ∧
    quatLeftRepr (-1) (-1) example7_iii_x =
      Matrix.of ![![0, -1 / 2, 1 / 2, -(Real.sqrt 2 / 2)],
        ![1 / 2, 0, -(Real.sqrt 2 / 2), -1 / 2],
        ![-1 / 2, Real.sqrt 2 / 2, 0, -1 / 2],
        ![Real.sqrt 2 / 2, 1 / 2, 1 / 2, 0]] ∧
    quatRightRepr (-1) (-1) example7_iii_x =
      Matrix.of ![![0, -1 / 2, 1 / 2, -(Real.sqrt 2 / 2)],
        ![1 / 2, 0, Real.sqrt 2 / 2, 1 / 2],
        ![-1 / 2, -(Real.sqrt 2 / 2), 0, 1 / 2],
        ![Real.sqrt 2 / 2, -1 / 2, -1 / 2, 0]] ∧
    IsKPotent (quatLeftRepr (-1) (-1) example7_iii_x) 5 ∧
    IsKPotent (quatRightRepr (-1) (-1) example7_iii_x) 5 := by
  have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt2_pow : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_div : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    nlinarith [hsqrt2_sq]
  have htheta : example7_iii_theta ^ 2 = -1 := by
    rw [sq]
    (ext <;> simp [example7_iii_theta]) <;> linarith
  have hpolar :
      example7_iii_x =
        Real.cos (Real.pi / 2) • (1 : ℍ[ℝ,(-1 : ℝ),0,(-1 : ℝ)]) +
          Real.sin (Real.pi / 2) • example7_iii_theta := by
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
    rfl
  have hnorm : quatNorm (-1) (-1) example7_iii_x = 1 := by
    simp only [quatNorm_apply, example7_iii_x, example7_iii_theta, div_pow, hsqrt2_pow]
    norm_num
  have hx2 : example7_iii_x ^ 2 = -1 := htheta
  have hx3 : example7_iii_x ^ 3 = -example7_iii_x := by
    have h3 : (3 : ℕ) = 2 + 1 := rfl
    rw [h3, pow_succ, hx2, neg_one_mul]
  have hpow4 : example7_iii_x ^ 4 = 1 := by
    have h4 : (4 : ℕ) = 2 + 2 := rfl
    rw [h4, pow_add, hx2, neg_one_mul, neg_neg]
  have hpow5 : example7_iii_x ^ 5 = example7_iii_x := by
    have h5 : (5 : ℕ) = 4 + 1 := rfl
    rw [h5, pow_succ, hpow4, one_mul]
  have hkpot : IsKPotent example7_iii_x 5 := by
    rw [isKPotent_iff, unitalMulPow_eq_pow]
    refine ⟨by decide, hpow5, fun m hm1 hm2 h ↦ ?_⟩
    rw [unitalMulPow_eq_pow] at h
    interval_cases m
    · rw [hx2] at h
      have hre := congrArg QuaternionAlgebra.re h
      norm_num [example7_iii_x, example7_iii_theta] at hre
    · rw [hx3] at h
      have him := congrArg QuaternionAlgebra.imI h
      norm_num [example7_iii_x, example7_iii_theta] at him
    · rw [hpow4] at h
      have hre := congrArg QuaternionAlgebra.re h
      norm_num [example7_iii_x, example7_iii_theta] at hre
  have hleft :
      quatLeftRepr (-1) (-1) example7_iii_x =
        Matrix.of ![![0, -1 / 2, 1 / 2, -(Real.sqrt 2 / 2)],
          ![1 / 2, 0, -(Real.sqrt 2 / 2), -1 / 2],
          ![-1 / 2, Real.sqrt 2 / 2, 0, -1 / 2],
          ![Real.sqrt 2 / 2, 1 / 2, 1 / 2, 0]] := by
    rw [quatLeftRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example7_iii_x, example7_iii_theta, vec4_0, vec4_1, vec4_2, vec4_3]) <;>
      ring
  have hright :
      quatRightRepr (-1) (-1) example7_iii_x =
        Matrix.of ![![0, -1 / 2, 1 / 2, -(Real.sqrt 2 / 2)],
          ![1 / 2, 0, Real.sqrt 2 / 2, 1 / 2],
          ![-1 / 2, -(Real.sqrt 2 / 2), 0, 1 / 2],
          ![Real.sqrt 2 / 2, -1 / 2, -1 / 2, 0]] := by
    rw [quatRightRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example7_iii_x, example7_iii_theta, vec4_0, vec4_1, vec4_2, vec4_3]) <;>
      ring
  exact ⟨htheta, hpolar, hnorm, hpow4, hpow5, hkpot, hleft, hright,
    (isKPotent_quatLeftRepr_iff (-1 : ℝ) (-1 : ℝ) example7_iii_x 5).mpr hkpot,
    (isKPotent_quatRightRepr_iff (-1 : ℝ) (-1 : ℝ) example7_iii_x 5).mpr hkpot⟩

end Example7

/-! ### 2. Example 9: split quaternion examples in $\mathbb{H}(1,1)$ and $\mathbb{H}(2,3)$
(`main.tex:606-755`) -/

section Example9

/-- Idempotent quaternion $q = \frac{1}{2}(1 + f_1 + f_2 + f_3) \in \mathbb{H}(1,1)$ in
Example 9 i) (`main.tex:609`). -/
noncomputable def example9_i_q : ℍ[ℝ,(1 : ℝ),0,(1 : ℝ)] :=
  ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

/-- Tripotent quaternion $w = \frac{1}{2}(-1 + f_1 + f_2 + f_3) \in \mathbb{H}(1,1)$ in
Example 9 i) (`main.tex:628-629`). -/
noncomputable def example9_i_w : ℍ[ℝ,(1 : ℝ),0,(1 : ℝ)] :=
  ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

/-- Nilpotent quaternion $z = \frac{1}{2}(f_1 + f_2 + \sqrt{2} f_3) \in \mathbb{H}(1,1)$ in
Example 9 i) (`main.tex:650`). -/
noncomputable def example9_i_z : ℍ[ℝ,(1 : ℝ),0,(1 : ℝ)] :=
  ⟨0, 1 / 2, 1 / 2, Real.sqrt 2 / 2⟩

/-- Complete formalization of Example 9 i) in $\mathbb{H}(1,1)$ (`main.tex:607-669`):
$q$ and $\varphi(q), \rho(q)$ are idempotent ($2$-potent) with $\mathbf{n}(q) = 0, \mathbf{t}(q) =
1$; $w$ and $\varphi(w), \rho(w)$ are tripotent ($3$-potent) with $\mathbf{n}(w) = 0,
\mathbf{t}(w) = -1$; $z$ and $\varphi(z), \rho(z)$ are nilpotent of index $2$ with
$\mathbf{n}(z) = 0, \mathbf{t}(z) = 0$; together with the explicit $4 \times 4$ matrices. -/
theorem example9_i_claims :
    (quatNorm 1 1 example9_i_q = 0 ∧
      quatTrace 1 1 example9_i_q = 1 ∧
      example9_i_q ^ 2 = example9_i_q ∧
      IsKPotent example9_i_q 2 ∧
      IsKPotent (quatLeftRepr 1 1 example9_i_q) 2 ∧
      IsKPotent (quatRightRepr 1 1 example9_i_q) 2 ∧
      quatLeftRepr 1 1 example9_i_q =
        Matrix.of ![![1 / 2, 1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, 1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, -1 / 2, 1 / 2, 1 / 2],
          ![1 / 2, -1 / 2, 1 / 2, 1 / 2]] ∧
      quatRightRepr 1 1 example9_i_q =
        Matrix.of ![![1 / 2, 1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, 1 / 2, -1 / 2, 1 / 2],
          ![1 / 2, 1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, 1 / 2, -1 / 2, 1 / 2]]) ∧
    (quatNorm 1 1 example9_i_w = 0 ∧
      quatTrace 1 1 example9_i_w = -1 ∧
      example9_i_w ^ 3 = example9_i_w ∧
      IsKPotent example9_i_w 3 ∧
      IsKPotent (quatLeftRepr 1 1 example9_i_w) 3 ∧
      IsKPotent (quatRightRepr 1 1 example9_i_w) 3 ∧
      quatLeftRepr 1 1 example9_i_w =
        Matrix.of ![![-1 / 2, 1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, -1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, -1 / 2, -1 / 2, 1 / 2],
          ![1 / 2, -1 / 2, 1 / 2, -1 / 2]] ∧
      quatRightRepr 1 1 example9_i_w =
        Matrix.of ![![-1 / 2, 1 / 2, 1 / 2, -1 / 2],
          ![1 / 2, -1 / 2, -1 / 2, 1 / 2],
          ![1 / 2, 1 / 2, -1 / 2, -1 / 2],
          ![1 / 2, 1 / 2, -1 / 2, -1 / 2]]) ∧
    (quatNorm 1 1 example9_i_z = 0 ∧
      quatTrace 1 1 example9_i_z = 0 ∧
      example9_i_z ^ 2 = 0 ∧
      IsNilpotentWithIndex example9_i_z 2 ∧
      IsNilpotentWithIndex (quatLeftRepr 1 1 example9_i_z) 2 ∧
      IsNilpotentWithIndex (quatRightRepr 1 1 example9_i_z) 2 ∧
      quatLeftRepr 1 1 example9_i_z =
        Matrix.of ![![0, 1 / 2, 1 / 2, -(Real.sqrt 2 / 2)],
          ![1 / 2, 0, Real.sqrt 2 / 2, -1 / 2],
          ![1 / 2, -(Real.sqrt 2 / 2), 0, 1 / 2],
          ![Real.sqrt 2 / 2, -1 / 2, 1 / 2, 0]] ∧
      quatRightRepr 1 1 example9_i_z =
        Matrix.of ![![0, 1 / 2, 1 / 2, -(Real.sqrt 2 / 2)],
          ![1 / 2, 0, -(Real.sqrt 2 / 2), 1 / 2],
          ![1 / 2, Real.sqrt 2 / 2, 0, -1 / 2],
          ![Real.sqrt 2 / 2, 1 / 2, -1 / 2, 0]]) := by
  have hnq : quatNorm 1 1 example9_i_q = 0 := by
    simp [quatNorm_apply, example9_i_q]
  have htq : quatTrace 1 1 example9_i_q = 1 := by
    simp [quatTrace_apply, example9_i_q]
  have hkq : IsKPotent example9_i_q 2 :=
    quat_isKPotent_two_of_norm_zero_trace_one hnq htq
  have hq2 : example9_i_q ^ 2 = example9_i_q := by
    rw [sq]
    exact (isKPotent_two_iff example9_i_q).mp hkq
  have hnw : quatNorm 1 1 example9_i_w = 0 := by
    simp [quatNorm_apply, example9_i_w]
    norm_num
  have htw : quatTrace 1 1 example9_i_w = -1 := by
    simp [quatTrace_apply, example9_i_w]
    norm_num
  have hkw : IsKPotent example9_i_w 3 :=
    quat_isKPotent_three_of_norm_zero_trace_neg_one hnw htw
  have hw3 : example9_i_w ^ 3 = example9_i_w := by
    obtain ⟨_, h, _⟩ := (isKPotent_iff example9_i_w 3).mp hkw
    rwa [unitalMulPow_eq_pow] at h
  have hsqrt2_pow : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnz : quatNorm 1 1 example9_i_z = 0 := by
    simp only [quatNorm_apply, example9_i_z, div_pow, hsqrt2_pow]
    norm_num
  have htz : quatTrace 1 1 example9_i_z = 0 := by
    simp [quatTrace_apply, example9_i_z]
  have hzne : example9_i_z ≠ 0 := by
    intro h
    have him := congrArg QuaternionAlgebra.imI h
    norm_num [example9_i_z] at him
  have hkz : IsNilpotentWithIndex example9_i_z 2 :=
    quat_nilpotent_two_of_norm_zero_trace_zero hnz htz hzne
  have hz2 : example9_i_z ^ 2 = 0 := by
    obtain ⟨_, h, _⟩ := (isNilpotentWithIndex_iff example9_i_z 2).mp hkz
    rwa [unitalMulPow_eq_pow] at h
  refine ⟨⟨hnq, htq, hq2, hkq,
      (isKPotent_quatLeftRepr_iff (1 : ℝ) (1 : ℝ) example9_i_q 2).mpr hkq,
      (isKPotent_quatRightRepr_iff (1 : ℝ) (1 : ℝ) example9_i_q 2).mpr hkq, ?_, ?_⟩,
    ⟨hnw, htw, hw3, hkw,
      (isKPotent_quatLeftRepr_iff (1 : ℝ) (1 : ℝ) example9_i_w 3).mpr hkw,
      (isKPotent_quatRightRepr_iff (1 : ℝ) (1 : ℝ) example9_i_w 3).mpr hkw, ?_, ?_⟩,
    ⟨hnz, htz, hz2, hkz,
      (isNilpotentWithIndex_quatLeftRepr_iff (1 : ℝ) (1 : ℝ) example9_i_z 2).mpr hkz,
      (isNilpotentWithIndex_quatRightRepr_iff (1 : ℝ) (1 : ℝ) example9_i_z 2).mpr hkz,
      ?_, ?_⟩⟩
  · rw [quatLeftRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_i_q, vec4_0, vec4_1, vec4_2, vec4_3]) <;> norm_num
  · rw [quatRightRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_i_q, vec4_0, vec4_1, vec4_2, vec4_3]) <;> norm_num
  · rw [quatLeftRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_i_w, vec4_0, vec4_1, vec4_2, vec4_3]) <;> norm_num
  · rw [quatRightRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_i_w, vec4_0, vec4_1, vec4_2, vec4_3]) <;> norm_num
  · rw [quatLeftRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_i_z, vec4_0, vec4_1, vec4_2, vec4_3]) <;> ring
  · rw [quatRightRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_i_z, vec4_0, vec4_1, vec4_2, vec4_3]) <;> ring

/-- Idempotent quaternion $q_1 = \frac{1}{2}(1 + f_1 + f_2 + \frac{\sqrt{6}}{3} f_3) \in
\mathbb{H}(2,3)$ in Example 9 ii) (`main.tex:671-672`). -/
noncomputable def example9_ii_q1 : ℍ[ℝ,(2 : ℝ),0,(3 : ℝ)] :=
  ⟨1 / 2, 1 / 2, 1 / 2, Real.sqrt 6 / 6⟩

/-- Tripotent quaternion $q_2 = \frac{1}{2}(-1 + f_1 + f_2 + \frac{\sqrt{6}}{3} f_3) \in
\mathbb{H}(2,3)$ in Example 9 ii) (`main.tex:693-694`). -/
noncomputable def example9_ii_q2 : ℍ[ℝ,(2 : ℝ),0,(3 : ℝ)] :=
  ⟨-1 / 2, 1 / 2, 1 / 2, Real.sqrt 6 / 6⟩

/-- Idempotent quaternion $q_3 = \frac{1}{2}(1 + \sqrt{2} f_1 + f_2 + f_3) \in
\mathbb{H}(2,3)$ in Example 9 ii) (`main.tex:715`). -/
noncomputable def example9_ii_q3 : ℍ[ℝ,(2 : ℝ),0,(3 : ℝ)] :=
  ⟨1 / 2, Real.sqrt 2 / 2, 1 / 2, 1 / 2⟩

/-- Tripotent quaternion $q_4 = \frac{1}{2}(-1 + \sqrt{2} f_1 + f_2 + f_3) \in
\mathbb{H}(2,3)$ in Example 9 ii) (`main.tex:735-736`). -/
noncomputable def example9_ii_q4 : ℍ[ℝ,(2 : ℝ),0,(3 : ℝ)] :=
  ⟨-1 / 2, Real.sqrt 2 / 2, 1 / 2, 1 / 2⟩

/-- Complete formalization of Example 9 ii) in $\mathbb{H}(2,3)$ (`main.tex:670-755`):
$q_1, q_3$ and their matrices $\varphi(q_1), \rho(q_1), \varphi(q_3), \rho(q_3)$ are idempotent
($2$-potent) with $\mathbf{n} = 0, \mathbf{t} = 1$; $q_2, q_4$ and their matrices
$\varphi(q_2), \rho(q_2), \varphi(q_4), \rho(q_4)$ are tripotent ($3$-potent) with
$\mathbf{n} = 0, \mathbf{t} = -1$; together with all eight explicit $4 \times 4$ matrices. -/
theorem example9_ii_claims :
    (quatNorm 2 3 example9_ii_q1 = 0 ∧
      quatTrace 2 3 example9_ii_q1 = 1 ∧
      IsKPotent example9_ii_q1 2 ∧
      IsKPotent (quatLeftRepr 2 3 example9_ii_q1) 2 ∧
      IsKPotent (quatRightRepr 2 3 example9_ii_q1) 2 ∧
      quatLeftRepr 2 3 example9_ii_q1 =
        Matrix.of ![![1 / 2, 1, 3 / 2, -Real.sqrt 6],
          ![1 / 2, 1 / 2, Real.sqrt 6 / 2, -3 / 2],
          ![1 / 2, -(Real.sqrt 6 / 3), 1 / 2, 1],
          ![Real.sqrt 6 / 6, -1 / 2, 1 / 2, 1 / 2]] ∧
      quatRightRepr 2 3 example9_ii_q1 =
        Matrix.of ![![1 / 2, 1, 3 / 2, -Real.sqrt 6],
          ![1 / 2, 1 / 2, -(Real.sqrt 6 / 2), 3 / 2],
          ![1 / 2, Real.sqrt 6 / 3, 1 / 2, -1],
          ![Real.sqrt 6 / 6, 1 / 2, -1 / 2, 1 / 2]]) ∧
    (quatNorm 2 3 example9_ii_q2 = 0 ∧
      quatTrace 2 3 example9_ii_q2 = -1 ∧
      IsKPotent example9_ii_q2 3 ∧
      IsKPotent (quatLeftRepr 2 3 example9_ii_q2) 3 ∧
      IsKPotent (quatRightRepr 2 3 example9_ii_q2) 3 ∧
      quatLeftRepr 2 3 example9_ii_q2 =
        Matrix.of ![![-1 / 2, 1, 3 / 2, -Real.sqrt 6],
          ![1 / 2, -1 / 2, Real.sqrt 6 / 2, -3 / 2],
          ![1 / 2, -(Real.sqrt 6 / 3), -1 / 2, 1],
          ![Real.sqrt 6 / 6, -1 / 2, 1 / 2, -1 / 2]] ∧
      quatRightRepr 2 3 example9_ii_q2 =
        Matrix.of ![![-1 / 2, 1, 3 / 2, -Real.sqrt 6],
          ![1 / 2, -1 / 2, -(Real.sqrt 6 / 2), 3 / 2],
          ![1 / 2, Real.sqrt 6 / 3, -1 / 2, -1],
          ![Real.sqrt 6 / 6, 1 / 2, -1 / 2, -1 / 2]]) ∧
    (quatNorm 2 3 example9_ii_q3 = 0 ∧
      quatTrace 2 3 example9_ii_q3 = 1 ∧
      IsKPotent example9_ii_q3 2 ∧
      IsKPotent (quatLeftRepr 2 3 example9_ii_q3) 2 ∧
      IsKPotent (quatRightRepr 2 3 example9_ii_q3) 2 ∧
      quatLeftRepr 2 3 example9_ii_q3 =
        Matrix.of ![![1 / 2, Real.sqrt 2, 3 / 2, -3],
          ![Real.sqrt 2 / 2, 1 / 2, 3 / 2, -3 / 2],
          ![1 / 2, -1, 1 / 2, Real.sqrt 2],
          ![1 / 2, -1 / 2, Real.sqrt 2 / 2, 1 / 2]] ∧
      quatRightRepr 2 3 example9_ii_q3 =
        Matrix.of ![![1 / 2, Real.sqrt 2, 3 / 2, -3],
          ![Real.sqrt 2 / 2, 1 / 2, -3 / 2, 3 / 2],
          ![1 / 2, 1, 1 / 2, -Real.sqrt 2],
          ![1 / 2, 1 / 2, -(Real.sqrt 2 / 2), 1 / 2]]) ∧
    (quatNorm 2 3 example9_ii_q4 = 0 ∧
      quatTrace 2 3 example9_ii_q4 = -1 ∧
      IsKPotent example9_ii_q4 3 ∧
      IsKPotent (quatLeftRepr 2 3 example9_ii_q4) 3 ∧
      IsKPotent (quatRightRepr 2 3 example9_ii_q4) 3 ∧
      quatLeftRepr 2 3 example9_ii_q4 =
        Matrix.of ![![-1 / 2, Real.sqrt 2, 3 / 2, -3],
          ![Real.sqrt 2 / 2, -1 / 2, 3 / 2, -3 / 2],
          ![1 / 2, -1, -1 / 2, Real.sqrt 2],
          ![1 / 2, -1 / 2, Real.sqrt 2 / 2, -1 / 2]] ∧
      quatRightRepr 2 3 example9_ii_q4 =
        Matrix.of ![![-1 / 2, Real.sqrt 2, 3 / 2, -3],
          ![Real.sqrt 2 / 2, -1 / 2, -3 / 2, 3 / 2],
          ![1 / 2, 1, -1 / 2, -Real.sqrt 2],
          ![1 / 2, 1 / 2, -(Real.sqrt 2 / 2), -1 / 2]]) := by
  have hsqrt6_pow : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pow : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnq1 : quatNorm 2 3 example9_ii_q1 = 0 := by
    simp only [quatNorm_apply, example9_ii_q1, div_pow, hsqrt6_pow]
    norm_num
  have htq1 : quatTrace 2 3 example9_ii_q1 = 1 := by
    simp [quatTrace_apply, example9_ii_q1]
  have hkq1 : IsKPotent example9_ii_q1 2 :=
    quat_isKPotent_two_of_norm_zero_trace_one hnq1 htq1
  have hnq2 : quatNorm 2 3 example9_ii_q2 = 0 := by
    simp only [quatNorm_apply, example9_ii_q2, div_pow, hsqrt6_pow]
    norm_num
  have htq2 : quatTrace 2 3 example9_ii_q2 = -1 := by
    simp [quatTrace_apply, example9_ii_q2]
    norm_num
  have hkq2 : IsKPotent example9_ii_q2 3 :=
    quat_isKPotent_three_of_norm_zero_trace_neg_one hnq2 htq2
  have hnq3 : quatNorm 2 3 example9_ii_q3 = 0 := by
    simp only [quatNorm_apply, example9_ii_q3, div_pow, hsqrt2_pow]
    norm_num
  have htq3 : quatTrace 2 3 example9_ii_q3 = 1 := by
    simp [quatTrace_apply, example9_ii_q3]
  have hkq3 : IsKPotent example9_ii_q3 2 :=
    quat_isKPotent_two_of_norm_zero_trace_one hnq3 htq3
  have hnq4 : quatNorm 2 3 example9_ii_q4 = 0 := by
    simp only [quatNorm_apply, example9_ii_q4, div_pow, hsqrt2_pow]
    norm_num
  have htq4 : quatTrace 2 3 example9_ii_q4 = -1 := by
    simp [quatTrace_apply, example9_ii_q4]
    norm_num
  have hkq4 : IsKPotent example9_ii_q4 3 :=
    quat_isKPotent_three_of_norm_zero_trace_neg_one hnq4 htq4
  refine ⟨⟨hnq1, htq1, hkq1,
      (isKPotent_quatLeftRepr_iff (2 : ℝ) (3 : ℝ) example9_ii_q1 2).mpr hkq1,
      (isKPotent_quatRightRepr_iff (2 : ℝ) (3 : ℝ) example9_ii_q1 2).mpr hkq1, ?_, ?_⟩,
    ⟨hnq2, htq2, hkq2,
      (isKPotent_quatLeftRepr_iff (2 : ℝ) (3 : ℝ) example9_ii_q2 3).mpr hkq2,
      (isKPotent_quatRightRepr_iff (2 : ℝ) (3 : ℝ) example9_ii_q2 3).mpr hkq2, ?_, ?_⟩,
    ⟨hnq3, htq3, hkq3,
      (isKPotent_quatLeftRepr_iff (2 : ℝ) (3 : ℝ) example9_ii_q3 2).mpr hkq3,
      (isKPotent_quatRightRepr_iff (2 : ℝ) (3 : ℝ) example9_ii_q3 2).mpr hkq3, ?_, ?_⟩,
    ⟨hnq4, htq4, hkq4,
      (isKPotent_quatLeftRepr_iff (2 : ℝ) (3 : ℝ) example9_ii_q4 3).mpr hkq4,
      (isKPotent_quatRightRepr_iff (2 : ℝ) (3 : ℝ) example9_ii_q4 3).mpr hkq4, ?_, ?_⟩⟩
  · rw [quatLeftRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_ii_q1, vec4_0, vec4_1, vec4_2, vec4_3]) <;> ring
  · rw [quatRightRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_ii_q1, vec4_0, vec4_1, vec4_2, vec4_3]) <;> ring
  · rw [quatLeftRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_ii_q2, vec4_0, vec4_1, vec4_2, vec4_3]) <;> ring
  · rw [quatRightRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_ii_q2, vec4_0, vec4_1, vec4_2, vec4_3]) <;> ring
  · rw [quatLeftRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_ii_q3, vec4_0, vec4_1, vec4_2, vec4_3]) <;> ring
  · rw [quatRightRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_ii_q3, vec4_0, vec4_1, vec4_2, vec4_3]) <;> ring
  · rw [quatLeftRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_ii_q4, vec4_0, vec4_1, vec4_2, vec4_3]) <;> ring
  · rw [quatRightRepr_def]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      dsimp [example9_ii_q4, vec4_0, vec4_1, vec4_2, vec4_3]) <;> ring

end Example9

end Papers.arxiv_2411_03856
