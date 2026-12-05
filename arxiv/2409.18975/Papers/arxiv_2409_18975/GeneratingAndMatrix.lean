module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Morales, "Unrestricted modified
   third-order Jacobsthal quaternions", arXiv:2409.18975 (v1), https://arxiv.org/abs/2409.18975v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2409_18975.Identities

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summation Formulas, Generating Functions, Matrix Representations, and Appendix Specializations

Formalizations of Theorem 2.6 (finite summation formula), Theorem 2.7 (formal and analytic
generating functions), Definition 2.9 and Theorem 2.10 (matrix representation), and Section 3
(Appendix specializations for `(a, b, c) = (1, 2, 3)`) from Gamaliel Morales, *Unrestricted
modified third-order Jacobsthal quaternions* (`arXiv:2409.18975v1`, Sections 2–3).

## Main declarations

* `Papers.arxiv_2409_18975.sum_unrestrictedModJacobsthalQuat` and
  `sum_unrestrictedModJacobsthalQuat_real`: Theorem 2.6.
* `Papers.arxiv_2409_18975.unrestrictedModJacobsthalSeries_mul` and
  `hasSum_unrestrictedModJacobsthalQuat`: Theorem 2.7 (formal power series and convergent sum).
* `Papers.arxiv_2409_18975.jacobsthalQuatMatrix`, `jacobsthalGenMatrix`, and
  `jacobsthalQuatMatrix_eq_zero_mul_pow`: Definition 2.9 and Theorem 2.10 (repaired).
* `Papers.arxiv_2409_18975.modJacobsthalQuat`, `normSq_modJacobsthalQuat`,
  `sum_modJacobsthalQuat`, and `hasSum_modJacobsthalQuat`: Section 3 (Appendix).

## Source correspondence

* `modified.quaternions.tex` lines 267–289: Theorem 2.6 (finite sum).
* `modified.quaternions.tex` lines 292–315: Theorem 2.7 (generating function).
* `modified.quaternions.tex` lines 367–427: Definition 2.9 and Theorem 2.10 (matrix generator).
* `modified.quaternions.tex` lines 429–452: Section 3 (Appendix, `(a, b, c) = (1, 2, 3)`).

## Formalization Notes

* Theorem 2.10 (line 379): the printed formula writes `\mathbf{J}_0(\mathcal{QM})` instead of
  `\mathbf{J}_0(\mathcal{QK})`; `jacobsthalQuatMatrix_eq_zero_mul_pow` proves the sharp identity
  with `jacobsthalQuatMatrix a b c 0`.
* Section 3 Appendix norm formula (line 441): inherits the spurious `+ 2^{n+1} M_{n-1}` term
  from Theorem 2.5 in place of `+ 2 \cdot 2^{n+1} M_{n-1}`; `normSq_modJacobsthalQuat` proves the
  exact formula.
-/

@[expose] public section

namespace Papers.arxiv_2409_18975

open scoped Quaternion

/-! ### Theorem 2.6: Finite summation formulas -/

/-- Helper for `ℍ[ℂ]` identities verified on all four complex coordinates. -/
private theorem complexQuat_eq_of_coord {p q : ℍ[ℂ]}
    (hre : p.re = q.re) (himI : p.imI = q.imI) (himJ : p.imJ = q.imJ) (himK : p.imK = q.imK) :
    p = q :=
  Quaternion.ext p q hre himI himJ himK

/-- Finite summation formula for `\mathcal{QK}_j^{(a,b,c)}` in `ℍ[ℂ]` (Theorem 2.6):
`\sum_{j=0}^n \mathcal{QK}_j^{(a,b,c)} = \frac{1}{3}(\mathcal{QK}_{n+2}^{(a,b,c)} +
2\mathcal{QK}_n^{(a,b,c)} - 3\Theta + (1-\omega_2)\Phi_1 + (1-\omega_1)\Phi_2)`. -/
theorem sum_unrestrictedModJacobsthalQuat (a b c : ℤ) (n : ℕ) :
    realToComplexQuat
        (∑ j ∈ Finset.range (n + 1), unrestrictedModJacobsthalQuat a b c j) =
      ((1 / 3 : ℂ)) •
        (realToComplexQuat (unrestrictedModJacobsthalQuat a b c (n + 2)) +
          (2 : ℂ) • realToComplexQuat (unrestrictedModJacobsthalQuat a b c n) -
          (3 : ℂ) • realToComplexQuat (thetaQuat a b c) +
          (1 - omega2) • phi1Quat a b c + (1 - omega1) • phi2Quat a b c) := by
  induction n with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add]
    rw [unrestrictedModJacobsthalQuat_binet a b c 2, unrestrictedModJacobsthalQuat_binet a b c 0]
    have hw1 : (omega1 ^ (2 : ℤ) : ℂ) = omega2 := by
      norm_cast; exact omega2_eq_omega1_sq.symm
    have hw2 : (omega2 ^ (2 : ℤ) : ℂ) = omega1 := by
      norm_cast; exact omega1_eq_omega2_sq.symm
    rw [hw1, hw2, zpow_zero, one_smul]
    refine complexQuat_eq_of_coord ?_ ?_ ?_ ?_ <;> (simp [smul_eq_mul]; ring)
  | succ k ih =>
    rw [Finset.sum_range_succ, map_add, ih]
    have hrec := congrArg realToComplexQuat
      (unrestrictedModJacobsthalQuat_linear_rec a b c k)
    simp only [map_add, realToComplexQuat_smul] at hrec
    push_cast at hrec
    have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hk1, show (k : ℤ) + 1 + 2 = (k : ℤ) + 3 by ring, hrec]
    refine complexQuat_eq_of_coord ?_ ?_ ?_ ?_ <;> (simp [smul_eq_mul]; ring)

/-- Real boundary-term summation formula for `\mathcal{QK}_j^{(a,b,c)}` (proof of Theorem 2.6):
`\sum_{j=0}^n \mathcal{QK}_j^{(a,b,c)} = \frac{1}{3}(\mathcal{QK}_{n+2}^{(a,b,c)} +
2\mathcal{QK}_n^{(a,b,c)} + \mathcal{QK}_0^{(a,b,c)} - \mathcal{QK}_2^{(a,b,c)})`. -/
theorem sum_unrestrictedModJacobsthalQuat_real (a b c : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), unrestrictedModJacobsthalQuat a b c j =
      ((1 / 3 : ℝ)) •
        (unrestrictedModJacobsthalQuat a b c (n + 2) +
          (2 : ℝ) • unrestrictedModJacobsthalQuat a b c n +
          unrestrictedModJacobsthalQuat a b c 0 -
          unrestrictedModJacobsthalQuat a b c 2) := by
  apply realToComplexQuat_injective
  rw [sum_unrestrictedModJacobsthalQuat]
  simp only [realToComplexQuat_smul, map_sub, map_add]
  rw [unrestrictedModJacobsthalQuat_binet a b c 0, unrestrictedModJacobsthalQuat_binet a b c 2]
  have hw1 : (omega1 ^ (2 : ℤ) : ℂ) = omega2 := by
    norm_cast; exact omega2_eq_omega1_sq.symm
  have hw2 : (omega2 ^ (2 : ℤ) : ℂ) = omega1 := by
    norm_cast; exact omega1_eq_omega2_sq.symm
  rw [hw1, hw2, zpow_zero]
  norm_num
  refine complexQuat_eq_of_coord ?_ ?_ ?_ ?_ <;> (simp [smul_eq_mul]; ring)

/-! ### Theorem 2.7: Formal and analytic generating functions -/

/-- Formal ordinary generating series `\sum_{j=0}^\infty \mathcal{QK}_j^{(a,b,c)} X^j`
in `PowerSeries ℍ[ℂ]`. -/
noncomputable def unrestrictedModJacobsthalSeries (a b c : ℤ) : PowerSeries ℍ[ℂ] :=
  PowerSeries.mk fun j : ℕ ↦ realToComplexQuat (unrestrictedModJacobsthalQuat a b c j)

/-- Generating function numerator polynomial
`\Theta(1 + X + X^2) + \Phi_1(1 + (\omega_1 - 1)X + 2\omega_2 X^2) +
\Phi_2(1 + (\omega_2 - 1)X + 2\omega_1 X^2)` in `PowerSeries ℍ[ℂ]`. -/
noncomputable def unrestrictedModJacobsthalNumPoly (a b c : ℤ) : PowerSeries ℍ[ℂ] :=
  PowerSeries.C (realToComplexQuat (thetaQuat a b c) + phi1Quat a b c + phi2Quat a b c) +
    PowerSeries.X *
      PowerSeries.C
        (realToComplexQuat (thetaQuat a b c) + (omega1 - 1) • phi1Quat a b c +
          (omega2 - 1) • phi2Quat a b c) +
    PowerSeries.X ^ 2 *
      PowerSeries.C
        (realToComplexQuat (thetaQuat a b c) + (2 * omega2) • phi1Quat a b c +
          (2 * omega1) • phi2Quat a b c)

/-- Coefficient extraction for `unrestrictedModJacobsthalSeries`. -/
@[simp] theorem coeff_unrestrictedModJacobsthalSeries (a b c : ℤ) (j : ℕ) :
    PowerSeries.coeff j (unrestrictedModJacobsthalSeries a b c) =
      realToComplexQuat (unrestrictedModJacobsthalQuat a b c j) :=
  PowerSeries.coeff_mk j _

/-- Formal power series identity for Theorem 2.7:
`(1 - X - X^2 - 2X^3) \sum_{j=0}^\infty \mathcal{QK}_j^{(a,b,c)} X^j =
\Theta(1 + X + X^2) + \Phi_1(1 + (\omega_1 - 1)X + 2\omega_2 X^2) +
\Phi_2(1 + (\omega_2 - 1)X + 2\omega_1 X^2)`. -/
theorem unrestrictedModJacobsthalSeries_mul (a b c : ℤ) :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) *
        unrestrictedModJacobsthalSeries a b c =
      unrestrictedModJacobsthalNumPoly a b c := by
  apply PowerSeries.ext
  intro n
  have hX2 (φ : PowerSeries ℍ[ℂ]) :
      PowerSeries.X ^ 2 * φ = PowerSeries.X * (PowerSeries.X * φ) := by
    rw [sq, mul_assoc]
  have hX3 (φ : PowerSeries ℍ[ℂ]) :
      PowerSeries.X ^ 3 * φ = PowerSeries.X * (PowerSeries.X * (PowerSeries.X * φ)) := by
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, mul_assoc, hX2]
  rw [sub_mul, sub_mul, sub_mul, one_mul, mul_assoc (2 : PowerSeries ℍ[ℂ]), hX2, hX3]
  simp only [unrestrictedModJacobsthalNumPoly, hX2, map_sub, map_add,
    PowerSeries.coeff_ofNat_mul]
  have h2smul : ∀ q : ℍ[ℂ], (2 : ℍ[ℂ]) * q = (2 : ℂ) • q := fun q ↦
    Quaternion.coe_mul_eq_smul 2 q
  match n with
  | 0 =>
    simp only [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_C,
      coeff_unrestrictedModJacobsthalSeries, Nat.cast_zero, sub_zero, mul_zero, add_zero]
    rw [unrestrictedModJacobsthalQuat_binet a b c 0]
    simp
  | 1 =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_succ_C,
      coeff_unrestrictedModJacobsthalSeries, Nat.cast_one, Nat.cast_zero,
      sub_zero, mul_zero, add_zero, zero_add]
    rw [unrestrictedModJacobsthalQuat_binet a b c 1, unrestrictedModJacobsthalQuat_binet a b c 0]
    simp only [zpow_one, zpow_zero, one_smul, map_add, PowerSeries.coeff_C, ite_true]
    apply Quaternion.ext <;>
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
        QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
        QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
        smul_eq_mul] <;>
      ring
  | 2 =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_succ_C,
      coeff_unrestrictedModJacobsthalSeries, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      sub_zero, mul_zero, zero_add]
    have hrec := congrArg realToComplexQuat
      (unrestrictedModJacobsthalQuat_linear_rec a b c (-1))
    simp only [map_add, realToComplexQuat_smul] at hrec
    push_cast at hrec
    have hdiff : realToComplexQuat (unrestrictedModJacobsthalQuat a b c 2) -
        realToComplexQuat (unrestrictedModJacobsthalQuat a b c 1) -
        realToComplexQuat (unrestrictedModJacobsthalQuat a b c 0) =
        (2 : ℂ) • realToComplexQuat (unrestrictedModJacobsthalQuat a b c (-1)) := by
      rw [hrec]
      apply Quaternion.ext <;>
        simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
          QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
          QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
          QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
          QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
          QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
          smul_eq_mul] <;>
        ring
    rw [hdiff, unrestrictedModJacobsthalQuat_binet a b c (-1),
      zpow_neg_one omega1, zpow_neg_one omega2, omega1_inv, omega2_inv]
    simp only [map_add, PowerSeries.coeff_C, ite_true, one_ne_zero, ite_false]
    apply Quaternion.ext <;>
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
        smul_eq_mul] <;>
      norm_num <;>
      ring
  | m + 3 =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_C,
      coeff_unrestrictedModJacobsthalSeries, add_zero]
    have hrec := congrArg realToComplexQuat
      (unrestrictedModJacobsthalQuat_linear_rec a b c m)
    simp only [map_add, realToComplexQuat_smul] at hrec
    push_cast at hrec
    have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    have hm2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    have hm3 : ((m + 3 : ℕ) : ℤ) = (m : ℤ) + 3 := by push_cast; ring
    rw [hm1, hm2, hm3, hrec, h2smul]
    simp only [map_add, PowerSeries.coeff_C, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      one_ne_zero, and_false, ite_false]
    apply Quaternion.ext <;>
      simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
        QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
        QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
        QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
        QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
        QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero,
        smul_eq_mul] <;>
      ring

/-- Norm of `ω₁` is `1`. -/
private theorem norm_omega1 : ‖omega1‖ = 1 := by
  have h1 : Complex.normSq omega1 = 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [Complex.normSq_apply, omega1_re, omega1_im]
    nlinarith
  rw [Complex.norm_def, h1, Real.sqrt_one]

/-- Norm of `ω₂` is `1`. -/
private theorem norm_omega2 : ‖omega2‖ = 1 := by
  have h1 : Complex.normSq omega2 = 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [Complex.normSq_apply, omega2_re, omega2_im]
    nlinarith
  rw [Complex.norm_def, h1, Real.sqrt_one]

/-- Factorization `1 - x - x^2 - 2x^3 = (1 - 2x)(1 - ω₁ x)(1 - ω₂ x)` in `ℂ`. -/
private theorem one_sub_x_sub_x_sq_sub_two_x_cube (x : ℂ) :
    1 - x - x ^ 2 - 2 * x ^ 3 = (1 - 2 * x) * (1 - omega1 * x) * (1 - omega2 * x) := by
  have h1 : (1 - 2 * x) * (1 - omega1 * x) * (1 - omega2 * x) =
      1 - (2 + (omega1 + omega2)) * x +
        (2 * (omega1 + omega2) + omega1 * omega2) * x ^ 2 -
        2 * (omega1 * omega2) * x ^ 3 := by ring
  rw [h1, omega1_add_omega2, omega1_mul_omega2]
  ring

/-- Scalar geometric-combination sum for `‖x‖ < 1 / 2`:
`∑_{j=0}^∞ (t_0 2^j + t_1 ω_1^j + t_2 ω_2^j) x^j =
(t_0(1+x+x^2) + t_1(1+(\omega_1-1)x+2\omega_2 x^2) + t_2(1+(\omega_2-1)x+2\omega_1 x^2)) /
(1 - x - x^2 - 2x^3)`. -/
private theorem hasSum_binet_coord (t0 t1 t2 : ℂ) {x : ℂ} (hx : ‖x‖ < 1 / 2) :
    HasSum (fun j : ℕ ↦ ((2 : ℂ) ^ (j : ℤ) * t0 + omega1 ^ (j : ℤ) * t1 +
        omega2 ^ (j : ℤ) * t2) * x ^ j)
      ((t0 * (1 + x + x ^ 2) + t1 * (1 + (omega1 - 1) * x + 2 * omega2 * x ^ 2) +
        t2 * (1 + (omega2 - 1) * x + 2 * omega1 * x ^ 2)) / (1 - x - x ^ 2 - 2 * x ^ 3)) := by
  have hx2 : ‖(2 : ℂ) * x‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]; linarith
  have hxw1 : ‖omega1 * x‖ < 1 := by
    rw [norm_mul, norm_omega1, one_mul]; linarith
  have hxw2 : ‖omega2 * x‖ < 1 := by
    rw [norm_mul, norm_omega2, one_mul]; linarith
  have hs0 : HasSum (fun j : ℕ ↦ ((2 : ℂ) * x) ^ j * t0) ((1 - 2 * x)⁻¹ * t0) :=
    (hasSum_geometric_of_norm_lt_one hx2).mul_right t0
  have hs1 : HasSum (fun j : ℕ ↦ (omega1 * x) ^ j * t1) ((1 - omega1 * x)⁻¹ * t1) :=
    (hasSum_geometric_of_norm_lt_one hxw1).mul_right t1
  have hs2 : HasSum (fun j : ℕ ↦ (omega2 * x) ^ j * t2) ((1 - omega2 * x)⁻¹ * t2) :=
    (hasSum_geometric_of_norm_lt_one hxw2).mul_right t2
  have hsum := (hs0.add hs1).add hs2
  have hterm : (fun j : ℕ ↦
      ((2 : ℂ) * x) ^ j * t0 + (omega1 * x) ^ j * t1 + (omega2 * x) ^ j * t2) =
      (fun j : ℕ ↦ ((2 : ℂ) ^ (j : ℤ) * t0 + omega1 ^ (j : ℤ) * t1 +
        omega2 ^ (j : ℤ) * t2) * x ^ j) := by
    ext j
    simp only [zpow_natCast, mul_pow]
    ring
  rw [hterm] at hsum
  have hne0 : (1 : ℂ) - 2 * x ≠ 0 := by
    intro h
    have heq : (2 : ℂ) * x = 1 := sub_eq_zero.mp h |>.symm
    have hn := congrArg norm heq
    rw [norm_one] at hn
    linarith
  have hne1 : (1 : ℂ) - omega1 * x ≠ 0 := by
    intro h
    have heq : omega1 * x = 1 := sub_eq_zero.mp h |>.symm
    have hn := congrArg norm heq
    rw [norm_one] at hn
    linarith
  have hne2 : (1 : ℂ) - omega2 * x ≠ 0 := by
    intro h
    have heq : omega2 * x = 1 := sub_eq_zero.mp h |>.symm
    have hn := congrArg norm heq
    rw [norm_one] at hn
    linarith
  have hden : (1 : ℂ) - x - x ^ 2 - 2 * x ^ 3 ≠ 0 := by
    rw [one_sub_x_sub_x_sq_sub_two_x_cube]
    exact mul_ne_zero (mul_ne_zero hne0 hne1) hne2
  have hlim : (1 - 2 * x)⁻¹ * t0 + (1 - omega1 * x)⁻¹ * t1 + (1 - omega2 * x)⁻¹ * t2 =
      (t0 * (1 + x + x ^ 2) + t1 * (1 + (omega1 - 1) * x + 2 * omega2 * x ^ 2) +
        t2 * (1 + (omega2 - 1) * x + 2 * omega1 * x ^ 2)) /
        (1 - x - x ^ 2 - 2 * x ^ 3) := by
    rw [eq_div_iff hden, one_sub_x_sub_x_sq_sub_two_x_cube]
    have h0 : (1 - 2 * x)⁻¹ * t0 * ((1 - 2 * x) * (1 - omega1 * x) * (1 - omega2 * x)) =
        t0 * (1 - omega1 * x) * (1 - omega2 * x) := by
      have : (1 - 2 * x)⁻¹ * (1 - 2 * x) = 1 := inv_mul_cancel₀ hne0
      calc
        (1 - 2 * x)⁻¹ * t0 * ((1 - 2 * x) * (1 - omega1 * x) * (1 - omega2 * x))
          = ((1 - 2 * x)⁻¹ * (1 - 2 * x)) * (t0 * (1 - omega1 * x) * (1 - omega2 * x)) := by ring
        _ = t0 * (1 - omega1 * x) * (1 - omega2 * x) := by rw [this, one_mul]
    have h1 : (1 - omega1 * x)⁻¹ * t1 * ((1 - 2 * x) * (1 - omega1 * x) * (1 - omega2 * x)) =
        t1 * (1 - 2 * x) * (1 - omega2 * x) := by
      have : (1 - omega1 * x)⁻¹ * (1 - omega1 * x) = 1 := inv_mul_cancel₀ hne1
      calc
        (1 - omega1 * x)⁻¹ * t1 * ((1 - 2 * x) * (1 - omega1 * x) * (1 - omega2 * x))
          = ((1 - omega1 * x)⁻¹ * (1 - omega1 * x)) *
              (t1 * (1 - 2 * x) * (1 - omega2 * x)) := by ring
        _ = t1 * (1 - 2 * x) * (1 - omega2 * x) := by rw [this, one_mul]
    have h2 : (1 - omega2 * x)⁻¹ * t2 * ((1 - 2 * x) * (1 - omega1 * x) * (1 - omega2 * x)) =
        t2 * (1 - 2 * x) * (1 - omega1 * x) := by
      have : (1 - omega2 * x)⁻¹ * (1 - omega2 * x) = 1 := inv_mul_cancel₀ hne2
      calc
        (1 - omega2 * x)⁻¹ * t2 * ((1 - 2 * x) * (1 - omega1 * x) * (1 - omega2 * x))
          = ((1 - omega2 * x)⁻¹ * (1 - omega2 * x)) *
              (t2 * (1 - 2 * x) * (1 - omega1 * x)) := by ring
        _ = t2 * (1 - 2 * x) * (1 - omega1 * x) := by rw [this, one_mul]
    rw [add_mul, add_mul, h0, h1, h2]
    have hw_sum : omega1 + omega2 = -1 := omega1_add_omega2
    have hw_prod : omega1 * omega2 = 1 := omega1_mul_omega2
    linear_combination
      (-t0 * x - t1 * x - t2 * x) * hw_sum +
      (t0 * x ^ 2) * hw_prod
  rwa [hlim] at hsum

/-- Analytic generating function for `\mathcal{QK}_j^{(a,b,c)}` when `‖x‖ < 1 / 2`
(Theorem 2.7, verified on all four complex quaternion coordinates). -/
theorem hasSum_unrestrictedModJacobsthalQuat (a b c : ℤ) {x : ℂ} (hx : ‖x‖ < 1 / 2) :
    let rhs : ℍ[ℂ] :=
      ((1 - x - x ^ 2 - 2 * x ^ 3)⁻¹) •
        ((1 + x + x ^ 2) • realToComplexQuat (thetaQuat a b c) +
          (1 + (omega1 - 1) * x + 2 * omega2 * x ^ 2) • phi1Quat a b c +
          (1 + (omega2 - 1) * x + 2 * omega1 * x ^ 2) • phi2Quat a b c)
    HasSum (fun j : ℕ ↦ (x ^ j) • (realToComplexQuat (unrestrictedModJacobsthalQuat a b c j)).re)
        rhs.re ∧
      HasSum (fun j : ℕ ↦ (x ^ j) • (realToComplexQuat (unrestrictedModJacobsthalQuat a b c j)).imI)
        rhs.imI ∧
      HasSum (fun j : ℕ ↦ (x ^ j) • (realToComplexQuat (unrestrictedModJacobsthalQuat a b c j)).imJ)
        rhs.imJ ∧
      HasSum (fun j : ℕ ↦ (x ^ j) • (realToComplexQuat (unrestrictedModJacobsthalQuat a b c j)).imK)
        rhs.imK := by
  dsimp only
  have hre := hasSum_binet_coord (realToComplexQuat (thetaQuat a b c)).re
    (phi1Quat a b c).re (phi2Quat a b c).re hx
  have himI := hasSum_binet_coord (realToComplexQuat (thetaQuat a b c)).imI
    (phi1Quat a b c).imI (phi2Quat a b c).imI hx
  have himJ := hasSum_binet_coord (realToComplexQuat (thetaQuat a b c)).imJ
    (phi1Quat a b c).imJ (phi2Quat a b c).imJ hx
  have himK := hasSum_binet_coord (realToComplexQuat (thetaQuat a b c)).imK
    (phi1Quat a b c).imK (phi2Quat a b c).imK hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hre using 2 with j
    · rw [unrestrictedModJacobsthalQuat_binet a b c j, smul_eq_mul]; simp; ring
    · simp [div_eq_inv_mul]; ring
  · convert himI using 2 with j
    · rw [unrestrictedModJacobsthalQuat_binet a b c j, smul_eq_mul]; simp; ring
    · simp [div_eq_inv_mul]; ring
  · convert himJ using 2 with j
    · rw [unrestrictedModJacobsthalQuat_binet a b c j, smul_eq_mul]; simp; ring
    · simp [div_eq_inv_mul]; ring
  · convert himK using 2 with j
    · rw [unrestrictedModJacobsthalQuat_binet a b c j, smul_eq_mul]; simp; ring
    · simp [div_eq_inv_mul]; ring

/-! ### Definition 2.9 and Theorem 2.10: Matrix representation -/

/-- The `3 × 3` unrestricted modified third-order Jacobsthal quaternion matrix
`\mathbf{J}_n(\mathcal{QK})` (Definition 2.9). -/
noncomputable def jacobsthalQuatMatrix (a b c n : ℤ) : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![
    ![unrestrictedModJacobsthalQuat a b c (n + 3),
      unrestrictedModJacobsthalQuat a b c (n + 4) - unrestrictedModJacobsthalQuat a b c (n + 3),
      (2 : ℝ) • unrestrictedModJacobsthalQuat a b c (n + 2)],
    ![unrestrictedModJacobsthalQuat a b c (n + 2),
      unrestrictedModJacobsthalQuat a b c (n + 3) - unrestrictedModJacobsthalQuat a b c (n + 2),
      (2 : ℝ) • unrestrictedModJacobsthalQuat a b c (n + 1)],
    ![unrestrictedModJacobsthalQuat a b c (n + 1),
      unrestrictedModJacobsthalQuat a b c (n + 2) - unrestrictedModJacobsthalQuat a b c (n + 1),
      (2 : ℝ) • unrestrictedModJacobsthalQuat a b c n]]

/-- Top-left `(0, 0)` entry of `\mathbf{J}_n(\mathcal{QK})`. -/
@[simp] theorem jacobsthalQuatMatrix_zero_zero (a b c n : ℤ) :
    jacobsthalQuatMatrix a b c n 0 0 = unrestrictedModJacobsthalQuat a b c (n + 3) :=
  rfl

/-- The `3 × 3` companion generator matrix for third-order Jacobsthal sequences. -/
def jacobsthalGenMatrix : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
  Matrix.of ![![1, 1, 2], ![1, 0, 0], ![0, 1, 0]]

/-- One-step matrix recurrence
`\mathbf{J}_{r+1}(\mathcal{QK}) = \mathbf{J}_r(\mathcal{QK}) \cdot A`. -/
theorem jacobsthalQuatMatrix_add_one (a b c r : ℤ) :
    jacobsthalQuatMatrix a b c (r + 1) = jacobsthalQuatMatrix a b c r * jacobsthalGenMatrix := by
  have hrec0 := unrestrictedModJacobsthalQuat_linear_rec a b c r
  have hrec1 := unrestrictedModJacobsthalQuat_linear_rec a b c (r + 1)
  have hrec2 := unrestrictedModJacobsthalQuat_linear_rec a b c (r + 2)
  have e2 : r + 2 + 3 = r + 5 := by ring
  have e2' : r + 2 + 2 = r + 4 := by ring
  have e2'' : r + 2 + 1 = r + 3 := by ring
  have e1 : r + 1 + 3 = r + 4 := by ring
  have e1' : r + 1 + 2 = r + 3 := by ring
  have e1'' : r + 1 + 1 = r + 2 := by ring
  rw [e2, e2', e2''] at hrec2
  rw [e1, e1', e1''] at hrec1
  have h2 : (2 : ℍ[ℝ]) = (2 : ℝ) • (1 : ℍ[ℝ]) := by rw [two_smul, one_add_one_eq_two]
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.elim0 i) i) i) i <;>
    refine Fin.cases ?_
      (fun j ↦ Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ Fin.elim0 j) j) j) j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three]; dsimp [jacobsthalQuatMatrix, jacobsthalGenMatrix])
  · simp [add_sub_cancel]; congr 1
  · rw [show r + 1 + 4 = r + 5 by ring, show r + 1 + 3 = r + 4 by ring, hrec2]; simp; abel
  · simp [show r + 1 + 2 = r + 3 by ring, h2]
  · simp [add_sub_cancel]; congr 1
  · rw [show r + 1 + 3 = r + 4 by ring, show r + 1 + 2 = r + 3 by ring, hrec1]; simp; abel
  · simp [show r + 1 + 1 = r + 2 by ring, h2]
  · simp [add_sub_cancel]; congr 1
  · rw [show r + 1 + 2 = r + 3 by ring, show r + 1 + 1 = r + 2 by ring, hrec0]; simp; abel
  · simp [h2]

/-- Repaired matrix representation (Theorem 2.10):
`\mathbf{J}_n(\mathcal{QK}) = \mathbf{J}_0(\mathcal{QK}) \cdot A^n` for all `n ∈ ℕ`. -/
theorem jacobsthalQuatMatrix_eq_zero_mul_pow (a b c : ℤ) (n : ℕ) :
    jacobsthalQuatMatrix a b c n = jacobsthalQuatMatrix a b c 0 * jacobsthalGenMatrix ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hk, jacobsthalQuatMatrix_add_one, ih, pow_succ, mul_assoc]

/-! ### Section 3 (Appendix): Classical modified third-order Jacobsthal quaternions `(1, 2, 3)` -/

/-- The classical modified third-order Jacobsthal quaternion
`\mathcal{QK}_n^{(1,2,3)} = K_n^{(3)} + K_{n+1}^{(3)} \mathbf{i} + K_{n+2}^{(3)} \mathbf{j} +
K_{n+3}^{(3)} \mathbf{k}` (Section 3, Appendix). -/
noncomputable def modJacobsthalQuat (n : ℤ) : ℍ[ℝ] :=
  unrestrictedModJacobsthalQuat 1 2 3 n

/-- Additive recurrence for `\mathcal{QK}_n^{(1,2,3)}` (Appendix, line 433). -/
theorem modJacobsthalQuat_add_three (n : ℤ) :
    modJacobsthalQuat (n + 3) =
      modJacobsthalQuat n + (7 * (2 : ℝ) ^ n) • (⟨1, 2, 4, 8⟩ : ℍ[ℝ]) := by
  have h := unrestrictedModJacobsthalQuat_add_three 1 2 3 n
  have hT : thetaQuat 1 2 3 = ⟨1, 2, 4, 8⟩ := by
    ext <;> simp <;> norm_num
  rwa [hT] at h

/-- Decomposition `\mathcal{QK}_n^{(1,2,3)} = 2^n(1 + 2\mathbf{i} + 4\mathbf{j} + 8\mathbf{k}) +
\mathcal{QM}_n^{(1,2,3)}` (Appendix, line 436). -/
theorem modJacobsthalQuat_eq_two_zpow_add (n : ℤ) :
    modJacobsthalQuat n =
      ((2 : ℝ) ^ n) • (⟨1, 2, 4, 8⟩ : ℍ[ℝ]) + unrestrictedModPeriodQuat 1 2 3 n := by
  have h := unrestrictedModJacobsthalQuat_eq_two_zpow_smul_theta_add 1 2 3 n
  have hT : thetaQuat 1 2 3 = ⟨1, 2, 4, 8⟩ := by
    ext <;> simp <;> norm_num
  rwa [hT] at h

/-- Binet-like formula for `\mathcal{QM}_n^{(1,2,3)}` with
`\Phi_1 = 1 + \omega_1\mathbf{i} + \omega_1^2\mathbf{j} + \mathbf{k}` and
`\Phi_2 = 1 + \omega_2\mathbf{i} + \omega_2^2\mathbf{j} + \mathbf{k}`
(Appendix, lines 437 and 451). -/
theorem modJacobsthalPeriodQuat_binet (n : ℤ) :
    realToComplexQuat (unrestrictedModPeriodQuat 1 2 3 n) =
      (omega1 ^ n) • (⟨1, omega1, omega1 ^ 2, 1⟩ : ℍ[ℂ]) +
        (omega2 ^ n) • (⟨1, omega2, omega2 ^ 2, 1⟩ : ℍ[ℂ]) := by
  have h := realToComplexQuat_unrestrictedModPeriodQuat 1 2 3 n
  have hP1 : phi1Quat 1 2 3 = ⟨1, omega1, omega1 ^ 2, 1⟩ := by
    ext <;> simp
  have hP2 : phi2Quat 1 2 3 = ⟨1, omega2, omega2 ^ 2, 1⟩ := by
    ext <;> simp
  rwa [hP1, hP2] at h

/-- Repaired norm formula for `\mathcal{QK}_n^{(1,2,3)}` (Appendix, lines 440–442;
with coefficient `2 \cdot 2^{n+1} M_{n-1}` rather than `2^{n+1} M_{n-1}`). -/
theorem normSq_modJacobsthalQuat (n : ℤ) :
    Quaternion.normSq (modJacobsthalQuat n) =
      85 * (2 : ℝ) ^ (2 * n) +
        7 * (2 : ℝ) ^ (n + 1) * (modJacobsthalPeriod n : ℝ) +
        2 * (2 : ℝ) ^ (n + 1) * (modJacobsthalPeriod (n - 1) : ℝ) +
        (modJacobsthalPeriod (2 * n) : ℝ) + (modJacobsthalPeriod (2 * (n + 1)) : ℝ) +
        (modJacobsthalPeriod (2 * (n + 2)) : ℝ) + (modJacobsthalPeriod (2 * (n + 3)) : ℝ) + 8 := by
  rw [modJacobsthalQuat, normSq_unrestrictedModJacobsthalQuat]
  have hT : Quaternion.normSq (thetaQuat 1 2 3) = 85 := by
    rw [Quaternion.normSq_def']; simp; norm_num
  have hX1 : (1 + (2 : ℝ) ^ (1 : ℤ) * (modJacobsthalAux (1 + 1) : ℝ) +
      (2 : ℝ) ^ (2 : ℤ) * (modJacobsthalAux (2 + 1) : ℝ) +
      (2 : ℝ) ^ (3 : ℤ) * (modJacobsthalAux (3 + 1) : ℝ)) = 7 := by
    have ha2 : modJacobsthalAux (1 + 1) = -1 := rfl
    have ha3 : modJacobsthalAux (2 + 1) = 0 := rfl
    have ha4 : modJacobsthalAux (3 + 1) = 1 := rfl
    rw [ha2, ha3, ha4]; norm_num
  have hX2 : ((2 : ℝ) ^ (1 : ℤ) * (modJacobsthalAux 1 : ℝ) +
      (2 : ℝ) ^ (2 : ℤ) * (modJacobsthalAux 2 : ℝ) +
      (2 : ℝ) ^ (3 : ℤ) * (modJacobsthalAux 3 : ℝ)) = -2 := by
    have ha3 : modJacobsthalAux 3 = 0 := rfl
    rw [modJacobsthalAux_one, modJacobsthalAux_two, ha3]; norm_num
  rw [hT, hX1, hX2]
  ring

/-- Finite summation formula for `\mathcal{QK}_j^{(1,2,3)}` (Appendix, lines 443–444). -/
theorem sum_modJacobsthalQuat (n : ℕ) :
    realToComplexQuat (∑ j ∈ Finset.range (n + 1), modJacobsthalQuat j) =
      ((1 / 3 : ℂ)) •
        (realToComplexQuat (modJacobsthalQuat (n + 2)) +
          (2 : ℂ) • realToComplexQuat (modJacobsthalQuat n) -
          (3 : ℂ) • realToComplexQuat (thetaQuat 1 2 3) +
          (1 - omega2) • phi1Quat 1 2 3 + (1 - omega1) • phi2Quat 1 2 3) :=
  sum_unrestrictedModJacobsthalQuat 1 2 3 n

/-- Formal generating function identity for `\mathcal{QK}_j^{(1,2,3)}` (Appendix, lines 445–449). -/
theorem modJacobsthalSeries_mul :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) *
        unrestrictedModJacobsthalSeries 1 2 3 =
      unrestrictedModJacobsthalNumPoly 1 2 3 :=
  unrestrictedModJacobsthalSeries_mul 1 2 3

/-- Analytic generating function for `\mathcal{QK}_j^{(1,2,3)}` when `‖x‖ < 1 / 2`
(Appendix, lines 445–449). -/
theorem hasSum_modJacobsthalQuat {x : ℂ} (hx : ‖x‖ < 1 / 2) :
    let rhs : ℍ[ℂ] :=
      ((1 - x - x ^ 2 - 2 * x ^ 3)⁻¹) •
        ((1 + x + x ^ 2) • realToComplexQuat (thetaQuat 1 2 3) +
          (1 + (omega1 - 1) * x + 2 * omega2 * x ^ 2) • phi1Quat 1 2 3 +
          (1 + (omega2 - 1) * x + 2 * omega1 * x ^ 2) • phi2Quat 1 2 3)
    HasSum (fun j : ℕ ↦ (x ^ j) • (realToComplexQuat (modJacobsthalQuat j)).re) rhs.re ∧
      HasSum (fun j : ℕ ↦ (x ^ j) • (realToComplexQuat (modJacobsthalQuat j)).imI) rhs.imI ∧
      HasSum (fun j : ℕ ↦ (x ^ j) • (realToComplexQuat (modJacobsthalQuat j)).imJ) rhs.imJ ∧
      HasSum (fun j : ℕ ↦ (x ^ j) • (realToComplexQuat (modJacobsthalQuat j)).imK) rhs.imK :=
  hasSum_unrestrictedModJacobsthalQuat 1 2 3 hx

end Papers.arxiv_2409_18975
