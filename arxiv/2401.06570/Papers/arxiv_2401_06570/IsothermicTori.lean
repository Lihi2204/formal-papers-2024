module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Discrete constant mean curvature cylinders and isothermic tori", arXiv:2401.06570 (v1),
   https://arxiv.org/abs/2401.06570v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2401_06570.Basic
public import Papers.arxiv_2401_06570.ContinuumAndResonance
public import Papers.arxiv_2401_06570.DiscreteCircle
public import Papers.arxiv_2401_06570.HomogeneousTori
public import Papers.arxiv_2401_06570.IsothermicAndDarboux
public import Papers.arxiv_2401_06570.Monodromy
public import Papers.arxiv_2401_06570.PolarisedCurves
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Explicit Discrete Isothermic Tori in `S³`

Formalization of the Riccati verification, explicit quotient parametrisation, double periodicity,
`S³`-preservation, and concrete witness of Section 4.5 (, lines 1373–1473) of
Joseph Cho, Katrin Leschke, and Yuta Ogata, *Discrete constant mean curvature cylinders and
isothermic tori* (`arXiv:2401.06570v1`, `CLO_discTori.tex`).

## Main declarations

- `torusSolA_torusSolB_vert_riccati`, `torusSolA_torusSolB_horiz_riccati`: verification that the
  closed-form pair `(torusSolA, torusSolB)` solves both the vertical (`n`-curvature line) and
  horizontal (`m`-curvature line) linearized Riccati equations on `homogeneousTorus`.
- `torusSolA_mul_inv_torusSolB_eq`, `torusDarboux_eq_add_mul_inv`: exact quotient identity
  `a_{m,n} b_{m,n}^{-1} = torusAbInv` and
  `\hat{f}_{m,n} = f_{m,n} + a_{m,n} b_{m,n}^{-1}`.
- `torusDarboux_isDarbouxTransform`, `torusDarboux_doubly_periodic`, `torusDarboux_mem_sphere`:
  Darboux-transform property, exact `(\rho_1 M, \rho_2 N)`-double periodicity, and
  `S³`-preservation of the closed-form parametrisation `torusDarboux`.
- `torusDarboux_example_5_5_3_2_2_3`: concrete non-degenerate `(15, 10)`-periodic discrete
  isothermic torus in `S³` from a `(5, 5)` homogeneous torus.

## Source correspondence

- `CLO_discTori.tex` (`arXiv:2401.06570v1`, Section 4.5):
  - Lines 1373–1436:
    Riccati verification, quotient simplification, double periodicity, and `S³`-preservation for
    explicit discrete isothermic tori.

## Formalization Notes

See `HomogeneousTori.lean` for the three minor typographical misprints in Section 4.5 of
`arXiv:2401.06570v1`.
-/

public section

open Metric
open scoped Quaternion

namespace Papers.arxiv_2401_06570

/-! ### Private algebraic and trigonometric helpers -/

section PrivateHelpers

private lemma coeComplex_sub (z w : ℂ) : ((z - w : ℂ) : ℍ) = (z : ℍ) - (w : ℍ) := by ext <;> simp
private lemma coeComplex_neg (z : ℂ) : ((-z : ℂ) : ℍ) = -(z : ℍ) := by ext <;> simp
private lemma coeComplex_eq_zero_iff {z : ℂ} : (z : ℍ) = 0 ↔ z = 0 :=
  ⟨fun h ↦ Complex.ext (congrArg QuaternionAlgebra.re h) (congrArg QuaternionAlgebra.imI h),
    fun h ↦ by simp [h]⟩
private lemma mul_coe_real (q : ℍ) (x : ℝ) : q * (x : ℍ) = (x : ℍ) * q :=
  (Quaternion.coe_commutes x q).symm
private lemma mul_coe_real_mid (a b : ℍ) (x : ℝ) : a * ((x : ℍ) * b) = (x : ℍ) * (a * b) := by
  rw [← mul_assoc, mul_coe_real, mul_assoc]
private lemma coe_real_inv (x : ℝ) : ((x : ℍ))⁻¹ = ((x⁻¹ : ℝ) : ℍ) := by
  rw [← Quaternion.coeComplex_coe, inv_coeComplex, ← Complex.ofReal_inv, Quaternion.coeComplex_coe]
private lemma normSq_add_quatJ_mul (z w : ℂ) :
    ((z : ℍ) + quatJ * (w : ℍ)).normSq = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  have hz : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hw : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((z : ℍ) + quatJ * (w : ℍ)).re = z.re := by simp
  have hi : ((z : ℍ) + quatJ * (w : ℍ)).imI = z.im := by simp
  have hj : ((z : ℍ) + quatJ * (w : ℍ)).imJ = w.re := by simp
  have hk : ((z : ℍ) + quatJ * (w : ℍ)).imK = -w.im := by simp
  rw [Quaternion.normSq_def', hre, hi, hj, hk]; nlinarith
private lemma pi_div_mem_Ioo {M : ℕ} (hM : 2 < M) :
    0 < Real.pi / M ∧ Real.pi / M < Real.pi / 2 :=
  ⟨div_pos Real.pi_pos (by exact_mod_cast (show 0 < M by omega)),
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast hM)⟩
private lemma sin_pi_div_pos {M : ℕ} (hM : 2 < M) : 0 < Real.sin (Real.pi / M) :=
  Real.sin_pos_of_pos_of_lt_pi (pi_div_mem_Ioo hM).1
    (by linarith [(pi_div_mem_Ioo hM).2, Real.pi_pos])
private lemma cos_pi_div_pos {M : ℕ} (hM : 2 < M) : 0 < Real.cos (Real.pi / M) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(pi_div_mem_Ioo hM).1, Real.pi_pos], (pi_div_mem_Ioo hM).2⟩
private lemma add_angle_eq {N ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    ((ρ : ℝ) + k) * Real.pi / (ρ * N) = Real.pi / N + k * Real.pi / (ρ * N) := by
  have hρ' : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρ.ne'; field_simp [hρ']
private lemma sub_angle_eq {N ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    ((ρ : ℝ) - k) * Real.pi / (ρ * N) = Real.pi / N - k * Real.pi / (ρ * N) := by
  have hρ' : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρ.ne'; field_simp [hρ']
private lemma one_sub_exp_two_mul_I (x : ℝ) :
    (1 : ℂ) - Complex.exp (2 * (x : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
  have h1 : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (x : ℂ) * Complex.I + -(x : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have h2 : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) =
      Complex.exp (2 * (x : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
  have hp : Complex.exp ((x : ℂ) * Complex.I) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hn : Complex.exp (-(x : ℂ) * Complex.I) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    rw [show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [← h1, ← h2, ← mul_sub, hn, hp]; ring
private lemma one_sub_cos_div_cos_exp_neg (A B : ℝ) (hcos : Real.cos B ≠ 0) :
    (1 : ℂ) - ((Real.cos A / Real.cos B : ℝ) : ℂ) *
        Complex.exp (-((A + B : ℝ) : ℂ) * Complex.I) =
      Complex.I * Complex.exp (-(A : ℂ) * Complex.I) *
        ((Real.sin (A + B) : ℂ) / (Real.cos B : ℂ)) := by
  have hcosc : (Real.cos B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  rw [show -((A + B : ℝ) : ℂ) * Complex.I = ((-(A + B) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -(A : ℂ) * Complex.I = ((-A : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.ofReal_neg,
    Complex.cos_neg, Complex.cos_neg, Complex.sin_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    Complex.ofReal_div (Real.cos A) (Real.cos B)]
  have hrec : (Real.cos B : ℂ) - (Real.cos A : ℂ) * (Real.cos (A + B) : ℂ) =
      (Real.sin A : ℂ) * (Real.sin (A + B) : ℂ) := by
    exact_mod_cast (show Real.cos B - Real.cos A * Real.cos (A + B) =
      Real.sin A * Real.sin (A + B) by
        rw [Real.cos_add, Real.sin_add]; linear_combination -Real.cos B * Real.sin_sq_add_cos_sq A)
  field_simp [hcosc]
  linear_combination hrec + (Real.sin A : ℂ) * (Real.sin (A + B) : ℂ) * Complex.I_sq
private lemma one_sub_cos_div_cos_exp_pos (A B : ℝ) (hcos : Real.cos B ≠ 0) :
    (1 : ℂ) - ((Real.cos A / Real.cos B : ℝ) : ℂ) *
        Complex.exp (((A + B : ℝ) : ℂ) * Complex.I) =
      -Complex.I * Complex.exp ((A : ℂ) * Complex.I) *
        ((Real.sin (A + B) : ℂ) / (Real.cos B : ℂ)) := by
  have hcosc : (Real.cos B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Complex.ofReal_div (Real.cos A) (Real.cos B)]
  have hrec : (Real.cos B : ℂ) - (Real.cos A : ℂ) * (Real.cos (A + B) : ℂ) =
      (Real.sin A : ℂ) * (Real.sin (A + B) : ℂ) := by
    exact_mod_cast (show Real.cos B - Real.cos A * Real.cos (A + B) =
      Real.sin A * Real.sin (A + B) by
        rw [Real.cos_add, Real.sin_add]; linear_combination -Real.cos B * Real.sin_sq_add_cos_sq A)
  field_simp [hcosc]
  linear_combination hrec + (Real.sin A : ℂ) * (Real.sin (A + B) : ℂ) * Complex.I_sq
private lemma exp_ofReal_mul_I_star (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) = Complex.exp (-(x : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, neg_mul]
private lemma exp_int_pi_mul_I (k : ℤ) :
    Complex.exp ((k : ℂ) * Real.pi * Complex.I) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
  rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.ofReal_zpow,
    Complex.ofReal_neg, Complex.ofReal_one]
private lemma exp_nat_pi_mul_I (n : ℕ) :
    Complex.exp ((n : ℂ) * Real.pi * Complex.I) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
  rw [mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
private lemma exp_shift_div_mul {M ρ : ℕ} (hM : M ≠ 0) (hρ : ρ ≠ 0) (k m : ℤ) :
    Complex.exp (-(k * Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / (ρ * M))) =
        (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) ∧
      Complex.exp (k * Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / (ρ * M)) =
        (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hρ' : (ρ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hρ
  exact ⟨by
    rw [show -(k * Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / (ρ * M)) =
        -((k : ℂ) * Real.pi * Complex.I) + -(k * Real.pi * Complex.I * m / (ρ * M)) by
          push_cast; field_simp [hM', hρ']; ring,
      Complex.exp_add, Complex.exp_neg, exp_int_pi_mul_I, ← Complex.ofReal_inv,
      ← inv_zpow, inv_neg, inv_one],
    by rw [show k * Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / (ρ * M) =
        (k : ℂ) * Real.pi * Complex.I + k * Real.pi * Complex.I * m / (ρ * M) by
          push_cast; field_simp [hM', hρ']; ring, Complex.exp_add, exp_int_pi_mul_I]⟩
private lemma exp_shift_div {M ρ : ℕ} (hM : M ≠ 0) (m : ℤ) :
    Complex.exp (-(Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / M)) =
        (((-1 : ℝ) ^ ρ : ℝ) : ℂ) * Complex.exp (-(Real.pi * Complex.I * m / M)) ∧
      Complex.exp (Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / M) =
        (((-1 : ℝ) ^ ρ : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * m / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  exact ⟨by
    rw [show -(Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / M) =
        -((ρ : ℂ) * Real.pi * Complex.I) + -(Real.pi * Complex.I * m / M) by
          push_cast; field_simp [hM']; ring,
      Complex.exp_add, Complex.exp_neg, exp_nat_pi_mul_I, ← Complex.ofReal_inv,
      ← inv_pow, inv_neg, inv_one],
    by rw [show Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / M =
        (ρ : ℂ) * Real.pi * Complex.I + Real.pi * Complex.I * m / M by
          push_cast; field_simp [hM']; ring, Complex.exp_add, exp_nat_pi_mul_I]⟩
private lemma neg_one_zpow_mul_self (k : ℤ) :
    ((((-1 : ℝ) ^ k : ℝ) : ℍ)) * ((((-1 : ℝ) ^ k : ℝ) : ℍ)) = 1 := by
  rw [← Quaternion.coe_mul, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul,
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, Quaternion.coe_one]
private lemma neg_one_pow_mul_self (n : ℕ) :
    ((((-1 : ℝ) ^ n : ℝ) : ℍ)) * ((((-1 : ℝ) ^ n : ℝ) : ℍ)) = 1 := by
  rw [← Quaternion.coe_mul, ← pow_add, ← two_mul, pow_mul,
    show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, Quaternion.coe_one]
private lemma nuRes_neg_sq_eq_sin_prod {q : ℝ} {N ρ₂ : ℕ} {k₂ : ℤ}
    (hq : q ≠ 0) (hN : 2 < N) (hρ₂ : 0 < ρ₂) (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0) :
    nuRes (-(q ^ 2)) N ρ₂ k₂ =
      -(Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) *
          Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N))) /
        (2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N))) ^ 2 := by
  have hsinN : Real.sin (Real.pi / N) ≠ 0 := (sin_pi_div_pos hN).ne'
  rw [nuRes_eq_sin_sq_sub_div _ N ρ₂ k₂ hsinN hcos2, add_angle_eq hρ₂ k₂, sub_angle_eq hρ₂ k₂]
  set A := Real.pi / N; set B := (k₂ : ℝ) * Real.pi / (ρ₂ * N)
  have hprod : Real.sin (A + B) * Real.sin (A - B) = Real.sin A ^ 2 - Real.sin B ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]
    have hcA := Real.sin_sq_add_cos_sq A; have hcB := Real.sin_sq_add_cos_sq B; nlinarith
  rw [hprod]; field_simp [hq, hsinN, hcos2]; ring
private lemma quat_complex_j_eq_zero {z w : ℂ} (h : (z : ℍ) + quatJ * (w : ℍ) = 0) :
    z = 0 ∧ w = 0 := by
  have hns : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 0 := by rw [← normSq_add_quatJ_mul, h, map_zero]
  exact ⟨norm_eq_zero.mp (by nlinarith [norm_nonneg z, norm_nonneg w]),
    norm_eq_zero.mp (by nlinarith [norm_nonneg z, norm_nonneg w])⟩
private lemma real_mul_df_assoc (r : ℝ) (df x : ℍ) : (r : ℍ) * (df * x) = df * ((r : ℍ) * x) := by
  rw [← mul_assoc, Quaternion.coe_commutes, mul_assoc]

end PrivateHelpers

/-! ### Riccati verification, closed-form quotient, and torus theorems -/

section ExplicitTori

/-- For every fixed `m`, `(torusSolA ... m, torusSolB ... m)` solves the vertical linearized
Riccati system along the `n`-curvature line of `homogeneousTorus p q M N` (lines 1373–1383 of
`CLO_discTori.tex`). -/
theorem torusSolA_torusSolB_vert_riccati {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hq : q ≠ 0) (hN : 2 < N) (hρ₂ : 0 < ρ₂)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hq2 : q ^ 2 = torusQ2 M N ρ₁ ρ₂ k₁ k₂) (hν0 : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0)
    (cPlus cMinus : ℍ) (m : ℤ) :
    IsLinearizedRiccati (nCurvatureLine (homogeneousTorus p q M N) m) (torusMuV q N)
      (torusNu M N ρ₁ ρ₂ k₁ k₂)
      (fun n ↦ torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n)
      (fun n ↦ torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n) := by
  set A2 : ℝ := Real.pi / N; set B2 : ℝ := (k₂ : ℝ) * Real.pi / (ρ₂ * N)
  set R2 : ℝ := Real.cos A2 / Real.cos B2
  set sP : ℝ := Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N))
  set sM : ℝ := Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N))
  set K : ℝ := 2 * q * Real.sin A2 * Real.cos B2
  set qP : ℂ := Complex.exp (Real.pi * Complex.I / N) * (R2 : ℂ)
  set qM : ℂ := Complex.exp (-(Real.pi * Complex.I / N)) * (R2 : ℂ)
  set γP : ℍ := torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m
  set γM : ℍ := torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m
  have hcosA2 : Real.cos A2 ≠ 0 := (cos_pi_div_pos hN).ne'
  have hsinA2 : Real.sin A2 ≠ 0 := (sin_pi_div_pos hN).ne'
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hsinA2c : (Real.sin A2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinA2
  have hcosB2c : (Real.cos B2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos2
  have hR2 : R2 ≠ 0 := div_ne_zero hcosA2 hcos2
  have hqP_ne : qP ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hR2)
  have hqM_ne : qM ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hR2)
  have hsP_eq : sP = Real.sin (A2 + B2) := by simp only [sP, A2, B2]; rw [add_angle_eq hρ₂ k₂]
  have hsM_eq : sM = Real.sin (A2 + (-B2)) := by
    simp only [sM, A2, B2]; rw [sub_angle_eq hρ₂ k₂, sub_eq_add_neg]
  have hν_eq : torusNu M N ρ₁ ρ₂ k₁ k₂ = -(sP * sM) / K ^ 2 := by
    rw [← torusNu_eq_neg_nuRes_n hν0 (hq2 ▸ pow_ne_zero 2 hq), ← hq2]
    exact nuRes_neg_sq_eq_sin_prod hq hN hρ₂ hcos2
  refine (isLinearizedRiccati_iff _ _ _ _ _).2 fun n ↦ ?_
  have hdf : nCurvatureLine (homogeneousTorus p q M N) m n -
      nCurvatureLine (homogeneousTorus p q M N) m (n + 1) =
      ((-2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
        Complex.exp (((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I) : ℂ) : ℍ) := by
    rw [nCurvatureLine_apply, nCurvatureLine_apply, homogeneousTorus_vert_sub]; congr 1
    rw [circleExp_def, circleExp_def,
      show (2 : ℂ) * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / N = 2 * (A2 : ℂ) * Complex.I by
        simp only [A2]; push_cast; ring,
      show (2 : ℂ) * Real.pi * Complex.I * n / N = 2 * (n : ℂ) * (A2 : ℂ) * Complex.I by
        simp only [A2]; push_cast; ring, one_sub_exp_two_mul_I A2,
      ← show Complex.exp (2 * (n : ℂ) * (A2 : ℂ) * Complex.I) *
          Complex.exp ((A2 : ℂ) * Complex.I) =
        Complex.exp (((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  have hdual : curveDualForm (nCurvatureLine (homogeneousTorus p q M N) m) (torusMuV q N) n =
      ((-2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
        Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I)) : ℂ) : ℍ) := by
    rw [curveDualForm_def, torusMuV_inv, norm_one_sub_circleUnit_sq, hdf, inv_coeComplex,
      ← Quaternion.coe_mul_eq_smul, ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul]
    congr 1
    have hfac : -2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hqc) Complex.I_ne_zero) hsinA2c
    rw [mul_inv, ← Complex.exp_neg]; apply mul_left_cancel₀ hfac
    have h1 : (-2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ)) *
        (((-(q ^ 2) * (4 * Real.sin A2 ^ 2) : ℝ) : ℂ) *
          ((-2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ))⁻¹ *
            Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I)))) =
        ((-(q ^ 2) * (4 * Real.sin A2 ^ 2) : ℝ) : ℂ) *
          Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I)) := by
      rw [mul_left_comm, ← mul_assoc (-2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ)),
        mul_inv_cancel₀ hfac, one_mul]
    rw [h1]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    linear_combination -(4 * (q : ℂ) ^ 2 * (Real.sin A2 : ℂ) ^ 2 *
      Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I))) * Complex.I_sq
  set zP : ℂ := Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N))
  set zM : ℂ := Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N)))
  set eB : ℂ := Complex.exp ((B2 : ℂ) * Complex.I)
  set eBn : ℂ := Complex.exp (-(B2 : ℂ) * Complex.I)
  have hzp1 : Complex.exp (k₂ * Real.pi * Complex.I * ((n + 1 : ℤ) : ℂ) / (ρ₂ * N)) =
      zP * eB := by
    simp only [zP, eB, ← Complex.exp_add]; congr 1; simp only [B2]; push_cast; ring
  have hzm1 : Complex.exp (-(k₂ * Real.pi * Complex.I * ((n + 1 : ℤ) : ℂ) / (ρ₂ * N))) =
      zM * eBn := by
    simp only [zM, eBn, ← Complex.exp_add]; congr 1; simp only [B2]; push_cast; ring
  have hqPn : qP ^ n = ((R2 ^ n : ℝ) : ℂ) * Complex.exp ((n : ℂ) * (A2 : ℂ) * Complex.I) := by
    simp only [qP, mul_zpow, ← Complex.exp_int_mul, Complex.ofReal_zpow]
    rw [mul_comm]; congr 2; simp only [A2]; push_cast; ring
  have hqMn : qM ^ n = ((R2 ^ n : ℝ) : ℂ) * Complex.exp (-((n : ℂ) * (A2 : ℂ) * Complex.I)) := by
    simp only [qM, mul_zpow, ← Complex.exp_int_mul, Complex.ofReal_zpow]
    rw [mul_comm]; congr 2; simp only [A2]; push_cast; ring
  have hdist : ∀ (u w : ℂ) (x y : ℍ), (u : ℍ) * ((w : ℍ) * (x + y)) =
      ((u * w : ℂ) : ℍ) * x + ((u * w : ℂ) : ℍ) * y := fun u w x y ↦ by
    rw [← mul_assoc, ← Quaternion.coeComplex_mul, mul_add]
  have hdiff2 : ∀ (c1 c2 v1 v2 : ℂ) (g1 g2 : ℍ),
      (c1 : ℍ) * ((v1 : ℍ) * g1 + (v2 : ℍ) * g2) - (c2 : ℍ) * ((v1 * eB : ℂ) * g1 +
          (v2 * eBn : ℂ) * g2) =
        (((c1 - c2 * eB) * v1 : ℂ) : ℍ) * g1 + (((c1 - c2 * eBn) * v2 : ℂ) : ℍ) * g2 :=
    fun c1 c2 v1 v2 g1 g2 ↦ by
      simp only [mul_add, ← mul_assoc, ← Quaternion.coeComplex_mul, sub_mul, coeComplex_sub]
      rw [show c2 * v1 * eB = c2 * eB * v1 by ring, show c2 * v2 * eBn = c2 * eBn * v2 by ring]
      abel
  constructor
  · have hcP : (1 : ℂ) - qP * eB =
        -Complex.I * Complex.exp ((A2 : ℂ) * Complex.I) / (Real.cos B2 : ℂ) * (sP : ℂ) := by
      rw [show qP * eB = ((Real.cos A2 / Real.cos B2 : ℝ) : ℂ) *
          Complex.exp (((A2 + B2 : ℝ) : ℂ) * Complex.I) by
            simp only [qP, eB, R2]; rw [mul_right_comm, ← Complex.exp_add, mul_comm]; congr 2
            simp only [A2]; push_cast; ring,
        one_sub_cos_div_cos_exp_pos A2 B2 hcos2, hsP_eq]; ring
    have hcM : (1 : ℂ) - qP * eBn =
        -Complex.I * Complex.exp ((A2 : ℂ) * Complex.I) / (Real.cos B2 : ℂ) * (sM : ℂ) := by
      rw [show qP * eBn = ((Real.cos A2 / Real.cos (-B2) : ℝ) : ℂ) *
          Complex.exp (((A2 + (-B2) : ℝ) : ℂ) * Complex.I) by
            simp only [qP, eBn, R2, Real.cos_neg]; rw [mul_right_comm, ← Complex.exp_add, mul_comm]
            congr 2; simp only [A2]; push_cast; ring,
        one_sub_cos_div_cos_exp_pos A2 (-B2) (by simpa [Real.cos_neg] using hcos2),
        Real.cos_neg, hsM_eq]; ring
    have hcomb : (2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
        Complex.exp (((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I)) *
        ((-(K⁻¹) : ℝ) : ℂ) * qM ^ n =
        qP ^ n * (-Complex.I * Complex.exp ((A2 : ℂ) * Complex.I) / (Real.cos B2 : ℂ)) := by
      rw [hqPn, hqMn]
      have hexp : Complex.exp (((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I) *
          Complex.exp (-((n : ℂ) * (A2 : ℂ) * Complex.I)) =
          Complex.exp ((n : ℂ) * (A2 : ℂ) * Complex.I) * Complex.exp ((A2 : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [K, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      have hre : 2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
          Complex.exp (((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I) *
          -(2 * (q : ℂ) * (Real.sin A2 : ℂ) * (Real.cos B2 : ℂ))⁻¹ *
          (((R2 ^ n : ℝ) : ℂ) * Complex.exp (-((n : ℂ) * (A2 : ℂ) * Complex.I))) =
          -(2 * (q : ℂ) * (Real.sin A2 : ℂ)) *
          (2 * (q : ℂ) * (Real.sin A2 : ℂ) * (Real.cos B2 : ℂ))⁻¹ *
          Complex.I * ((R2 ^ n : ℝ) : ℂ) *
          (Complex.exp (((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I) *
            Complex.exp (-((n : ℂ) * (A2 : ℂ) * Complex.I))) := by ring
      rw [hre, hexp]; field_simp [hqc, hsinA2c, hcosB2c]
    rw [torusSolA_def, torusSolA_def, torusSolB_def, hzp1, hzm1, hdf, ← neg_mul, ← coeComplex_neg,
      show -(-2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
          Complex.exp (((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I)) =
        2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
          Complex.exp (((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I) by ring]
    change ((qP ^ n : ℂ) : ℍ) * ((zP : ℍ) * γP + (zM : ℍ) * γM) -
        ((qP ^ (n + 1) : ℂ) : ℍ) * (((zP * eB : ℂ) : ℍ) * γP + ((zM * eBn : ℂ) : ℍ) * γM) =
      ((2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
          Complex.exp (((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I) : ℂ) : ℍ) *
        (((-(K⁻¹) : ℝ) : ℍ) * ((qM ^ n : ℂ) : ℍ) *
          ((sP : ℍ) * (zP : ℍ) * γP + (sM : ℍ) * (zM : ℍ) * γM))
    rw [hdiff2, zpow_add₀ hqP_ne n 1, zpow_one,
      show qP ^ n - qP ^ n * qP * eB = qP ^ n * (1 - qP * eB) by ring,
      show qP ^ n - qP ^ n * qP * eBn = qP ^ n * (1 - qP * eBn) by ring, hcP, hcM,
      ← Quaternion.coeComplex_coe (-(K⁻¹)), ← Quaternion.coeComplex_mul, hdist]
    congr 1 <;> (
      simp only [← mul_assoc, ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul]
      congr 2; rw [← hcomb])
  · have hcP : (1 : ℂ) - qM * eB =
        Complex.I * Complex.exp (-(A2 : ℂ) * Complex.I) / (Real.cos B2 : ℂ) * (sM : ℂ) := by
      rw [show qM * eB = ((Real.cos A2 / Real.cos (-B2) : ℝ) : ℂ) *
          Complex.exp (-((A2 + (-B2) : ℝ) : ℂ) * Complex.I) by
            simp only [qM, eB, R2, Real.cos_neg]; rw [mul_right_comm, ← Complex.exp_add, mul_comm]
            congr 2; simp only [A2]; push_cast; ring,
        one_sub_cos_div_cos_exp_neg A2 (-B2) (by simpa [Real.cos_neg] using hcos2),
        Real.cos_neg, hsM_eq]; ring
    have hcM : (1 : ℂ) - qM * eBn =
        Complex.I * Complex.exp (-(A2 : ℂ) * Complex.I) / (Real.cos B2 : ℂ) * (sP : ℂ) := by
      rw [show qM * eBn = ((Real.cos A2 / Real.cos B2 : ℝ) : ℂ) *
          Complex.exp (-((A2 + B2 : ℝ) : ℂ) * Complex.I) by
            simp only [qM, eBn, R2]; rw [mul_right_comm, ← Complex.exp_add, mul_comm]; congr 2
            simp only [A2]; push_cast; ring,
        one_sub_cos_div_cos_exp_neg A2 B2 hcos2, hsP_eq]; ring
    have hcomb : ((-(sP * sM) / K ^ 2 : ℝ) : ℂ) *
        (2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
          Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I))) * qP ^ n =
        ((-(K⁻¹) : ℝ) : ℂ) * qM ^ n *
          (Complex.I * Complex.exp (-(A2 : ℂ) * Complex.I) / (Real.cos B2 : ℂ)) *
          ((sP : ℂ) * (sM : ℂ)) := by
      rw [hqPn, hqMn]
      have hexp : Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I)) *
          Complex.exp ((n : ℂ) * (A2 : ℂ) * Complex.I) =
          Complex.exp (-((n : ℂ) * (A2 : ℂ) * Complex.I)) *
            Complex.exp (-(A2 : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [K, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hre : -((sP : ℂ) * (sM : ℂ)) /
            (2 * (q : ℂ) * (Real.sin A2 : ℂ) * (Real.cos B2 : ℂ)) ^ 2 *
          (2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
            Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I))) *
          (((R2 ^ n : ℝ) : ℂ) * Complex.exp ((n : ℂ) * (A2 : ℂ) * Complex.I)) =
          -((sP : ℂ) * (sM : ℂ)) /
          (2 * (q : ℂ) * (Real.sin A2 : ℂ) * (Real.cos B2 : ℂ)) ^ 2 *
          (2 * (q : ℂ) * (Real.sin A2 : ℂ)) * Complex.I * ((R2 ^ n : ℝ) : ℂ) *
          (Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I)) *
            Complex.exp ((n : ℂ) * (A2 : ℂ) * Complex.I)) := by ring
      rw [hre, hexp]; field_simp [hqc, hsinA2c, hcosB2c]
    have hneg_pull : ∀ (r : ℝ) (z : ℂ) (x : ℍ),
        -((r : ℍ) * (z : ℍ) * x) = ((r : ℍ) * ((-z : ℂ) : ℍ)) * x :=
      fun r z x ↦ by simp only [coeComplex_neg, mul_neg, neg_mul]
    rw [torusSolB_def, torusSolB_def, torusSolA_def, hzp1, hzm1, hdual, hν_eq, hneg_pull,
      show -(-2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
          Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I))) =
        2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
          Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I)) by ring]
    change (((-(K⁻¹) : ℝ) : ℍ) * ((qM ^ n : ℂ) : ℍ)) *
          ((sP : ℍ) * (zP : ℍ) * γP + (sM : ℍ) * (zM : ℍ) * γM) -
        (((-(K⁻¹) : ℝ) : ℍ) * ((qM ^ (n + 1) : ℂ) : ℍ)) *
          ((sP : ℍ) * ((zP * eB : ℂ) : ℍ) * γP + (sM : ℍ) * ((zM * eBn : ℂ) : ℍ) * γM) =
      (((-(sP * sM) / K ^ 2 : ℝ) : ℍ) *
        ((2 * (q : ℂ) * Complex.I * (Real.sin A2 : ℂ) *
            Complex.exp (-(((2 * n + 1 : ℤ) : ℂ) * (A2 : ℂ) * Complex.I)) : ℂ) : ℍ)) *
        (((qP ^ n : ℂ) : ℍ) * ((zP : ℍ) * γP + (zM : ℍ) * γM))
    have hpull : ∀ (s : ℝ) (v : ℂ) (g : ℍ), (s : ℍ) * (v : ℍ) * g = (v : ℍ) * ((s : ℍ) * g) :=
      fun s v g ↦ by rw [← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul, mul_comm (s : ℂ),
        Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, mul_assoc]
    rw [hpull sP zP γP, hpull sM zM γM, hpull sP (zP * eB) γP, hpull sM (zM * eBn) γM,
      ← Quaternion.coeComplex_coe (-(K⁻¹)), ← Quaternion.coeComplex_mul,
      ← Quaternion.coeComplex_mul, hdiff2, zpow_add₀ hqM_ne n 1, zpow_one,
      show ((-(K⁻¹) : ℝ) : ℂ) * qM ^ n - ((-(K⁻¹) : ℝ) : ℂ) * (qM ^ n * qM) * eB =
          ((-(K⁻¹) : ℝ) : ℂ) * qM ^ n * (1 - qM * eB) by ring,
      show ((-(K⁻¹) : ℝ) : ℂ) * qM ^ n - ((-(K⁻¹) : ℝ) : ℂ) * (qM ^ n * qM) * eBn =
          ((-(K⁻¹) : ℝ) : ℂ) * qM ^ n * (1 - qM * eBn) by ring,
      hcP, hcM, ← Quaternion.coeComplex_coe (-(sP * sM) / K ^ 2), ← Quaternion.coeComplex_mul,
      hdist]
    simp only [← mul_assoc, ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul]
    congr 1
    · congr 2; linear_combination -zP * hcomb
    · congr 2; linear_combination -zM * hcomb

private lemma discreteCircle_sub_isPure (p : ℝ) (M : ℕ) (m : ℤ) :
    (discreteCircle p M m - discreteCircle p M (m + 1)).IsPure :=
  (Quaternion.isPure_iff.2 (discreteCircle_re p M m)).sub
    (Quaternion.isPure_iff.2 (discreteCircle_re p M (m + 1)))

private lemma torusGamma_horiz_diff {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hcos1 : Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hp2 : p ^ 2 = torusP2 M N ρ₁ ρ₂ k₁ k₂) (hq2 : q ^ 2 = torusQ2 M N ρ₁ ρ₂ k₁ k₂)
    (hν0 : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) (cPlus cMinus : ℍ) (m : ℤ) :
    torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
        torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + 1) =
      (((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) /
          (2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N))) : ℝ) : ℍ)) *
        (discreteCircle p M m - discreteCircle p M (m + 1)) *
        torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m ∧
      torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
          torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + 1) =
        (((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) /
            (2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N))) : ℝ) : ℍ)) *
          (discreteCircle p M m - discreteCircle p M (m + 1)) *
          torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m := by
  set c : ℝ := (1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ * (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹
  set sP : ℝ := Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N))
  set sM : ℝ := Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N))
  set K : ℝ := 2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N))
  set df := discreteCircle p M m - discreteCircle p M (m + 1)
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hq)
    (sin_pi_div_pos hN).ne') hcos2
  have hν_m : nuRes (p ^ 2) M ρ₁ k₁ = torusNu M N ρ₁ ρ₂ k₁ k₂ := by
    rw [hp2]; exact torusNu_eq_nuRes_m hν0 (hp2 ▸ pow_ne_zero 2 hp)
  have hν_n : torusNu M N ρ₁ ρ₂ k₁ k₂ = -(sP * sM) / K ^ 2 := by
    rw [← torusNu_eq_neg_nuRes_n hν0 (hq2 ▸ pow_ne_zero 2 hq), ← hq2]
    exact nuRes_neg_sq_eq_sin_prod hq hN hρ₂ hcos2
  have hric := (isLinearizedRiccati_iff _ _ _ _ _).1
    (circleSolA_circleSolB_isLinearizedRiccati hp (pow_ne_zero 2 hp) hM hρ₁ hcos1 cPlus cMinus) m
  have hdual : curveDualForm (discreteCircle p M) (circlePol (p ^ 2) M) m = -df := by
    have hns : df.normSq = (circlePol (p ^ 2) M m)⁻¹ := by
      rw [discreteCircle_sub_normSq, circlePol_inv]
    have hns_ne : df.normSq ≠ 0 := mt Quaternion.normSq_eq_zero.mp
      (sub_ne_zero.mpr (discreteCircle_step_ne hp hM m))
    rw [curveDualForm_def, inv_eq_neg_div_normSq_of_pure (discreteCircle_sub_isPure p M m),
      smul_neg, smul_smul, ← hns, mul_inv_cancel₀ hns_ne, one_smul]
  have hb_diff : circleSolB p M ρ₁ k₁ cPlus cMinus m - circleSolB p M ρ₁ k₁ cPlus cMinus (m + 1) =
      ((torusNu M N ρ₁ ρ₂ k₁ k₂ : ℝ) : ℍ) * (df * circleSolA M ρ₁ k₁ cPlus cMinus m) := by
    rw [hric.2, hν_m, hdual, mul_neg, neg_mul, neg_neg, mul_assoc]
  have hKν : -(K * torusNu M N ρ₁ ρ₂ k₁ k₂) = sP * sM / K := by rw [hν_n]; field_simp [hK]
  have hneg : ((-(1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
      (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) = -(c : ℍ) := by
    rw [← Quaternion.coe_neg]; congr 1; simp only [c]; ring
  set a0 := circleSolA M ρ₁ k₁ cPlus cMinus m; set b0 := circleSolB p M ρ₁ k₁ cPlus cMinus m
  rw [torusGammaPlus_eq_circleSol, torusGammaPlus_eq_circleSol,
    torusGammaMinus_eq_circleSol, torusGammaMinus_eq_circleSol, hneg]
  have hlin : ∀ s : ℝ, (s : ℍ) * (a0 - circleSolA M ρ₁ k₁ cPlus cMinus (m + 1)) +
      (K : ℍ) * (b0 - circleSolB p M ρ₁ k₁ cPlus cMinus (m + 1)) =
      -(df * ((s : ℍ) * b0 + ((sP * sM / K : ℝ) : ℍ) * a0)) := fun s ↦ by
    rw [hric.1, hb_diff, mul_neg, real_mul_df_assoc s, ← mul_assoc (K : ℍ), ← Quaternion.coe_mul,
      real_mul_df_assoc (K * torusNu M N ρ₁ ρ₂ k₁ k₂), mul_add, ← hKν, Quaternion.coe_neg,
      neg_mul, mul_neg, neg_add, neg_neg]
  constructor
  · have hlhs : -(c : ℍ) * ((sM : ℍ) * a0 + (K : ℍ) * b0) -
        -(c : ℍ) * ((sM : ℍ) * circleSolA M ρ₁ k₁ cPlus cMinus (m + 1) +
          (K : ℍ) * circleSolB p M ρ₁ k₁ cPlus cMinus (m + 1)) =
        -(c : ℍ) * ((sM : ℍ) * (a0 - circleSolA M ρ₁ k₁ cPlus cMinus (m + 1)) +
          (K : ℍ) * (b0 - circleSolB p M ρ₁ k₁ cPlus cMinus (m + 1))) := by
      simp only [mul_add, mul_sub, neg_mul]; abel
    rw [hlhs, hlin sM, mul_neg, neg_mul, neg_neg, real_mul_df_assoc c]
    change df * ((c : ℍ) * ((sM : ℍ) * b0 + ((sP * sM / K : ℝ) : ℍ) * a0)) =
      ((sM / K : ℝ) : ℍ) * df * ((c : ℍ) * ((sP : ℍ) * a0 + (K : ℍ) * b0))
    rw [mul_assoc ((sM / K : ℝ) : ℍ), real_mul_df_assoc (sM / K)]
    congr 1; simp only [mul_add, ← mul_assoc, ← Quaternion.coe_mul]
    rw [add_comm]; congr 1
    · congr 2; ring
    · congr 2; field_simp [hK]
  · have hlhs : (c : ℍ) * ((sP : ℍ) * a0 + (K : ℍ) * b0) -
        (c : ℍ) * ((sP : ℍ) * circleSolA M ρ₁ k₁ cPlus cMinus (m + 1) +
          (K : ℍ) * circleSolB p M ρ₁ k₁ cPlus cMinus (m + 1)) =
        (c : ℍ) * ((sP : ℍ) * (a0 - circleSolA M ρ₁ k₁ cPlus cMinus (m + 1)) +
          (K : ℍ) * (b0 - circleSolB p M ρ₁ k₁ cPlus cMinus (m + 1))) := by
      simp only [mul_add, mul_sub]; abel
    rw [hlhs, hlin sP, mul_neg, real_mul_df_assoc c, ← mul_neg df]
    change df * -((c : ℍ) * ((sP : ℍ) * b0 + ((sP * sM / K : ℝ) : ℍ) * a0)) =
      ((sP / K : ℝ) : ℍ) * df * (-(c : ℍ) * ((sM : ℍ) * a0 + (K : ℍ) * b0))
    rw [mul_assoc ((sP / K : ℝ) : ℍ), real_mul_df_assoc (sP / K)]
    congr 1
    simp only [mul_add, neg_mul, mul_neg, neg_add, ← mul_assoc, ← Quaternion.coe_mul]
    rw [add_comm]; congr 1
    · congr 3; ring
    · congr 3; field_simp [hK]

private lemma discreteCircle_sub_comm_complex (p : ℝ) (M : ℕ) (m : ℤ) (z : ℂ) :
    (z : ℍ) * (discreteCircle p M m - discreteCircle p M (m + 1)) =
      (discreteCircle p M m - discreteCircle p M (m + 1)) * ((star z : ℂ) : ℍ) := by
  rw [discreteCircle_sub, ← mul_assoc, coeComplex_mul_quatJ, mul_assoc,
    ← Quaternion.coeComplex_mul, mul_comm (star z), Quaternion.coeComplex_mul, ← mul_assoc]

/-- For every fixed `n`, `(fun m ↦ torusSolA ... m n, fun m ↦ torusSolB ... m n)` solves the
horizontal linearized Riccati system along the `m`-curvature line of `homogeneousTorus p q M N`. -/
theorem torusSolA_torusSolB_horiz_riccati {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hcos1 : Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hp2 : p ^ 2 = torusP2 M N ρ₁ ρ₂ k₁ k₂) (hq2 : q ^ 2 = torusQ2 M N ρ₁ ρ₂ k₁ k₂)
    (hν0 : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) (cPlus cMinus : ℍ) (n : ℤ) :
    IsLinearizedRiccati (mCurvatureLine (homogeneousTorus p q M N) n) (torusMuH p M)
      (torusNu M N ρ₁ ρ₂ k₁ k₂)
      (fun m ↦ torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n)
      (fun m ↦ torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n) := by
  set A2 : ℝ := Real.pi / N; set B2 : ℝ := (k₂ : ℝ) * Real.pi / (ρ₂ * N)
  set R2 : ℝ := Real.cos A2 / Real.cos B2
  set sP : ℝ := Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N))
  set sM : ℝ := Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N))
  set K : ℝ := 2 * q * Real.sin A2 * Real.cos B2
  set qP : ℂ := Complex.exp (Real.pi * Complex.I / N) * (R2 : ℂ)
  set qM : ℂ := Complex.exp (-(Real.pi * Complex.I / N)) * (R2 : ℂ)
  set zP : ℂ := Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N))
  set zM : ℂ := Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N)))
  have hstar_qP : star (qP ^ n) = qM ^ n := by
    rw [star_zpow₀]; congr 1
    simp only [qP, qM, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm, ← Complex.star_def, show Real.pi * Complex.I / (N : ℂ) =
        ((Real.pi / N : ℝ) : ℂ) * Complex.I by push_cast; ring, exp_ofReal_mul_I_star]
    congr 2; push_cast; ring
  have hstar_qM : star (qM ^ n) = qP ^ n := by rw [← hstar_qP, star_star]
  have hstar_zP : star zP = zM := by
    simp only [zP, zM]
    rw [show k₂ * Real.pi * Complex.I * n / (ρ₂ * N) =
        (((k₂ : ℝ) * Real.pi * n / (ρ₂ * N) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_ofReal_mul_I_star]; congr 1; push_cast; ring
  have hstar_zM : star zM = zP := by rw [← hstar_zP, star_star]
  have hν_n : torusNu M N ρ₁ ρ₂ k₁ k₂ = -(sP * sM) / K ^ 2 := by
    rw [← torusNu_eq_neg_nuRes_n hν0 (hq2 ▸ pow_ne_zero 2 hq), ← hq2]
    exact nuRes_neg_sq_eq_sin_prod hq hN hρ₂ hcos2
  refine (isLinearizedRiccati_iff _ _ _ _ _).2 fun m ↦ ?_
  set df := discreteCircle p M m - discreteCircle p M (m + 1)
  have hdf_m : mCurvatureLine (homogeneousTorus p q M N) n m -
      mCurvatureLine (homogeneousTorus p q M N) n (m + 1) = df := by
    simpa [mCurvatureLine_apply] using homogeneousTorus_horiz_sub p q M N m n
  have hdual_m : curveDualForm (mCurvatureLine (homogeneousTorus p q M N) n) (torusMuH p M) m =
      -df := by
    have hns : df.normSq = (torusMuH p M m)⁻¹ := by rw [discreteCircle_sub_normSq, torusMuH_inv]
    have hns_ne : df.normSq ≠ 0 := mt Quaternion.normSq_eq_zero.mp
      (sub_ne_zero.mpr (discreteCircle_step_ne hp hM m))
    rw [curveDualForm_def, hdf_m, inv_eq_neg_div_normSq_of_pure (discreteCircle_sub_isPure p M m),
      smul_neg, smul_smul, ← hns, mul_inv_cancel₀ hns_ne, one_smul]
  obtain ⟨hdP, hdM⟩ := torusGamma_horiz_diff hp hq hM hN hρ₁ hρ₂ hcos1 hcos2 hp2 hq2 hν0
    cPlus cMinus m
  set γP := torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m
  set γM := torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m
  have hcomm : ∀ (z : ℂ) (r : ℝ) (g : ℍ),
      (z : ℍ) * ((r : ℍ) * df * g) = (r : ℍ) * (df * (((star z : ℂ) : ℍ) * g)) := fun z r g ↦ by
    rw [mul_assoc (r : ℍ), mul_coe_real_mid (z : ℍ), ← mul_assoc (z : ℍ),
      discreteCircle_sub_comm_complex p M m z, mul_assoc df]
  constructor
  · rw [hdf_m, torusSolA_def, torusSolA_def, torusSolB_def]
    have hdiff : ((qP ^ n : ℂ) : ℍ) * ((zP : ℍ) * γP + (zM : ℍ) * γM) -
        ((qP ^ n : ℂ) : ℍ) * ((zP : ℍ) * torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + 1) +
          (zM : ℍ) * torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + 1)) =
        (((qP ^ n * zP : ℂ) : ℍ) *
            (γP - torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + 1))) +
        (((qP ^ n * zM : ℂ) : ℍ) *
            (γM - torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + 1))) := by
      simp only [Quaternion.coeComplex_mul, mul_add, mul_sub, ← mul_assoc]; abel
    have hterm : ∀ (s : ℝ) (w : ℂ) (g : ℍ),
        ((s / K : ℝ) : ℍ) * (df * (((w * qM ^ n : ℂ) : ℍ) * g)) =
          df * (((K⁻¹ : ℝ) : ℍ) * ((qM ^ n : ℂ) : ℍ) * ((s : ℍ) * (w : ℍ) * g)) := fun s w g ↦ by
      rw [mul_comm w (qM ^ n), Quaternion.coeComplex_mul, real_mul_df_assoc (s / K),
        div_eq_mul_inv, mul_comm s K⁻¹, Quaternion.coe_mul]
      congr 1; simp only [mul_assoc, mul_coe_real_mid ((qM ^ n : ℂ) : ℍ)]
    rw [hdiff, hdP, hdM, hcomm, hcomm, star_mul, star_mul, hstar_qP, hstar_zP, hstar_zM,
      hterm sM zM γM, hterm sP zP γP, add_comm]
    change df * (((K⁻¹ : ℝ) : ℍ) * ((qM ^ n : ℂ) : ℍ) * ((sP : ℍ) * (zP : ℍ) * γP)) +
        df * (((K⁻¹ : ℝ) : ℍ) * ((qM ^ n : ℂ) : ℍ) * ((sM : ℍ) * (zM : ℍ) * γM)) =
      -(df * (((-(K⁻¹) : ℝ) : ℍ) * ((qM ^ n : ℂ) : ℍ) *
        ((sP : ℍ) * (zP : ℍ) * γP + (sM : ℍ) * (zM : ℍ) * γM)))
    simp only [Quaternion.coe_neg, mul_neg, neg_mul, mul_add, ← mul_assoc]; abel
  · rw [hdual_m, hν_n, torusSolB_def, torusSolB_def, torusSolA_def]
    have hdiff : ((-(K⁻¹) : ℝ) : ℍ) * ((qM ^ n : ℂ) : ℍ) *
          ((sP : ℍ) * (zP : ℍ) * γP + (sM : ℍ) * (zM : ℍ) * γM) -
        ((-(K⁻¹) : ℝ) : ℍ) * ((qM ^ n : ℂ) : ℍ) *
          ((sP : ℍ) * (zP : ℍ) * torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + 1) +
            (sM : ℍ) * (zM : ℍ) * torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + 1)) =
        ((-(K⁻¹ * sP) : ℝ) : ℍ) * (((qM ^ n * zP : ℂ) : ℍ) *
            (γP - torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + 1))) +
        ((-(K⁻¹ * sM) : ℝ) : ℍ) * (((qM ^ n * zM : ℂ) : ℍ) *
            (γM - torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + 1))) := by
      simp only [Quaternion.coe_neg, Quaternion.coe_mul, Quaternion.coeComplex_mul, mul_add,
        mul_sub, neg_mul, ← mul_assoc]
      have h1 : ∀ (s : ℝ) (z : ℂ), ((K⁻¹ : ℝ) : ℍ) * ((qM ^ n : ℂ) : ℍ) * (s : ℍ) * (z : ℍ) =
          ((K⁻¹ : ℝ) : ℍ) * (s : ℍ) * ((qM ^ n : ℂ) : ℍ) * (z : ℍ) := fun s z ↦ by
        rw [mul_assoc ((K⁻¹ : ℝ) : ℍ), mul_coe_real ((qM ^ n : ℂ) : ℍ) s,
          ← mul_assoc ((K⁻¹ : ℝ) : ℍ)]
      rw [h1 sP zP, h1 sM zM]; abel
    rw [hdiff, hdP, hdM, hcomm, hcomm, star_mul, star_mul, hstar_qM, hstar_zP, hstar_zM,
      mul_comm zM (qP ^ n), mul_comm zP (qP ^ n), Quaternion.coeComplex_mul,
      Quaternion.coeComplex_mul]
    have hc1 : (-(K⁻¹ * sP)) * (sM / K) = -(sP * sM) / K ^ 2 := by ring
    have hc2 : (-(K⁻¹ * sM)) * (sP / K) = -(sP * sM) / K ^ 2 := by ring
    rw [← mul_assoc ((-(K⁻¹ * sP) : ℝ) : ℍ), ← Quaternion.coe_mul, hc1,
      ← mul_assoc ((-(K⁻¹ * sM) : ℝ) : ℍ), ← Quaternion.coe_mul, hc2, add_comm]
    change ((-(sP * sM) / K ^ 2 : ℝ) : ℍ) * (df * (((qP ^ n : ℂ) : ℍ) * (zP : ℍ) * γP)) +
        ((-(sP * sM) / K ^ 2 : ℝ) : ℍ) * (df * (((qP ^ n : ℂ) : ℍ) * (zM : ℍ) * γM)) =
      -((((-(sP * sM) / K ^ 2 : ℝ) : ℍ) * -df) *
        (((qP ^ n : ℂ) : ℍ) * ((zP : ℍ) * γP + (zM : ℍ) * γM)))
    simp only [mul_neg, neg_mul, mul_add, mul_assoc]; abel

/-- Exact quotient formula `a_{m,n} b_{m,n}^{-1} = torusAbInv` (,
lines 1414–1420 of `CLO_discTori.tex`). -/
theorem torusSolA_mul_inv_torusSolB_eq {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N)
    (hcos1 : Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hsin2 : Real.sin (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (cPlus cMinus : ℍ) (m n : ℤ) :
    torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n *
        (torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n)⁻¹ =
      torusAbInv p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n := by
  rw [torusSolA_eq_tildeGamma, torusSolB_eq_tildeGamma, torusAbInv_def]
  set R1 : ℝ := Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M))
  set R2 : ℝ := Real.cos (Real.pi / N) / Real.cos (k₂ * Real.pi / (ρ₂ * N))
  set Em : ℂ := Complex.exp (-(Real.pi * Complex.I * m / M))
  set En : ℂ := Complex.exp (Real.pi * Complex.I * n / N)
  set Ca : ℝ := -(1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ * (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹
  set Cb : ℝ := (q * Real.sin (2 * Real.pi / N) * Real.sin (2 * k₂ * Real.pi / (ρ₂ * N)))⁻¹
  have hR1 : R1 ^ m ≠ 0 := zpow_ne_zero m (div_ne_zero (cos_pi_div_pos hM).ne' hcos1)
  have hR2 : R2 ^ n ≠ 0 := zpow_ne_zero n (div_ne_zero (cos_pi_div_pos hN).ne' hcos2)
  have hCaCb : Ca * Cb⁻¹ =
      -2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) := by
    have h2A : 2 * Real.pi / (N : ℝ) = 2 * (Real.pi / N) := by ring
    have h2B : 2 * (k₂ : ℝ) * Real.pi / ((ρ₂ : ℝ) * N) = 2 * (k₂ * Real.pi / (ρ₂ * N)) := by ring
    simp only [Ca, Cb, inv_inv, h2A, h2B, Real.sin_two_mul]
    set A := Real.pi / N; set B := (k₂ : ℝ) * Real.pi / (ρ₂ * N)
    have hcosN : Real.cos A ≠ 0 := (cos_pi_div_pos hN).ne'
    field_simp [hq, hcosN, hsin2]
  have hpow1 : (Complex.exp (-(Real.pi * Complex.I / M)) * (R1 : ℂ)) ^ m =
      Em * ((R1 ^ m : ℝ) : ℂ) := by
    rw [mul_zpow, ← Complex.exp_int_mul, Complex.ofReal_zpow]; congr 2; ring
  have hpow2p : (Complex.exp (Real.pi * Complex.I / N) * (R2 : ℂ)) ^ n =
      En * ((R2 ^ n : ℝ) : ℂ) := by
    rw [mul_zpow, ← Complex.exp_int_mul, Complex.ofReal_zpow]; congr 2; ring
  have hpow2m : (Complex.exp (-(Real.pi * Complex.I / N)) * (R2 : ℂ)) ^ n =
      En⁻¹ * ((R2 ^ n : ℝ) : ℂ) := by
    rw [mul_zpow, ← Complex.exp_int_mul, Complex.ofReal_zpow, show En⁻¹ =
        Complex.exp (-(Real.pi * Complex.I * n / N)) from (Complex.exp_neg _).symm]
    congr 2; ring
  have hEm_inv : ((Em⁻¹ : ℂ) : ℍ) = ((Complex.exp (Real.pi * Complex.I * m / M) : ℂ) : ℍ) := by
    congr 1; simp only [Em, ← Complex.exp_neg, neg_neg]
  rw [hpow1, hpow2p, hpow2m, Quaternion.coeComplex_mul, Quaternion.coeComplex_mul,
    Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, Quaternion.coeComplex_coe]
  simp only [mul_inv_rev, inv_coeComplex, inv_inv, hEm_inv, coe_real_inv]
  set X : ℍ := ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
      torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
    ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
      torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m
  set Y : ℍ := ((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
      ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
      torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
    ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
      ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
      torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m
  set Emp : ℍ := ((Complex.exp (Real.pi * Complex.I * m / M) : ℂ) : ℍ)
  have hL : (Ca : ℍ) * ((Em : ℍ) * ((R1 ^ m : ℝ) : ℍ)) * ((En : ℍ) * ((R2 ^ n : ℝ) : ℍ)) =
      ((Ca * R1 ^ m * R2 ^ n : ℝ) : ℍ) * (Em : ℍ) * (En : ℍ) := by
    simp only [← mul_assoc, ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul]
    congr 1; simp only [Complex.ofReal_mul]; ring
  have hR : (((((R2 ^ n)⁻¹ : ℝ) : ℍ) * (En : ℍ)) *
        ((((R1 ^ m)⁻¹ : ℝ) : ℍ) * Emp * ((Cb⁻¹ : ℝ) : ℍ))) =
      (((R2 ^ n)⁻¹ * (R1 ^ m)⁻¹ * Cb⁻¹ : ℝ) : ℍ) * (Emp * (En : ℍ)) := by
    simp only [Emp, ← mul_assoc, ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul]
    congr 1; simp only [Complex.ofReal_mul]; ring
  have hscalar : (Ca * R1 ^ m * R2 ^ n) * ((R2 ^ n)⁻¹ * (R1 ^ m)⁻¹ * Cb⁻¹) = Ca * Cb⁻¹ := by
    field_simp [hR1, hR2]
  rw [hL, hR]
  have hpull_all : ∀ (r1 r2 : ℝ) (a b c d e : ℍ),
      ((r1 : ℍ) * a * b * c) * (d⁻¹ * ((r2 : ℍ) * e)) =
        ((r1 * r2 : ℝ) : ℍ) * (a * b * c * d⁻¹ * e) := fun r1 r2 a b c d e ↦ by
    simp only [mul_assoc]
    rw [mul_coe_real_mid d⁻¹, mul_coe_real_mid c, mul_coe_real_mid b, mul_coe_real_mid a,
      ← mul_assoc (r1 : ℍ), ← Quaternion.coe_mul]
  rw [hpull_all (Ca * R1 ^ m * R2 ^ n) ((R2 ^ n)⁻¹ * (R1 ^ m)⁻¹ * Cb⁻¹) Em En X Y (Emp * En),
    hscalar, hCaCb]
  simp only [← mul_assoc]

/-- Direct Riccati-quotient representation `f_{m,n} + a_{m,n} b_{m,n}^{-1} = torusDarboux`. -/
theorem torusDarboux_eq_add_mul_inv {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N)
    (hcos1 : Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hsin2 : Real.sin (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (cPlus cMinus : ℍ) (m n : ℤ) :
    homogeneousTorus p q M N (m, n) +
        torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n *
          (torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n)⁻¹ =
      torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m, n) := by
  rw [torusDarboux_def, torusSolA_mul_inv_torusSolB_eq hq hM hN hcos1 hsin2 hcos2]

/-- Whenever `(torusSolA, torusSolB)` is nowhere vanishing, the explicit closed-form surface
`torusDarboux` is a Darboux transform of `homogeneousTorus p q M N` with spectral parameter
`torusNu M N ρ₁ ρ₂ k₁ k₂` (lines 1414–1435 of `CLO_discTori.tex`). -/
theorem torusDarboux_isDarbouxTransform {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hcos1 : Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hsin2 : Real.sin (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hp2 : p ^ 2 = torusP2 M N ρ₁ ρ₂ k₁ k₂) (hq2 : q ^ 2 = torusQ2 M N ρ₁ ρ₂ k₁ k₂)
    (hν0 : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) {cPlus cMinus : ℍ}
    (ha : ∀ m n, torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n ≠ 0)
    (hb : ∀ m n, torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n ≠ 0) :
    IsDarbouxTransform (homogeneousTorus p q M N)
      (torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus)
      (torusMuH p M) (torusMuV q N) (torusNu M N ρ₁ ρ₂ k₁ k₂) := by
  have hf := homogeneousTorus_isDiscreteIsothermic hp hq hM hN
  have hνh := torusNu_ne_torusMuH hp hM hcos1 hp2 hν0
  have hνv := torusNu_ne_torusMuV hq hN hcos2 hq2 hν0
  have hhoriz : ∀ n, IsCurveDarbouxPair (mCurvatureLine (homogeneousTorus p q M N) n)
      (mCurvatureLine (torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus) n)
      (torusMuH p M) (torusNu M N ρ₁ ρ₂ k₁ k₂) := fun n ↦ by
    have hcurve := isLinearizedRiccati_darboux (mCurvatureLine_isPolarisedCurve hf n)
      (torusSolA_torusSolB_horiz_riccati hp hq hM hN hρ₁ hρ₂ hcos1 hcos2 hp2 hq2 hν0 cPlus cMinus n)
      hν0 hνh (fun m ↦ ha m n) (fun m ↦ hb m n)
    have hfun : (fun m ↦ mCurvatureLine (homogeneousTorus p q M N) n m +
        torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n *
          (torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n)⁻¹) =
        mCurvatureLine (torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus) n :=
      funext fun m ↦ by
        rw [mCurvatureLine_apply, mCurvatureLine_apply]
        exact torusDarboux_eq_add_mul_inv hq hM hN hcos1 hsin2 hcos2 cPlus cMinus m n
    rwa [hfun] at hcurve
  have hvert : ∀ m, IsCurveDarbouxPair (nCurvatureLine (homogeneousTorus p q M N) m)
      (nCurvatureLine (torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus) m)
      (torusMuV q N) (torusNu M N ρ₁ ρ₂ k₁ k₂) := fun m ↦ by
    have hcurve := isLinearizedRiccati_darboux (nCurvatureLine_isPolarisedCurve hf m)
      (torusSolA_torusSolB_vert_riccati hq hN hρ₂ hcos2 hq2 hν0 cPlus cMinus m)
      hν0 hνv (fun n ↦ ha m n) (fun n ↦ hb m n)
    have hfun : (fun n ↦ nCurvatureLine (homogeneousTorus p q M N) m n +
        torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n *
          (torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n)⁻¹) =
        nCurvatureLine (torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus) m :=
      funext fun n ↦ by
        rw [nCurvatureLine_apply, nCurvatureLine_apply]
        exact torusDarboux_eq_add_mul_inv hq hM hN hcos1 hsin2 hcos2 cPlus cMinus m n
    rwa [hfun] at hcurve
  refine (isDarbouxTransform_iff _ _ _ _ _).2 ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    simpa [mCurvatureLine_apply] using ((isCurveDarbouxPair_iff _ _ _ _).1 (hhoriz n)).1 m
  · intro m n
    simpa [mCurvatureLine_apply] using ((isCurveDarbouxPair_iff _ _ _ _).1 (hhoriz n)).2.1 m
  · intro m n
    simpa [nCurvatureLine_apply] using ((isCurveDarbouxPair_iff _ _ _ _).1 (hvert m)).2.1 n
  · intro m n
    simpa [mCurvatureLine_apply] using ((isCurveDarbouxPair_iff _ _ _ _).1 (hhoriz n)).2.2 m
  · intro m n
    simpa [nCurvatureLine_apply] using ((isCurveDarbouxPair_iff _ _ _ _).1 (hvert m)).2.2 n

private lemma torusTildeGamma_shift_m {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} (hM : M ≠ 0) (hρ₁ : ρ₁ ≠ 0)
    (k₁ k₂ : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + (ρ₁ * M : ℕ)) =
        (((-1 : ℝ) ^ k₁ : ℝ) : ℍ) * torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m ∧
      torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + (ρ₁ * M : ℕ)) =
        (((-1 : ℝ) ^ k₁ : ℝ) : ℍ) * torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m := by
  obtain ⟨h1, h2⟩ := exp_shift_div_mul hM hρ₁ k₁ m
  have hα : circleAlpha M ρ₁ k₁ cPlus cMinus (m + (ρ₁ * M : ℕ)) =
      (((-1 : ℝ) ^ k₁ : ℝ) : ℍ) * circleAlpha M ρ₁ k₁ cPlus cMinus m := by
    rw [circleAlpha_def, circleAlpha_def, h1, h2, Quaternion.coeComplex_mul,
      Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, mul_add]; simp only [mul_assoc]
  have hβ : circleBeta M ρ₁ k₁ cPlus cMinus (m + (ρ₁ * M : ℕ)) =
      (((-1 : ℝ) ^ k₁ : ℝ) : ℍ) * circleBeta M ρ₁ k₁ cPlus cMinus m := by
    rw [circleBeta_def, circleBeta_def, h1, h2, Quaternion.coeComplex_mul,
      Quaternion.coeComplex_mul, Quaternion.coeComplex_coe]; simp only [mul_assoc]
    rw [mul_coe_real_mid (Real.sin _ : ℍ) _ ((-1 : ℝ) ^ k₁),
      mul_coe_real_mid (Real.sin _ : ℍ) _ ((-1 : ℝ) ^ k₁), ← mul_add, mul_coe_real_mid quatJ]
  constructor
  · rw [torusTildeGammaPlus_def, torusTildeGammaPlus_def, hα, hβ,
      mul_coe_real_mid _ _ ((-1 : ℝ) ^ k₁), mul_coe_real_mid _ _ ((-1 : ℝ) ^ k₁), ← mul_add]
  · rw [torusTildeGammaMinus_def, torusTildeGammaMinus_def, hα, hβ,
      mul_coe_real_mid _ _ ((-1 : ℝ) ^ k₁), mul_coe_real_mid _ _ ((-1 : ℝ) ^ k₁), ← mul_add]

/-- Exact `(\rho_1 M, \rho_2 N)`-double periodicity of the closed-form parametrisation
`torusDarboux`. -/
theorem torusDarboux_doubly_periodic (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) :
    (∀ m n, torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m + (ρ₁ * M : ℕ), n) =
        torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m, n)) ∧
      (∀ m n, torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m, n + (ρ₂ * N : ℕ)) =
        torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus (m, n)) := by
  constructor
  · intro m n
    by_cases hρM : ρ₁ * M = 0
    · simp [hρM]
    · have hM := right_ne_zero_of_mul hρM; have hρ₁ := left_ne_zero_of_mul hρM
      obtain ⟨hEm, hEp⟩ := exp_shift_div (ρ := ρ₁) hM m
      obtain ⟨hgP, hgM⟩ := torusTildeGamma_shift_m (p := p) (q := q) (N := N) (ρ₂ := ρ₂)
        hM hρ₁ k₁ k₂ cPlus cMinus m
      set sρ : ℍ := (((-1 : ℝ) ^ ρ₁ : ℝ) : ℍ); set sk : ℍ := (((-1 : ℝ) ^ k₁ : ℝ) : ℍ)
      have hsk_inv : sk⁻¹ = sk := by rw [coe_real_inv, ← inv_zpow, inv_neg, inv_one]
      rw [torusDarboux_def, torusDarboux_def]; dsimp only
      rw [homogeneousTorus_periodic_m, torusAbInv_def, torusAbInv_def, hEm, hEp, hgP, hgM]
      simp only [Quaternion.coeComplex_mul, Quaternion.coeComplex_coe]
      congr 1
      set X : ℍ := ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
          torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
        ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
          torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m
      set Y : ℍ := ((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
          ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
          torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
        ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
          ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
          torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m
      have hX : ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
            (sk * torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m) -
          ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
            (sk * torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m) = sk * X := by
        rw [mul_coe_real_mid _ _ ((-1 : ℝ) ^ k₁), mul_coe_real_mid _ _ ((-1 : ℝ) ^ k₁), ← mul_sub]
      have hY : (((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
            (sk * torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m) -
          ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
            (sk * torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m))⁻¹ = Y⁻¹ * sk := by
        rw [mul_coe_real_mid _ _ ((-1 : ℝ) ^ k₁), mul_coe_real_mid _ _ ((-1 : ℝ) ^ k₁), ← mul_sub,
          mul_inv_rev, hsk_inv]
      rw [hX, hY]
      set Em0 : ℍ := ((Complex.exp (-(Real.pi * Complex.I * m / M)) : ℂ) : ℍ)
      set En0 : ℍ := ((Complex.exp (Real.pi * Complex.I * n / N) : ℂ) : ℍ)
      simp only [mul_assoc]
      rw [mul_coe_real_mid Y⁻¹, mul_coe_real_mid X, ← mul_assoc sk sk, neg_one_zpow_mul_self,
        one_mul, mul_coe_real_mid Y⁻¹, mul_coe_real_mid X, mul_coe_real_mid En0,
        mul_coe_real_mid Em0, ← mul_assoc sρ sρ, neg_one_pow_mul_self, one_mul]
  · intro m n
    by_cases hρN : ρ₂ * N = 0
    · simp [hρN]
    · have hN := right_ne_zero_of_mul hρN; have hρ₂ := left_ne_zero_of_mul hρN
      obtain ⟨_, hEn⟩ := exp_shift_div (ρ := ρ₂) hN n
      obtain ⟨hBn, hBp⟩ := exp_shift_div_mul hN hρ₂ k₂ n
      set sρ : ℍ := (((-1 : ℝ) ^ ρ₂ : ℝ) : ℍ); set sk : ℍ := (((-1 : ℝ) ^ k₂ : ℝ) : ℍ)
      have hsk_inv : sk⁻¹ = sk := by rw [coe_real_inv, ← inv_zpow, inv_neg, inv_one]
      rw [torusDarboux_def, torusDarboux_def]; dsimp only
      rw [homogeneousTorus_periodic_n, torusAbInv_def, torusAbInv_def, hEn, hBp, hBn]
      simp only [Quaternion.coeComplex_mul, Quaternion.coeComplex_coe]
      congr 1
      set X : ℍ := ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
          torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
        ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
          torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m
      set Y : ℍ := ((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
          ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
          torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
        ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
          ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
          torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m
      have hX : sk * ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
            torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
          sk * ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
            torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m = sk * X := by
        simp only [X, mul_sub, mul_assoc]
      have hY : (((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            (sk * ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ)) *
            torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
          ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            (sk * ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ)) *
            torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m)⁻¹ = Y⁻¹ * sk := by
        have hYeq : ((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
              (sk * ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ)) *
              torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
            ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
              (sk * ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ)) *
              torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m = sk * Y := by
          simp only [Y, mul_sub, mul_assoc]
          rw [mul_coe_real_mid (Real.sin _ : ℍ) _ ((-1 : ℝ) ^ k₂),
            mul_coe_real_mid (Real.sin _ : ℍ) _ ((-1 : ℝ) ^ k₂)]
        rw [hYeq, mul_inv_rev, hsk_inv]
      rw [hX, hY]
      set Ep0 : ℍ := ((Complex.exp (Real.pi * Complex.I * m / M) : ℂ) : ℍ)
      set En0 : ℍ := ((Complex.exp (Real.pi * Complex.I * n / N) : ℂ) : ℍ)
      simp only [mul_assoc]
      rw [mul_coe_real_mid Y⁻¹, mul_coe_real_mid X, ← mul_assoc sk sk, neg_one_zpow_mul_self,
        one_mul, mul_coe_real_mid Ep0, mul_coe_real_mid Y⁻¹, mul_coe_real_mid X,
        mul_coe_real_mid En0, ← mul_assoc sρ sρ, neg_one_pow_mul_self, one_mul]

/-- `S³`-preservation for the closed-form parametrisation `torusDarboux` (line 1435 of
`CLO_discTori.tex`, ). -/
theorem torusDarboux_mem_sphere {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hcos1 : Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hsin2 : Real.sin (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hp2 : p ^ 2 = torusP2 M N ρ₁ ρ₂ k₁ k₂) (hq2 : q ^ 2 = torusQ2 M N ρ₁ ρ₂ k₁ k₂)
    (hν0 : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) {cPlus cMinus : ℍ}
    (ha : ∀ m n, torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n ≠ 0)
    (hb : ∀ m n, torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n ≠ 0)
    (h0 : ∃ v₀ : ℤ × ℤ, torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus v₀ ∈ sphere (0 : ℍ) 1) :
    ∀ v : ℤ × ℤ, torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus v ∈ sphere (0 : ℍ) 1 :=
  homogeneousTorus_darboux_sphere hp hq hM hN hcos1 hcos2 hp2 hq2 hν0
    (torusDarboux_isDarbouxTransform hp hq hM hN hρ₁ hρ₂ hcos1 hsin2 hcos2 hp2 hq2 hν0 ha hb) h0

/-- The closed-form Darboux transform `torusDarboux` is a discrete isothermic surface with the
same cross-ratio factorising functions `(torusMuH p M, torusMuV q N)` (lines 1430–1435 of
`CLO_discTori.tex`). -/
theorem torusDarboux_isDiscreteIsothermic {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hcos1 : Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hsin2 : Real.sin (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hp2 : p ^ 2 = torusP2 M N ρ₁ ρ₂ k₁ k₂) (hq2 : q ^ 2 = torusQ2 M N ρ₁ ρ₂ k₁ k₂)
    (hν0 : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) {cPlus cMinus : ℍ}
    (ha : ∀ m n, torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n ≠ 0)
    (hb : ∀ m n, torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n ≠ 0) :
    IsDiscreteIsothermic (torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus)
      (torusMuH p M) (torusMuV q N) :=
  homogeneousTorus_darboux_isDiscreteIsothermic hp hq hM hN hν0
    (torusDarboux_isDarbouxTransform hp hq hM hN hρ₁ hρ₂ hcos1 hsin2 hcos2 hp2 hq2 hν0 ha hb)

/-- Intended-domain witness on `(M, N, ρ₁, ρ₂, k₁, k₂) = (5, 5, 3, 2, 2, 3)` with
`p = √(torusP2 ...)`, `q = √(torusQ2 ...)`, and `c⁺ = c⁻ = 1`: `homogeneousTorus p q 5 5` is a
discrete isothermic surface in `S³`, and `torusDarboux p q 5 5 3 2 2 3 1 1` is a genuine
everywhere-finite `(15, 10)`-periodic discrete isothermic Darboux transform lying entirely in
`S³`. -/
theorem torusDarboux_example_5_5_3_2_2_3 :
    let p := Real.sqrt (torusP2 5 5 3 2 2 3)
    let q := Real.sqrt (torusQ2 5 5 3 2 2 3)
    (∀ v, homogeneousTorus p q 5 5 v ∈ sphere (0 : ℍ) 1) ∧
      IsDiscreteIsothermic (homogeneousTorus p q 5 5) (torusMuH p 5) (torusMuV q 5) ∧
      IsDarbouxTransform (homogeneousTorus p q 5 5) (torusDarboux p q 5 5 3 2 2 3 1 1)
        (torusMuH p 5) (torusMuV q 5) (torusNu 5 5 3 2 2 3) ∧
      IsDiscreteIsothermic (torusDarboux p q 5 5 3 2 2 3 1 1) (torusMuH p 5) (torusMuV q 5) ∧
      ((∀ m n, torusDarboux p q 5 5 3 2 2 3 1 1 (m + (3 * 5 : ℕ), n) =
          torusDarboux p q 5 5 3 2 2 3 1 1 (m, n)) ∧
        (∀ m n, torusDarboux p q 5 5 3 2 2 3 1 1 (m, n + (2 * 5 : ℕ)) =
          torusDarboux p q 5 5 3 2 2 3 1 1 (m, n))) ∧
      (∀ v, torusDarboux p q 5 5 3 2 2 3 1 1 v ∈ sphere (0 : ℍ) 1) := by
  intro p q
  obtain ⟨hp2_pos, hq2_pos, hν_pos⟩ :=
    torusP2_pos_and_torusQ2_pos_of_lt_gt (M := 5) (N := 5) (ρ₁ := 3) (ρ₂ := 2) (k₁ := 2) (k₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hp2 : p ^ 2 = torusP2 5 5 3 2 2 3 := Real.sq_sqrt hp2_pos.le
  have hq2 : q ^ 2 = torusQ2 5 5 3 2 2 3 := Real.sq_sqrt hq2_pos.le
  have hp_pos : 0 < p := Real.sqrt_pos.mpr hp2_pos
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hq2_pos
  have hpq : p ^ 2 + q ^ 2 = 1 := by rw [hp2, hq2]; exact torusP2_add_torusQ2 hν_pos.ne'
  have hcos1_pos : 0 < Real.cos (((2 : ℤ) : ℝ) * Real.pi / ((3 : ℕ) * (5 : ℕ))) := by
    rw [show ((2 : ℤ) : ℝ) * Real.pi / ((3 : ℕ) * (5 : ℕ)) = 2 * Real.pi / 15 by push_cast; ring]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin2_pos : 0 < Real.sin (((3 : ℤ) : ℝ) * Real.pi / ((2 : ℕ) * (5 : ℕ))) := by
    rw [show ((3 : ℤ) : ℝ) * Real.pi / ((2 : ℕ) * (5 : ℕ)) = 3 * Real.pi / 10 by push_cast; ring]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos2_pos : 0 < Real.cos (((3 : ℤ) : ℝ) * Real.pi / ((2 : ℕ) * (5 : ℕ))) := by
    rw [show ((3 : ℤ) : ℝ) * Real.pi / ((2 : ℕ) * (5 : ℕ)) = 3 * Real.pi / 10 by push_cast; ring]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_ne : ∀ m : ℤ, Real.cos (2 * Real.pi * m / 15) ≠ 0 := fun m h0 ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (by rw [Real.sin_add_pi_div_two]; exact h0)
    have hmul : (4 : ℝ) * (m : ℝ) + 15 = 30 * (k : ℝ) := by
      have := congrArg (· * (30 / Real.pi)) hk; field_simp [Real.pi_ne_zero] at this; linarith
    have hint : (4 : ℤ) * m + 15 = 30 * k := by exact_mod_cast hmul
    omega
  have hs2P : Real.sin ((((2 : ℕ) : ℝ) + (3 : ℤ)) * Real.pi / ((2 : ℕ) * (5 : ℕ))) = 1 := by
    rw [show ((((2 : ℕ) : ℝ) + (3 : ℤ)) * Real.pi / ((2 : ℕ) * (5 : ℕ))) = Real.pi / 2 by
      push_cast; ring, Real.sin_pi_div_two]
  have hs2M_lt :
      |Real.sin ((((2 : ℕ) : ℝ) - (3 : ℤ)) * Real.pi / ((2 : ℕ) * (5 : ℕ)))| < 1 := by
    rw [show ((((2 : ℕ) : ℝ) - (3 : ℤ)) * Real.pi / ((2 : ℕ) * (5 : ℕ))) = -(Real.pi / 10) by
      push_cast; ring, Real.sin_neg, abs_neg,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])),
      ← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])
  have hα_eq : ∀ m : ℤ, circleAlpha 5 3 2 1 1 m =
      ((2 * Real.cos (2 * Real.pi * m / 15) : ℝ) : ℍ) := fun m ↦ by
    rw [circleAlpha_def, mul_one, mul_one, ← Quaternion.coeComplex_add, ← Quaternion.coeComplex_coe]
    congr 1; set θ : ℝ := 2 * Real.pi * m / 15
    rw [show -((2 : ℤ) * Real.pi * Complex.I * m / ((3 : ℕ) * (5 : ℕ))) = ((-θ : ℝ) : ℂ) * Complex.I
        by simp only [θ]; push_cast; ring,
      show (2 : ℤ) * Real.pi * Complex.I * m / ((3 : ℕ) * (5 : ℕ)) = (θ : ℂ) * Complex.I
        by simp only [θ]; push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hβ_eq : ∀ m : ℤ, ∃ w : ℂ, w ≠ 0 ∧ circleBeta 5 3 2 1 1 m = quatJ * (w : ℍ) := fun m ↦ by
    set s1P : ℝ := Real.sin ((((3 : ℕ) : ℝ) + (2 : ℤ)) * Real.pi / ((3 : ℕ) * (5 : ℕ)))
    set s1M : ℝ := Real.sin ((((3 : ℕ) : ℝ) - (2 : ℤ)) * Real.pi / ((3 : ℕ) * (5 : ℕ)))
    set θ : ℝ := 2 * Real.pi * m / 15
    set w : ℂ := (s1P : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) +
      (s1M : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hw_re : w.re = 2 * Real.sin (Real.pi / (5 : ℕ)) *
        Real.cos (((2 : ℤ) : ℝ) * Real.pi / ((3 : ℕ) * (5 : ℕ))) * Real.cos θ := by
      have hs1_sum : s1P + s1M = 2 * Real.sin (Real.pi / (5 : ℕ)) *
          Real.cos (((2 : ℤ) : ℝ) * Real.pi / ((3 : ℕ) * (5 : ℕ))) := by
        simp only [s1P, s1M, add_angle_eq (by decide : 0 < 3), sub_angle_eq (by decide : 0 < 3),
          Real.sin_add, Real.sin_sub]; ring
      have hre1 : ((s1P : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re =
          s1P * Real.cos θ := by
        rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          ← Complex.ofReal_cos, Complex.ofReal_re, ← Complex.ofReal_sin]
        simp
      have hre2 : ((s1M : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = s1M * Real.cos θ := by
        rw [Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          ← Complex.ofReal_cos, Complex.ofReal_re, ← Complex.ofReal_sin]
        simp
      rw [Complex.add_re, hre1, hre2, ← add_mul, hs1_sum]
    refine ⟨w, fun h0 ↦ ?_, ?_⟩
    · have hre0 : w.re = 0 := by rw [h0]; rfl
      rw [hw_re] at hre0
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (sin_pi_div_pos (by decide : 2 < 5)).ne') hcos1_pos.ne') (hcos_ne m) hre0
    · rw [circleBeta_def, mul_one, mul_one]; congr 1
      simp only [w, Quaternion.coeComplex_add, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe]
      congr 2 <;> (congr 2; simp only [θ]; push_cast; ring)
  set C : ℝ := q / p * Real.sin (Real.pi / (5 : ℕ)) *
    Real.cos (((3 : ℤ) : ℝ) * Real.pi / ((2 : ℕ) * (5 : ℕ))) *
    (Real.sin (Real.pi / (5 : ℕ)))⁻¹ *
    (Real.cos (((2 : ℤ) : ℝ) * Real.pi / ((3 : ℕ) * (5 : ℕ))))⁻¹
  have hC_ne : C ≠ 0 := by
    have hsin5 : Real.sin (Real.pi / (5 : ℕ)) ≠ 0 := (sin_pi_div_pos (by decide)).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hq_pos.ne' hp_pos.ne')
      hsin5) hcos2_pos.ne') (inv_ne_zero hsin5)) (inv_ne_zero hcos1_pos.ne')
  have hnorm_sub : ∀ (a b : ℝ) (z1 z2 : ℂ), ‖z1‖ = 1 → ‖z2‖ = 1 → |b| < |a| →
      z1 * (a : ℂ) - z2 * (b : ℂ) ≠ 0 := fun a b z1 z2 hz1 hz2 hlt h0 ↦ by
    have hn := congrArg (‖·‖) (sub_eq_zero.mp h0)
    simp only [norm_mul, hz1, hz2, one_mul, Complex.norm_real, Real.norm_eq_abs] at hn; linarith
  have hq1_ne : ∀ m : ℤ, (Complex.exp (-(Real.pi * Complex.I / (5 : ℕ))) *
      ((Real.cos (Real.pi / (5 : ℕ)) /
        Real.cos (((2 : ℤ) : ℝ) * Real.pi / ((3 : ℕ) * (5 : ℕ))) : ℝ) : ℂ)) ^ m ≠ 0 := fun m ↦
    zpow_ne_zero m (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (cos_pi_div_pos (by decide)).ne' hcos1_pos.ne')))
  have hq2p_ne : ∀ n : ℤ, (Complex.exp (Real.pi * Complex.I / (5 : ℕ)) *
      ((Real.cos (Real.pi / (5 : ℕ)) /
        Real.cos (((3 : ℤ) : ℝ) * Real.pi / ((2 : ℕ) * (5 : ℕ))) : ℝ) : ℂ)) ^ n ≠ 0 := fun n ↦
    zpow_ne_zero n (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (cos_pi_div_pos (by decide)).ne' hcos2_pos.ne')))
  have hq2m_ne : ∀ n : ℤ, (Complex.exp (-(Real.pi * Complex.I / (5 : ℕ))) *
      ((Real.cos (Real.pi / (5 : ℕ)) /
        Real.cos (((3 : ℤ) : ℝ) * Real.pi / ((2 : ℕ) * (5 : ℕ))) : ℝ) : ℂ)) ^ n ≠ 0 := fun n ↦
    zpow_ne_zero n (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (cos_pi_div_pos (by decide)).ne' hcos2_pos.ne')))
  have hePM_norm : ∀ n : ℤ,
      ‖Complex.exp ((3 : ℤ) * Real.pi * Complex.I * n / ((2 : ℕ) * (5 : ℕ)))‖ = 1 ∧
      ‖Complex.exp (-((3 : ℤ) * Real.pi * Complex.I * n / ((2 : ℕ) * (5 : ℕ))))‖ = 1 := fun n ↦
    ⟨by
      rw [show (3 : ℤ) * Real.pi * Complex.I * n / ((2 : ℕ) * (5 : ℕ)) =
          ((3 * Real.pi * n / 10 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _,
     by
      rw [show -((3 : ℤ) * Real.pi * Complex.I * n / ((2 : ℕ) * (5 : ℕ))) =
          ((-(3 * Real.pi * n / 10) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _⟩
  have hstar_ofReal : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r ↦ by
    rw [Complex.star_def, Complex.conj_ofReal]
  have ha : ∀ m n, torusSolA p q 5 5 3 2 2 3 1 1 m n ≠ 0 := fun m n ↦ by
    rw [torusSolA_eq_tildeGamma]
    have hc1 : (-(1 / 2 : ℝ) * (Real.cos (Real.pi / (5 : ℕ)))⁻¹ *
        (Real.sin (((3 : ℤ) : ℝ) * Real.pi / ((2 : ℕ) * (5 : ℕ))))⁻¹ : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero (cos_pi_div_pos (by decide)).ne'))
        (inv_ne_zero hsin2_pos.ne')
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mt Quaternion.coe_inj.mp hc1)
      (mt coeComplex_eq_zero_iff.mp (hq1_ne m))) (mt coeComplex_eq_zero_iff.mp (hq2p_ne n)))
      fun hX0 ↦ ?_
    obtain ⟨w, _, hw⟩ := hβ_eq m
    set eP : ℂ := Complex.exp ((3 : ℤ) * Real.pi * Complex.I * n / ((2 : ℕ) * (5 : ℕ)))
    set eM : ℂ := Complex.exp (-((3 : ℤ) * Real.pi * Complex.I * n / ((2 : ℕ) * (5 : ℕ))))
    set s2M : ℝ := Real.sin ((((2 : ℕ) : ℝ) - (3 : ℤ)) * Real.pi / ((2 : ℕ) * (5 : ℕ)))
    have hdecomp : ((eP : ℂ) : ℍ) * torusTildeGammaPlus p q 5 5 3 2 2 3 1 1 m -
        ((eM : ℂ) : ℍ) * torusTildeGammaMinus p q 5 5 3 2 2 3 1 1 m =
        (((eP * (s2M : ℂ) - eM * ((1 : ℝ) : ℂ)) *
            ((2 * Real.cos (2 * Real.pi * m / 15) : ℝ) : ℂ) : ℂ) : ℍ) +
          quatJ * (((star eP - star eM) * ((C : ℂ) * w) : ℂ) : ℍ) := by
      rw [torusTildeGammaPlus_def, torusTildeGammaMinus_def, hα_eq, hw, hs2P]
      change ((eP : ℂ) : ℍ) * (((s2M : ℝ) : ℍ) * ((2 * Real.cos (2 * Real.pi * m / 15) : ℝ) : ℍ) +
            (C : ℍ) * (quatJ * (w : ℍ))) -
          ((eM : ℂ) : ℍ) * (((1 : ℝ) : ℍ) * ((2 * Real.cos (2 * Real.pi * m / 15) : ℝ) : ℍ) +
            (C : ℍ) * (quatJ * (w : ℍ))) = _
      simp only [mul_add, ← mul_assoc, ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul,
        coeComplex_mul_quatJ]
      simp only [mul_assoc, ← Quaternion.coeComplex_mul]
      have h1 : ∀ a b c d : ℍ, (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ ↦ by abel
      rw [h1, ← coeComplex_sub, ← mul_sub, ← coeComplex_sub]
      congr 1; · congr 1; ring
      · congr 2; simp only [hstar_ofReal C]; ring
    have h1 := (mul_eq_zero.mp (quat_complex_j_eq_zero (hdecomp ▸ hX0)).1).resolve_right
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (hcos_ne m)))
    exact hnorm_sub 1 s2M eM eP (hePM_norm n).2 (hePM_norm n).1 (by simpa using hs2M_lt)
      (by linear_combination -h1)
  have hb : ∀ m n, torusSolB p q 5 5 3 2 2 3 1 1 m n ≠ 0 := fun m n ↦ by
    rw [torusSolB_eq_tildeGamma]
    have hc1 : (q * Real.sin (2 * Real.pi / (5 : ℕ)) *
        Real.sin (2 * (3 : ℤ) * Real.pi / ((2 : ℕ) * (5 : ℕ))))⁻¹ ≠ 0 := by
      refine inv_ne_zero (mul_ne_zero (mul_ne_zero hq_pos.ne' ?_) ?_)
      · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by push_cast; linarith [Real.pi_pos])).ne'
      · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by push_cast; linarith [Real.pi_pos])).ne'
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mt Quaternion.coe_inj.mp hc1)
      (mt coeComplex_eq_zero_iff.mp (hq1_ne m))) (mt coeComplex_eq_zero_iff.mp (hq2m_ne n)))
      fun hY0 ↦ ?_
    obtain ⟨w, hw0, hw⟩ := hβ_eq m
    set eP : ℂ := Complex.exp ((3 : ℤ) * Real.pi * Complex.I * n / ((2 : ℕ) * (5 : ℕ)))
    set eM : ℂ := Complex.exp (-((3 : ℤ) * Real.pi * Complex.I * n / ((2 : ℕ) * (5 : ℕ))))
    set s2M : ℝ := Real.sin ((((2 : ℕ) : ℝ) - (3 : ℤ)) * Real.pi / ((2 : ℕ) * (5 : ℕ)))
    have hdecomp : ((1 : ℝ) : ℍ) * ((eP : ℂ) : ℍ) * torusTildeGammaPlus p q 5 5 3 2 2 3 1 1 m -
        ((s2M : ℝ) : ℍ) * ((eM : ℂ) : ℍ) * torusTildeGammaMinus p q 5 5 3 2 2 3 1 1 m =
        (((eP * (s2M : ℂ) - (s2M : ℂ) * eM) *
            ((2 * Real.cos (2 * Real.pi * m / 15) : ℝ) : ℂ) : ℂ) : ℍ) +
          quatJ * (((star eP * ((1 : ℝ) : ℂ) - star eM * (s2M : ℂ)) * ((C : ℂ) * w) : ℂ) : ℍ) := by
      rw [torusTildeGammaPlus_def, torusTildeGammaMinus_def, hα_eq, hw, hs2P]
      change ((1 : ℝ) : ℍ) * ((eP : ℂ) : ℍ) *
            (((s2M : ℝ) : ℍ) * ((2 * Real.cos (2 * Real.pi * m / 15) : ℝ) : ℍ) +
              (C : ℍ) * (quatJ * (w : ℍ))) -
          ((s2M : ℝ) : ℍ) * ((eM : ℂ) : ℍ) *
            (((1 : ℝ) : ℍ) * ((2 * Real.cos (2 * Real.pi * m / 15) : ℝ) : ℍ) +
              (C : ℍ) * (quatJ * (w : ℍ))) = _
      simp only [mul_add, ← mul_assoc, ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul,
        coeComplex_mul_quatJ]
      simp only [mul_assoc, ← Quaternion.coeComplex_mul]
      have h1 : ∀ a b c d : ℍ, (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ ↦ by abel
      rw [h1, ← coeComplex_sub, ← mul_sub, ← coeComplex_sub]
      congr 1; · congr 1; simp only [Complex.ofReal_one]; ring
      · congr 2
        simp only [star_mul, star_one, hstar_ofReal C, hstar_ofReal s2M, Complex.ofReal_one]
        ring
    rw [hs2P] at hY0
    have h1 := (mul_eq_zero.mp (quat_complex_j_eq_zero (hdecomp ▸ hY0)).2).resolve_right
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hC_ne) hw0)
    exact hnorm_sub 1 s2M (star eP) (star eM) (by rw [norm_star]; exact (hePM_norm n).1)
      (by rw [norm_star]; exact (hePM_norm n).2) (by simpa using hs2M_lt) h1
  have h0_sphere : torusDarboux p q 5 5 3 2 2 3 1 1 (0, 0) ∈ sphere (0 : ℍ) 1 := by
    rw [← torusDarboux_eq_add_mul_inv hq_pos.ne' (by decide) (by decide) hcos1_pos.ne'
      hsin2_pos.ne' hcos2_pos.ne', torusSolA_zero_eq (by decide) (by decide) hsin2_pos.ne',
      torusSolB_zero_eq hq_pos.ne' (by decide) (by decide) hsin2_pos.ne' hcos2_pos.ne']
    have hA0 : circleSolA 5 3 2 1 1 0 = ((2 : ℝ) : ℍ) := by
      rw [circleSolA_def, hα_eq]; simp [Quaternion.coeComplex_one]
    have hB0 : circleSolB p 5 3 2 1 1 0 = ((p⁻¹ : ℝ) : ℍ) * quatJ := by
      rw [circleSolB_def, circleBeta_def]
      simp only [zpow_zero, Int.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero,
        Quaternion.coeComplex_one, mul_one]
      have hs1_sum :
          Real.sin ((((3 : ℕ) : ℝ) + (2 : ℤ)) * Real.pi / ((3 : ℕ) * (5 : ℕ))) +
            Real.sin ((((3 : ℕ) : ℝ) - (2 : ℤ)) * Real.pi / ((3 : ℕ) * (5 : ℕ))) =
            2 * Real.sin (Real.pi / (5 : ℕ)) *
              Real.cos (((2 : ℤ) : ℝ) * Real.pi / ((3 : ℕ) * (5 : ℕ))) := by
        rw [add_angle_eq (by decide : 0 < 3), sub_angle_eq (by decide : 0 < 3),
          Real.sin_add, Real.sin_sub]; ring
      have hsin5 : Real.sin (Real.pi / (5 : ℕ)) ≠ 0 := (sin_pi_div_pos (by decide)).ne'
      rw [← Quaternion.coe_add, hs1_sum, mul_coe_real quatJ, ← mul_assoc, ← Quaternion.coe_mul]
      congr 2
      set A := Real.pi / (5 : ℕ); set B := ((2 : ℤ) : ℝ) * Real.pi / ((3 : ℕ) * (5 : ℕ))
      field_simp [hp_pos.ne', hsin5, hcos1_pos.ne']
    have hval : homogeneousTorus p q 5 5 (0, 0) +
        circleSolA 5 3 2 1 1 0 * (circleSolB p 5 3 2 1 1 0)⁻¹ =
        ((q : ℂ) : ℍ) + quatJ * (((-p : ℝ) : ℂ) : ℍ) := by
      rw [homogeneousTorus_zero_zero, hA0, hB0, mul_inv_rev, coe_real_inv, inv_inv,
        show quatJ⁻¹ = -quatJ from inv_eq_of_mul_eq_one_right (by rw [mul_neg, quatJ_sq, neg_neg]),
        Quaternion.coeComplex_coe, Quaternion.coeComplex_coe, Quaternion.coe_neg, mul_neg,
        neg_mul, mul_neg, ← mul_assoc, Quaternion.coe_commutes (2 : ℝ) quatJ, mul_assoc quatJ,
        ← Quaternion.coe_mul]
      have h2p : ((2 * p : ℝ) : ℍ) = (p : ℍ) + (p : ℍ) := by
        rw [← Quaternion.coe_add]; congr 1; ring
      rw [h2p, mul_add]; abel
    rw [hval]
    refine normSq_eq_one_iff_mem_sphere.mp ?_
    rw [normSq_add_quatJ_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, neg_sq, add_comm, hpq]
  exact ⟨homogeneousTorus_mem_sphere hpq 5 5,
    homogeneousTorus_isDiscreteIsothermic hp_pos.ne' hq_pos.ne' (by decide) (by decide),
    torusDarboux_isDarbouxTransform hp_pos.ne' hq_pos.ne' (by decide) (by decide) (by decide)
      (by decide) hcos1_pos.ne' hsin2_pos.ne' hcos2_pos.ne' hp2 hq2 hν_pos.ne' ha hb,
    torusDarboux_isDiscreteIsothermic hp_pos.ne' hq_pos.ne' (by decide) (by decide) (by decide)
      (by decide) hcos1_pos.ne' hsin2_pos.ne' hcos2_pos.ne' hp2 hq2 hν_pos.ne' ha hb,
    torusDarboux_doubly_periodic p q 5 5 3 2 2 3 1 1,
    torusDarboux_mem_sphere hp_pos.ne' hq_pos.ne' (by decide) (by decide) (by decide) (by decide)
      hcos1_pos.ne' hsin2_pos.ne' hcos2_pos.ne' hp2 hq2 hν_pos.ne' ha hb ⟨(0, 0), h0_sphere⟩⟩

end ExplicitTori

end Papers.arxiv_2401_06570
