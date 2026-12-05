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
public import Papers.arxiv_2401_06570.PolarisedCurves
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Closed Darboux Transforms of Multiply-Covered Discrete Circles

Formalization of Section 4.1 (, lines 815–935) of Joseph Cho, Katrin Leschke,
and Yuta Ogata, *Discrete constant mean curvature cylinders and isothermic tori*
(`arXiv:2401.06570v1`, `CLO_discTori.tex`): the uniformly sampled
`\rho`-fold discrete circle with constant polarisation, its second-order linearized Riccati
recurrence and explicit complex-component solutions, its monodromy multipliers
and sharp resonance-point characterization, and closed-form general and
planar `\mathbf{j}\mathbf{k}`-plane Darboux transforms.

## Formalization Notes

In `CLO_discTori.tex` (`arXiv:2401.06570v1`, lines 888–892,
), the characterization of resonance points via
`\nu = \frac{1}{4\alpha}(1 - \cot^2(\pi/M)\tan^2(k\pi/(\rho M)))` omits the nondegeneracy
exclusions `\sin(k\pi/(\rho M)) \neq 0` (at which `1 - 4\nu\alpha = 0`, `\nu = 1/(4\alpha)`,
and the monodromy has a nontrivial Jordan block, proved in
`discreteCircle_not_isResonancePoint_quarter`) and `\cos(k\pi/(\rho M)) \neq 0` (poles of
`\tan(k\pi/(\rho M))`). The sharp equivalence with both guards is proved in
`discreteCircle_isResonancePoint_iff`.
-/

public section

open scoped Quaternion

namespace Papers.arxiv_2401_06570

/-! ### Private quaternion and complex-trigonometric helpers -/

section PrivateHelpers

private lemma coeComplex_sub (z w : ℂ) : ((z - w : ℂ) : ℍ) = (z : ℍ) - (w : ℍ) := by ext <;> simp
private lemma coeComplex_neg (z : ℂ) : ((-z : ℂ) : ℍ) = -(z : ℍ) := by ext <;> simp
private lemma coeComplex_inj {z w : ℂ} (h : (z : ℍ) = (w : ℍ)) : z = w :=
  Complex.ext (congrArg QuaternionAlgebra.re h) (congrArg QuaternionAlgebra.imI h)
private lemma coeComplex_eq_zero_iff {z : ℂ} : (z : ℍ) = 0 ↔ z = 0 :=
  ⟨fun h ↦ coeComplex_inj (by simpa using h), fun h ↦ by simp [h]⟩
private lemma mul_coe_real (q : ℍ) (x : ℝ) : q * (x : ℍ) = (x : ℍ) * q :=
  (Quaternion.coe_commutes x q).symm
private lemma mul_coe_real_mid (a b : ℍ) (x : ℝ) : a * ((x : ℍ) * b) = (x : ℍ) * (a * b) := by
  rw [← mul_assoc, mul_coe_real, mul_assoc]
private lemma coe_real_inv (x : ℝ) : ((x : ℍ))⁻¹ = ((x⁻¹ : ℝ) : ℍ) := by
  rw [← Quaternion.coeComplex_coe, inv_coeComplex, ← Complex.ofReal_inv, Quaternion.coeComplex_coe]
private lemma quatJ_mul_coeComplex_re (z : ℂ) : (quatJ * (z : ℍ)).re = 0 := by simp
private lemma quatJ_mul_coeComplex_imI (z : ℂ) : (quatJ * (z : ℍ)).imI = 0 := by simp
private lemma quat_decompose (q : ℍ) :
    q = ((⟨q.re, q.imI⟩ : ℂ) : ℍ) + quatJ * ((⟨q.imJ, -q.imK⟩ : ℂ) : ℍ) := by ext <;> simp
private lemma quat_decompose_inj {z0 z1 w0 w1 : ℂ}
    (h : (z0 : ℍ) + quatJ * (z1 : ℍ) = (w0 : ℍ) + quatJ * (w1 : ℍ)) : z0 = w0 ∧ z1 = w1 :=
  ⟨Complex.ext (by simpa using congrArg QuaternionAlgebra.re h)
      (by simpa using congrArg QuaternionAlgebra.imI h),
    Complex.ext (by simpa using congrArg QuaternionAlgebra.imJ h)
      (by have hk : -z1.im = -w1.im := (by simpa using congrArg QuaternionAlgebra.imK h); linarith)⟩
private lemma mul_coeComplex_quat_split (z x0 x1 : ℂ) :
    (z : ℍ) * ((x0 : ℍ) + quatJ * (x1 : ℍ)) =
      ((z * x0 : ℂ) : ℍ) + quatJ * ((star z * x1 : ℂ) : ℍ) := by
  rw [mul_add, ← Quaternion.coeComplex_mul, ← mul_assoc, coeComplex_mul_quatJ, mul_assoc,
    ← Quaternion.coeComplex_mul]
private lemma inv_quatJ_mul_coeComplex (z : ℂ) :
    (quatJ * (z : ℍ))⁻¹ = -(((z⁻¹ : ℂ) : ℍ) * quatJ) := by
  by_cases hz : z = 0
  · simp [hz]
  · exact inv_eq_of_mul_eq_one_right (by
      rw [mul_neg, ← mul_assoc, mul_assoc quatJ, ← Quaternion.coeComplex_mul, mul_inv_cancel₀ hz,
        Quaternion.coeComplex_one, mul_one, quatJ_sq, neg_neg])
private lemma pi_div_mem_Ioo {M : ℕ} (hM : 2 < M) :
    0 < Real.pi / M ∧ Real.pi / M < Real.pi / 2 :=
  ⟨div_pos Real.pi_pos (by exact_mod_cast (show 0 < M by omega)),
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast hM)⟩
private lemma sin_pi_div_pos_of_two_lt {M : ℕ} (hM : 2 < M) : 0 < Real.sin (Real.pi / M) :=
  Real.sin_pos_of_pos_of_lt_pi (pi_div_mem_Ioo hM).1
    (by linarith [(pi_div_mem_Ioo hM).2, Real.pi_pos])
private lemma cos_pi_div_pos_of_two_lt {M : ℕ} (hM : 2 < M) : 0 < Real.cos (Real.pi / M) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(pi_div_mem_Ioo hM).1, Real.pi_pos], (pi_div_mem_Ioo hM).2⟩
private lemma tan_pi_div_pos_of_two_lt {M : ℕ} (hM : 2 < M) : 0 < Real.tan (Real.pi / M) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (pi_div_mem_Ioo hM).1 (pi_div_mem_Ioo hM).2
private lemma exp_ofReal_mul_I_star (x : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I)) = Complex.exp (-(x : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, neg_mul]
private lemma one_add_sub_exp_neg_two_mul_I (x : ℝ) :
    (1 : ℂ) + Complex.exp (-(2 * (x : ℂ) * Complex.I)) =
        2 * Complex.exp (-(x : ℂ) * Complex.I) * (Real.cos x : ℂ) ∧
      (1 : ℂ) - Complex.exp (-(2 * (x : ℂ) * Complex.I)) =
        2 * Complex.I * Complex.exp (-(x : ℂ) * Complex.I) * (Real.sin x : ℂ) := by
  have h1 : Complex.exp (-(x : ℂ) * Complex.I) * Complex.exp ((x : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show -(x : ℂ) * Complex.I + (x : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have h2 : Complex.exp (-(x : ℂ) * Complex.I) * Complex.exp (-(x : ℂ) * Complex.I) =
      Complex.exp (-(2 * (x : ℂ) * Complex.I)) := by rw [← Complex.exp_add]; congr 1; ring
  have hn : Complex.exp (-(x : ℂ) * Complex.I) =
      (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    rw [show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hp : Complex.exp ((x : ℂ) * Complex.I) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsum : Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
      2 * (Real.cos x : ℂ) := by rw [hp, hn]; ring
  have hdiff : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin x : ℂ) := by rw [hp, hn]; ring
  exact ⟨by rw [← h1, ← h2, ← mul_add, hsum]; ring, by rw [← h1, ← h2, ← mul_sub, hdiff]; ring⟩
private lemma one_sub_exp_two_mul_I (x : ℝ) :
    (1 : ℂ) - Complex.exp (2 * (x : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin x : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
  have h := (one_add_sub_exp_neg_two_mul_I (-x)).2
  simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, Real.sin_neg] at h; rw [h]; ring
private lemma exp_int_pi_mul_I (k : ℤ) :
    Complex.exp ((k : ℂ) * Real.pi * Complex.I) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
  rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.ofReal_zpow,
    Complex.ofReal_neg, Complex.ofReal_one]
private lemma exp_nat_pi_mul_I (n : ℕ) :
    Complex.exp ((n : ℂ) * Real.pi * Complex.I) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
  rw [mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
private lemma add_angle_eq_pi_add {M ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    ((ρ : ℝ) + k) * Real.pi / (ρ * M) = Real.pi / M + k * Real.pi / (ρ * M) := by
  have hρ' : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρ.ne'; field_simp [hρ']
private lemma sub_angle_eq_pi_sub {M ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    ((ρ : ℝ) - k) * Real.pi / (ρ * M) = Real.pi / M - k * Real.pi / (ρ * M) := by
  have hρ' : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρ.ne'; field_simp [hρ']

end PrivateHelpers

/-! ### 1. Discrete `ρ`-fold circle and constant polarisation -/

section DiscreteCircleBasics

/-- Complex exponential factor `e^{2\pi i m / M}` sampling the unit circle in `M` steps. -/
noncomputable def circleExp (M : ℕ) (m : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / M)
theorem circleExp_def (M : ℕ) (m : ℤ) :
    circleExp M m = Complex.exp (2 * Real.pi * Complex.I * m / M) := by rfl

/-- Primitive `M`-th root of unity `e^{2\pi i / M}` as `circleExp M 1`. -/
noncomputable def circleUnit (M : ℕ) : ℂ := circleExp M 1
theorem circleUnit_def (M : ℕ) : circleUnit M = circleExp M 1 := by rfl
theorem circleUnit_eq_exp (M : ℕ) : circleUnit M = Complex.exp (2 * Real.pi * Complex.I / M) := by
  simp [circleUnit, circleExp]
@[simp] theorem circleExp_zero (M : ℕ) : circleExp M 0 = 1 := by simp [circleExp]
theorem circleExp_add (M : ℕ) (m n : ℤ) : circleExp M (m + n) = circleExp M m * circleExp M n := by
  simp only [circleExp, ← Complex.exp_add]; congr 1; push_cast; ring
theorem circleExp_neg (M : ℕ) (m : ℤ) : circleExp M (-m) = (circleExp M m)⁻¹ := by
  simp only [circleExp, ← Complex.exp_neg]; congr 1; push_cast; ring
theorem circleExp_ne_zero (M : ℕ) (m : ℤ) : circleExp M m ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem norm_circleExp (M : ℕ) (m : ℤ) : ‖circleExp M m‖ = 1 := by
  rw [circleExp_def, show (2 : ℂ) * Real.pi * Complex.I * m / M =
    ((2 * Real.pi * m / M : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
theorem star_circleExp (M : ℕ) (m : ℤ) : star (circleExp M m) = (circleExp M m)⁻¹ := by
  rw [circleExp_def, show (2 : ℂ) * Real.pi * Complex.I * m / M =
    ((2 * Real.pi * m / M : ℝ) : ℂ) * Complex.I by push_cast; ring,
    exp_ofReal_mul_I_star, ← Complex.exp_neg, neg_mul]
theorem circleExp_eq_zpow (M : ℕ) (m : ℤ) : circleExp M m = (circleUnit M) ^ m := by
  rw [circleExp_def, circleUnit_eq_exp, ← Complex.exp_int_mul]; congr 1; ring
theorem circleExp_periodic (M ρ : ℕ) (m : ℤ) : circleExp M (m + (ρ * M : ℕ)) = circleExp M m := by
  by_cases hM : M = 0
  · subst hM; simp [circleExp]
  · have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    rw [circleExp_add, circleExp_def M ((ρ * M : ℕ) : ℤ),
      show (2 : ℂ) * Real.pi * Complex.I * ((ρ * M : ℕ) : ℤ) / M =
        (ρ : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hM'],
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
theorem circleUnit_pow_mul (M ρ : ℕ) : (circleUnit M) ^ (ρ * M) = 1 := by
  have h := circleExp_periodic M ρ 0
  rwa [zero_add, circleExp_zero, circleExp_eq_zpow, zpow_natCast] at h
theorem circleUnit_inv_pow_mul (M ρ : ℕ) : ((circleUnit M)⁻¹) ^ (ρ * M) = 1 := by
  rw [inv_pow, circleUnit_pow_mul, inv_one]

/-- Exact squared chord length `|1 - e^{2\pi i / M}|^2 = 4 \sin^2(\pi / M)`. -/
theorem norm_one_sub_circleUnit_sq (M : ℕ) :
    ‖(1 : ℂ) - circleExp M 1‖ ^ 2 = 4 * Real.sin (Real.pi / M) ^ 2 := by
  rw [← circleUnit_def, circleUnit_eq_exp,
    show (2 : ℂ) * Real.pi * Complex.I / M = 2 * ((Real.pi / M : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    one_sub_exp_two_mul_I, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul,
    norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]; ring
theorem one_sub_circleUnit_ne_zero {M : ℕ} (hM : 2 < M) : (1 : ℂ) - circleExp M 1 ≠ 0 := fun h0 ↦ by
  have hsq := norm_one_sub_circleUnit_sq M; rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  nlinarith [sq_pos_of_pos (sin_pi_div_pos_of_two_lt hM)]
theorem circleUnit_ne_one {M : ℕ} (hM : 2 < M) : circleExp M 1 ≠ 1 :=
  fun h ↦ one_sub_circleUnit_ne_zero hM (by rw [h, sub_self])

/-- Uniformly sampled discrete circle `f_m = \mathbf{j} r e^{2\pi i m / M}` in the
`\mathbf{j}\mathbf{k}`-plane (line 822 of `CLO_discTori.tex`). -/
noncomputable def discreteCircle (r : ℝ) (M : ℕ) (m : ℤ) : ℍ :=
  quatJ * (((r : ℂ) * circleExp M m : ℂ) : ℍ)
theorem discreteCircle_def (r : ℝ) (M : ℕ) (m : ℤ) :
    discreteCircle r M m = quatJ * (((r : ℂ) * circleExp M m : ℂ) : ℍ) := by rfl
@[simp] theorem discreteCircle_re (r : ℝ) (M : ℕ) (m : ℤ) : (discreteCircle r M m).re = 0 :=
  quatJ_mul_coeComplex_re _
@[simp] theorem discreteCircle_imI (r : ℝ) (M : ℕ) (m : ℤ) : (discreteCircle r M m).imI = 0 :=
  quatJ_mul_coeComplex_imI _
theorem discreteCircle_mem_imagSpace (r : ℝ) (M : ℕ) (m : ℤ) :
    discreteCircle r M m ∈ imagSpace := mem_imagSpace_iff.2 (discreteCircle_re r M m)
theorem discreteCircle_periodic (r : ℝ) (M ρ : ℕ) (m : ℤ) :
    discreteCircle r M (m + (ρ * M : ℕ)) = discreteCircle r M m := by
  rw [discreteCircle_def, discreteCircle_def, circleExp_periodic]
theorem discreteCircle_sub (r : ℝ) (M : ℕ) (m : ℤ) :
    discreteCircle r M m - discreteCircle r M (m + 1) =
      quatJ * (((r : ℂ) * circleExp M m * (1 - circleExp M 1) : ℂ) : ℍ) := by
  rw [discreteCircle_def, discreteCircle_def, circleExp_add, ← mul_sub, ← coeComplex_sub]
  congr 2; ring

/-- Squared Euclidean edge length `|f_m - f_{m+1}|^2 = r^2 |1 - e^{2\pi i / M}|^2`
(line 833 of `CLO_discTori.tex`). -/
theorem discreteCircle_sub_normSq (r : ℝ) (M : ℕ) (m : ℤ) :
    (discreteCircle r M m - discreteCircle r M (m + 1)).normSq =
      r ^ 2 * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 := by
  rw [discreteCircle_sub, map_mul, quatJ_normSq, one_mul, Quaternion.normSq_eq_norm_mul_self,
    norm_coeComplex, ← sq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_circleExp, mul_one, mul_pow, sq_abs]
theorem discreteCircle_sub_normSq_eq_sin (r : ℝ) (M : ℕ) (m : ℤ) :
    (discreteCircle r M m - discreteCircle r M (m + 1)).normSq =
      4 * r ^ 2 * Real.sin (Real.pi / M) ^ 2 := by
  rw [discreteCircle_sub_normSq, norm_one_sub_circleUnit_sq]; ring
theorem discreteCircle_step_ne {r : ℝ} {M : ℕ} (hr : r ≠ 0) (hM : 2 < M) (m : ℤ) :
    discreteCircle r M m ≠ discreteCircle r M (m + 1) := fun heq ↦ by
  have hns := discreteCircle_sub_normSq r M m; rw [heq, sub_self, map_zero] at hns
  exact mul_ne_zero (pow_ne_zero 2 hr)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_sub_circleUnit_ne_zero hM))) hns.symm

/-- Constant edge polarisation `\mu_m = (\alpha |1 - e^{2\pi i / M}|^2)^{-1}` so that
`1/\mu_m = \alpha |1 - e^{2\pi i / M}|^2` (line 828 of `CLO_discTori.tex`). -/
noncomputable def circlePol (α : ℝ) (M : ℕ) : ℤ → ℝ :=
  fun _ ↦ (α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2)⁻¹
theorem circlePol_def (α : ℝ) (M : ℕ) (m : ℤ) :
    circlePol α M m = (α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2)⁻¹ := by rfl
@[simp] theorem circlePol_inv (α : ℝ) (M : ℕ) (m : ℤ) :
    (circlePol α M m)⁻¹ = α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 := by simp [circlePol]
theorem circlePol_ne_zero {α : ℝ} {M : ℕ} (hα : α ≠ 0) (hM : 2 < M) (m : ℤ) :
    circlePol α M m ≠ 0 :=
  inv_ne_zero (mul_ne_zero hα
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_sub_circleUnit_ne_zero hM))))
theorem discreteCircle_isPolarisedCurve {r α : ℝ} {M : ℕ} (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) :
    IsPolarisedCurve (discreteCircle r M) (circlePol α M) :=
  (isPolarisedCurve_iff _ _).2 ⟨circlePol_ne_zero hα hM, discreteCircle_step_ne hr hM⟩
theorem discreteCircle_isArcLengthPolarised (r : ℝ) (M : ℕ) :
    IsArcLengthPolarised (discreteCircle r M) (circlePol (r ^ 2) M) :=
  (isArcLengthPolarised_iff _ _).2 fun m ↦ by rw [discreteCircle_sub_normSq, circlePol_inv]
end DiscreteCircleBasics

/-! ### 2. Second-order `a`-recurrence and explicit complex-component solutions -/
section RecurrenceAndSolutions

private lemma circleUnit_mul_discreteCircle_sub (r : ℝ) (M : ℕ) (m : ℤ) :
    ((circleExp M 1 : ℂ) : ℍ) * (discreteCircle r M (m + 1) - discreteCircle r M (m + 2)) =
      discreteCircle r M m - discreteCircle r M (m + 1) := by
  rw [show m + 2 = m + 1 + 1 by omega, discreteCircle_sub r M (m + 1), discreteCircle_sub r M m,
    ← mul_assoc, coeComplex_mul_quatJ, star_circleExp, mul_assoc, ← Quaternion.coeComplex_mul]
  congr 2; rw [circleExp_add]; field_simp [circleExp_ne_zero M 1]
private lemma discreteCircle_recurrence_mul_eq {r α : ℝ} {M : ℕ} {ν : ℝ} {a : ℤ → ℍ}
    (hr : r ≠ 0) (hM : 2 < M) (m : ℤ) :
    -(discreteCircle r M m - discreteCircle r M (m + 1)) *
      ((ν : ℍ) * curveDualForm (discreteCircle r M) (circlePol α M) m * a m -
        (discreteCircle r M m - discreteCircle r M (m + 1))⁻¹ * (a m - a (m + 1)) +
        (discreteCircle r M (m + 1) - discreteCircle r M (m + 2))⁻¹ * (a (m + 1) - a (m + 2))) =
      ((circleExp M 1 : ℂ) : ℍ) * a (m + 2) -
        (((1 : ℂ) + circleExp M 1 : ℂ) : ℍ) * a (m + 1) +
        ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℍ) * a m := by
  set d₀ : ℍ := discreteCircle r M m - discreteCircle r M (m + 1)
  set d₁ : ℍ := discreteCircle r M (m + 1) - discreteCircle r M (m + 2)
  have hd₀ : d₀ ≠ 0 := sub_ne_zero.mpr (discreteCircle_step_ne hr hM m)
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr (by
    rw [show m + 2 = m + 1 + 1 by omega]; exact discreteCircle_step_ne hr hM (m + 1))
  have hd_rel : d₀ * d₁⁻¹ = ((circleExp M 1 : ℂ) : ℍ) := by
    have hrel := circleUnit_mul_discreteCircle_sub r M m
    change ((circleExp M 1 : ℂ) : ℍ) * d₁ = d₀ at hrel
    rw [← hrel, mul_assoc, mul_inv_cancel₀ hd₁, mul_one]
  have hdual : d₀ * ((ν : ℍ) * curveDualForm (discreteCircle r M) (circlePol α M) m) =
      ((ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℍ) := by
    rw [curveDualForm_def, circlePol_inv, ← Quaternion.coe_mul_eq_smul, mul_coe_real_mid d₀,
      mul_coe_real_mid d₀, mul_inv_cancel₀ hd₀, mul_one, ← Quaternion.coe_mul, mul_assoc]
  rw [mul_add, mul_sub, neg_mul, neg_mul, neg_mul, sub_neg_eq_add, ← mul_assoc d₀, hdual,
    ← mul_assoc d₀, mul_inv_cancel₀ hd₀, one_mul, ← mul_assoc d₀, hd_rel,
    Quaternion.coeComplex_add, Quaternion.coeComplex_one, Quaternion.coe_sub, Quaternion.coe_one,
    mul_sub, add_mul, sub_mul, one_mul, one_mul]; abel

/-- Second-order constant-coefficient recurrence for `a` on a discrete circle
(line 845 of `CLO_discTori.tex`). -/
theorem discreteCircle_a_recurrence {r α : ℝ} {M : ℕ} {ν : ℝ} {a b : ℤ → ℍ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M)
    (hric : IsLinearizedRiccati (discreteCircle r M) (circlePol α M) ν a b) (m : ℤ) :
    ((circleExp M 1 : ℂ) : ℍ) * a (m + 2) -
      (((1 : ℂ) + circleExp M 1 : ℂ) : ℍ) * a (m + 1) +
      ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℍ) * a m = 0 := by
  have h1 := isLinearizedRiccati_a_recurrence (discreteCircle_isPolarisedCurve hr hα hM) hric m
  rw [← discreteCircle_recurrence_mul_eq hr hM m, h1, mul_zero]

/-- Converse reconstruction of a linearized Riccati solution `(a, b)` on a discrete circle from
any solution `a` of the constant-coefficient second-order recurrence (line 845 of
`CLO_discTori.tex`). -/
theorem discreteCircle_isLinearizedRiccati_of_recurrence {r α : ℝ} {M : ℕ} {ν : ℝ} {a : ℤ → ℍ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M)
    (hrec : ∀ m, ((circleExp M 1 : ℂ) : ℍ) * a (m + 2) -
      (((1 : ℂ) + circleExp M 1 : ℂ) : ℍ) * a (m + 1) +
      ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℍ) * a m = 0) :
    IsLinearizedRiccati (discreteCircle r M) (circlePol α M) ν a
      (fun m ↦ -((discreteCircle r M m - discreteCircle r M (m + 1))⁻¹ * (a m - a (m + 1)))) := by
  refine isLinearizedRiccati_of_a_recurrence (discreteCircle_isPolarisedCurve hr hα hM) fun m ↦ ?_
  have hmul := discreteCircle_recurrence_mul_eq (α := α) (ν := ν) (a := a) hr hM m
  rw [hrec m] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left
    (neg_ne_zero.mpr (sub_ne_zero.mpr (discreteCircle_step_ne hr hM m)))

/-- Characteristic root `a_0^+`. -/
noncomputable def a0RootPlus (M : ℕ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((circleExp M 1)⁻¹ * (1 + s) + (1 - s))
/-- Characteristic root `a_0^-`. -/
noncomputable def a0RootMinus (M : ℕ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((circleExp M 1)⁻¹ * (1 - s) + (1 + s))
/-- Characteristic root `a_1^+`. -/
noncomputable def a1RootPlus (M : ℕ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (circleExp M 1 * (1 - s) + (1 + s))
/-- Characteristic root `a_1^-`. -/
noncomputable def a1RootMinus (M : ℕ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (circleExp M 1 * (1 + s) + (1 - s))
theorem a0RootPlus_def (M : ℕ) (s : ℂ) :
    a0RootPlus M s = (1 / 2 : ℂ) * ((circleExp M 1)⁻¹ * (1 + s) + (1 - s)) := by rfl
theorem a0RootMinus_def (M : ℕ) (s : ℂ) :
    a0RootMinus M s = (1 / 2 : ℂ) * ((circleExp M 1)⁻¹ * (1 - s) + (1 + s)) := by rfl
theorem a1RootPlus_def (M : ℕ) (s : ℂ) :
    a1RootPlus M s = (1 / 2 : ℂ) * (circleExp M 1 * (1 - s) + (1 + s)) := by rfl
theorem a1RootMinus_def (M : ℕ) (s : ℂ) :
    a1RootMinus M s = (1 / 2 : ℂ) * (circleExp M 1 * (1 + s) + (1 - s)) := by rfl

/-- Complex-component basis combination `a_{0, m}`. -/
noncomputable def circleA0 (M : ℕ) (s c0 c1 : ℂ) (m : ℤ) : ℂ :=
  (a0RootPlus M s) ^ m * c0 + (a0RootMinus M s) ^ m * c1
/-- Complex-component basis combination `a_{1, m}`. -/
noncomputable def circleA1 (M : ℕ) (s c2 c3 : ℂ) (m : ℤ) : ℂ :=
  (a1RootPlus M s) ^ m * c2 + (a1RootMinus M s) ^ m * c3
theorem circleA0_def (M : ℕ) (s c0 c1 : ℂ) (m : ℤ) :
    circleA0 M s c0 c1 m = (a0RootPlus M s) ^ m * c0 + (a0RootMinus M s) ^ m * c1 := by rfl
theorem circleA1_def (M : ℕ) (s c2 c3 : ℂ) (m : ℤ) :
    circleA1 M s c2 c3 m = (a1RootPlus M s) ^ m * c2 + (a1RootMinus M s) ^ m * c3 := by rfl
theorem a1RootPlus_eq_mul_a0RootPlus (M : ℕ) (s : ℂ) :
    a1RootPlus M s = circleExp M 1 * a0RootPlus M s := by
  rw [a1RootPlus_def, a0RootPlus_def]; field_simp [circleExp_ne_zero M 1]; ring
theorem a1RootMinus_eq_mul_a0RootMinus (M : ℕ) (s : ℂ) :
    a1RootMinus M s = circleExp M 1 * a0RootMinus M s := by
  rw [a1RootMinus_def, a0RootMinus_def]; field_simp [circleExp_ne_zero M 1]; ring
theorem a0RootPlus_add_a0RootMinus (M : ℕ) (s : ℂ) :
    circleExp M 1 * (a0RootPlus M s + a0RootMinus M s) = 1 + circleExp M 1 := by
  rw [a0RootPlus_def, a0RootMinus_def]; field_simp [circleExp_ne_zero M 1]; ring
theorem a0RootPlus_mul_a0RootMinus (M : ℕ) {α ν : ℝ} {s : ℂ}
    (hs : s ^ 2 = ((1 - 4 * ν * α : ℝ) : ℂ)) :
    circleExp M 1 * (a0RootPlus M s * a0RootMinus M s) =
      ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℂ) := by
  have hne := circleExp_ne_zero M 1
  have hsq : ((‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℂ) =
      -(circleExp M 1 * ((circleExp M 1)⁻¹ - 1) ^ 2) := by
    rw [show ((‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℂ) =
      (1 - circleExp M 1) * star (1 - circleExp M 1) by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
      star_sub, star_one, star_circleExp]
    field_simp [hne]; ring
  rw [a0RootPlus_def, a0RootMinus_def, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_mul, hsq,
    show circleExp M 1 * ((1 / 2 : ℂ) * ((circleExp M 1)⁻¹ * (1 + s) + (1 - s)) *
        ((1 / 2 : ℂ) * ((circleExp M 1)⁻¹ * (1 - s) + (1 + s)))) =
      (1 / 4 : ℂ) * (circleExp M 1 *
        (((circleExp M 1)⁻¹ + 1) ^ 2 - s ^ 2 * ((circleExp M 1)⁻¹ - 1) ^ 2)) by ring,
    hs, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  field_simp [hne]; ring
theorem a0RootPlus_char_eq (M : ℕ) {α ν : ℝ} {s : ℂ} (hs : s ^ 2 = ((1 - 4 * ν * α : ℝ) : ℂ)) :
    circleExp M 1 * (a0RootPlus M s) ^ 2 - (1 + circleExp M 1) * a0RootPlus M s +
      ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℂ) = 0 := by
  rw [← a0RootPlus_add_a0RootMinus M s, ← a0RootPlus_mul_a0RootMinus M hs]; ring
theorem a0RootMinus_char_eq (M : ℕ) {α ν : ℝ} {s : ℂ} (hs : s ^ 2 = ((1 - 4 * ν * α : ℝ) : ℂ)) :
    circleExp M 1 * (a0RootMinus M s) ^ 2 - (1 + circleExp M 1) * a0RootMinus M s +
      ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℂ) = 0 := by
  rw [← a0RootPlus_add_a0RootMinus M s, ← a0RootPlus_mul_a0RootMinus M hs]; ring
theorem a1RootPlus_char_eq (M : ℕ) {α ν : ℝ} {s : ℂ} (hs : s ^ 2 = ((1 - 4 * ν * α : ℝ) : ℂ)) :
    (circleExp M 1)⁻¹ * (a1RootPlus M s) ^ 2 - (1 + (circleExp M 1)⁻¹) * a1RootPlus M s +
      ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℂ) = 0 := by
  rw [a1RootPlus_eq_mul_a0RootPlus, ← a0RootPlus_char_eq M hs]
  field_simp [circleExp_ne_zero M 1]; ring
theorem a1RootMinus_char_eq (M : ℕ) {α ν : ℝ} {s : ℂ} (hs : s ^ 2 = ((1 - 4 * ν * α : ℝ) : ℂ)) :
    (circleExp M 1)⁻¹ * (a1RootMinus M s) ^ 2 - (1 + (circleExp M 1)⁻¹) * a1RootMinus M s +
      ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℂ) = 0 := by
  rw [a1RootMinus_eq_mul_a0RootMinus, ← a0RootMinus_char_eq M hs]
  field_simp [circleExp_ne_zero M 1]; ring
theorem a0RootPlus_ne_a0RootMinus {M : ℕ} {s : ℂ} (hM : 2 < M) (hs : s ≠ 0) :
    a0RootPlus M s ≠ a0RootMinus M s := fun heq ↦ by
  have hsub : a0RootPlus M s - a0RootMinus M s = s * ((circleExp M 1)⁻¹ - 1) := by
    rw [a0RootPlus_def, a0RootMinus_def]; ring
  rw [heq, sub_self] at hsub
  exact mul_ne_zero hs (fun h0 ↦ circleUnit_ne_one hM (inv_eq_one.mp (sub_eq_zero.mp h0))) hsub.symm
theorem a1RootPlus_ne_a1RootMinus {M : ℕ} {s : ℂ} (hM : 2 < M) (hs : s ≠ 0) :
    a1RootPlus M s ≠ a1RootMinus M s := by
  rw [a1RootPlus_eq_mul_a0RootPlus, a1RootMinus_eq_mul_a0RootMinus]
  exact fun h ↦ a0RootPlus_ne_a0RootMinus hM hs (mul_left_cancel₀ (circleExp_ne_zero M 1) h)
theorem a0RootPlus_ne_zero (M : ℕ) {α ν : ℝ} {s : ℂ} (hs : s ^ 2 = ((1 - 4 * ν * α : ℝ) : ℂ))
    (hnondeg : 1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 ≠ 0) : a0RootPlus M s ≠ 0 := fun h0 ↦ by
  have hprod := a0RootPlus_mul_a0RootMinus M hs; rw [h0, zero_mul, mul_zero] at hprod
  exact hnondeg (Complex.ofReal_eq_zero.mp hprod.symm)
theorem a0RootMinus_ne_zero (M : ℕ) {α ν : ℝ} {s : ℂ} (hs : s ^ 2 = ((1 - 4 * ν * α : ℝ) : ℂ))
    (hnondeg : 1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 ≠ 0) : a0RootMinus M s ≠ 0 := fun h0 ↦ by
  have hprod := a0RootPlus_mul_a0RootMinus M hs; rw [h0, mul_zero, mul_zero] at hprod
  exact hnondeg (Complex.ofReal_eq_zero.mp hprod.symm)
private lemma zpow_recurrence_step {ω c t : ℂ} (ht : t ≠ 0)
    (hchar : ω * t ^ 2 - (1 + ω) * t + c = 0) (m : ℤ) :
    ω * t ^ (m + 2) - (1 + ω) * t ^ (m + 1) + c * t ^ m = 0 := by
  rw [zpow_add₀ ht m 2, zpow_add₀ ht m 1, zpow_two, zpow_one]; linear_combination t ^ m * hchar
private lemma quat_recurrence_iff_components (M : ℕ) (c : ℝ) (a0 a1 : ℤ → ℂ) (m : ℤ) :
    (((circleExp M 1 : ℂ) : ℍ) * ((a0 (m + 2) : ℍ) + quatJ * (a1 (m + 2) : ℍ)) -
      (((1 : ℂ) + circleExp M 1 : ℂ) : ℍ) * ((a0 (m + 1) : ℍ) + quatJ * (a1 (m + 1) : ℍ)) +
      (c : ℍ) * ((a0 m : ℍ) + quatJ * (a1 m : ℍ)) = 0) ↔
      (circleExp M 1 * a0 (m + 2) - (1 + circleExp M 1) * a0 (m + 1) + (c : ℂ) * a0 m = 0 ∧
      (circleExp M 1)⁻¹ * a1 (m + 2) - (1 + (circleExp M 1)⁻¹) * a1 (m + 1) +
        (c : ℂ) * a1 m = 0) := by
  rw [← Quaternion.coeComplex_coe c, mul_coeComplex_quat_split, mul_coeComplex_quat_split,
    mul_coeComplex_quat_split, star_circleExp,
    show star ((1 : ℂ) + circleExp M 1) = 1 + (circleExp M 1)⁻¹ by
      rw [star_add, star_one, star_circleExp], Complex.star_def, Complex.conj_ofReal,
    show (((circleExp M 1 * a0 (m + 2) : ℂ) : ℍ) +
          quatJ * (((circleExp M 1)⁻¹ * a1 (m + 2) : ℂ) : ℍ)) -
        ((((1 + circleExp M 1) * a0 (m + 1) : ℂ) : ℍ) +
          quatJ * (((1 + (circleExp M 1)⁻¹) * a1 (m + 1) : ℂ) : ℍ)) +
        ((((c : ℂ) * a0 m : ℂ) : ℍ) + quatJ * (((c : ℂ) * a1 m : ℂ) : ℍ)) =
      ((circleExp M 1 * a0 (m + 2) - (1 + circleExp M 1) * a0 (m + 1) + (c : ℂ) * a0 m : ℂ) : ℍ) +
        quatJ * (((circleExp M 1)⁻¹ * a1 (m + 2) - (1 + (circleExp M 1)⁻¹) * a1 (m + 1) +
          (c : ℂ) * a1 m : ℂ) : ℍ) by
      simp only [Quaternion.coeComplex_add, coeComplex_sub, mul_add, mul_sub]; abel,
    show (0 : ℍ) = ((0 : ℂ) : ℍ) + quatJ * ((0 : ℂ) : ℍ) by simp]
  exact ⟨quat_decompose_inj, fun ⟨h0, h1⟩ ↦ by rw [h0, h1]⟩

/-- Every linear combination `a_m = circleA0 + \mathbf{j} \cdot circleA1` (,
line 849 of `CLO_discTori.tex`) solves the second-order discrete-circle recurrence. -/
theorem circleA_solves_recurrence {α ν : ℝ} {M : ℕ} {s : ℂ}
    (hs : s ^ 2 = ((1 - 4 * ν * α : ℝ) : ℂ))
    (hnondeg : 1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 ≠ 0) (c0 c1 c2 c3 : ℂ) (m : ℤ) :
    ((circleExp M 1 : ℂ) : ℍ) *
        (((circleA0 M s c0 c1 (m + 2) : ℂ) : ℍ) + quatJ * ((circleA1 M s c2 c3 (m + 2) : ℂ) : ℍ)) -
      (((1 : ℂ) + circleExp M 1 : ℂ) : ℍ) *
        (((circleA0 M s c0 c1 (m + 1) : ℂ) : ℍ) + quatJ * ((circleA1 M s c2 c3 (m + 1) : ℂ) : ℍ)) +
      ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℍ) *
        (((circleA0 M s c0 c1 m : ℂ) : ℍ) + quatJ * ((circleA1 M s c2 c3 m : ℂ) : ℍ)) = 0 := by
  have hr0p := a0RootPlus_ne_zero M hs hnondeg; have hr0m := a0RootMinus_ne_zero M hs hnondeg
  have hr1p : a1RootPlus M s ≠ 0 := by
    rw [a1RootPlus_eq_mul_a0RootPlus]; exact mul_ne_zero (circleExp_ne_zero M 1) hr0p
  have hr1m : a1RootMinus M s ≠ 0 := by
    rw [a1RootMinus_eq_mul_a0RootMinus]; exact mul_ne_zero (circleExp_ne_zero M 1) hr0m
  refine (quat_recurrence_iff_components M _ _ _ m).2 ⟨?_, ?_⟩
  · simp only [circleA0_def]
    linear_combination c0 * zpow_recurrence_step hr0p (a0RootPlus_char_eq M hs) m +
      c1 * zpow_recurrence_step hr0m (a0RootMinus_char_eq M hs) m
  · simp only [circleA1_def]
    linear_combination c2 * zpow_recurrence_step hr1p (a1RootPlus_char_eq M hs) m +
      c3 * zpow_recurrence_step hr1m (a1RootMinus_char_eq M hs) m
private lemma complex_recurrence_existsUnique {ω c r₁ r₂ : ℂ}
    (hω : ω ≠ 0) (hc : c ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hne : r₁ ≠ r₂)
    (hc₁ : ω * r₁ ^ 2 - (1 + ω) * r₁ + c = 0) (hc₂ : ω * r₂ ^ 2 - (1 + ω) * r₂ + c = 0)
    {x : ℤ → ℂ} (hrec : ∀ m, ω * x (m + 2) - (1 + ω) * x (m + 1) + c * x m = 0) :
    ∃! p : ℂ × ℂ, ∀ m : ℤ, x m = r₁ ^ m * p.1 + r₂ ^ m * p.2 := by
  have hdiff : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  let c0 : ℂ := (x 1 - r₂ * x 0) / (r₁ - r₂); let c1 : ℂ := (r₁ * x 0 - x 1) / (r₁ - r₂)
  refine ⟨(c0, c1), fun m ↦ ?_, fun ⟨u, v⟩ huv ↦ ?_⟩
  · let d : ℤ → ℂ := fun n ↦ x n - (r₁ ^ n * c0 + r₂ ^ n * c1)
    have hdrec : ∀ n, ω * d (n + 2) - (1 + ω) * d (n + 1) + c * d n = 0 := fun n ↦ by
      dsimp only [d]; linear_combination hrec n - c0 * zpow_recurrence_step hr₁ hc₁ n -
        c1 * zpow_recurrence_step hr₂ hc₂ n
    have hd0 : d 0 = 0 := by simp only [d, zpow_zero, one_mul, c0, c1]; field_simp [hdiff]; ring
    have hd1 : d 1 = 0 := by simp only [d, zpow_one, c0, c1]; field_simp [hdiff]; ring
    have hpos : ∀ n : ℕ, d (n : ℤ) = 0 ∧ d ((n + 1 : ℕ) : ℤ) = 0 := fun n ↦ by
      induction n with
      | zero => exact ⟨hd0, hd1⟩
      | succ n ih =>
        refine ⟨ih.2, (mul_eq_zero.mp ?_).resolve_left hω⟩
        have hm := hdrec (n : ℤ)
        rwa [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
          show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by omega, ih.1, ih.2,
          mul_zero, mul_zero, sub_zero, add_zero] at hm
    have hneg : ∀ n : ℕ, d (-(n : ℤ)) = 0 ∧ d (1 - (n : ℤ)) = 0 := fun n ↦ by
      induction n with
      | zero => exact ⟨by simpa using hd0, by simpa using hd1⟩
      | succ n ih =>
        refine ⟨(mul_eq_zero.mp ?_).resolve_left hc,
          by simpa [show 1 - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega] using ih.1⟩
        have hm := hdrec (-((n + 1 : ℕ) : ℤ))
        rwa [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega,
          show -((n + 1 : ℕ) : ℤ) + 2 = 1 - (n : ℤ) by omega, ih.1, ih.2,
          mul_zero, mul_zero, sub_zero, zero_add] at hm
    exact sub_eq_zero.mp (match m with
      | Int.ofNat n => (hpos n).1
      | Int.negSucc n => by
          rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega]; exact (hneg (n + 1)).1)
  · have h0 := huv 0; have h1 := huv 1; simp only [zpow_zero, one_mul, zpow_one] at h0 h1
    exact Prod.ext
      (by rw [show c0 = (x 1 - r₂ * x 0) / (r₁ - r₂) from rfl, eq_div_iff hdiff]
          linear_combination -h1 + r₂ * h0)
      (by rw [show c1 = (r₁ * x 0 - x 1) / (r₁ - r₂) from rfl, eq_div_iff hdiff]
          linear_combination h1 - r₁ * h0)

/-- When `M > 2`, `s ≠ 0`, `s^2 = 1 - 4\nu\alpha`, and `1 - \nu\alpha|1 - e^{2\pi i/M}|^2 ≠ 0`,
every solution `a : ℤ → ℍ` of the discrete-circle recurrence has a unique explicit representation
 (line 849 of `CLO_discTori.tex`). -/
theorem discreteCircle_recurrence_existsUnique_explicit {α ν : ℝ} {M : ℕ} {s : ℂ}
    (hM : 2 < M) (hs0 : s ≠ 0) (hs : s ^ 2 = ((1 - 4 * ν * α : ℝ) : ℂ))
    (hnondeg : 1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 ≠ 0) {a : ℤ → ℍ}
    (hrec : ∀ m, ((circleExp M 1 : ℂ) : ℍ) * a (m + 2) -
      (((1 : ℂ) + circleExp M 1 : ℂ) : ℍ) * a (m + 1) +
      ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℍ) * a m = 0) :
    ∃! c : ℂ × ℂ × ℂ × ℂ, ∀ m : ℤ,
      a m = ((circleA0 M s c.1 c.2.1 m : ℂ) : ℍ) +
        quatJ * ((circleA1 M s c.2.2.1 c.2.2.2 m : ℂ) : ℍ) := by
  let a0 : ℤ → ℂ := fun m ↦ ⟨(a m).re, (a m).imI⟩; let a1 : ℤ → ℂ := fun m ↦ ⟨(a m).imJ, -(a m).imK⟩
  have hdec : ∀ m, a m = (a0 m : ℍ) + quatJ * (a1 m : ℍ) := fun m ↦ quat_decompose (a m)
  have hsplit := fun m ↦ (quat_recurrence_iff_components M _ a0 a1 m).1 (by
    simpa only [← hdec] using hrec m)
  have hc0 : ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hnondeg
  have hω := circleExp_ne_zero M 1
  have hr0p := a0RootPlus_ne_zero M hs hnondeg; have hr0m := a0RootMinus_ne_zero M hs hnondeg
  have hr1p : a1RootPlus M s ≠ 0 := by rw [a1RootPlus_eq_mul_a0RootPlus]; exact mul_ne_zero hω hr0p
  have hr1m : a1RootMinus M s ≠ 0 := by
    rw [a1RootMinus_eq_mul_a0RootMinus]; exact mul_ne_zero hω hr0m
  obtain ⟨⟨c0, c1⟩, h0eq, h0uniq⟩ := complex_recurrence_existsUnique hω hc0 hr0p hr0m
    (a0RootPlus_ne_a0RootMinus hM hs0) (a0RootPlus_char_eq M hs) (a0RootMinus_char_eq M hs)
    (fun m ↦ (hsplit m).1)
  obtain ⟨⟨c2, c3⟩, h1eq, h1uniq⟩ := complex_recurrence_existsUnique (inv_ne_zero hω) hc0 hr1p hr1m
    (a1RootPlus_ne_a1RootMinus hM hs0) (a1RootPlus_char_eq M hs) (a1RootMinus_char_eq M hs)
    (fun m ↦ (hsplit m).2)
  refine ⟨(c0, c1, c2, c3), fun m ↦ by rw [hdec m, circleA0_def, circleA1_def, h0eq m, h1eq m], ?_⟩
  rintro ⟨d0, d1, d2, d3⟩ hd
  have hcomp : ∀ m, a0 m = circleA0 M s d0 d1 m ∧ a1 m = circleA1 M s d2 d3 m := fun m ↦
    quat_decompose_inj (by rw [← hdec m]; exact hd m)
  cases h0uniq (d0, d1) (fun m ↦ (hcomp m).1); cases h1uniq (d2, d3) (fun m ↦ (hcomp m).2); rfl

end RecurrenceAndSolutions

/-! ### 3. Monodromy multipliers and explicit resonance solutions -/
section ResonanceAndParametrisations

/-- Equality of `a_0`- and `a_1`-component monodromy multipliers `h_0^\pm = h_1^\pm`
(, lines 877–882 of `CLO_discTori.tex`). -/
theorem h0_eq_h1 (M ρ : ℕ) (s : ℂ) :
    (a0RootPlus M s) ^ (ρ * M) = (a1RootPlus M s) ^ (ρ * M) ∧
      (a0RootMinus M s) ^ (ρ * M) = (a1RootMinus M s) ^ (ρ * M) :=
  ⟨by rw [a1RootPlus_eq_mul_a0RootPlus, mul_pow, ← circleUnit_def, circleUnit_pow_mul, one_mul],
    by rw [a1RootMinus_eq_mul_a0RootMinus, mul_pow, ← circleUnit_def, circleUnit_pow_mul, one_mul]⟩
theorem a0RootPlus_eq_trig (M : ℕ) (s : ℂ) :
    a0RootPlus M s =
      Complex.exp (-((Real.pi / M : ℝ) : ℂ) * Complex.I) *
        ((Real.cos (Real.pi / M) : ℂ) - Complex.I * s * (Real.sin (Real.pi / M) : ℂ)) := by
  rw [a0RootPlus_def, ← circleUnit_def, circleUnit_eq_exp,
    show (2 : ℂ) * Real.pi * Complex.I / M = 2 * ((Real.pi / M : ℝ) : ℂ) * Complex.I by
      push_cast; ring, ← Complex.exp_neg]
  set A : ℝ := Real.pi / M
  rw [show (1 / 2 : ℂ) * (Complex.exp (-(2 * (A : ℂ) * Complex.I)) * (1 + s) + (1 - s)) =
      (1 / 2 : ℂ) * ((1 + Complex.exp (-(2 * (A : ℂ) * Complex.I))) -
        s * (1 - Complex.exp (-(2 * (A : ℂ) * Complex.I)))) by ring,
    (one_add_sub_exp_neg_two_mul_I A).1, (one_add_sub_exp_neg_two_mul_I A).2]; ring
theorem a0RootMinus_eq_trig (M : ℕ) (s : ℂ) :
    a0RootMinus M s =
      Complex.exp (-((Real.pi / M : ℝ) : ℂ) * Complex.I) *
        ((Real.cos (Real.pi / M) : ℂ) + Complex.I * s * (Real.sin (Real.pi / M) : ℂ)) := by
  rw [show a0RootMinus M s = a0RootPlus M (-s) by rw [a0RootMinus_def, a0RootPlus_def]; ring,
    a0RootPlus_eq_trig]; ring
theorem one_sub_nuRes_mul_pol_inv {α : ℝ} {M ρ : ℕ} {k : ℤ}
    (hα : α ≠ 0) (hM : 2 < M) (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) :
    1 - nuRes α M ρ k * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 =
      (Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))) ^ 2 := by
  rw [norm_one_sub_circleUnit_sq, nuRes_eq_cos_sin]
  have hsin : Real.sin (Real.pi / M) ≠ 0 := (sin_pi_div_pos_of_two_lt hM).ne'
  set A := Real.pi / M; set B := (k : ℝ) * Real.pi / (ρ * M)
  have hcA := Real.sin_sq_add_cos_sq A; have hcB := Real.sin_sq_add_cos_sq B
  field_simp [hα, hsin, hcos]; nlinarith
theorem nuRes_ne_circlePol {α : ℝ} {M ρ : ℕ} {k : ℤ}
    (hα : α ≠ 0) (hM : 2 < M) (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (m : ℤ) :
    nuRes α M ρ k ≠ circlePol α M m := fun heq ↦ by
  have h1 := one_sub_nuRes_mul_pol_inv hα hM hcos
  have hpol_ne : α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 ≠ 0 :=
    mul_ne_zero hα (pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_sub_circleUnit_ne_zero hM)))
  rw [heq, circlePol_def, mul_assoc, inv_mul_cancel₀ hpol_ne, sub_self] at h1
  nlinarith [sq_pos_of_ne_zero (div_ne_zero (cos_pi_div_pos_of_two_lt hM).ne' hcos)]
theorem a0RootPlus_at_nuRes {M ρ : ℕ} {k : ℤ} (hM : 2 < M)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) :
    a0RootPlus M (((Real.tan (Real.pi / M))⁻¹ * Real.tan (k * Real.pi / (ρ * M)) : ℝ) : ℂ) =
      Complex.exp (-(Real.pi * Complex.I / M)) *
        ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ) *
        Complex.exp (-(k * Real.pi * Complex.I / (ρ * M))) := by
  rw [a0RootPlus_eq_trig]
  set A : ℝ := Real.pi / M; set B : ℝ := (k : ℝ) * Real.pi / (ρ * M)
  have hsinA : Real.sin A ≠ 0 := (sin_pi_div_pos_of_two_lt hM).ne'
  have hcosA : Real.cos A ≠ 0 := (cos_pi_div_pos_of_two_lt hM).ne'
  have hcosB : (Real.cos B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have h1c : (((Real.tan A)⁻¹ * Real.tan B : ℝ) : ℂ) * (Real.sin A : ℂ) =
      (Real.cos A : ℂ) * (Real.sin B : ℂ) / (Real.cos B : ℂ) := by
    exact_mod_cast (show (Real.tan A)⁻¹ * Real.tan B * Real.sin A =
      Real.cos A * Real.sin B / Real.cos B by
        rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, inv_div]
        field_simp [hsinA, hcosA, hcos])
  rw [show -(A : ℂ) * Complex.I = -(Real.pi * Complex.I / M) by simp only [A]; push_cast; ring,
    show -(k * Real.pi * Complex.I / (ρ * M)) = ((-B : ℝ) : ℂ) * Complex.I by
      simp only [B]; push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_div (Real.cos A) (Real.cos B),
    mul_assoc (Complex.exp _)]
  congr 1; rw [mul_assoc Complex.I, h1c]; field_simp [hcosB]; ring
theorem a0RootMinus_at_nuRes {M ρ : ℕ} {k : ℤ} (hM : 2 < M)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) :
    a0RootMinus M (((Real.tan (Real.pi / M))⁻¹ * Real.tan (k * Real.pi / (ρ * M)) : ℝ) : ℂ) =
      Complex.exp (-(Real.pi * Complex.I / M)) *
        ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ) *
        Complex.exp (k * Real.pi * Complex.I / (ρ * M)) := by
  have hneg :
      a0RootMinus M (((Real.tan (Real.pi / M))⁻¹ * Real.tan (k * Real.pi / (ρ * M)) : ℝ) : ℂ) =
        a0RootPlus M (((Real.tan (Real.pi / M))⁻¹ *
          Real.tan (((-k : ℤ) : ℝ) * Real.pi / (ρ * M)) : ℝ) : ℂ) := by
    rw [a0RootMinus_def, a0RootPlus_def]
    simp only [Int.cast_neg, neg_mul, neg_div, Real.tan_neg, mul_neg, Complex.ofReal_neg]; ring
  rw [hneg, a0RootPlus_at_nuRes hM (by simpa [Int.cast_neg, neg_mul, neg_div, Real.cos_neg]
    using hcos)]
  simp only [Int.cast_neg, neg_mul, neg_div, Real.cos_neg, neg_neg]

/-- Auxiliary periodic factor `\alpha_m = e^{-k\pi i m/(\rho M)} c^+ + e^{k\pi i m/(\rho M)} c^-`
(line 924 of `CLO_discTori.tex`). -/
noncomputable def circleAlpha (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  ((Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) : ℂ) : ℍ) * cPlus +
    ((Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) : ℂ) : ℍ) * cMinus

/-- Auxiliary periodic factor `\beta_m = \mathbf{j}(\sin(\frac{(\rho+k)\pi}{\rho M})
e^{-k\pi i m/(\rho M)} c^+ + \sin(\frac{(\rho-k)\pi}{\rho M}) e^{k\pi i m/(\rho M)} c^-)`
(line 925 of `CLO_discTori.tex`). -/
noncomputable def circleBeta (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  quatJ * (((Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) : ℝ) : ℍ) *
      ((Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) : ℂ) : ℍ) * cPlus +
    ((Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) : ℝ) : ℍ) *
      ((Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) : ℂ) : ℍ) * cMinus)

/-- Closed-form `a`-solution `a_m = (e^{-\pi i / M} \cos(\pi/M) \sec(k\pi/(\rho M)))^m \alpha_m`
at a resonance point (line 908 of `CLO_discTori.tex`). -/
noncomputable def circleSolA (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  (((Complex.exp (-(Real.pi * Complex.I / M)) *
      ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) *
    circleAlpha M ρ k cPlus cMinus m

/-- Closed-form `b`-solution `b_m = (e^{-\pi i / M} \cos(\pi/M) \sec(k\pi/(\rho M)))^m \beta_m /
(2 r \sin(\pi/M) \cos(k\pi/(\rho M)))` at a resonance point (line 914 of `CLO_discTori.tex`). -/
noncomputable def circleSolB (r : ℝ) (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  (((2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)))⁻¹ : ℝ) : ℍ) *
    (((Complex.exp (-(Real.pi * Complex.I / M)) *
        ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) *
    circleBeta M ρ k cPlus cMinus m

/-- Closed-form periodic Darboux transform `\hat{f}_m` of a discrete circle at a resonance point
(line 920 of `CLO_discTori.tex`). -/
noncomputable def circleDarboux (r : ℝ) (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  discreteCircle r M m +
    ((2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℍ) *
      ((Complex.exp (-(Real.pi * Complex.I * m / M)) : ℂ) : ℍ) *
      circleAlpha M ρ k cPlus cMinus m * (circleBeta M ρ k cPlus cMinus m)⁻¹ *
      ((Complex.exp (Real.pi * Complex.I * m / M) : ℂ) : ℍ)

theorem circleAlpha_def (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    circleAlpha M ρ k cPlus cMinus m =
      ((Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) : ℂ) : ℍ) * cPlus +
        ((Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) : ℂ) : ℍ) * cMinus := by rfl
theorem circleBeta_def (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    circleBeta M ρ k cPlus cMinus m =
      quatJ * (((Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) : ℝ) : ℍ) *
          ((Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) : ℂ) : ℍ) * cPlus +
        ((Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) : ℝ) : ℍ) *
          ((Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) : ℂ) : ℍ) * cMinus) := by rfl
theorem circleSolA_def (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    circleSolA M ρ k cPlus cMinus m =
      (((Complex.exp (-(Real.pi * Complex.I / M)) *
          ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) *
        circleAlpha M ρ k cPlus cMinus m := by rfl
theorem circleSolB_def (r : ℝ) (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    circleSolB r M ρ k cPlus cMinus m =
      (((2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)))⁻¹ : ℝ) : ℍ) *
        (((Complex.exp (-(Real.pi * Complex.I / M)) *
            ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) *
        circleBeta M ρ k cPlus cMinus m := by rfl
theorem circleDarboux_def (r : ℝ) (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    circleDarboux r M ρ k cPlus cMinus m =
      discreteCircle r M m +
        ((2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℍ) *
          ((Complex.exp (-(Real.pi * Complex.I * m / M)) : ℂ) : ℍ) *
          circleAlpha M ρ k cPlus cMinus m * (circleBeta M ρ k cPlus cMinus m)⁻¹ *
          ((Complex.exp (Real.pi * Complex.I * m / M) : ℂ) : ℍ) := by rfl

private lemma circleSolBase_ne_zero {M ρ : ℕ} {k : ℤ} (hM : 2 < M)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) :
    Complex.exp (-(Real.pi * Complex.I / M)) *
      ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ) ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (cos_pi_div_pos_of_two_lt hM).ne' hcos))
theorem circleSolA_ne_zero_iff {M ρ : ℕ} {k : ℤ} (hM : 2 < M)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (cPlus cMinus : ℍ) (m : ℤ) :
    circleSolA M ρ k cPlus cMinus m ≠ 0 ↔ circleAlpha M ρ k cPlus cMinus m ≠ 0 := by
  rw [circleSolA_def]
  have hbase : (((Complex.exp (-(Real.pi * Complex.I / M)) *
      ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) ≠ 0 :=
    mt coeComplex_eq_zero_iff.mp (zpow_ne_zero _ (circleSolBase_ne_zero hM hcos))
  exact ⟨fun h hα ↦ h (by rw [hα, mul_zero]), fun hα ↦ mul_ne_zero hbase hα⟩
theorem circleSolB_ne_zero_iff {r : ℝ} {M ρ : ℕ} {k : ℤ} (hr : r ≠ 0) (hM : 2 < M)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (cPlus cMinus : ℍ) (m : ℤ) :
    circleSolB r M ρ k cPlus cMinus m ≠ 0 ↔ circleBeta M ρ k cPlus cMinus m ≠ 0 := by
  rw [circleSolB_def]
  have hden : (2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr)
      (sin_pi_div_pos_of_two_lt hM).ne') hcos)
  have hbase : (((Complex.exp (-(Real.pi * Complex.I / M)) *
      ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) ≠ 0 :=
    mt coeComplex_eq_zero_iff.mp (zpow_ne_zero _ (circleSolBase_ne_zero hM hcos))
  exact ⟨fun h hβ ↦ h (by rw [hβ, mul_zero]),
    fun hβ ↦ mul_ne_zero (mul_ne_zero (mt Quaternion.coe_inj.mp hden) hbase) hβ⟩
private lemma one_sub_cos_div_cos_exp (A B : ℝ) (hcos : Real.cos B ≠ 0) :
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

private lemma circleSolA_sub_next {M ρ : ℕ} {k : ℤ} (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (cPlus cMinus : ℍ) (m : ℤ) :
    circleSolA M ρ k cPlus cMinus m - circleSolA M ρ k cPlus cMinus (m + 1) =
      (((Complex.exp (-(Real.pi * Complex.I / M)) *
        ((Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ)) ^ m *
        (Complex.I * Complex.exp (-((Real.pi / M : ℝ) : ℂ) * Complex.I) /
          (Real.cos (k * Real.pi / (ρ * M)) : ℂ)) : ℂ) : ℍ) *
        (((Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) : ℝ) : ℍ) *
            ((Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) : ℂ) : ℍ) * cPlus +
          ((Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) : ℝ) : ℍ) *
            ((Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) : ℂ) : ℍ) * cMinus) := by
  set A : ℝ := Real.pi / M; set B : ℝ := (k : ℝ) * Real.pi / (ρ * M)
  set q : ℂ := Complex.exp (-(Real.pi * Complex.I / M)) * ((Real.cos A / Real.cos B : ℝ) : ℂ)
  set zP : ℂ := Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M)))
  set zM : ℂ := Complex.exp (k * Real.pi * Complex.I * m / (ρ * M))
  set eB : ℂ := Complex.exp ((B : ℂ) * Complex.I); set eBn : ℂ := Complex.exp (-(B : ℂ) * Complex.I)
  have hq_ne : q ≠ 0 := circleSolBase_ne_zero hM hcos
  have hzp1 : Complex.exp (-(k * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) / (ρ * M))) =
      zP * eBn := by simp only [zP, eBn, ← Complex.exp_add]; congr 1; simp only [B]; push_cast; ring
  have hzm1 : Complex.exp (k * Real.pi * Complex.I * ((m + 1 : ℤ) : ℂ) / (ρ * M)) =
      zM * eB := by simp only [zM, eB, ← Complex.exp_add]; congr 1; simp only [B]; push_cast; ring
  have hqmul : ∀ x : ℝ, q * Complex.exp ((x : ℂ) * Complex.I) =
      ((Real.cos A / Real.cos B : ℝ) : ℂ) *
        Complex.exp (-((A - x : ℝ) : ℂ) * Complex.I) := fun x ↦ by
    simp only [q]; rw [mul_right_comm, ← Complex.exp_add, mul_comm]; congr 2
    simp only [A]; push_cast; ring
  have hcP : (1 : ℂ) - q * eBn =
      Complex.I * Complex.exp (-(A : ℂ) * Complex.I) / (Real.cos B : ℂ) *
        (Real.sin (A + B) : ℂ) := by
    have h1 := hqmul (-B); simp only [Complex.ofReal_neg, sub_neg_eq_add] at h1
    rw [show eBn = Complex.exp (-(B : ℂ) * Complex.I) from rfl, h1,
      one_sub_cos_div_cos_exp A B hcos]; ring
  have hcM : (1 : ℂ) - q * eB =
      Complex.I * Complex.exp (-(A : ℂ) * Complex.I) / (Real.cos B : ℂ) *
        (Real.sin (A - B) : ℂ) := by
    rw [show eB = Complex.exp ((B : ℂ) * Complex.I) from rfl, hqmul B, ← Real.cos_neg B,
      sub_eq_add_neg A B, one_sub_cos_div_cos_exp A (-B) (by simpa [Real.cos_neg] using hcos),
      Real.cos_neg, ← sub_eq_add_neg]; ring
  have hstep : ∀ (v e : ℂ) (c : ℍ),
      ((q ^ m : ℂ) : ℍ) * ((v : ℂ) : ℍ) * c - ((q ^ (m + 1) : ℂ) : ℍ) * ((v * e : ℂ) : ℍ) * c =
        ((q ^ m * (1 - q * e) * v : ℂ) : ℍ) * c := fun v e c ↦ by
    rw [zpow_add₀ hq_ne m 1, zpow_one, ← sub_mul, ← Quaternion.coeComplex_mul,
      ← Quaternion.coeComplex_mul, ← coeComplex_sub]; congr 2; ring
  rw [circleSolA_def, circleSolA_def, circleAlpha_def, circleAlpha_def, hzp1, hzm1,
    add_angle_eq_pi_add hρ k, sub_angle_eq_pi_sub hρ k,
    show ((q ^ m : ℂ) : ℍ) * ((zP : ℍ) * cPlus + (zM : ℍ) * cMinus) -
      ((q ^ (m + 1) : ℂ) : ℍ) * (((zP * eBn : ℂ) : ℍ) * cPlus + ((zM * eB : ℂ) : ℍ) * cMinus) =
      (((q ^ m : ℂ) : ℍ) * (zP : ℍ) * cPlus -
          ((q ^ (m + 1) : ℂ) : ℍ) * ((zP * eBn : ℂ) : ℍ) * cPlus) +
      (((q ^ m : ℂ) : ℍ) * (zM : ℍ) * cMinus -
          ((q ^ (m + 1) : ℂ) : ℍ) * ((zM * eB : ℂ) : ℍ) * cMinus)
      by simp only [mul_add, ← mul_assoc]; abel,
    hstep zP eBn cPlus, hstep zM eB cMinus, hcP, hcM, mul_add]
  congr 1 <;> (rw [← mul_assoc, ← mul_assoc, ← Quaternion.coeComplex_coe,
    ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul]; congr 2; ring)

private lemma circleSolB_eq_neg_inv_sub_mul_sub {r : ℝ} {M ρ : ℕ} {k : ℤ}
    (hr : r ≠ 0) (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (cPlus cMinus : ℍ) (m : ℤ) :
    circleSolB r M ρ k cPlus cMinus m =
      -((discreteCircle r M m - discreteCircle r M (m + 1))⁻¹ *
        (circleSolA M ρ k cPlus cMinus m - circleSolA M ρ k cPlus cMinus (m + 1))) := by
  set A : ℝ := Real.pi / M; set B : ℝ := (k : ℝ) * Real.pi / (ρ * M)
  set R : ℝ := Real.cos A / Real.cos B
  set q : ℂ := Complex.exp (-(Real.pi * Complex.I / M)) * (R : ℂ)
  have h2rsin : (2 * (r : ℂ) * (Real.sin A : ℂ)) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (mul_ne_zero two_ne_zero hr) (sin_pi_div_pos_of_two_lt hM).ne')
  have hcosB' : (Real.cos B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hdf : discreteCircle r M m - discreteCircle r M (m + 1) =
      quatJ * ((-2 * (r : ℂ) * Complex.I * (Real.sin A : ℂ) *
        Complex.exp (((2 * m + 1 : ℤ) : ℂ) * (A : ℂ) * Complex.I) : ℂ) : ℍ) := by
    rw [discreteCircle_sub]; congr 2
    rw [circleExp_def, circleExp_def,
      show (2 : ℂ) * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / M = 2 * (A : ℂ) * Complex.I by
        simp only [A]; push_cast; ring,
      show (2 : ℂ) * Real.pi * Complex.I * m / M = 2 * (m : ℂ) * (A : ℂ) * Complex.I by
        simp only [A]; push_cast; ring, one_sub_exp_two_mul_I A,
      ← show Complex.exp (2 * (m : ℂ) * (A : ℂ) * Complex.I) * Complex.exp ((A : ℂ) * Complex.I) =
        Complex.exp (((2 * m + 1 : ℤ) : ℂ) * (A : ℂ) * Complex.I) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  have hqm : q ^ m = ((R ^ m : ℝ) : ℂ) * Complex.exp (-(m * (A : ℂ) * Complex.I)) := by
    simp only [q, mul_zpow, ← Complex.exp_int_mul, Complex.ofReal_zpow]
    rw [mul_comm]; congr 2; simp only [A]; push_cast; ring
  rw [hdf, inv_quatJ_mul_coeComplex, neg_mul, neg_neg,
    circleSolA_sub_next hM hρ hcos cPlus cMinus m]
  set w₀ : ℂ := (-2 * (r : ℂ) * Complex.I * (Real.sin A : ℂ) *
    Complex.exp (((2 * m + 1 : ℤ) : ℂ) * (A : ℂ) * Complex.I))⁻¹
  set w₁ : ℂ := q ^ m * (Complex.I * Complex.exp (-(A : ℂ) * Complex.I) / (Real.cos B : ℂ))
  rw [← mul_assoc (((w₀ : ℂ) : ℍ) * quatJ),
    show ((w₀ : ℂ) : ℍ) * quatJ * ((w₁ : ℂ) : ℍ) = ((w₀ * star w₁ : ℂ) : ℍ) * quatJ by
      rw [mul_assoc, quatJ_mul_coeComplex, ← mul_assoc, ← Quaternion.coeComplex_mul],
    circleSolB_def, circleBeta_def, ← mul_assoc _ quatJ]
  congr 2; rw [← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul]; congr 1
  have hstar_e : ∀ x : ℝ, (starRingEnd ℂ) (Complex.exp (-(x : ℂ) * Complex.I)) =
      Complex.exp ((x : ℂ) * Complex.I) := fun x ↦ by
    rw [show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.star_def, exp_ofReal_mul_I_star]; congr 1; push_cast; ring
  have hstar_w1 : star w₁ = ((R ^ m : ℝ) : ℂ) *
      (-Complex.I * Complex.exp ((((m + 1 : ℤ) : ℂ) * (A : ℂ)) * Complex.I) /
        (Real.cos B : ℂ)) := by
    simp only [w₁, hqm, star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [show (starRingEnd ℂ) (Complex.exp (-(m * (A : ℂ) * Complex.I))) =
        Complex.exp ((m : ℂ) * (A : ℂ) * Complex.I) by
          have h := hstar_e (m * A)
          rw [show -(((m * A : ℝ) : ℂ)) * Complex.I = -(m * (A : ℂ) * Complex.I) by push_cast; ring,
            show ((m * A : ℝ) : ℂ) * Complex.I = (m : ℂ) * (A : ℂ) * Complex.I by push_cast; ring]
            at h; exact h,
      hstar_e A,
      ← show Complex.exp ((m : ℂ) * (A : ℂ) * Complex.I) * Complex.exp ((A : ℂ) * Complex.I) =
        Complex.exp ((((m + 1 : ℤ) : ℂ) * (A : ℂ)) * Complex.I) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  have hw0_eq : w₀ = Complex.I / (2 * (r : ℂ) * (Real.sin A : ℂ)) *
      Complex.exp (-(((2 * m + 1 : ℤ) : ℂ) * (A : ℂ) * Complex.I)) := by
    simp only [w₀]; rw [mul_inv, ← Complex.exp_neg]; congr 1
    have hfac : -2 * (r : ℂ) * Complex.I * (Real.sin A : ℂ) ≠ 0 := by
      rw [show -2 * (r : ℂ) * Complex.I * (Real.sin A : ℂ) =
        -(Complex.I * (2 * (r : ℂ) * (Real.sin A : ℂ))) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero h2rsin)
    rw [eq_div_iff h2rsin]; apply mul_left_cancel₀ hfac
    rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
    linear_combination (2 * (r : ℂ) * (Real.sin A : ℂ)) * Complex.I_sq
  have hexp_comb : Complex.exp (-(((2 * m + 1 : ℤ) : ℂ) * (A : ℂ) * Complex.I)) *
      Complex.exp ((((m + 1 : ℤ) : ℂ) * (A : ℂ)) * Complex.I) =
      Complex.exp (-(m * (A : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hstar_w1, hqm, hw0_eq, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    (2 * (r : ℂ) * (Real.sin A : ℂ) * (Real.cos B : ℂ))⁻¹ *
        (((R ^ m : ℝ) : ℂ) * Complex.exp (-(m * (A : ℂ) * Complex.I)))
      = (2 * (r : ℂ) * (Real.sin A : ℂ) * (Real.cos B : ℂ))⁻¹ * (((R ^ m : ℝ) : ℂ) *
          ((Complex.I * (-Complex.I)) *
            (Complex.exp (-(((2 * m + 1 : ℤ) : ℂ) * (A : ℂ) * Complex.I)) *
              Complex.exp ((((m + 1 : ℤ) : ℂ) * (A : ℂ)) * Complex.I)))) := by
          rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul, hexp_comb]
    _ = Complex.I / (2 * (r : ℂ) * (Real.sin A : ℂ)) *
          Complex.exp (-(((2 * m + 1 : ℤ) : ℂ) * (A : ℂ) * Complex.I)) *
          (((R ^ m : ℝ) : ℂ) * (-Complex.I *
            Complex.exp ((((m + 1 : ℤ) : ℂ) * (A : ℂ)) * Complex.I) / (Real.cos B : ℂ))) := by
          field_simp [h2rsin, hcosB']

/-- The explicit resonance pair `(circleSolA, circleSolB)` solves the linearized Riccati system
(lines 908–915 of `CLO_discTori.tex`). -/
theorem circleSolA_circleSolB_isLinearizedRiccati {r α : ℝ} {M ρ : ℕ} {k : ℤ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (cPlus cMinus : ℍ) :
    IsLinearizedRiccati (discreteCircle r M) (circlePol α M) (nuRes α M ρ k)
      (circleSolA M ρ k cPlus cMinus) (circleSolB r M ρ k cPlus cMinus) := by
  set A : ℝ := Real.pi / M; set B : ℝ := (k : ℝ) * Real.pi / (ρ * M)
  set sR : ℝ := (Real.tan A)⁻¹ * Real.tan B; set s : ℂ := (sR : ℂ)
  have hs : s ^ 2 = ((1 - 4 * nuRes α M ρ k * α : ℝ) : ℂ) := by
    rw [show 1 - 4 * nuRes α M ρ k * α = sR ^ 2 by
      rw [nuRes_def]; change 1 - 4 * (1 / (4 * α) * (1 - (Real.tan A)⁻¹ ^ 2 * Real.tan B ^ 2)) * α
        = ((Real.tan A)⁻¹ * Real.tan B) ^ 2; field_simp [hα]; ring, Complex.ofReal_pow]
  have hnondeg : 1 - nuRes α M ρ k * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 ≠ 0 := by
    rw [one_sub_nuRes_mul_pol_inv hα hM hcos]
    exact pow_ne_zero 2 (div_ne_zero (cos_pi_div_pos_of_two_lt hM).ne' hcos)
  have hstar_p : star (a0RootPlus M s) = a1RootMinus M s := by
    rw [a0RootPlus_def, a1RootMinus_def, star_mul, star_add, star_mul, star_add, star_sub, star_one,
      star_inv₀, star_circleExp, inv_inv]
    simp only [s, Complex.star_def, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]; ring
  have hstar_m : star (a0RootMinus M s) = a1RootPlus M s := by
    rw [a0RootMinus_def, a1RootPlus_def, star_mul, star_add, star_mul, star_add, star_sub, star_one,
      star_inv₀, star_circleExp, inv_inv]
    simp only [s, Complex.star_def, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]; ring
  let c0 : ℂ := ⟨cPlus.re, cPlus.imI⟩; let c3 : ℂ := ⟨cPlus.imJ, -cPlus.imK⟩
  let c1 : ℂ := ⟨cMinus.re, cMinus.imI⟩; let c2 : ℂ := ⟨cMinus.imJ, -cMinus.imK⟩
  have hA_eq : ∀ m : ℤ, circleSolA M ρ k cPlus cMinus m =
      ((circleA0 M s c0 c1 m : ℂ) : ℍ) + quatJ * ((circleA1 M s c2 c3 m : ℂ) : ℍ) := fun m ↦ by
    have hAp : (a0RootPlus M s) ^ m = (Complex.exp (-(Real.pi * Complex.I / M)) *
        ((Real.cos A / Real.cos B : ℝ) : ℂ)) ^ m *
        Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) := by
      rw [show s = (((Real.tan (Real.pi / M))⁻¹ * Real.tan (k * Real.pi / (ρ * M)) : ℝ) : ℂ)
        from rfl, a0RootPlus_at_nuRes hM hcos, mul_zpow, ← Complex.exp_int_mul]; congr 2; ring
    have hAm : (a0RootMinus M s) ^ m = (Complex.exp (-(Real.pi * Complex.I / M)) *
        ((Real.cos A / Real.cos B : ℝ) : ℂ)) ^ m *
        Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) := by
      rw [show s = (((Real.tan (Real.pi / M))⁻¹ * Real.tan (k * Real.pi / (ρ * M)) : ℝ) : ℂ)
        from rfl, a0RootMinus_at_nuRes hM hcos, mul_zpow, ← Complex.exp_int_mul]; congr 2; ring
    rw [circleSolA_def, circleAlpha_def, mul_add, ← mul_assoc, ← mul_assoc,
      ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul, ← hAp, ← hAm,
      quat_decompose cPlus, quat_decompose cMinus]
    change (((a0RootPlus M s) ^ m : ℂ) : ℍ) * ((c0 : ℍ) + quatJ * (c3 : ℍ)) +
        (((a0RootMinus M s) ^ m : ℂ) : ℍ) * ((c1 : ℍ) + quatJ * (c2 : ℍ)) = _
    rw [mul_coeComplex_quat_split, mul_coeComplex_quat_split, star_zpow₀, star_zpow₀,
      hstar_p, hstar_m, circleA0_def, circleA1_def, Quaternion.coeComplex_add,
      Quaternion.coeComplex_add, mul_add]; abel
  have hric := discreteCircle_isLinearizedRiccati_of_recurrence (ν := nuRes α M ρ k)
    (a := circleSolA M ρ k cPlus cMinus) hr hα hM fun m ↦ by
      rw [hA_eq (m + 2), hA_eq (m + 1), hA_eq m]
      exact circleA_solves_recurrence hs hnondeg c0 c1 c2 c3 m
  rwa [show (fun m ↦ -((discreteCircle r M m - discreteCircle r M (m + 1))⁻¹ *
      (circleSolA M ρ k cPlus cMinus m - circleSolA M ρ k cPlus cMinus (m + 1)))) =
      circleSolB r M ρ k cPlus cMinus from
    funext fun m ↦ (circleSolB_eq_neg_inv_sub_mul_sub hr hM hρ hcos cPlus cMinus m).symm] at hric
private lemma exp_shift_pi_mul_I {M ρ : ℕ} (hM : M ≠ 0) (hρ : ρ ≠ 0) (k m : ℤ) :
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
private lemma circleAlpha_shift {M ρ : ℕ} (hM : M ≠ 0) (hρ : ρ ≠ 0) (k : ℤ)
    (cPlus cMinus : ℍ) (m : ℤ) :
    circleAlpha M ρ k cPlus cMinus (m + (ρ * M : ℕ)) =
      (((-1 : ℝ) ^ k : ℝ) : ℍ) * circleAlpha M ρ k cPlus cMinus m := by
  obtain ⟨h1, h2⟩ := exp_shift_pi_mul_I hM hρ k m
  rw [circleAlpha_def, circleAlpha_def, h1, h2, Quaternion.coeComplex_mul,
    Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, mul_add]; simp only [mul_assoc]
private lemma circleBeta_shift {M ρ : ℕ} (hM : M ≠ 0) (hρ : ρ ≠ 0) (k : ℤ)
    (cPlus cMinus : ℍ) (m : ℤ) :
    circleBeta M ρ k cPlus cMinus (m + (ρ * M : ℕ)) =
      (((-1 : ℝ) ^ k : ℝ) : ℍ) * circleBeta M ρ k cPlus cMinus m := by
  obtain ⟨h1, h2⟩ := exp_shift_pi_mul_I hM hρ k m
  rw [circleBeta_def, circleBeta_def, h1, h2, Quaternion.coeComplex_mul,
    Quaternion.coeComplex_mul, Quaternion.coeComplex_coe]; simp only [mul_assoc]
  rw [mul_coe_real_mid (Real.sin _ : ℍ) _ ((-1 : ℝ) ^ k),
    mul_coe_real_mid (Real.sin _ : ℍ) _ ((-1 : ℝ) ^ k), ← mul_add, mul_coe_real_mid quatJ]

private lemma discreteCircle_not_resonance_of_one_sub_four_eq_zero {r α : ℝ} {M ρ : ℕ} {ν : ℝ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) (hρ : 0 < ρ) (h0 : 1 - 4 * ν * α = 0) :
    ¬ IsResonancePoint (discreteCircle r M) (circlePol α M) (ρ * M) ν := fun hres ↦ by
  have hfper : discreteCircle r M (ρ * M : ℕ) = discreteCircle r M 0 := by
    simpa using discreteCircle_periodic r M ρ 0
  obtain ⟨h, -, hMscal⟩ := (isResonancePoint_iff_monodromyMatD_scalar hfper).1 hres
  set t : ℂ := a0RootPlus M 0
  have ht_ne : t ≠ 0 := by
    rw [show t = a0RootPlus M 0 from rfl, a0RootPlus_eq_trig]
    simp only [mul_zero, zero_mul, sub_zero]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (cos_pi_div_pos_of_two_lt hM).ne')
  have hchar := a0RootPlus_char_eq M (α := α) (ν := ν) (s := 0) (by simp [h0])
  have hderiv : 2 * circleExp M 1 * t - (1 + circleExp M 1) = 0 := by
    simp only [t, a0RootPlus_def]; field_simp [circleExp_ne_zero M 1]; ring
  let a : ℤ → ℍ := fun m ↦ (((m : ℂ) * t ^ m : ℂ) : ℍ)
  have hrec : ∀ m, ((circleExp M 1 : ℂ) : ℍ) * a (m + 2) -
      (((1 : ℂ) + circleExp M 1 : ℂ) : ℍ) * a (m + 1) +
      ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℍ) * a m = 0 := fun m ↦ by
    dsimp only [a]
    rw [← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul, ← Quaternion.coeComplex_mul,
      ← Quaternion.coeComplex_mul, ← coeComplex_sub, ← Quaternion.coeComplex_add,
      coeComplex_eq_zero_iff, zpow_add₀ ht_ne m 2, zpow_add₀ ht_ne m 1, zpow_two, zpow_one,
      Int.cast_add, Int.cast_add, Int.cast_ofNat, Int.cast_one]
    linear_combination (m : ℂ) * t ^ m * hchar + t ^ m * t * hderiv
  have hmono := monodromyMatD_mulVec_parallel
    ((isLinearizedRiccati_iff_connD_parallel _ _ _ _ _).1
      (discreteCircle_isLinearizedRiccati_of_recurrence hr hα hM hrec)) 0 (ρ * M)
  rw [zero_add, hMscal] at hmono
  have haM : a ((ρ * M : ℕ) : ℤ) = (h : ℍ) * a 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hmono 0).symm
  rw [show a 0 = 0 by simp [a], mul_zero] at haM
  exact (mt coeComplex_eq_zero_iff.mp (mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hρ.ne' (by omega))) (zpow_ne_zero _ ht_ne))) haM

/-- At the double-root parameter `\nu = 1/(4\alpha)` (corresponding to `k = 0` in
), the monodromy matrix is not scalar, so `1/(4\alpha)` is never a
resonance point of the discrete circle. -/
theorem discreteCircle_not_isResonancePoint_quarter {r α : ℝ} {M ρ : ℕ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) (hρ : 0 < ρ) :
    ¬ IsResonancePoint (discreteCircle r M) (circlePol α M) (ρ * M) (1 / (4 * α)) :=
  discreteCircle_not_resonance_of_one_sub_four_eq_zero hr hα hM hρ (by field_simp [hα]; ring)
private lemma discreteCircle_ne_circlePol_of_isResonancePoint {r α : ℝ} {M ρ : ℕ} {ν : ℝ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) (hρ : 0 < ρ)
    (hres : IsResonancePoint (discreteCircle r M) (circlePol α M) (ρ * M) ν) :
    ν ≠ circlePol α M 0 := fun hEq ↦ by
  have hfper : discreteCircle r M (ρ * M : ℕ) = discreteCircle r M 0 := by
    simpa using discreteCircle_periodic r M ρ 0
  obtain ⟨h, hh, hMscal⟩ := (isResonancePoint_iff_monodromyMatD_scalar hfper).1 hres
  set f := discreteCircle r M; set μ := circlePol α M; let v : Fin 2 → ℍ := ![f 0 - f 1, -1]
  have hd0 : f 0 - f 1 ≠ 0 := sub_ne_zero.mpr (discreteCircle_step_ne hr hM 0)
  have hμ0 : μ 0 ≠ 0 := circlePol_ne_zero hα hM 0
  have hv_ker : Matrix.mulVec (curveConnD f μ ν 0) v = 0 := by
    funext i; fin_cases i
    · change Matrix.mulVec (curveConnD f μ ν 0) v 0 = 0
      simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change Matrix.mulVec (curveConnD f μ ν 0) v 1 = 0
      simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, curveConnD_10, curveConnD_11,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hEq, div_self hμ0,
        one_smul, zero_add, inv_mul_cancel₀ hd0, mul_neg, mul_one, add_neg_cancel]
  have hzero : ∀ n : ℕ, 0 < n → Matrix.mulVec (monodromyMatD f μ ν 0 n) v = 0 := fun n hn ↦ by
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa [monodromyMatD_succ, monodromyMatD_zero] using hv_ker
      | succ k' =>
        rw [monodromyMatD_succ, show Matrix.mulVec (curveConnD f μ ν (0 + ↑(k' + 1)) *
            monodromyMatD f μ ν 0 (k' + 1)) v = Matrix.mulVec (curveConnD f μ ν (0 + ↑(k' + 1)))
              (Matrix.mulVec (monodromyMatD f μ ν 0 (k' + 1)) v) by
            funext i; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
              mul_add, add_mul, mul_assoc]; abel,
          ih (Nat.succ_pos k'), Matrix.mulVec_zero]
  have h0 := hzero (ρ * M) (Nat.mul_pos hρ (by omega)); rw [hMscal] at h0
  have h1 := congrFun h0 1
  simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.one_apply_eq, smul_eq_mul,
    mul_zero, zero_mul, zero_add, mul_one, mul_neg, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.zero_apply, neg_eq_zero] at h1
  exact hh (Quaternion.coe_inj.mp h1)
private lemma discreteCircle_isResonancePoint_mp {r α : ℝ} {M ρ : ℕ} {ν : ℝ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) (hρ : 0 < ρ)
    (hres : IsResonancePoint (discreteCircle r M) (circlePol α M) (ρ * M) ν) :
    ∃ k : ℤ, Real.sin (k * Real.pi / (ρ * M)) ≠ 0 ∧ Real.cos (k * Real.pi / (ρ * M)) ≠ 0 ∧
      ν = nuRes α M ρ k := by
  have hfper : discreteCircle r M (ρ * M : ℕ) = discreteCircle r M 0 := by
    simpa using discreteCircle_periodic r M ρ 0
  have hnondeg : 1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 ≠ 0 := fun h0 ↦
    discreteCircle_ne_circlePol_of_isResonancePoint hr hα hM hρ hres
      (by rw [circlePol_def]; exact eq_inv_of_mul_eq_one_left (by linarith))
  have h4 : 1 - 4 * ν * α ≠ 0 := fun h0 ↦
    discreteCircle_not_resonance_of_one_sub_four_eq_zero hr hα hM hρ h0 hres
  obtain ⟨h, hh, hMscal⟩ := (isResonancePoint_iff_monodromyMatD_scalar hfper).1 hres
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = ((1 - 4 * ν * α : ℝ) : ℂ) := by
    by_cases hx : 0 ≤ 1 - 4 * ν * α
    · exact ⟨(Real.sqrt (1 - 4 * ν * α) : ℂ), by rw [← Complex.ofReal_pow, Real.sq_sqrt hx]⟩
    · exact ⟨Complex.I * (Real.sqrt (-(1 - 4 * ν * α)) : ℂ), by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
        push_cast; ring⟩
  have hs0 : s ≠ 0 := fun h0 ↦
    h4 (Complex.ofReal_eq_zero.mp (by rw [h0, zero_pow two_ne_zero] at hs; exact hs.symm))
  have hpow_eq : ∀ c0 c1 : ℂ,
      ((circleA0 M s c0 c1 ((ρ * M : ℕ) : ℤ) : ℂ) : ℍ) =
        (h : ℍ) * ((circleA0 M s c0 c1 0 : ℂ) : ℍ) := fun c0 c1 ↦ by
    let a : ℤ → ℍ := fun m ↦ ((circleA0 M s c0 c1 m : ℂ) : ℍ)
    have hrec : ∀ m, ((circleExp M 1 : ℂ) : ℍ) * a (m + 2) -
        (((1 : ℂ) + circleExp M 1 : ℂ) : ℍ) * a (m + 1) +
        ((1 - ν * α * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 : ℝ) : ℍ) * a m = 0 := fun m ↦ by
      simpa [a, circleA1_def] using circleA_solves_recurrence hs hnondeg c0 c1 0 0 m
    have hmono := monodromyMatD_mulVec_parallel
      ((isLinearizedRiccati_iff_connD_parallel _ _ _ _ _).1
        (discreteCircle_isLinearizedRiccati_of_recurrence hr hα hM hrec)) 0 (ρ * M)
    rw [zero_add, hMscal] at hmono
    simpa [a, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hmono 0).symm
  have hp_pow : (a0RootPlus M s) ^ (ρ * M) = (h : ℂ) := by
    have h1 := hpow_eq 1 0
    simp only [circleA0_def, zpow_natCast, zpow_zero, mul_one, mul_zero, add_zero,
      Quaternion.coeComplex_one] at h1; exact coeComplex_inj (by simpa using h1)
  have hm_pow : (a0RootMinus M s) ^ (ρ * M) = (h : ℂ) := by
    have h1 := hpow_eq 0 1
    simp only [circleA0_def, zpow_natCast, zpow_zero, mul_one, mul_zero, zero_add,
      Quaternion.coeComplex_one] at h1; exact coeComplex_inj (by simpa using h1)
  have hrm_ne := a0RootMinus_ne_zero M hs hnondeg
  have hNpos : 0 < ρ * M := Nat.mul_pos hρ (by omega)
  have hdiv_pow : (a0RootPlus M s / a0RootMinus M s) ^ (ρ * M) = 1 := by
    rw [div_pow, hp_pow, hm_pow, div_self (Complex.ofReal_ne_zero.mpr hh)]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, a0RootPlus M s / a0RootMinus M s =
      Complex.exp (-(2 * Real.pi * Complex.I * k / (ρ * M : ℕ))) := by
    set w := a0RootPlus M s / a0RootMinus M s
    have hnorm : ‖w‖ = 1 := (pow_left_inj₀ (norm_nonneg w) zero_le_one hNpos.ne').mp
      (by rw [← norm_pow, hdiv_pow, norm_one, one_pow])
    have hw_exp : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
      simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I w
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (by rw [Complex.exp_nat_mul, hw_exp, hdiv_pow])
    refine ⟨-n, ?_⟩; rw [← hw_exp]; congr 1
    have hdiv := congrArg (· / ((ρ * M : ℕ) : ℂ)) hn
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hNpos.ne')] at hdiv; rw [hdiv]; push_cast; ring
  set A : ℝ := Real.pi / M; set B : ℝ := (k : ℝ) * Real.pi / (ρ * M)
  have hcosAc : (Real.cos A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cos_pi_div_pos_of_two_lt hM).ne'
  have htanAc : (Real.tan A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (tan_pi_div_pos_of_two_lt hM).ne'
  set u : ℂ := Complex.I * s * (Real.tan A : ℂ)
  have hp_trig : a0RootPlus M s =
      Complex.exp (-(A : ℂ) * Complex.I) * (Real.cos A : ℂ) * (1 - u) := by
    rw [a0RootPlus_eq_trig]; change Complex.exp (-(A : ℂ) * Complex.I) *
      ((Real.cos A : ℂ) - Complex.I * s * (Real.sin A : ℂ)) = _
    simp only [u, Real.tan_eq_sin_div_cos, Complex.ofReal_div (Real.sin A) (Real.cos A)]
    field_simp [hcosAc]
  have hm_trig : a0RootMinus M s =
      Complex.exp (-(A : ℂ) * Complex.I) * (Real.cos A : ℂ) * (1 + u) := by
    rw [a0RootMinus_eq_trig]; change Complex.exp (-(A : ℂ) * Complex.I) *
      ((Real.cos A : ℂ) + Complex.I * s * (Real.sin A : ℂ)) = _
    simp only [u, Real.tan_eq_sin_div_cos, Complex.ofReal_div (Real.sin A) (Real.cos A)]
    field_simp [hcosAc]
  have h1u_ne : 1 + u ≠ 0 := fun h0 ↦ hrm_ne (by rw [hm_trig, h0, mul_zero])
  have hcayley : (1 - u) / (1 + u) = Complex.exp (-(2 * (B : ℂ) * Complex.I)) := by
    rw [← show -(2 * Real.pi * Complex.I * k / (ρ * M : ℕ)) = -(2 * (B : ℂ) * Complex.I) by
        simp only [B]; push_cast; ring, ← hk, hp_trig, hm_trig,
      mul_div_mul_left _ _ (mul_ne_zero (Complex.exp_ne_zero _) hcosAc)]
  have hlin : u * (1 + Complex.exp (-(2 * (B : ℂ) * Complex.I))) =
      1 - Complex.exp (-(2 * (B : ℂ) * Complex.I)) := by
    linear_combination -((div_eq_iff h1u_ne).mp hcayley)
  have hcosB : Real.cos B ≠ 0 := fun h0 ↦ by
    have hadd0 : 1 + Complex.exp (-(2 * (B : ℂ) * Complex.I)) = 0 := by
      rw [(one_add_sub_exp_neg_two_mul_I B).1, h0, Complex.ofReal_zero, mul_zero]
    have hsub0 : 1 - Complex.exp (-(2 * (B : ℂ) * Complex.I)) = 0 := by rw [← hlin, hadd0, mul_zero]
    exact two_ne_zero (show (2 : ℂ) = 0 by linear_combination hadd0 + hsub0)
  have hu_eq : u = Complex.I * (Real.tan B : ℂ) := by
    have hcosBc : (Real.cos B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcosB
    have hden : 2 * Complex.exp (-(B : ℂ) * Complex.I) * (Real.cos B : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hcosBc
    rw [(one_add_sub_exp_neg_two_mul_I B).1, (one_add_sub_exp_neg_two_mul_I B).2] at hlin
    rw [eq_div_of_mul_eq hden hlin, Real.tan_eq_sin_div_cos B,
      Complex.ofReal_div (Real.sin B) (Real.cos B)]
    field_simp [Complex.exp_ne_zero _, hcosBc]
  have hs_eq : s = (((Real.tan A)⁻¹ * Real.tan B : ℝ) : ℂ) := by
    have hmul : s * (Real.tan A : ℂ) = (Real.tan B : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero (by simpa [u, mul_assoc] using hu_eq)
    rw [Complex.ofReal_mul, Complex.ofReal_inv, mul_comm, ← div_eq_mul_inv]
    exact (eq_div_iff htanAc).mpr hmul
  have hsinB : Real.sin B ≠ 0 := fun h0 ↦ by
    rw [Real.tan_eq_sin_div_cos B, h0, zero_div, mul_zero, Complex.ofReal_zero] at hs_eq
    exact hs0 hs_eq
  refine ⟨k, hsinB, hcosB, ?_⟩
  have hsq_r : 1 - 4 * ν * α = (Real.tan A)⁻¹ ^ 2 * Real.tan B ^ 2 :=
    Complex.ofReal_inj.mp (by rw [← hs, hs_eq, ← Complex.ofReal_pow]; congr 1; ring)
  rw [nuRes_def]; change ν = 1 / (4 * α) * (1 - (Real.tan A)⁻¹ ^ 2 * Real.tan B ^ 2)
  rw [← hsq_r]; field_simp [hα]; ring
private lemma discreteCircle_isResonancePoint_mpr {r α : ℝ} {M ρ : ℕ} {k : ℤ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) (hρ : 0 < ρ)
    (hsinB : Real.sin (k * Real.pi / (ρ * M)) ≠ 0) (hcosB : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) :
    IsResonancePoint (discreteCircle r M) (circlePol α M) (ρ * M) (nuRes α M ρ k) := by
  have hfper : discreteCircle r M (ρ * M : ℕ) = discreteCircle r M 0 := by
    simpa using discreteCircle_periodic r M ρ 0
  set A : ℝ := Real.pi / M; set B : ℝ := (k : ℝ) * Real.pi / (ρ * M)
  set sP : ℝ := Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M))
  set sM : ℝ := Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M))
  set lam : ℝ := 2 * r * Real.sin A * Real.cos B
  set h : ℝ := (-1 : ℝ) ^ ρ * (Real.cos A / Real.cos B) ^ (ρ * M) * (-1 : ℝ) ^ k
  have hh : h ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (div_ne_zero (cos_pi_div_pos_of_two_lt hM).ne' hcosB)))
    (zpow_ne_zero _ (by norm_num))
  have hlam : lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr) (sin_pi_div_pos_of_two_lt hM).ne') hcosB
  have hdet : sP - sM ≠ 0 := by
    rw [show sP - sM = 2 * Real.cos A * Real.sin B by
      simp only [sP, sM, add_angle_eq_pi_add hρ k, sub_angle_eq_pi_sub hρ k, Real.sin_add,
        Real.sin_sub]; ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (cos_pi_div_pos_of_two_lt hM).ne') hsinB
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbase : (Complex.exp (-(Real.pi * Complex.I / M)) *
      ((Real.cos A / Real.cos B : ℝ) : ℂ)) ^ ((ρ * M : ℕ) : ℤ) =
      (((-1 : ℝ) ^ ρ * (Real.cos A / Real.cos B) ^ (ρ * M) : ℝ) : ℂ) := by
    rw [zpow_natCast, mul_pow, ← Complex.exp_nat_mul,
      show ((ρ * M : ℕ) : ℂ) * -(Real.pi * Complex.I / M) = -((ρ : ℂ) * Real.pi * Complex.I) by
        push_cast; field_simp [hM'],
      Complex.exp_neg, exp_nat_pi_mul_I, ← Complex.ofReal_inv, ← inv_pow, inv_neg, inv_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have hmulVec_eq : ∀ v : Fin 2 → ℍ,
      Matrix.mulVec (monodromyMatD (discreteCircle r M) (circlePol α M) (nuRes α M ρ k) 0 (ρ * M))
        v = (h : ℍ) • v := fun v ↦ by
    set d : ℍ := -((lam : ℍ) * quatJ * v 1)
    set cP : ℍ := (((sP - sM)⁻¹ : ℝ) : ℍ) * (d - (sM : ℍ) * v 0)
    set cM : ℍ := (((sP - sM)⁻¹ : ℝ) : ℍ) * ((sP : ℍ) * v 0 - d)
    have hmono := monodromyMatD_mulVec_parallel
      ((isLinearizedRiccati_iff_connD_parallel _ _ _ _ _).1
        (circleSolA_circleSolB_isLinearizedRiccati hr hα hM hρ hcosB cP cM)) 0 (ρ * M)
    have hA0 : circleSolA M ρ k cP cM 0 = v 0 := by
      simp only [circleSolA_def, circleAlpha_def, zpow_zero, Int.cast_zero, mul_zero, zero_div,
        neg_zero, Complex.exp_zero, Quaternion.coeComplex_one, one_mul, cP, cM]
      rw [← mul_add, show d - (sM : ℍ) * v 0 + ((sP : ℍ) * v 0 - d) = ((sP - sM : ℝ) : ℍ) * v 0 by
        rw [Quaternion.coe_sub, sub_mul]; abel, ← mul_assoc, ← Quaternion.coe_mul,
        inv_mul_cancel₀ hdet, Quaternion.coe_one, one_mul]
    have hB0 : circleSolB r M ρ k cP cM 0 = v 1 := by
      simp only [circleSolB_def, circleBeta_def, zpow_zero, Int.cast_zero, mul_zero, zero_div,
        neg_zero, Complex.exp_zero, Quaternion.coeComplex_one, mul_one]
      change ((lam⁻¹ : ℝ) : ℍ) * (quatJ * ((sP : ℍ) * cP + (sM : ℍ) * cM)) = v 1
      have hcomb : (sP : ℍ) * cP + (sM : ℍ) * cM = d := by
        simp only [cP, cM, ← mul_assoc, ← Quaternion.coe_mul]
        rw [mul_sub, mul_sub, ← mul_assoc, ← Quaternion.coe_mul, ← mul_assoc, ← Quaternion.coe_mul,
          show ((sP * (sP - sM)⁻¹ : ℝ) : ℍ) * d - ((sP * (sP - sM)⁻¹ * sM : ℝ) : ℍ) * v 0 +
              (((sM * (sP - sM)⁻¹ * sP : ℝ) : ℍ) * v 0 - ((sM * (sP - sM)⁻¹ : ℝ) : ℍ) * d) =
            ((sP * (sP - sM)⁻¹ - sM * (sP - sM)⁻¹ : ℝ) : ℍ) * d +
              ((sM * (sP - sM)⁻¹ * sP - sP * (sP - sM)⁻¹ * sM : ℝ) : ℍ) * v 0 by
            rw [Quaternion.coe_sub, Quaternion.coe_sub, sub_mul, sub_mul]; abel,
          show sP * (sP - sM)⁻¹ - sM * (sP - sM)⁻¹ = 1 by field_simp [hdet],
          show sM * (sP - sM)⁻¹ * sP - sP * (sP - sM)⁻¹ * sM = 0 by ring,
          Quaternion.coe_one, Quaternion.coe_zero, one_mul, zero_mul, add_zero]
      rw [hcomb, show d = -((lam : ℍ) * quatJ * v 1) from rfl, mul_neg, mul_neg,
        Quaternion.coe_commutes lam quatJ, mul_assoc quatJ (lam : ℍ), ← mul_assoc quatJ quatJ,
        quatJ_sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, ← Quaternion.coe_mul,
        inv_mul_cancel₀ hlam, Quaternion.coe_one, one_mul]
    have hv_eq : ![circleSolA M ρ k cP cM 0, circleSolB r M ρ k cP cM 0] = v := by
      funext i; fin_cases i <;> simp [hA0, hB0]
    have hαs := circleAlpha_shift (show M ≠ 0 by omega) hρ.ne' k cP cM 0
    have hβs := circleBeta_shift (show M ≠ 0 by omega) hρ.ne' k cP cM 0
    rw [zero_add] at hαs hβs; rw [hv_eq, zero_add] at hmono; rw [hmono]
    funext i; fin_cases i
    · change circleSolA M ρ k cP cM (ρ * M : ℕ) = (h : ℍ) * v 0
      rw [← hA0, circleSolA_def, circleSolA_def, hbase, hαs, zpow_zero,
        Quaternion.coeComplex_one, one_mul, Quaternion.coeComplex_coe, ← mul_assoc,
        ← Quaternion.coe_mul]
    · change circleSolB r M ρ k cP cM (ρ * M : ℕ) = (h : ℍ) * v 1
      rw [← hB0, circleSolB_def, circleSolB_def, hbase, hβs, zpow_zero,
        Quaternion.coeComplex_one, mul_one, Quaternion.coeComplex_coe, ← mul_assoc, ← mul_assoc,
        ← Quaternion.coe_mul, ← Quaternion.coe_mul, ← mul_assoc, ← Quaternion.coe_mul]
      congr 2; ring
  refine (isResonancePoint_iff_monodromyMatD_scalar hfper).2 ⟨h, hh, Matrix.ext fun i j ↦ ?_⟩
  have he0 := congrFun (hmulVec_eq ![1, 0]) i; have he1 := congrFun (hmulVec_eq ![0, 1]) i
  fin_cases j
  · fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using he0
  · fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using he1

/-- Sharp characterization of resonance points of a `\rho`-fold discrete circle with constant
polarisation (repaired , lines 888–891 of `CLO_discTori.tex`):
`\nu` is a resonance point of period `\rho M` if and only if
`\nu = \frac{1}{4\alpha}(1 - \cot^2(\pi/M)\tan^2(k\pi/(\rho M)))` for some `k \in \mathbb{Z}`
with `\sin(k\pi/(\rho M)) \neq 0` and `\cos(k\pi/(\rho M)) \neq 0`. -/
theorem discreteCircle_isResonancePoint_iff {r α : ℝ} {M ρ : ℕ} {ν : ℝ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) (hρ : 0 < ρ) :
    IsResonancePoint (discreteCircle r M) (circlePol α M) (ρ * M) ν ↔
      ∃ k : ℤ, Real.sin (k * Real.pi / (ρ * M)) ≠ 0 ∧ Real.cos (k * Real.pi / (ρ * M)) ≠ 0 ∧
        ν = nuRes α M ρ k :=
  ⟨discreteCircle_isResonancePoint_mp hr hα hM hρ,
    fun ⟨_, hsin, hcos, hν⟩ ↦ hν ▸ discreteCircle_isResonancePoint_mpr hr hα hM hρ hsin hcos⟩

/-- Exact cancellation formula `f_m + a_m b_m^{-1} = circleDarboux` (lines 919–921 of
`CLO_discTori.tex`). -/
theorem circleDarboux_eq_add_mul_inv {r : ℝ} {M ρ : ℕ} {k : ℤ}
    (hM : 2 < M) (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (cPlus cMinus : ℍ) (m : ℤ) :
    discreteCircle r M m +
        circleSolA M ρ k cPlus cMinus m * (circleSolB r M ρ k cPlus cMinus m)⁻¹ =
      circleDarboux r M ρ k cPlus cMinus m := by
  rw [circleDarboux_def, circleSolA_def, circleSolB_def]; congr 1
  set R : ℝ := Real.cos (Real.pi / M) / Real.cos (k * Real.pi / (ρ * M))
  set lam : ℝ := 2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M))
  set E : ℂ := Complex.exp (-(Real.pi * Complex.I * m / M))
  have hR : R ^ m ≠ 0 := zpow_ne_zero m (div_ne_zero (cos_pi_div_pos_of_two_lt hM).ne' hcos)
  have hpow : (Complex.exp (-(Real.pi * Complex.I / M)) * (R : ℂ)) ^ m = E * ((R ^ m : ℝ) : ℂ) := by
    rw [mul_zpow, ← Complex.exp_int_mul, Complex.ofReal_zpow]; congr 2; ring
  have hEinv : ((E⁻¹ : ℂ) : ℍ) = ((Complex.exp (Real.pi * Complex.I * m / M) : ℂ) : ℍ) := by
    congr 1; simp only [E, ← Complex.exp_neg, neg_neg]
  rw [hpow, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe, mul_inv_rev, mul_inv_rev,
    mul_inv_rev, inv_coeComplex, hEinv, coe_real_inv (R ^ m), coe_real_inv lam⁻¹, inv_inv]
  set αm := circleAlpha M ρ k cPlus cMinus m; set βm := circleBeta M ρ k cPlus cMinus m
  set Ep : ℍ := ((Complex.exp (Real.pi * Complex.I * m / M) : ℂ) : ℍ)
  simp only [mul_assoc]
  rw [mul_coe_real Ep lam, ← mul_assoc (((R ^ m)⁻¹ : ℝ) : ℍ) (lam : ℍ), ← Quaternion.coe_mul,
    mul_coe_real_mid βm⁻¹, mul_coe_real_mid αm, ← mul_assoc ((R ^ m : ℝ) : ℍ),
    ← Quaternion.coe_mul, ← mul_assoc (R ^ m), mul_inv_cancel₀ hR, one_mul,
    mul_coe_real_mid (E : ℍ)]

/-- Exact `\rho M`-periodicity of `circleDarboux`. -/
theorem circleDarboux_periodic (r : ℝ) (M ρ : ℕ) (k : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    circleDarboux r M ρ k cPlus cMinus (m + (ρ * M : ℕ)) =
      circleDarboux r M ρ k cPlus cMinus m := by
  by_cases hρM : ρ * M = 0
  · simp [hρM]
  · have hM := right_ne_zero_of_mul hρM; have hρ := left_ne_zero_of_mul hρM
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hEm_neg : Complex.exp (-(Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / M)) =
        (((-1 : ℝ) ^ ρ : ℝ) : ℂ) * Complex.exp (-(Real.pi * Complex.I * m / M)) := by
      rw [show -(Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / M) =
          -((ρ : ℂ) * Real.pi * Complex.I) + -(Real.pi * Complex.I * m / M) by
            push_cast; field_simp [hM']; ring,
        Complex.exp_add, Complex.exp_neg, exp_nat_pi_mul_I, ← Complex.ofReal_inv,
        ← inv_pow, inv_neg, inv_one]
    have hEm_pos : Complex.exp (Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / M) =
        (((-1 : ℝ) ^ ρ : ℝ) : ℂ) * Complex.exp (Real.pi * Complex.I * m / M) := by
      rw [show Real.pi * Complex.I * ((m + (ρ * M : ℕ) : ℤ) : ℂ) / M =
          (ρ : ℂ) * Real.pi * Complex.I + Real.pi * Complex.I * m / M by
            push_cast; field_simp [hM']; ring, Complex.exp_add, exp_nat_pi_mul_I]
    set sρ : ℍ := (((-1 : ℝ) ^ ρ : ℝ) : ℍ); set sk : ℍ := (((-1 : ℝ) ^ k : ℝ) : ℍ)
    have hβ_inv : (circleBeta M ρ k cPlus cMinus (m + (ρ * M : ℕ)))⁻¹ =
        (circleBeta M ρ k cPlus cMinus m)⁻¹ * sk := by
      rw [circleBeta_shift hM hρ k cPlus cMinus m, mul_inv_rev,
        show sk⁻¹ = sk by rw [coe_real_inv, ← inv_zpow, inv_neg, inv_one]]
    have hsign_k : sk * sk = 1 := by
      simp only [sk, ← Quaternion.coe_mul, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul,
        zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, Quaternion.coe_one]
    have hsign_ρ : sρ * sρ = 1 := by
      simp only [sρ, ← Quaternion.coe_mul, ← pow_add, ← two_mul, pow_mul,
        show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, Quaternion.coe_one]
    rw [circleDarboux_def, circleDarboux_def, discreteCircle_periodic, hEm_neg, hEm_pos,
      circleAlpha_shift hM hρ k cPlus cMinus m, hβ_inv, Quaternion.coeComplex_mul,
      Quaternion.coeComplex_mul, Quaternion.coeComplex_coe]; congr 1
    set Em := ((Complex.exp (-(Real.pi * Complex.I * m / M)) : ℂ) : ℍ)
    set αm := circleAlpha M ρ k cPlus cMinus m; set βm := circleBeta M ρ k cPlus cMinus m
    simp only [mul_assoc]
    rw [mul_coe_real_mid βm⁻¹ _ ((-1 : ℝ) ^ k), mul_coe_real_mid αm _ ((-1 : ℝ) ^ k),
      ← mul_assoc sk sk, hsign_k, one_mul, mul_coe_real_mid βm⁻¹ _ ((-1 : ℝ) ^ ρ),
      mul_coe_real_mid αm _ ((-1 : ℝ) ^ ρ), mul_coe_real_mid Em _ ((-1 : ℝ) ^ ρ),
      ← mul_assoc sρ sρ, hsign_ρ, one_mul]

/-- Whenever `circleSolA` and `circleSolB` are nowhere vanishing and `nuRes α M ρ k ≠ 0`,
`circleDarboux` is a Darboux transform of `discreteCircle r M`. -/
theorem circleDarboux_isCurveDarbouxPair {r α : ℝ} {M ρ : ℕ} {k : ℤ}
    (hr : r ≠ 0) (hα : α ≠ 0) (hM : 2 < M) (hρ : 0 < ρ)
    (hcos : Real.cos (k * Real.pi / (ρ * M)) ≠ 0) (hν : nuRes α M ρ k ≠ 0) {cPlus cMinus : ℍ}
    (ha : ∀ m, circleSolA M ρ k cPlus cMinus m ≠ 0)
    (hb : ∀ m, circleSolB r M ρ k cPlus cMinus m ≠ 0) :
    IsCurveDarbouxPair (discreteCircle r M) (circleDarboux r M ρ k cPlus cMinus)
      (circlePol α M) (nuRes α M ρ k) := by
  rw [← show (fun m ↦ discreteCircle r M m +
      circleSolA M ρ k cPlus cMinus m * (circleSolB r M ρ k cPlus cMinus m)⁻¹) =
      circleDarboux r M ρ k cPlus cMinus from
    funext fun m ↦ circleDarboux_eq_add_mul_inv hM hcos cPlus cMinus m]
  exact isLinearizedRiccati_darboux (discreteCircle_isPolarisedCurve hr hα hM)
    (circleSolA_circleSolB_isLinearizedRiccati hr hα hM hρ hcos cPlus cMinus)
    hν (nuRes_ne_circlePol hα hM hcos) ha hb
private lemma circleDarboux_planar_as_quatJ (r : ℝ) (M ρ : ℕ) (k : ℤ) (c₂ : ℂ) (m : ℤ) :
    circleDarboux r M ρ k quatJ (quatJ * (c₂ : ℍ)) m =
      quatJ * ((((r : ℂ) * circleExp M m -
        ((2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ) *
          circleExp M m *
          ((Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) +
            Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) * c₂) /
          (Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) *
              Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * c₂ +
            Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) *
              Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M))))) : ℂ) : ℍ) := by
  set B : ℝ := (k : ℝ) * Real.pi * m / (ρ * M)
  have hB2 : k * Real.pi * Complex.I * m / (ρ * M) = (B : ℂ) * Complex.I := by
    simp only [B]; push_cast; ring
  have hst2 : star (Complex.exp (k * Real.pi * Complex.I * m / (ρ * M))) =
      Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) := by
    rw [hB2, exp_ofReal_mul_I_star]; congr 1; ring
  have hst1 : star (Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M)))) =
      Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) := by rw [← hst2, star_star]
  have hαp : circleAlpha M ρ k quatJ (quatJ * (c₂ : ℍ)) m =
      quatJ * ((Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) +
        Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) * c₂ : ℂ) : ℍ) := by
    rw [circleAlpha_def, ← mul_assoc _ quatJ (c₂ : ℍ), coeComplex_mul_quatJ, coeComplex_mul_quatJ,
      hst1, hst2, mul_assoc quatJ, ← Quaternion.coeComplex_mul, ← mul_add,
      ← Quaternion.coeComplex_add]
  have hβp : circleBeta M ρ k quatJ (quatJ * (c₂ : ℍ)) m =
      -(((Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) *
          (Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) : ℂ) * c₂ +
        Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) *
          (Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) : ℂ) : ℂ) : ℍ)) := by
    rw [circleBeta_def, mul_assoc _ _ quatJ, mul_assoc _ _ (quatJ * (c₂ : ℍ)),
      ← mul_assoc _ quatJ (c₂ : ℍ), coeComplex_mul_quatJ, coeComplex_mul_quatJ, hst1, hst2, mul_add]
    have hqstep : ∀ (x : ℝ) (z : ℂ), quatJ * ((x : ℍ) * (quatJ * (z : ℍ))) =
        -(((x : ℂ) * z : ℂ) : ℍ) := fun x z ↦ by
      rw [mul_coe_real_mid quatJ, ← mul_assoc quatJ quatJ, quatJ_sq, neg_one_mul, mul_neg,
        ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul]
    rw [mul_assoc quatJ (Complex.exp _ : ℍ), ← Quaternion.coeComplex_mul, hqstep, hqstep, ← neg_add,
      ← Quaternion.coeComplex_add]; congr 2; ring
  set Em : ℂ := Complex.exp (-(Real.pi * Complex.I * m / M))
  set Ep : ℂ := Complex.exp (Real.pi * Complex.I * m / M)
  have hEstar : star Em = Ep := by
    simp only [Em, Ep]
    rw [show -(Real.pi * Complex.I * m / M) = (((-(Real.pi * m / M) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, exp_ofReal_mul_I_star]; congr 1; push_cast; ring
  have hEsq : Ep * Ep = circleExp M m := by rw [circleExp_def, ← Complex.exp_add]; congr 1; ring
  rw [circleDarboux_def, discreteCircle_def, hαp, hβp, inv_neg, inv_coeComplex]
  set lam : ℝ := 2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M))
  set w : ℂ := Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) +
    Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) * c₂
  set D : ℂ := Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) *
      Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * c₂ +
    Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) *
      Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M))
  have hterm : (lam : ℍ) * (Em : ℍ) * (quatJ * (w : ℍ)) * -(((D⁻¹ : ℂ) : ℍ)) * (Ep : ℍ) =
      -(quatJ * (((lam : ℂ) * circleExp M m * (w / D) : ℂ) : ℍ)) := by
    simp only [mul_neg, neg_mul]; congr 1; simp only [mul_assoc]
    rw [← mul_assoc (Em : ℍ) quatJ, coeComplex_mul_quatJ, hEstar, mul_assoc quatJ,
      ← mul_assoc (lam : ℍ) quatJ, Quaternion.coe_commutes lam quatJ, mul_assoc quatJ]
    congr 1; rw [← Quaternion.coeComplex_coe lam]
    simp only [← Quaternion.coeComplex_mul]; congr 1; rw [← hEsq, div_eq_mul_inv]; ring
  rw [hterm, ← sub_eq_add_neg, ← mul_sub, ← coeComplex_sub]

/-- Explicit closed-form parametrisation  (lines 929–934 of `CLO_discTori.tex`)
for closed Darboux transforms of discrete circles living in the `\mathbf{j}\mathbf{k}`-plane,
obtained by setting `c^+ = \mathbf{j}` and `c^- = \mathbf{j} c_2` (`c_2 \in \mathbb{C}`). -/
theorem circleDarboux_planar_eq {r : ℝ} {M ρ : ℕ} {k : ℤ} (hρ : 0 < ρ) (c₂ : ℂ) (m : ℤ)
    (hden : Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) *
          Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * c₂ +
        Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) *
          Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) ≠ 0) :
    circleDarboux r M ρ k quatJ (quatJ * (c₂ : ℍ)) m =
      -quatJ * (((r : ℂ) * circleExp M m *
        ((Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) *
            Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)) * c₂ +
          Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) *
            Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M))) /
        (Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M))) *
            Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M)) * c₂ +
          Complex.exp (k * Real.pi * Complex.I * m / (ρ * M)) *
            Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M)))) : ℂ) : ℍ) := by
  rw [circleDarboux_planar_as_quatJ, neg_mul, ← mul_neg, ← coeComplex_neg]; congr 2
  set zP : ℂ := Complex.exp (k * Real.pi * Complex.I * m / (ρ * M))
  set zM : ℂ := Complex.exp (-(k * Real.pi * Complex.I * m / (ρ * M)))
  set sP : ℝ := Real.sin (((ρ : ℝ) + k) * Real.pi / (ρ * M))
  set sM : ℝ := Real.sin (((ρ : ℝ) - k) * Real.pi / (ρ * M))
  set D : ℂ := zM * (sM : ℂ) * c₂ + zP * (sP : ℂ)
  have hsum_c : ((2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ) =
      (r : ℂ) * ((sP : ℂ) + (sM : ℂ)) := by
    exact_mod_cast (show 2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)) =
      r * (sP + sM) by simp only [sP, sM, add_angle_eq_pi_add hρ k, sub_angle_eq_pi_sub hρ k,
        Real.sin_add, Real.sin_sub]; ring)
  change (r : ℂ) * circleExp M m -
      ((2 * r * Real.sin (Real.pi / M) * Real.cos (k * Real.pi / (ρ * M)) : ℝ) : ℂ) *
        circleExp M m * ((zP + zM * c₂) / D) =
    -((r : ℂ) * circleExp M m * ((zM * (sP : ℂ) * c₂ + zP * (sM : ℂ)) / D))
  rw [hsum_c]; field_simp [hden]; simp only [D]; ring
theorem circleDarboux_planar_in_jk_plane (r : ℝ) (M ρ : ℕ) (k : ℤ) (c₂ : ℂ) (m : ℤ) :
    (circleDarboux r M ρ k quatJ (quatJ * (c₂ : ℍ)) m).re = 0 ∧
      (circleDarboux r M ρ k quatJ (quatJ * (c₂ : ℍ)) m).imI = 0 := by
  rw [circleDarboux_planar_as_quatJ]; exact ⟨quatJ_mul_coeComplex_re _, quatJ_mul_coeComplex_imI _⟩
theorem circleDarboux_planar_mem_imagSpace (r : ℝ) (M ρ : ℕ) (k : ℤ) (c₂ : ℂ) (m : ℤ) :
    circleDarboux r M ρ k quatJ (quatJ * (c₂ : ℍ)) m ∈ imagSpace :=
  mem_imagSpace_iff.2 (circleDarboux_planar_in_jk_plane r M ρ k c₂ m).1
theorem discreteCircle_example_hexagon :
    nuRes 1 6 1 2 = -2 ∧
      IsResonancePoint (discreteCircle 1 6) (circlePol 1 6) (1 * 6) (-2) ∧
      ¬ IsResonancePoint (discreteCircle 1 6) (circlePol 1 6) (1 * 6) (1 / 4) ∧
      IsCurveDarbouxPair (discreteCircle 1 6) (circleDarboux 1 6 1 2 quatJ 0)
        (circlePol 1 6) (-2) := by
  have harg : ((2 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) * (6 : ℕ)) = Real.pi / 3 := by push_cast; ring
  have hsin : Real.sin (((2 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) * (6 : ℕ))) ≠ 0 := by
    rw [harg, Real.sin_pi_div_three]; positivity
  have hcos : Real.cos (((2 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) * (6 : ℕ))) ≠ 0 := by
    rw [harg, Real.cos_pi_div_three]; norm_num
  have hnu : nuRes 1 6 1 2 = -2 := by
    rw [nuRes_def, harg, show Real.pi / (6 : ℕ) = Real.pi / 6 by push_cast; rfl,
      Real.tan_pi_div_six, Real.tan_pi_div_three, inv_div, div_one, Real.sq_sqrt (by norm_num)]
    norm_num
  have hres : IsResonancePoint (discreteCircle 1 6) (circlePol 1 6) (1 * 6) (-2) :=
    (discreteCircle_isResonancePoint_iff (by norm_num) (by norm_num) (by decide) (by decide)).2
      ⟨2, hsin, hcos, hnu.symm⟩
  have hnotres : ¬ IsResonancePoint (discreteCircle 1 6) (circlePol 1 6) (1 * 6) (1 / 4) := by
    simpa using discreteCircle_not_isResonancePoint_quarter (r := 1) (α := 1) (M := 6) (ρ := 1)
      (by norm_num) (by norm_num) (by decide) (by decide)
  have ha : ∀ m, circleSolA 6 1 2 quatJ 0 m ≠ 0 := fun m ↦ by
    rw [circleSolA_ne_zero_iff (by decide) hcos, circleAlpha_def, mul_zero, add_zero]
    exact mul_ne_zero (mt coeComplex_eq_zero_iff.mp (Complex.exp_ne_zero _)) quatJ_ne_zero
  have hb : ∀ m, circleSolB 1 6 1 2 quatJ 0 m ≠ 0 := fun m ↦ by
    rw [circleSolB_ne_zero_iff (by norm_num) (by decide) hcos, circleBeta_def, mul_zero, add_zero]
    have hsin3 : Real.sin (((1 : ℕ) + (2 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) * (6 : ℕ))) ≠ 0 := by
      rw [show (((1 : ℕ) + (2 : ℤ) : ℝ) * Real.pi / ((1 : ℕ) * (6 : ℕ))) = Real.pi / 2 by
        push_cast; ring, Real.sin_pi_div_two]; norm_num
    exact mul_ne_zero quatJ_ne_zero (mul_ne_zero (mul_ne_zero (mt Quaternion.coe_inj.mp hsin3)
      (mt coeComplex_eq_zero_iff.mp (Complex.exp_ne_zero _))) quatJ_ne_zero)
  refine ⟨hnu, hres, hnotres, ?_⟩; rw [← hnu]
  exact circleDarboux_isCurveDarbouxPair (by norm_num) (by norm_num) (by decide) (by decide)
    hcos (by rw [hnu]; norm_num) ha hb

end ResonanceAndParametrisations
end Papers.arxiv_2401_06570
