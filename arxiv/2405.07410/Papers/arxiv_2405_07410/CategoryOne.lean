module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Ni, Yihao Zhao, Zhonghan Hu,
   "Non-unique Hamiltonians for Discrete Symplectic Dynamics", arXiv:2405.07410,
   https://arxiv.org/abs/2405.07410, DOI: https://doi.org/10.1063/5.0221014. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07410.HamiltonianFlow
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Multivalued Complex Logarithm and Category i Shadow Hamiltonians

Multivalued complex logarithm and complete Category i classification of time-independent quadratic
shadow Hamiltonians for `2 × 2` symplectic transition matrices `R` with distinct eigenvalues
(`(R₁ + R₄)^2 ≠ 4`, `det R = 1`), proved under standard Lean axioms (`arXiv:2405.07410`):

1. **Multivalued complex logarithm**:
   `multivaluedLog y m = Complex.log y + (2 * m * Real.pi) * Complex.I` (`m : ℤ`), together with
   its forward exponential identity `exp (multivaluedLog y m) = y`, the exhaustiveness converse
   for solutions of `exp x = y`, injectivity in `m`, and vanishing characterization.
2. **Category i matrix logarithm and binomial shadow Hamiltonian**:
   - Existence of reciprocal nonzero eigenvalues `y, y⁻¹` satisfying `y + y⁻¹ = R₁ + R₄` and
     `(y • 1 - R).det = (y⁻¹ • 1 - R).det = 0`, with `y ≠ y⁻¹` when `(R₁ + R₄)^2 ≠ 4`.
   - Traceless logarithm `categoryOneLogMatrix R y m`, shadow Hamiltonian
     `categoryOneHamiltonian R y τ q p m`, forward exponential identity `exp Z(m) = R`,
     exhaustiveness converse for every traceless `Z` with `exp Z = R`, and infinite multiplicity
     for distinct integers `m : ℤ`.
3. **Real vs. complex Subcases i-a, i-b, and i-c**:
   - **Subcase i-a (`|R₁ + R₄| < 2`)**: unit-modulus eigenvalues `‖y‖ = 1`, `y⁻¹ = star y`,
     `arg y ∉ {0, π}`, purely real matrix logarithm `Z_R` and real-valued Hamiltonians for all
     `m : ℤ`, satisfying `SatisfiesRealCanonicalEquations` and exact coincidence with
     `discreteStep`.
   - **Subcase i-b (`R₁ + R₄ > 2`)**: `H(τ, q, p | m)` is real for `m = 0` and non-real for
     `m ≠ 0`, and `Z_R(0)` is the unique real traceless matrix logarithm of `R`.
   - **Subcase i-c (`R₁ + R₄ < -2`)**: `H(τ, q, p | m)` is non-real for every `m : ℤ`, and no
     real traceless matrix logarithm of `R` exists.

## Main declarations

* `Papers.arxiv_2405_07410.multivaluedLog`,
  `Papers.arxiv_2405_07410.exp_multivaluedLog`,
  `Papers.arxiv_2405_07410.exists_int_eq_multivaluedLog_of_exp_eq`,
  `Papers.arxiv_2405_07410.multivaluedLog_injective`: multivalued complex logarithm.
* `Papers.arxiv_2405_07410.categoryOneLogMatrix`,
  `Papers.arxiv_2405_07410.categoryOneHamiltonian`,
  `Papers.arxiv_2405_07410.exists_eigenvalue_of_det_eq_one`,
  `Papers.arxiv_2405_07410.exp_categoryOneLogMatrix`,
  `Papers.arxiv_2405_07410.exists_int_eq_categoryOneLogMatrix_of_exp_eq`,
  `Papers.arxiv_2405_07410.categoryOneHamiltonian_injective_int`: Category i forward and
  converse classification.
* `Papers.arxiv_2405_07410.norm_eq_one_and_inv_eq_star_of_abs_trace_lt_two`,
  `Papers.arxiv_2405_07410.categoryOneLogMatrix_im_eq_zero_of_abs_trace_lt_two`,
  `Papers.arxiv_2405_07410.categoryOneHamiltonian_im_eq_zero_of_abs_trace_lt_two`,
  `Papers.arxiv_2405_07410.categoryOneHamiltonian_case_ia_real_flow`: Subcase i-a.
* `Papers.arxiv_2405_07410.categoryOneHamiltonian_case_ib`,
  `Papers.arxiv_2405_07410.unique_real_traceless_log_of_two_lt_trace`: Subcase i-b.
* `Papers.arxiv_2405_07410.categoryOneHamiltonian_case_ic`,
  `Papers.arxiv_2405_07410.not_exists_real_traceless_log_of_trace_lt_neg_two`: Subcase i-c.

## Source correspondence

* `nonunique.tex`:
  * `\label{eq:log1}` (`nonunique.tex:61`): `multivaluedLog`, `exp_multivaluedLog`,
    `exists_int_eq_multivaluedLog_of_exp_eq`.
  * `\label{eq:h1}` (`nonunique.tex:59`) and `\label{eq:z2}` (`nonunique.tex:108`):
    `categoryOneLogMatrix`, `categoryOneHamiltonian`, `exp_categoryOneLogMatrix`,
    `exists_int_eq_categoryOneLogMatrix_of_exp_eq`, `categoryOneHamiltonian_injective_int`.
  * Subcase i-a (`nonunique.tex:63-67`): `norm_eq_one_and_inv_eq_star_of_abs_trace_lt_two`,
    `categoryOneLogMatrix_im_eq_zero_of_abs_trace_lt_two`,
    `categoryOneHamiltonian_im_eq_zero_of_abs_trace_lt_two`,
    `categoryOneHamiltonian_case_ia_real_flow`.
  * Subcase i-b (`nonunique.tex:68`): `categoryOneHamiltonian_case_ib`,
    `unique_real_traceless_log_of_two_lt_trace`.
  * Subcase i-c (`nonunique.tex:69`): `categoryOneHamiltonian_case_ic`,
    `not_exists_real_traceless_log_of_trace_lt_neg_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_07410

open Matrix NormedSpace

section MultivaluedLog

/-- Multivalued complex logarithm `log |y| + i (arg y + 2 m π)` for `y : ℂ` and integer
branch index `m : ℤ`. -/
noncomputable def multivaluedLog (y : ℂ) (m : ℤ) : ℂ :=
  Complex.log y + (2 * m * Real.pi) * Complex.I

/-- Definitional unfolding of `multivaluedLog`. -/
theorem multivaluedLog_def (y : ℂ) (m : ℤ) :
    multivaluedLog y m = Complex.log y + (2 * m * Real.pi) * Complex.I := by rfl

/-- The principal branch (`m = 0`) of `multivaluedLog` coincides with `Complex.log`. -/
@[simp] theorem multivaluedLog_zero (y : ℂ) :
    multivaluedLog y 0 = Complex.log y := by
  simp [multivaluedLog_def]

/-- Decomposition of `multivaluedLog y m` into real part `Real.log ‖y‖` and imaginary part
`Complex.arg y + 2 * m * Real.pi` with `-Real.pi < Complex.arg y ≤ Real.pi`. -/
theorem multivaluedLog_eq_re_add_im (y : ℂ) (m : ℤ) :
    multivaluedLog y m =
      (Real.log ‖y‖ : ℂ) + ((Complex.arg y + 2 * m * Real.pi : ℝ) : ℂ) * Complex.I ∧
      -Real.pi < Complex.arg y ∧ Complex.arg y ≤ Real.pi := by
  refine ⟨?_, Complex.neg_pi_lt_arg y, Complex.arg_le_pi y⟩
  rw [multivaluedLog_def, ← Complex.log_re, ← Complex.log_im]
  apply Complex.ext <;> simp

/-- For every `y ≠ 0` and `m : ℤ`, `Complex.exp (multivaluedLog y m) = y`. -/
theorem exp_multivaluedLog {y : ℂ} (hy : y ≠ 0) (m : ℤ) :
    Complex.exp (multivaluedLog y m) = y := by
  rw [multivaluedLog_def, Complex.exp_add, Complex.exp_log hy]
  have hper : Complex.exp ((2 * m * Real.pi) * Complex.I) = 1 := by
    have h1 : ((2 * m * Real.pi) * Complex.I) = (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  rw [hper, mul_one]

/-- Exhaustiveness converse for `multivaluedLog`: every complex solution `x` to `Complex.exp x = y`
with `y ≠ 0` equals `multivaluedLog y m` for some `m : ℤ`. -/
theorem exists_int_eq_multivaluedLog_of_exp_eq {y x : ℂ} (hy : y ≠ 0)
    (hx : Complex.exp x = y) :
    ∃ m : ℤ, x = multivaluedLog y m := by
  have hexp : Complex.exp x = Complex.exp (Complex.log y) := by
    rw [hx, Complex.exp_log hy]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨m, ?_⟩
  rw [hm, multivaluedLog_def]
  ring

/-- Different integer branches `m : ℤ` yield distinct values of `multivaluedLog y m`. -/
theorem multivaluedLog_injective (y : ℂ) : Function.Injective (multivaluedLog y) := by
  intro m₁ m₂ h
  have him_val (m : ℤ) :
      (multivaluedLog y m).im = (Complex.log y).im + 2 * (m : ℝ) * Real.pi := by
    have hc : (2 : ℂ) * (m : ℂ) * (Real.pi : ℂ) = ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ) := by
      push_cast; rfl
    rw [multivaluedLog_def, Complex.add_im, hc, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  have him : (Complex.log y).im + 2 * (m₁ : ℝ) * Real.pi =
      (Complex.log y).im + 2 * (m₂ : ℝ) * Real.pi := by
    simpa only [him_val] using congr_arg Complex.im h
  have hm : (m₁ : ℝ) = (m₂ : ℝ) := by
    have hdiff : ((m₁ : ℝ) - (m₂ : ℝ)) * (2 * Real.pi) = 0 := by linear_combination him
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hdiff).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  exact Int.cast_injective hm

/-- `multivaluedLog y m` vanishes if and only if `y = 1` and `m = 0`. -/
theorem multivaluedLog_eq_zero_iff {y : ℂ} (hy : y ≠ 0) (m : ℤ) :
    multivaluedLog y m = 0 ↔ y = 1 ∧ m = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hy1, hm0⟩ ↦ by simp [multivaluedLog_def, hy1, hm0]⟩
  have hy1 : y = 1 := by
    rw [← exp_multivaluedLog hy m, h, Complex.exp_zero]
  refine ⟨hy1, ?_⟩
  apply multivaluedLog_injective y
  rw [h, hy1, multivaluedLog_zero]
  simp

end MultivaluedLog

section CategoryOne

/-- Category i matrix logarithm `(log(y, m) / (y - y⁻¹)) • (2 • R - (R₁ + R₄) • 1)` for a `2 × 2`
matrix `R` with distinct eigenvalues. -/
noncomputable def categoryOneLogMatrix (R : Matrix (Fin 2) (Fin 2) ℂ) (y : ℂ) (m : ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (multivaluedLog y m / (y - y⁻¹)) • ((2 : ℂ) • R - (R 0 0 + R 1 1) • 1)

/-- Definitional unfolding of `categoryOneLogMatrix`. -/
theorem categoryOneLogMatrix_def (R : Matrix (Fin 2) (Fin 2) ℂ) (y : ℂ) (m : ℤ) :
    categoryOneLogMatrix R y m =
      (multivaluedLog y m / (y - y⁻¹)) • ((2 : ℂ) • R - (R 0 0 + R 1 1) • 1) := by rfl

/-- Category i binomial shadow Hamiltonian
`(log(y, m) / (y - y⁻¹)) * (R₂ p^2 - R₃ q^2 + (R₁ - R₄) p q) / τ`. -/
noncomputable def categoryOneHamiltonian (R : Matrix (Fin 2) (Fin 2) ℂ) (y τ q p : ℂ)
    (m : ℤ) : ℂ :=
  (multivaluedLog y m / (y - y⁻¹)) *
    ((R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + (R 0 0 - R 1 1) * p * q) / τ)

/-- Definitional unfolding of `categoryOneHamiltonian`. -/
theorem categoryOneHamiltonian_def (R : Matrix (Fin 2) (Fin 2) ℂ) (y τ q p : ℂ) (m : ℤ) :
    categoryOneHamiltonian R y τ q p m =
      (multivaluedLog y m / (y - y⁻¹)) *
        ((R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + (R 0 0 - R 1 1) * p * q) / τ) := by rfl

/-- Evaluation lemma for `categoryOneHamiltonian`. -/
@[simp] theorem categoryOneHamiltonian_apply (R : Matrix (Fin 2) (Fin 2) ℂ) (y τ q p : ℂ)
    (m : ℤ) :
    categoryOneHamiltonian R y τ q p m =
      (multivaluedLog y m / (y - y⁻¹)) *
        ((R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + (R 0 0 - R 1 1) * p * q) / τ) := by rfl

/-- Every `categoryOneLogMatrix R y m` has zero trace. -/
theorem trace_categoryOneLogMatrix (R : Matrix (Fin 2) (Fin 2) ℂ) (y : ℂ) (m : ℤ) :
    Matrix.trace (categoryOneLogMatrix R y m) = 0 := by
  simp only [categoryOneLogMatrix_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  have htr : Matrix.trace R = R 0 0 + R 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  rw [htr]
  ring

/-- `generalShadowHamiltonian` evaluated on `categoryOneLogMatrix R y m` coincides identically
with `categoryOneHamiltonian R y τ q p m`. -/
theorem generalShadowHamiltonian_categoryOneLogMatrix (R : Matrix (Fin 2) (Fin 2) ℂ)
    (y τ q p : ℂ) (m : ℤ) :
    generalShadowHamiltonian (categoryOneLogMatrix R y m) τ q p =
      categoryOneHamiltonian R y τ q p m := by
  simp only [generalShadowHamiltonian_def, categoryOneLogMatrix_def, categoryOneHamiltonian_def,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, zero_ne_one,
    one_ne_zero, smul_eq_mul]
  ring

/-- Every `2 × 2` complex matrix `R` with `det R = 1` admits a nonzero eigenvalue `y : ℂ` with
`y + y⁻¹ = R 0 0 + R 1 1`, `(y • 1 - R).det = 0`, `(y⁻¹ • 1 - R).det = 0`, and `y ≠ y⁻¹`
whenever `(R 0 0 + R 1 1) ^ 2 ≠ 4`. -/
theorem exists_eigenvalue_of_det_eq_one {R : Matrix (Fin 2) (Fin 2) ℂ} (hdet : R.det = 1) :
    ∃ y : ℂ, y ≠ 0 ∧ y + y⁻¹ = R 0 0 + R 1 1 ∧ (y • 1 - R).det = 0 ∧
      (y⁻¹ • 1 - R).det = 0 ∧ ((R 0 0 + R 1 1) ^ 2 ≠ 4 → y ≠ y⁻¹) := by
  set tr := R 0 0 + R 1 1
  obtain ⟨δ, hδ⟩ := exists_complex_sq_eq (tr ^ 2 - 4)
  set y := (tr + δ) / 2
  have hy_quad : y ^ 2 - tr * y + 1 = 0 := by
    have h1 : (2 * y - tr) ^ 2 = tr ^ 2 - 4 := by
      have h2y : 2 * y - tr = δ := by dsimp only [y]; ring
      rw [h2y, hδ]
    linear_combination (1 / 4 : ℂ) * h1
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy_quad
    norm_num at hy_quad
  have hchar : ∀ x : ℂ, (x • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R).det = x ^ 2 - tr * x + 1 := by
    intro x
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, smul_eq_mul, mul_one]
    have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdet
    linear_combination hdet'
  have hdet_y : (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R).det = 0 := by
    rw [hchar y]
    exact hy_quad
  have hdet_inv : (y⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - R).det = 0 := by
    rw [hchar (y⁻¹)]
    apply mul_left_cancel₀ (pow_ne_zero 2 hy0)
    calc y ^ 2 * ((y⁻¹) ^ 2 - tr * y⁻¹ + 1)
        = (y * y⁻¹) ^ 2 - tr * (y * (y * y⁻¹)) + y ^ 2 := by ring
      _ = 1 ^ 2 - tr * (y * 1) + y ^ 2 := by rw [mul_inv_cancel₀ hy0]
      _ = y ^ 2 - tr * y + 1 := by ring
      _ = 0 := hy_quad
      _ = y ^ 2 * 0 := (mul_zero _).symm
  have hy_sum : y + y⁻¹ = tr := by
    field_simp [hy0]
    linear_combination hy_quad
  refine ⟨y, hy0, hy_sum, hdet_y, hdet_inv, fun hne hsame ↦ hne ?_⟩
  calc tr ^ 2 = (y + y⁻¹) ^ 2 := by rw [hy_sum]
    _ = (y - y⁻¹) ^ 2 + 4 * (y * y⁻¹) := by ring
    _ = 4 := by rw [mul_inv_cancel₀ hy0, mul_one, ← hsame, sub_self, sq, zero_mul, zero_add]

private lemma sub_inv_ne_zero_of_trace_sq_ne_four {tr y : ℂ} (hne : tr ^ 2 ≠ 4)
    (hy0 : y ≠ 0) (hy_sum : y + y⁻¹ = tr) :
    y - y⁻¹ ≠ 0 := by
  intro hdiff
  apply hne
  rw [← hy_sum]
  calc (y + y⁻¹) ^ 2 = (y - y⁻¹) ^ 2 + 4 * (y * y⁻¹) := by ring
    _ = 0 ^ 2 + 4 * 1 := by rw [hdiff, mul_inv_cancel₀ hy0]
    _ = 4 := by ring

/-- Category i matrix logarithm theorem: for any `2 × 2` complex matrix `R` with `det R = 1`,
`(R 0 0 + R 1 1) ^ 2 ≠ 4`, and nonzero eigenvalue `y` satisfying `y + y⁻¹ = R 0 0 + R 1 1`,
`NormedSpace.exp (categoryOneLogMatrix R y m) = R` for every `m : ℤ`. -/
theorem exp_categoryOneLogMatrix {R : Matrix (Fin 2) (Fin 2) ℂ} (hdet : R.det = 1)
    (hne : (R 0 0 + R 1 1) ^ 2 ≠ 4) {y : ℂ} (hy0 : y ≠ 0) (hy_sum : y + y⁻¹ = R 0 0 + R 1 1)
    (m : ℤ) :
    NormedSpace.exp (categoryOneLogMatrix R y m) = R := by
  have hy_diff : y - y⁻¹ ≠ 0 := sub_inv_ne_zero_of_trace_sq_ne_four hne hy0 hy_sum
  set ω := multivaluedLog y m
  have hω0 : ω ≠ 0 := by
    intro h0
    have hy1 : y = 1 := (multivaluedLog_eq_zero_iff hy0 m).mp h0 |>.1
    apply hy_diff
    rw [hy1, inv_one, sub_self]
  set c := ω / (y - y⁻¹)
  have hZ_mat : categoryOneLogMatrix R y m =
      mat2 (c * (R 0 0 - R 1 1)) (c * (2 * R 0 1)) (c * (2 * R 1 0))
        (-(c * (R 0 0 - R 1 1))) := by
    have hR2 : (2 : ℂ) • R - (R 0 0 + R 1 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        mat2 (R 0 0 - R 1 1) (2 * R 0 1) (2 * R 1 0) (-(R 0 0 - R 1 1)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [categoryOneLogMatrix_def, hR2, mat2_smul]
    simp only [smul_eq_mul, mul_neg]
    rfl
  have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hsq : (c * (R 0 0 - R 1 1)) ^ 2 + (c * (2 * R 0 1)) * (c * (2 * R 1 0)) = ω ^ 2 := by
    have hdisc : (R 0 0 - R 1 1) ^ 2 + 4 * R 0 1 * R 1 0 = (y - y⁻¹) ^ 2 := by
      calc (R 0 0 - R 1 1) ^ 2 + 4 * R 0 1 * R 1 0
          = (R 0 0 + R 1 1) ^ 2 - 4 * (R 0 0 * R 1 1 - R 0 1 * R 1 0) := by ring
        _ = (y + y⁻¹) ^ 2 - 4 * 1 := by rw [hy_sum, hdet']
        _ = (y + y⁻¹) ^ 2 - 4 * (y * y⁻¹) := by rw [mul_inv_cancel₀ hy0]
        _ = (y - y⁻¹) ^ 2 := by ring
    calc (c * (R 0 0 - R 1 1)) ^ 2 + (c * (2 * R 0 1)) * (c * (2 * R 1 0))
        = c ^ 2 * ((R 0 0 - R 1 1) ^ 2 + 4 * R 0 1 * R 1 0) := by ring
      _ = (ω / (y - y⁻¹)) ^ 2 * (y - y⁻¹) ^ 2 := by rw [hdisc]
      _ = ω ^ 2 / (y - y⁻¹) ^ 2 * (y - y⁻¹) ^ 2 := by rw [div_pow]
      _ = ω ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hy_diff)
  rw [hZ_mat, exp_traceless_eq_cosh_sinh hω0 hsq, ← hZ_mat]
  have hexp_ω : Complex.exp ω = y := exp_multivaluedLog hy0 m
  have hexp_neg_ω : Complex.exp (-ω) = y⁻¹ := by rw [Complex.exp_neg, hexp_ω]
  have hcosh : Complex.cosh ω = (R 0 0 + R 1 1) / 2 := by
    rw [Complex.cosh, hexp_ω, hexp_neg_ω, hy_sum]
  have hsinh : Complex.sinh ω / ω = (y - y⁻¹) / (2 * ω) := by
    rw [Complex.sinh, hexp_ω, hexp_neg_ω]
    ring
  rw [hcosh, hsinh, categoryOneLogMatrix_def, smul_smul]
  have hcoeff : (y - y⁻¹) / (2 * ω) * (ω / (y - y⁻¹)) = (1 / 2 : ℂ) := by
    calc (y - y⁻¹) / (2 * ω) * (ω / (y - y⁻¹))
        = ((y - y⁻¹) / (y - y⁻¹)) * (ω / ω) * (1 / 2) := by ring
      _ = 1 * 1 * (1 / 2) := by rw [div_self hy_diff, div_self hω0]
      _ = 1 / 2 := by ring
  rw [hcoeff, smul_sub, smul_smul, smul_smul]
  have hc1 : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  have hc2 : (1 / 2 : ℂ) * (R 0 0 + R 1 1) = (R 0 0 + R 1 1) / 2 := by ring
  rw [hc1, hc2, one_smul]
  abel

/-- Category i exhaustiveness converse: if `(R 0 0 + R 1 1) ^ 2 ≠ 4`, `y ≠ 0` satisfies
`y + y⁻¹ = R 0 0 + R 1 1`, and `Z` is any traceless `2 × 2` complex matrix satisfying
`NormedSpace.exp Z = R`, then `Z = categoryOneLogMatrix R y m` for some `m : ℤ`. -/
theorem exists_int_eq_categoryOneLogMatrix_of_exp_eq
    {R Z : Matrix (Fin 2) (Fin 2) ℂ} (hne : (R 0 0 + R 1 1) ^ 2 ≠ 4)
    {y : ℂ} (hy0 : y ≠ 0) (hy_sum : y + y⁻¹ = R 0 0 + R 1 1)
    (htrZ : Matrix.trace Z = 0) (hexp : NormedSpace.exp Z = R) :
    ∃ m : ℤ, Z = categoryOneLogMatrix R y m := by
  have hy_diff : y - y⁻¹ ≠ 0 := sub_inv_ne_zero_of_trace_sq_ne_four hne hy0 hy_sum
  have htrZ' : Z 1 1 = -Z 0 0 := by
    have h0 : Z 0 0 + Z 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htrZ
    exact eq_neg_of_add_eq_zero_right h0
  have hZ_mat : Z = mat2 (Z 0 0) (Z 0 1) (Z 1 0) (-(Z 0 0)) := by
    conv_lhs => rw [← mat2_eta Z]
    rw [htrZ']
  obtain ⟨ω₀, hω₀⟩ := exists_complex_sq_eq (Z 0 0 ^ 2 + Z 0 1 * Z 1 0)
  have hω₀_ne : ω₀ ≠ 0 := by
    intro h0
    have hnilp : Z 0 0 ^ 2 + Z 0 1 * Z 1 0 = 0 := by rw [← hω₀, h0, sq, zero_mul]
    have hR : R = 1 + Z := by
      rw [← hexp, hZ_mat, exp_traceless_eq_one_add hnilp, ← hZ_mat]
    have htrR : R 0 0 + R 1 1 = 2 := by
      have htr1 : Matrix.trace R = Matrix.trace (1 + Z) := congr_arg Matrix.trace hR
      have htrL : Matrix.trace R = R 0 0 + R 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
      have htrR' : Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℂ) + Z) = 2 := by
        rw [Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, htrZ, add_zero]
        norm_num
      rw [← htrL, htr1, htrR']
    apply hne
    rw [htrR]
    norm_num
  have hR_cosh_sinh0 : R = Complex.cosh ω₀ • 1 + (Complex.sinh ω₀ / ω₀) • Z := by
    rw [← hexp, hZ_mat, exp_traceless_eq_cosh_sinh hω₀_ne hω₀.symm, ← hZ_mat]
  have hcosh_eq : 2 * Complex.cosh ω₀ = y + y⁻¹ := by
    have htr_R : Matrix.trace R = 2 * Complex.cosh ω₀ := by
      rw [hR_cosh_sinh0, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, htrZ, smul_zero, add_zero, smul_eq_mul]
      norm_num; ring
    have htr_R2 : Matrix.trace R = R 0 0 + R 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
    calc 2 * Complex.cosh ω₀ = Matrix.trace R := htr_R.symm
      _ = R 0 0 + R 1 1 := htr_R2
      _ = y + y⁻¹ := hy_sum.symm
  have hexp_or : Complex.exp ω₀ = y ∨ Complex.exp ω₀ = y⁻¹ := by
    have hquad : (Complex.exp ω₀ - y) * (Complex.exp ω₀ - y⁻¹) = 0 := by
      have h1 : Complex.exp ω₀ + Complex.exp (-ω₀) = y + y⁻¹ := by
        rw [Complex.cosh] at hcosh_eq
        linear_combination hcosh_eq
      have hmul : (Complex.exp ω₀ + Complex.exp (-ω₀)) * Complex.exp ω₀ =
          (y + y⁻¹) * Complex.exp ω₀ := by rw [h1]
      rw [Complex.exp_neg, add_mul, inv_mul_cancel₀ (Complex.exp_ne_zero ω₀)] at hmul
      calc (Complex.exp ω₀ - y) * (Complex.exp ω₀ - y⁻¹)
          = Complex.exp ω₀ ^ 2 - (y + y⁻¹) * Complex.exp ω₀ + y * y⁻¹ := by ring
        _ = Complex.exp ω₀ ^ 2 - (y + y⁻¹) * Complex.exp ω₀ + 1 := by rw [mul_inv_cancel₀ hy0]
        _ = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp hquad with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  have hω_ex : ∃ ω : ℂ, ω ≠ 0 ∧ Z 0 0 ^ 2 + Z 0 1 * Z 1 0 = ω ^ 2 ∧ Complex.exp ω = y := by
    rcases hexp_or with h | h
    · exact ⟨ω₀, hω₀_ne, hω₀.symm, h⟩
    · refine ⟨-ω₀, neg_ne_zero.mpr hω₀_ne, by rw [neg_sq, hω₀], ?_⟩
      rw [Complex.exp_neg, h, inv_inv]
  obtain ⟨ω, hω0, hωsq, hexp_ω⟩ := hω_ex
  obtain ⟨m, hm⟩ := exists_int_eq_multivaluedLog_of_exp_eq hy0 hexp_ω
  refine ⟨m, ?_⟩
  have hR_eq : R = Complex.cosh ω • 1 + (Complex.sinh ω / ω) • Z := by
    rw [← hexp, hZ_mat, exp_traceless_eq_cosh_sinh hω0 hωsq, ← hZ_mat]
  have hexp_neg_ω : Complex.exp (-ω) = y⁻¹ := by rw [Complex.exp_neg, hexp_ω]
  have hcosh : Complex.cosh ω = (R 0 0 + R 1 1) / 2 := by
    rw [Complex.cosh, hexp_ω, hexp_neg_ω, hy_sum]
  have hsinh : Complex.sinh ω / ω = (y - y⁻¹) / (2 * ω) := by
    rw [Complex.sinh, hexp_ω, hexp_neg_ω]
    ring
  have hZ_lhs : (2 : ℂ) • R - (R 0 0 + R 1 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((y - y⁻¹) / ω) • Z := by
    have h2R : (2 : ℂ) • R =
        (R 0 0 + R 1 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((y - y⁻¹) / ω) • Z := by
      calc (2 : ℂ) • R
          = (2 : ℂ) • (Complex.cosh ω • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (Complex.sinh ω / ω) • Z) := by rw [hR_eq]
        _ = (2 : ℂ) • (((R 0 0 + R 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              ((y - y⁻¹) / (2 * ω)) • Z) := by rw [hcosh, hsinh]
        _ = (2 * ((R 0 0 + R 1 1) / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              (2 * ((y - y⁻¹) / (2 * ω))) • Z := by rw [smul_add, smul_smul, smul_smul]
        _ = (R 0 0 + R 1 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((y - y⁻¹) / ω) • Z := by
              have hc1 : (2 : ℂ) * ((R 0 0 + R 1 1) / 2) = R 0 0 + R 1 1 := by ring
              have hc2 : (2 : ℂ) * ((y - y⁻¹) / (2 * ω)) = (y - y⁻¹) / ω := by ring
              rw [hc1, hc2]
    rw [h2R, add_sub_cancel_left]
  rw [categoryOneLogMatrix_def, ← hm, hZ_lhs, smul_smul]
  have hcoeff : (ω / (y - y⁻¹)) * ((y - y⁻¹) / ω) = 1 := by
    calc (ω / (y - y⁻¹)) * ((y - y⁻¹) / ω)
        = (ω / ω) * ((y - y⁻¹) / (y - y⁻¹)) := by ring
      _ = 1 * 1 := by rw [div_self hω0, div_self hy_diff]
      _ = 1 := one_mul 1
  rw [hcoeff, one_smul]

private lemma exists_real_point_quad_ne_zero {R : Matrix (Fin 2) (Fin 2) ℂ} (hdet : R.det = 1)
    (hne : (R 0 0 + R 1 1) ^ 2 ≠ 4) :
    ∃ q p : ℝ,
      R 0 1 * (p : ℂ) ^ 2 - R 1 0 * (q : ℂ) ^ 2 + (R 0 0 - R 1 1) * (p : ℂ) * (q : ℂ) ≠ 0 := by
  have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hquad_ne : ¬ (R 0 1 = 0 ∧ R 1 0 = 0 ∧ R 0 0 - R 1 1 = 0) := by
    rintro ⟨h01, h10, hdiff⟩
    apply hne
    have h1 : (R 0 0 + R 1 1) ^ 2 =
        (R 0 0 - R 1 1) ^ 2 + 4 * (R 0 0 * R 1 1 - R 0 1 * R 1 0) + 4 * R 0 1 * R 1 0 := by ring
    rw [h1, hdiff, hdet', h01, h10]
    ring
  by_cases h01 : R 0 1 ≠ 0
  · exact ⟨0, 1, by simp [h01]⟩
  · push Not at h01
    by_cases h10 : R 1 0 ≠ 0
    · exact ⟨1, 0, by simp [h10]⟩
    · push Not at h10
      have hdiff : R 0 0 - R 1 1 ≠ 0 := fun hd ↦ hquad_ne ⟨h01, h10, hd⟩
      exact ⟨1, 1, by simp [h01, h10, hdiff]⟩

/-- Infinite multiplicity in Category i: for any `R` with `det R = 1`, `(R 0 0 + R 1 1) ^ 2 ≠ 4`,
nonzero eigenvalue `y` (`y + y⁻¹ = R 0 0 + R 1 1`), and `τ ≠ 0`, there exists a real phase-space
point `(q, p)` at which `m ↦ categoryOneHamiltonian R y τ q p m` takes pairwise distinct values
for all `m : ℤ`. -/
theorem categoryOneHamiltonian_injective_int {R : Matrix (Fin 2) (Fin 2) ℂ} (hdet : R.det = 1)
    (hne : (R 0 0 + R 1 1) ^ 2 ≠ 4) {y τ : ℂ} (hy0 : y ≠ 0) (hy_sum : y + y⁻¹ = R 0 0 + R 1 1)
    (hτ : τ ≠ 0) :
    ∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ categoryOneHamiltonian R y τ q p m) := by
  have hy_diff : y - y⁻¹ ≠ 0 := sub_inv_ne_zero_of_trace_sq_ne_four hne hy0 hy_sum
  obtain ⟨q, p, hqp⟩ := exists_real_point_quad_ne_zero hdet hne
  refine ⟨q, p, fun m₁ m₂ h ↦ ?_⟩
  simp only [categoryOneHamiltonian_apply] at h
  have hfactor :
      ((R 0 1 * (p : ℂ) ^ 2 - R 1 0 * (q : ℂ) ^ 2 +
        (R 0 0 - R 1 1) * (p : ℂ) * (q : ℂ)) / τ) ≠ 0 := div_ne_zero hqp hτ
  have hdiv : multivaluedLog y m₁ / (y - y⁻¹) = multivaluedLog y m₂ / (y - y⁻¹) :=
    mul_right_cancel₀ hfactor h
  have hlog : multivaluedLog y m₁ = multivaluedLog y m₂ :=
    div_left_inj₀ hy_diff |>.mp hdiv
  exact multivaluedLog_injective y hlog

private lemma eigenvalue_im_mul_normSq_sub_one {tr : ℝ} {y : ℂ}
    (hy_sum : y + y⁻¹ = (tr : ℂ)) :
    y.im * (Complex.normSq y - 1) = 0 := by
  have him := congr_arg Complex.im hy_sum
  simp only [Complex.add_im, Complex.inv_im, Complex.ofReal_im] at him
  by_cases hns : Complex.normSq y = 0
  · have hy0 : y = 0 := Complex.normSq_eq_zero.mp hns
    simp [hy0]
  · have h1 : (y.im * Complex.normSq y - y.im) / Complex.normSq y = 0 := by
      convert him using 1
      field_simp [hns]
      ring
    have h2 := (div_eq_zero_iff.mp h1).resolve_right hns
    linear_combination h2

private lemma abs_add_inv_ge_two {x : ℝ} (hx : x ≠ 0) : 2 ≤ |x + x⁻¹| := by
  have hpos : 0 < |x| := abs_pos.mpr hx
  have habs : |x + x⁻¹| = |x| + |x|⁻¹ := by
    rw [← abs_inv]
    by_cases h : 0 < x
    · rw [abs_of_pos (add_pos h (inv_pos.mpr h)), abs_of_pos h, abs_of_pos (inv_pos.mpr h)]
    · have hneg : x < 0 := lt_of_le_of_ne (le_of_not_gt h) hx
      rw [abs_of_neg (add_neg hneg (inv_lt_zero.mpr hneg)), abs_of_neg hneg,
        abs_of_neg (inv_lt_zero.mpr hneg)]
      ring
  rw [habs]
  have hmul : 2 * |x| ≤ (|x| + |x|⁻¹) * |x| := by
    field_simp [hpos.ne']
    nlinarith [sq_nonneg (|x| - 1)]
  exact le_of_mul_le_mul_right hmul hpos

/-- In Subcase i-a (`|R 0 0 + R 1 1| < 2`), any nonzero eigenvalue `y` satisfying
`y + y⁻¹ = R 0 0 + R 1 1` lies on the unit circle (`‖y‖ = 1`), satisfies `y⁻¹ = star y`, and has
argument `Complex.arg y` different from `0` and `Real.pi`. -/
theorem norm_eq_one_and_inv_eq_star_of_abs_trace_lt_two
    {R : Matrix (Fin 2) (Fin 2) ℝ} (htr : |R 0 0 + R 1 1| < 2)
    {y : ℂ} (hy0 : y ≠ 0) (hy_sum : y + y⁻¹ = (R 0 0 : ℂ) + (R 1 1 : ℂ)) :
    ‖y‖ = 1 ∧ y⁻¹ = star y ∧ Complex.arg y ≠ 0 ∧ Complex.arg y ≠ Real.pi := by
  have hy_sum' : y + y⁻¹ = ((R 0 0 + R 1 1 : ℝ) : ℂ) := by push_cast; exact hy_sum
  have hy_im_ne : y.im ≠ 0 := by
    intro him0
    have hy_real : y = (y.re : ℂ) := Complex.ext rfl him0
    have hy_re0 : y.re ≠ 0 := fun hr0 ↦ hy0 (by rw [hy_real, hr0, Complex.ofReal_zero])
    have htr_eq : R 0 0 + R 1 1 = y.re + y.re⁻¹ := by
      apply Complex.ofReal_injective
      rw [← hy_sum', hy_real]
      push_cast; rfl
    have hge := abs_add_inv_ge_two hy_re0
    rw [← htr_eq] at hge
    linarith
  have hns1 : Complex.normSq y = 1 := by
    have hprod := eigenvalue_im_mul_normSq_sub_one hy_sum'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hy_im_ne)
  have hnorm1 : ‖y‖ = 1 := by
    have hnsq : ‖y‖ ^ 2 = 1 := by simpa [Complex.normSq_eq_norm_sq] using hns1
    nlinarith [norm_nonneg y]
  have hinv_star : y⁻¹ = star y := by
    rw [Complex.inv_def, hns1]
    simp
  have harg0 : Complex.arg y ≠ 0 := by
    intro h0
    apply hy_im_ne
    have hre : y = (‖y‖ : ℂ) := by
      calc y = (‖y‖ : ℂ) * Complex.exp ((Complex.arg y : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I y).symm
        _ = (‖y‖ : ℂ) := by simp [h0]
    rw [hre, Complex.ofReal_im]
  have harg_pi : Complex.arg y ≠ Real.pi := by
    intro hpi
    apply hy_im_ne
    have hre : y = -(‖y‖ : ℂ) := by
      calc y = (‖y‖ : ℂ) * Complex.exp ((Complex.arg y : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I y).symm
        _ = -(‖y‖ : ℂ) := by simp [hpi]
    rw [hre, Complex.neg_im, Complex.ofReal_im, neg_zero]
  exact ⟨hnorm1, hinv_star, harg0, harg_pi⟩

private lemma categoryOne_ratio_im_eq_zero_of_abs_trace_lt_two
    {R : Matrix (Fin 2) (Fin 2) ℝ} (htr : |R 0 0 + R 1 1| < 2)
    {y : ℂ} (hy0 : y ≠ 0) (hy_sum : y + y⁻¹ = (R 0 0 : ℂ) + (R 1 1 : ℂ)) (m : ℤ) :
    (multivaluedLog y m / (y - y⁻¹)).im = 0 := by
  obtain ⟨hnorm1, hinv_star, _, _⟩ :=
    norm_eq_one_and_inv_eq_star_of_abs_trace_lt_two htr hy0 hy_sum
  have hlog_re : (multivaluedLog y m).re = 0 := by
    simp [multivaluedLog_def, Complex.log_re, hnorm1]
  have hdiff_re : (y - y⁻¹).re = 0 := by
    rw [hinv_star]
    simp
  rw [Complex.div_im, hlog_re, hdiff_re]
  ring

/-- Subcase i-a: when `R` is a real `2 × 2` matrix with `|R 0 0 + R 1 1| < 2`, every entry of
`categoryOneLogMatrix (R.map Complex.ofReal) y m` has zero imaginary part for all `m : ℤ`. -/
theorem categoryOneLogMatrix_im_eq_zero_of_abs_trace_lt_two
    {R : Matrix (Fin 2) (Fin 2) ℝ} (htr : |R 0 0 + R 1 1| < 2)
    {y : ℂ} (hy0 : y ≠ 0) (hy_sum : y + y⁻¹ = (R 0 0 : ℂ) + (R 1 1 : ℂ))
    (m : ℤ) (i j : Fin 2) :
    (categoryOneLogMatrix (R.map Complex.ofReal) y m i j).im = 0 := by
  have hratio := categoryOne_ratio_im_eq_zero_of_abs_trace_lt_two htr hy0 hy_sum m
  have hmat_im :
      (((2 : ℂ) • R.map Complex.ofReal -
        ((R.map Complex.ofReal) 0 0 + (R.map Complex.ofReal) 1 1) • 1) i j).im = 0 := by
    fin_cases i <;> fin_cases j <;> simp
  rw [categoryOneLogMatrix_def, Matrix.smul_apply, smul_eq_mul, Complex.mul_im, hratio, hmat_im,
    mul_zero, zero_mul, add_zero]

/-- Subcase i-a: for a real `2 × 2` matrix `R` with `|R 0 0 + R 1 1| < 2` and `τ ≠ 0`,
`categoryOneHamiltonian` is real-valued for every `m : ℤ` and every real `(q, p)`. -/
theorem categoryOneHamiltonian_im_eq_zero_of_abs_trace_lt_two
    {R : Matrix (Fin 2) (Fin 2) ℝ} (htr : |R 0 0 + R 1 1| < 2)
    {y : ℂ} (hy0 : y ≠ 0) (hy_sum : y + y⁻¹ = (R 0 0 : ℂ) + (R 1 1 : ℂ))
    {τ : ℝ} (_hτ : τ ≠ 0) (q p : ℝ) (m : ℤ) :
    (categoryOneHamiltonian (R.map Complex.ofReal) y τ q p m).im = 0 := by
  have hratio := categoryOne_ratio_im_eq_zero_of_abs_trace_lt_two htr hy0 hy_sum m
  have hquad_im :
      (((R.map Complex.ofReal) 0 1 * (p : ℂ) ^ 2 - (R.map Complex.ofReal) 1 0 * (q : ℂ) ^ 2 +
        ((R.map Complex.ofReal) 0 0 - (R.map Complex.ofReal) 1 1) * (p : ℂ) * (q : ℂ)) /
        (τ : ℂ)).im = 0 := by
    have hreal :
        (((R.map Complex.ofReal) 0 1 * (p : ℂ) ^ 2 - (R.map Complex.ofReal) 1 0 * (q : ℂ) ^ 2 +
          ((R.map Complex.ofReal) 0 0 - (R.map Complex.ofReal) 1 1) * (p : ℂ) * (q : ℂ)) /
          (τ : ℂ)) =
        (((R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + (R 0 0 - R 1 1) * p * q) / τ : ℝ) : ℂ) := by
      simp only [Matrix.map_apply]
      push_cast; rfl
    rw [hreal, Complex.ofReal_im]
  simp only [categoryOneHamiltonian_apply, Complex.mul_im, hratio, hquad_im, mul_zero, zero_mul,
    add_zero]

/-- Subcase i-a real Hamiltonian flow: for a real symplectic `2 × 2` matrix `R` with `R.det = 1`,
`|R 0 0 + R 1 1| < 2`, `τ ≠ 0`, and branch index `m : ℤ`, the real entrywise projection `Z_R` of
`categoryOneLogMatrix (R.map Complex.ofReal) y m` is traceless, lifts back to the same complex
logarithm, exponentiates to `R.map Complex.ofReal`, defines a real shadow Hamiltonian agreeing
with `categoryOneHamiltonian`, satisfies `SatisfiesRealCanonicalEquations`, and coincides with
`discreteStep` and `discreteZStep` at every integer multiple `n * τ`. -/
theorem categoryOneHamiltonian_case_ia_real_flow
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hdet : R.det = 1) (htr : |R 0 0 + R 1 1| < 2)
    {y : ℂ} (hy0 : y ≠ 0) (hy_sum : y + y⁻¹ = (R 0 0 : ℂ) + (R 1 1 : ℂ))
    {τ : ℝ} (hτ : τ ≠ 0) (m : ℤ) :
    let Z_R : Matrix (Fin 2) (Fin 2) ℝ :=
      (categoryOneLogMatrix (R.map Complex.ofReal) y m).map Complex.re
    Matrix.trace Z_R = 0 ∧
    Z_R.map Complex.ofReal = categoryOneLogMatrix (R.map Complex.ofReal) y m ∧
    NormedSpace.exp (Z_R.map Complex.ofReal) = R.map Complex.ofReal ∧
    (∀ q p : ℝ,
      realShadowHamiltonian Z_R τ q p =
        (categoryOneHamiltonian (R.map Complex.ofReal) y τ q p m).re) ∧
    (∀ q₀ p₀ : ℝ,
      SatisfiesRealCanonicalEquations (realShadowHamiltonian Z_R τ)
        (fun t ↦ (expTrajectory (Z_R.map Complex.ofReal) τ t q₀ p₀).1.re)
        (fun t ↦ (expTrajectory (Z_R.map Complex.ofReal) τ t q₀ p₀).2.re) ∧
      (∀ n : ℕ,
        ((expTrajectory (Z_R.map Complex.ofReal) τ (n * τ) q₀ p₀).1.re,
         (expTrajectory (Z_R.map Complex.ofReal) τ (n * τ) q₀ p₀).2.re) =
          discreteStep R n q₀ p₀) ∧
      (∀ n : ℤ,
        ((expTrajectory (Z_R.map Complex.ofReal) τ (n * τ) q₀ p₀).1.re,
         (expTrajectory (Z_R.map Complex.ofReal) τ (n * τ) q₀ p₀).2.re) =
          discreteZStep R n q₀ p₀)) := by
  intro Z_R
  have htr_Z : Matrix.trace Z_R = 0 := by
    have htrC := trace_categoryOneLogMatrix (R.map Complex.ofReal) y m
    have hre := congr_arg Complex.re htrC
    simpa [Z_R, Matrix.trace, Fin.sum_univ_two] using hre
  have hZ_map : Z_R.map Complex.ofReal = categoryOneLogMatrix (R.map Complex.ofReal) y m := by
    ext i j
    simp only [Z_R, Matrix.map_apply]
    exact Complex.ext rfl
      (categoryOneLogMatrix_im_eq_zero_of_abs_trace_lt_two htr hy0 hy_sum m i j).symm
  have hexp : NormedSpace.exp (Z_R.map Complex.ofReal) = R.map Complex.ofReal := by
    rw [hZ_map]
    have hdetC : (R.map Complex.ofReal).det = 1 := by
      change (Complex.ofRealHom.mapMatrix R).det = 1
      rw [← Complex.ofRealHom.map_det R, hdet, map_one]
    have hneC : ((R.map Complex.ofReal) 0 0 + (R.map Complex.ofReal) 1 1) ^ 2 ≠ 4 := by
      have hsq : (R 0 0 + R 1 1) ^ 2 < 4 := by
        rw [← sq_abs]
        have hnonneg : 0 ≤ |R 0 0 + R 1 1| := abs_nonneg _
        nlinarith
      intro h0
      have hR : (R 0 0 + R 1 1) ^ 2 = 4 := by
        apply Complex.ofReal_injective
        simpa using h0
      linarith
    exact exp_categoryOneLogMatrix hdetC hneC hy0 hy_sum m
  refine ⟨htr_Z, hZ_map, hexp, fun q p ↦ ?_, fun q₀ p₀ ↦ ⟨?_, fun n ↦ ?_, fun n ↦ ?_⟩⟩
  · have hH : (realShadowHamiltonian Z_R τ q p : ℂ) =
        categoryOneHamiltonian (R.map Complex.ofReal) y τ q p m := by
      rw [← generalShadowHamiltonian_map_ofReal, hZ_map,
        generalShadowHamiltonian_categoryOneLogMatrix]
    calc realShadowHamiltonian Z_R τ q p
        = ((realShadowHamiltonian Z_R τ q p : ℂ)).re := (Complex.ofReal_re _).symm
      _ = (categoryOneHamiltonian (R.map Complex.ofReal) y τ q p m).re := congr_arg Complex.re hH
  · exact satisfiesRealCanonicalEquations_realShadowHamiltonian htr_Z hτ q₀ p₀
  · have hcoin := expTrajectory_nat_mul_ofReal hexp hτ n q₀ p₀
    rw [hcoin]
    rfl
  · have hcoin := expTrajectory_int_mul_ofReal hexp hτ n q₀ p₀
    rw [hcoin]
    rfl

private lemma eigenvalue_real_of_two_lt_abs_trace {tr : ℝ} (htr : 2 < |tr|) {y : ℂ}
    (hy_sum : y + y⁻¹ = (tr : ℂ)) :
    y.im = 0 ∧ y.re ≠ 0 ∧ y.re - y.re⁻¹ ≠ 0 := by
  have him0 : y.im = 0 := by
    by_contra him_ne
    have hns1 : Complex.normSq y = 1 :=
      sub_eq_zero.mp
        ((mul_eq_zero.mp (eigenvalue_im_mul_normSq_sub_one hy_sum)).resolve_left him_ne)
    have hre := congr_arg Complex.re hy_sum
    simp only [Complex.add_re, Complex.inv_re, hns1, div_one, Complex.ofReal_re] at hre
    have habs_re : |y.re| ≤ 1 := by
      have h1 : y.re ^ 2 ≤ 1 := by
        have hns_def : y.re ^ 2 + y.im ^ 2 = 1 := by
          simpa [Complex.normSq_apply, sq] using hns1
        nlinarith [sq_nonneg y.im]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (y.re - 1), sq_nonneg (y.re + 1)]
    have habs_tr : |tr| ≤ 2 := by
      rw [← hre, ← two_mul, abs_mul]
      norm_num
      exact habs_re
    linarith
  have hy_real : y = (y.re : ℂ) := Complex.ext rfl him0
  have hre0 : y.re ≠ 0 := by
    intro h0
    rw [hy_real, h0] at hy_sum
    simp only [Complex.ofReal_zero, _root_.inv_zero, add_zero] at hy_sum
    have htr0 : tr = 0 := Complex.ofReal_injective hy_sum.symm
    rw [htr0, abs_zero] at htr
    norm_num at htr
  have hdiff0 : y.re - y.re⁻¹ ≠ 0 := by
    intro hd
    have htr_eq : tr = y.re + y.re⁻¹ := by
      apply Complex.ofReal_injective
      rw [← hy_sum, hy_real]; push_cast; rfl
    have htr_sq : tr ^ 2 = 4 := by
      rw [htr_eq]
      calc (y.re + y.re⁻¹) ^ 2 = (y.re - y.re⁻¹) ^ 2 + 4 * (y.re * y.re⁻¹) := by ring
        _ = 0 ^ 2 + 4 * 1 := by rw [hd, mul_inv_cancel₀ hre0]
        _ = 4 := by ring
    have habs_eq : |tr| = 2 := by
      have h2 : (|tr| - 2) * (|tr| + 2) = 0 := by
        calc (|tr| - 2) * (|tr| + 2) = |tr| ^ 2 - 4 := by ring
          _ = tr ^ 2 - 4 := by rw [sq_abs]
          _ = 0 := sub_eq_zero.mpr htr_sq
      rcases mul_eq_zero.mp h2 with h | h
      · exact sub_eq_zero.mp h
      · linarith [abs_nonneg tr]
    linarith
  exact ⟨him0, hre0, hdiff0⟩

private lemma exists_real_point_div_ne_zero {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : R.det = 1) (hne : (R 0 0 + R 1 1) ^ 2 ≠ 4) {τ : ℝ} (hτ : τ ≠ 0) :
    ∃ q p : ℝ,
      let Q : ℝ := (R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + (R 0 0 - R 1 1) * p * q) / τ
      Q ≠ 0 ∧
      ((R.map Complex.ofReal) 0 1 * (p : ℂ) ^ 2 - (R.map Complex.ofReal) 1 0 * (q : ℂ) ^ 2 +
        ((R.map Complex.ofReal) 0 0 - (R.map Complex.ofReal) 1 1) * (p : ℂ) * (q : ℂ)) /
        (τ : ℂ) = (Q : ℂ) := by
  have hdetC : (R.map Complex.ofReal).det = 1 := by
    change (Complex.ofRealHom.mapMatrix R).det = 1
    rw [← Complex.ofRealHom.map_det R, hdet, map_one]
  have hneC : ((R.map Complex.ofReal) 0 0 + (R.map Complex.ofReal) 1 1) ^ 2 ≠ 4 := by
    intro h0; apply hne; apply Complex.ofReal_injective; simpa using h0
  obtain ⟨q, p, hqp⟩ := exists_real_point_quad_ne_zero hdetC hneC
  refine ⟨q, p, ?_⟩
  dsimp only
  have hQ_eq :
      ((R.map Complex.ofReal) 0 1 * (p : ℂ) ^ 2 - (R.map Complex.ofReal) 1 0 * (q : ℂ) ^ 2 +
        ((R.map Complex.ofReal) 0 0 - (R.map Complex.ofReal) 1 1) * (p : ℂ) * (q : ℂ)) /
        (τ : ℂ) =
      (((R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + (R 0 0 - R 1 1) * p * q) / τ : ℝ) : ℂ) := by
    simp only [Matrix.map_apply]; push_cast; rfl
  refine ⟨fun h0 ↦ hqp ?_, hQ_eq⟩
  have hdiv0 :
      ((R.map Complex.ofReal) 0 1 * (p : ℂ) ^ 2 - (R.map Complex.ofReal) 1 0 * (q : ℂ) ^ 2 +
        ((R.map Complex.ofReal) 0 0 - (R.map Complex.ofReal) 1 1) * (p : ℂ) * (q : ℂ)) /
        (τ : ℂ) = 0 := by rw [hQ_eq, h0, Complex.ofReal_zero]
  exact (div_eq_zero_iff.mp hdiv0).resolve_right (Complex.ofReal_ne_zero.mpr hτ)

/-- Subcase i-b: for a real symplectic `2 × 2` matrix `R` with `R 0 0 + R 1 1 > 2` and `τ ≠ 0`,
`categoryOneHamiltonian` is real-valued for `m = 0`, whereas for every `m ≠ 0` it is non-real
complex-valued at a real phase-space point `(q, p)`. -/
theorem categoryOneHamiltonian_case_ib
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hdet : R.det = 1) (htr : 2 < R 0 0 + R 1 1)
    {y : ℂ} (hy_sum : y + y⁻¹ = (R 0 0 : ℂ) + (R 1 1 : ℂ))
    {τ : ℝ} (hτ : τ ≠ 0) :
    (∀ q p : ℝ, (categoryOneHamiltonian (R.map Complex.ofReal) y τ q p 0).im = 0) ∧
    (∀ m : ℤ, m ≠ 0 → ∃ q p : ℝ,
      (categoryOneHamiltonian (R.map Complex.ofReal) y τ q p m).im ≠ 0) := by
  have hy_sum' : y + y⁻¹ = ((R 0 0 + R 1 1 : ℝ) : ℂ) := by push_cast; exact hy_sum
  have habs : 2 < |R 0 0 + R 1 1| := lt_of_lt_of_le htr (le_abs_self _)
  obtain ⟨him0, hre0, hdiff0⟩ := eigenvalue_real_of_two_lt_abs_trace habs hy_sum'
  have hy_real : y = (y.re : ℂ) := Complex.ext rfl him0
  have hy_pos : 0 < y.re := by
    have htr_eq : R 0 0 + R 1 1 = y.re + y.re⁻¹ := by
      apply Complex.ofReal_injective; rw [← hy_sum', hy_real]; push_cast; rfl
    by_contra hle
    have hneg : y.re < 0 := lt_of_le_of_ne (le_of_not_gt hle) hre0
    have hsum_neg : y.re + y.re⁻¹ < 0 := add_neg hneg (inv_lt_zero.mpr hneg)
    linarith
  have harg0 : Complex.arg y = 0 := by
    rw [hy_real]
    exact Complex.arg_ofReal_of_nonneg hy_pos.le
  have hdiff_eq : y - y⁻¹ = ((y.re - y.re⁻¹ : ℝ) : ℂ) := by rw [hy_real]; push_cast; rfl
  refine ⟨fun q p ↦ ?_, fun m hm ↦ ?_⟩
  · have hlog0 : multivaluedLog y 0 = (Real.log ‖y‖ : ℂ) := by
      have h := (multivaluedLog_eq_re_add_im y 0).1
      rw [harg0] at h
      simpa using h
    have hreal : categoryOneHamiltonian (R.map Complex.ofReal) y τ q p 0 =
        (((Real.log ‖y‖ / (y.re - y.re⁻¹)) *
          ((R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + (R 0 0 - R 1 1) * p * q) / τ) : ℝ) : ℂ) := by
      simp only [categoryOneHamiltonian_apply, hlog0, hdiff_eq]
      push_cast; rfl
    rw [hreal, Complex.ofReal_im]
  · obtain ⟨q, p, hQ0, hQ_eq⟩ := exists_real_point_div_ne_zero hdet (by nlinarith) hτ
    refine ⟨q, p, ?_⟩
    set Q : ℝ := (R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + (R 0 0 - R 1 1) * p * q) / τ
    have hlogm := (multivaluedLog_eq_re_add_im y m).1
    rw [harg0, zero_add] at hlogm
    have hham :
        categoryOneHamiltonian (R.map Complex.ofReal) y τ q p m =
          (((Real.log ‖y‖ / (y.re - y.re⁻¹)) * Q : ℝ) : ℂ) +
            ((((2 * (m : ℝ) * Real.pi) / (y.re - y.re⁻¹)) * Q : ℝ) : ℂ) * Complex.I := by
      simp only [categoryOneHamiltonian_apply, hlogm, hdiff_eq]
      rw [hQ_eq]
      push_cast; ring
    rw [hham]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    refine mul_ne_zero (div_ne_zero ?_ hdiff0) hQ0
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm)) Real.pi_ne_zero

/-- Uniqueness of the real traceless logarithm in Subcase i-b: when `R.det = 1`,
`2 < R 0 0 + R 1 1`, `y ≠ 0`, and `y + y⁻¹ = R 0 0 + R 1 1`, every entry of
`categoryOneLogMatrix (R.map Complex.ofReal) y 0` is real, and its real projection is the unique
real traceless matrix `Z` satisfying
`NormedSpace.exp (Z.map Complex.ofReal) = R.map Complex.ofReal`. -/
theorem unique_real_traceless_log_of_two_lt_trace
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hdet : R.det = 1) (htr : 2 < R 0 0 + R 1 1)
    {y : ℂ} (hy0 : y ≠ 0) (hy_sum : y + y⁻¹ = (R 0 0 : ℂ) + (R 1 1 : ℂ)) :
    (∀ i j : Fin 2, (categoryOneLogMatrix (R.map Complex.ofReal) y 0 i j).im = 0) ∧
    (∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.trace Z = 0 →
      NormedSpace.exp (Z.map Complex.ofReal) = R.map Complex.ofReal →
      Z = (categoryOneLogMatrix (R.map Complex.ofReal) y 0).map Complex.re) := by
  have hy_sum' : y + y⁻¹ = ((R 0 0 + R 1 1 : ℝ) : ℂ) := by push_cast; exact hy_sum
  have habs : 2 < |R 0 0 + R 1 1| := lt_of_lt_of_le htr (le_abs_self _)
  obtain ⟨him0, hre0, _⟩ := eigenvalue_real_of_two_lt_abs_trace habs hy_sum'
  have hy_real : y = (y.re : ℂ) := Complex.ext rfl him0
  have hy_pos : 0 < y.re := by
    have htr_eq : R 0 0 + R 1 1 = y.re + y.re⁻¹ := by
      apply Complex.ofReal_injective; rw [← hy_sum', hy_real]; push_cast; rfl
    by_contra hle
    have hneg : y.re < 0 := lt_of_le_of_ne (le_of_not_gt hle) hre0
    have hsum_neg : y.re + y.re⁻¹ < 0 := add_neg hneg (inv_lt_zero.mpr hneg)
    linarith
  have harg0 : Complex.arg y = 0 := by
    rw [hy_real]
    exact Complex.arg_ofReal_of_nonneg hy_pos.le
  refine ⟨fun i j ↦ ?_, fun Z htrZ hexp ↦ ?_⟩
  · have hlog0 : multivaluedLog y 0 = (Real.log ‖y‖ : ℂ) := by
      have h := (multivaluedLog_eq_re_add_im y 0).1
      rw [harg0] at h
      simpa using h
    have hratio_im : (multivaluedLog y 0 / (y - y⁻¹)).im = 0 := by
      have hdiff_eq : y - y⁻¹ = ((y.re - y.re⁻¹ : ℝ) : ℂ) := by rw [hy_real]; push_cast; rfl
      rw [hlog0, hdiff_eq, ← Complex.ofReal_div, Complex.ofReal_im]
    have hmat_im :
        (((2 : ℂ) • R.map Complex.ofReal -
          ((R.map Complex.ofReal) 0 0 + (R.map Complex.ofReal) 1 1) • 1) i j).im = 0 := by
      fin_cases i <;> fin_cases j <;> simp
    rw [categoryOneLogMatrix_def, Matrix.smul_apply, smul_eq_mul, Complex.mul_im, hratio_im,
      hmat_im, mul_zero, zero_mul, add_zero]
  · have hneC : ((R.map Complex.ofReal) 0 0 + (R.map Complex.ofReal) 1 1) ^ 2 ≠ 4 := by
      have hneR : (R 0 0 + R 1 1) ^ 2 ≠ 4 := by nlinarith
      intro h0; apply hneR; apply Complex.ofReal_injective; simpa using h0
    have htrZ_C : Matrix.trace (Z.map Complex.ofReal) = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using congr_arg Complex.ofReal htrZ
    have hy_sum_C : y + y⁻¹ = (R.map Complex.ofReal) 0 0 + (R.map Complex.ofReal) 1 1 := by
      simpa using hy_sum
    obtain ⟨m, hm⟩ :=
      exists_int_eq_categoryOneLogMatrix_of_exp_eq hneC hy0 hy_sum_C htrZ_C hexp
    have hm0 : m = 0 := by
      by_contra hne0
      obtain ⟨q, p, him_ne⟩ :=
        (categoryOneHamiltonian_case_ib hdet htr hy_sum one_ne_zero).2 m hne0
      apply him_ne
      rw [← generalShadowHamiltonian_categoryOneLogMatrix, ← hm,
        generalShadowHamiltonian_map_ofReal, Complex.ofReal_im]
    rw [hm0] at hm
    ext i j
    have hre := congr_arg Complex.re (congr_fun (congr_fun hm i) j)
    simpa [Matrix.map_apply] using hre

/-- Subcase i-c: for a real symplectic `2 × 2` matrix `R` with `R 0 0 + R 1 1 < -2` and `τ ≠ 0`,
`categoryOneHamiltonian` is non-real complex-valued for every `m : ℤ`. -/
theorem categoryOneHamiltonian_case_ic
    {R : Matrix (Fin 2) (Fin 2) ℝ} (hdet : R.det = 1) (htr : R 0 0 + R 1 1 < -2)
    {y : ℂ} (hy_sum : y + y⁻¹ = (R 0 0 : ℂ) + (R 1 1 : ℂ))
    {τ : ℝ} (hτ : τ ≠ 0) (m : ℤ) :
    ∃ q p : ℝ, (categoryOneHamiltonian (R.map Complex.ofReal) y τ q p m).im ≠ 0 := by
  have hy_sum' : y + y⁻¹ = ((R 0 0 + R 1 1 : ℝ) : ℂ) := by push_cast; exact hy_sum
  have habs : 2 < |R 0 0 + R 1 1| := by
    rw [abs_of_neg (by linarith)]
    linarith
  obtain ⟨him0, hre0, hdiff0⟩ := eigenvalue_real_of_two_lt_abs_trace habs hy_sum'
  have hy_real : y = (y.re : ℂ) := Complex.ext rfl him0
  have hy_neg : y.re < 0 := by
    have htr_eq : R 0 0 + R 1 1 = y.re + y.re⁻¹ := by
      apply Complex.ofReal_injective; rw [← hy_sum', hy_real]; push_cast; rfl
    by_contra hge
    have hpos : 0 < y.re := lt_of_le_of_ne (le_of_not_gt hge) hre0.symm
    have hsum_pos : 0 < y.re + y.re⁻¹ := add_pos hpos (inv_pos.mpr hpos)
    linarith
  have harg_pi : Complex.arg y = Real.pi := by
    rw [hy_real]
    exact Complex.arg_ofReal_of_neg hy_neg
  have hdiff_eq : y - y⁻¹ = ((y.re - y.re⁻¹ : ℝ) : ℂ) := by rw [hy_real]; push_cast; rfl
  obtain ⟨q, p, hQ0, hQ_eq⟩ := exists_real_point_div_ne_zero hdet (by nlinarith) hτ
  refine ⟨q, p, ?_⟩
  set Q : ℝ := (R 0 1 * p ^ 2 - R 1 0 * q ^ 2 + (R 0 0 - R 1 1) * p * q) / τ
  have hlogm := (multivaluedLog_eq_re_add_im y m).1
  rw [harg_pi] at hlogm
  have hham :
      categoryOneHamiltonian (R.map Complex.ofReal) y τ q p m =
        (((Real.log ‖y‖ / (y.re - y.re⁻¹)) * Q : ℝ) : ℂ) +
          ((((2 * (m : ℝ) + 1) * Real.pi / (y.re - y.re⁻¹)) * Q : ℝ) : ℂ) * Complex.I := by
    simp only [categoryOneHamiltonian_apply, hlogm, hdiff_eq]
    rw [hQ_eq]
    push_cast; ring
  rw [hham]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  refine mul_ne_zero (div_ne_zero ?_ hdiff0) hQ0
  refine mul_ne_zero ?_ Real.pi_ne_zero
  exact_mod_cast (by omega : (2 * m + 1 : ℤ) ≠ 0)

/-- Non-existence of any real traceless matrix logarithm in Subcase i-c: for any real traceless
`2 × 2` matrix `Z`, `trace (exp (Z.map Complex.ofReal))` has real part at least `-2`, so
`NormedSpace.exp (Z.map Complex.ofReal)` cannot equal `R.map Complex.ofReal` when
`R 0 0 + R 1 1 < -2`. -/
theorem not_exists_real_traceless_log_of_trace_lt_neg_two
    {R : Matrix (Fin 2) (Fin 2) ℝ} (htr : R 0 0 + R 1 1 < -2) :
    ¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.trace Z = 0 ∧ NormedSpace.exp (Z.map Complex.ofReal) = R.map Complex.ofReal := by
  rintro ⟨Z, htrZ, hexp⟩
  have htrZ' : Z 1 1 = -Z 0 0 := by
    have h0 : Z 0 0 + Z 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htrZ
    exact eq_neg_of_add_eq_zero_right h0
  set z₁ : ℝ := Z 0 0
  set z₂ : ℝ := Z 0 1
  set z₃ : ℝ := Z 1 0
  have hZ_map : Z.map Complex.ofReal = mat2 (z₁ : ℂ) (z₂ : ℂ) (z₃ : ℂ) (-(z₁ : ℂ)) := by
    rw [← mat2_eta Z, htrZ']
    ext i j; fin_cases i <;> fin_cases j <;> simp [z₁, z₂, z₃]
  set d : ℝ := z₁ ^ 2 + z₂ * z₃
  have htr_exp : (Matrix.trace (NormedSpace.exp (Z.map Complex.ofReal))).re = R 0 0 + R 1 1 := by
    rw [hexp]
    simp [Matrix.trace, Fin.sum_univ_two]
  by_cases hd : 0 ≤ d
  · set ω : ℝ := Real.sqrt d
    have hω_sq : (z₁ : ℂ) ^ 2 + (z₂ : ℂ) * (z₃ : ℂ) = (ω : ℂ) ^ 2 := by
      have h1 : d = ω ^ 2 := (Real.sq_sqrt hd).symm
      simpa [d] using congr_arg Complex.ofReal h1
    by_cases hω0 : ω = 0
    · have h0 : (z₁ : ℂ) ^ 2 + (z₂ : ℂ) * (z₃ : ℂ) = 0 := by rw [hω_sq, hω0]; simp
      rw [hZ_map, exp_traceless_eq_one_add h0] at htr_exp
      simp at htr_exp
      linarith
    · have htr_cs :
          Matrix.trace (Complex.cosh (ω : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (Complex.sinh (ω : ℂ) / (ω : ℂ)) •
              mat2 (z₁ : ℂ) (z₂ : ℂ) (z₃ : ℂ) (-(z₁ : ℂ))) =
            ((2 * Real.cosh ω : ℝ) : ℂ) := by
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, mat2_trace, add_neg_cancel, smul_zero, add_zero, smul_eq_mul,
          ← Complex.ofReal_cosh]
        push_cast; ring
      rw [hZ_map, exp_traceless_eq_cosh_sinh (Complex.ofReal_ne_zero.mpr hω0) hω_sq, htr_cs,
        Complex.ofReal_re] at htr_exp
      have hcosh_ge : 1 ≤ Real.cosh ω := by
        rw [Real.cosh_eq, Real.exp_neg, le_div_iff₀ two_pos]
        have hexp_pos : 0 < Real.exp ω := Real.exp_pos ω
        have hmul : 2 * Real.exp ω ≤ (Real.exp ω + (Real.exp ω)⁻¹) * Real.exp ω := by
          field_simp [hexp_pos.ne']
          nlinarith [sq_nonneg (Real.exp ω - 1)]
        have h2 : 2 ≤ Real.exp ω + (Real.exp ω)⁻¹ := le_of_mul_le_mul_right hmul hexp_pos
        linarith
      linarith
  · push Not at hd
    set r : ℝ := Real.sqrt (-d)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    set ω : ℂ := (r : ℂ) * Complex.I
    have hω0 : ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') Complex.I_ne_zero
    have hω_sq : (z₁ : ℂ) ^ 2 + (z₂ : ℂ) * (z₃ : ℂ) = ω ^ 2 := by
      have h1 : -d = r ^ 2 := (Real.sq_sqrt (by linarith)).symm
      have h2 : (d : ℂ) = -(r : ℂ) ^ 2 := by
        have h3 := congr_arg Complex.ofReal h1
        simp only [Complex.ofReal_neg, Complex.ofReal_pow] at h3
        linear_combination -h3
      calc (z₁ : ℂ) ^ 2 + (z₂ : ℂ) * (z₃ : ℂ) = (d : ℂ) := by simp [d]
        _ = -(r : ℂ) ^ 2 := h2
        _ = ((r : ℂ) * Complex.I) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
    have hcosh_I : Complex.cosh ω = (Real.cos r : ℂ) := by
      rw [show ω = (r : ℂ) * Complex.I from rfl, Complex.cosh_mul_I, Complex.ofReal_cos]
    have htr_cs :
        Matrix.trace (Complex.cosh ω • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.sinh ω / ω) • mat2 (z₁ : ℂ) (z₂ : ℂ) (z₃ : ℂ) (-(z₁ : ℂ))) =
          ((2 * Real.cos r : ℝ) : ℂ) := by
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, mat2_trace, add_neg_cancel, smul_zero, add_zero, smul_eq_mul, hcosh_I]
      push_cast; ring
    rw [hZ_map, exp_traceless_eq_cosh_sinh hω0 hω_sq, htr_cs, Complex.ofReal_re] at htr_exp
    have hcos_ge : -1 ≤ Real.cos r := Real.neg_one_le_cos r
    linarith

end CategoryOne

end Papers.arxiv_2405_07410
