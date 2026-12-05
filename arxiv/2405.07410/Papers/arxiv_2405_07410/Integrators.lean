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

public import Papers.arxiv_2405_07410.SymplecticEuler

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Velocity-Verlet, Position-Verlet, Double Euler, and Combined Verlet Integrators

Symplecticity, explicit shadow Hamiltonians, critical time-steps, and category classifications for
Velocity-Verlet `R_v(τ)`, Position-Verlet `R_p(τ)`, Double Euler `R_dE(τ) = R_E(τ/2)^2`, and
Combined Verlet `R_vp(τ) = R_v(τ/2) R_p(τ/2)` on the 1D harmonic oscillator (`arXiv:2405.07410`,
standard Lean axioms).

## Source correspondence (`nonunique.tex`)

* `nonunique.tex:151-160`: all definitions and classification theorems in this module.

## Formalization Notes: None.
-/

public section

namespace Papers.arxiv_2405_07410

open Matrix NormedSpace

section MatrixDefinitions

/-- Transition matrix of the Velocity-Verlet integrator on the 1D harmonic oscillator. -/
noncomputable def velocityVerletMatrix (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (1 - τ ^ 2 / 2) τ (-τ * (1 - τ ^ 2 / 4)) (1 - τ ^ 2 / 2)
theorem velocityVerletMatrix_def (τ : ℝ) : velocityVerletMatrix τ =
    mat2 (1 - τ ^ 2 / 2) τ (-τ * (1 - τ ^ 2 / 4)) (1 - τ ^ 2 / 2) := by rfl
@[simp] theorem velocityVerletMatrix_apply_zero_zero (τ : ℝ) :
    velocityVerletMatrix τ 0 0 = 1 - τ ^ 2 / 2 := by simp [velocityVerletMatrix_def]
@[simp] theorem velocityVerletMatrix_apply_zero_one (τ : ℝ) :
    velocityVerletMatrix τ 0 1 = τ := by simp [velocityVerletMatrix_def]
@[simp] theorem velocityVerletMatrix_apply_one_zero (τ : ℝ) :
    velocityVerletMatrix τ 1 0 = -τ * (1 - τ ^ 2 / 4) := by simp [velocityVerletMatrix_def]
@[simp] theorem velocityVerletMatrix_apply_one_one (τ : ℝ) :
    velocityVerletMatrix τ 1 1 = 1 - τ ^ 2 / 2 := by simp [velocityVerletMatrix_def]
@[simp] theorem velocityVerletMatrix_det (τ : ℝ) : (velocityVerletMatrix τ).det = 1 := by
  simp only [velocityVerletMatrix_def, mat2_det]; ring
@[simp] theorem velocityVerletMatrix_trace (τ : ℝ) : Matrix.trace (velocityVerletMatrix τ) =
    2 - τ ^ 2 := by simp only [velocityVerletMatrix_def, mat2_trace]; ring

/-- Transition matrix of the Position-Verlet integrator on the 1D harmonic oscillator. -/
noncomputable def positionVerletMatrix (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (1 - τ ^ 2 / 2) (τ * (1 - τ ^ 2 / 4)) (-τ) (1 - τ ^ 2 / 2)
theorem positionVerletMatrix_def (τ : ℝ) : positionVerletMatrix τ =
    mat2 (1 - τ ^ 2 / 2) (τ * (1 - τ ^ 2 / 4)) (-τ) (1 - τ ^ 2 / 2) := by rfl
@[simp] theorem positionVerletMatrix_apply_zero_zero (τ : ℝ) :
    positionVerletMatrix τ 0 0 = 1 - τ ^ 2 / 2 := by simp [positionVerletMatrix_def]
@[simp] theorem positionVerletMatrix_apply_zero_one (τ : ℝ) :
    positionVerletMatrix τ 0 1 = τ * (1 - τ ^ 2 / 4) := by simp [positionVerletMatrix_def]
@[simp] theorem positionVerletMatrix_apply_one_zero (τ : ℝ) :
    positionVerletMatrix τ 1 0 = -τ := by simp [positionVerletMatrix_def]
@[simp] theorem positionVerletMatrix_apply_one_one (τ : ℝ) :
    positionVerletMatrix τ 1 1 = 1 - τ ^ 2 / 2 := by simp [positionVerletMatrix_def]
@[simp] theorem positionVerletMatrix_det (τ : ℝ) : (positionVerletMatrix τ).det = 1 := by
  simp only [positionVerletMatrix_def, mat2_det]; ring
@[simp] theorem positionVerletMatrix_trace (τ : ℝ) : Matrix.trace (positionVerletMatrix τ) =
    2 - τ ^ 2 := by simp only [positionVerletMatrix_def, mat2_trace]; ring

/-- Transition matrix `R_E(τ/2) * R_E(τ/2)` of the Double Euler integrator. -/
noncomputable def doubleEulerMatrix (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  symplecticEulerMatrix (τ / 2) * symplecticEulerMatrix (τ / 2)
theorem doubleEulerMatrix_def (τ : ℝ) : doubleEulerMatrix τ =
    symplecticEulerMatrix (τ / 2) * symplecticEulerMatrix (τ / 2) := by rfl
@[simp] theorem doubleEulerMatrix_apply_zero_zero (τ : ℝ) : doubleEulerMatrix τ 0 0 =
    1 - 3 * τ ^ 2 / 4 + τ ^ 4 / 16 := by
  rw [doubleEulerMatrix_def]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp] theorem doubleEulerMatrix_apply_zero_one (τ : ℝ) : doubleEulerMatrix τ 0 1 =
    τ * (1 - τ ^ 2 / 8) := by
  rw [doubleEulerMatrix_def]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp] theorem doubleEulerMatrix_apply_one_zero (τ : ℝ) : doubleEulerMatrix τ 1 0 =
    -τ * (1 - τ ^ 2 / 8) := by
  rw [doubleEulerMatrix_def]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp] theorem doubleEulerMatrix_apply_one_one (τ : ℝ) :
    doubleEulerMatrix τ 1 1 = 1 - τ ^ 2 / 4 := by
  rw [doubleEulerMatrix_def]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp] theorem doubleEulerMatrix_det (τ : ℝ) : (doubleEulerMatrix τ).det = 1 := by
  simp only [doubleEulerMatrix_def, Matrix.det_mul, symplecticEulerMatrix_det, mul_one]
@[simp] theorem doubleEulerMatrix_trace (τ : ℝ) : Matrix.trace (doubleEulerMatrix τ) =
    (2 - τ ^ 2 / 4) ^ 2 - 2 := by simp [Matrix.trace, Fin.sum_univ_two]; ring

/-- Transition matrix `R_v(τ/2) * R_p(τ/2)` of the Combined Verlet integrator. -/
noncomputable def combinedVerletMatrix (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  velocityVerletMatrix (τ / 2) * positionVerletMatrix (τ / 2)
theorem combinedVerletMatrix_def (τ : ℝ) : combinedVerletMatrix τ =
    velocityVerletMatrix (τ / 2) * positionVerletMatrix (τ / 2) := by rfl
@[simp] theorem combinedVerletMatrix_apply_zero_zero (τ : ℝ) : combinedVerletMatrix τ 0 0 =
    1 - τ ^ 2 / 2 + τ ^ 4 / 64 := by
  rw [combinedVerletMatrix_def]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp] theorem combinedVerletMatrix_apply_zero_one (τ : ℝ) : combinedVerletMatrix τ 0 1 =
    (τ / 2) * (1 - τ ^ 2 / 8) * (2 - τ ^ 2 / 16) := by
  rw [combinedVerletMatrix_def]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp] theorem combinedVerletMatrix_apply_one_zero (τ : ℝ) : combinedVerletMatrix τ 1 0 =
    -(τ / 2) * (1 - τ ^ 2 / 8) * (2 - τ ^ 2 / 16) := by
  rw [combinedVerletMatrix_def]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp] theorem combinedVerletMatrix_apply_one_one (τ : ℝ) : combinedVerletMatrix τ 1 1 =
    1 - τ ^ 2 / 2 + 3 * τ ^ 4 / 64 - τ ^ 6 / 1024 := by
  rw [combinedVerletMatrix_def]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
@[simp] theorem combinedVerletMatrix_det (τ : ℝ) : (combinedVerletMatrix τ).det = 1 := by
  rw [combinedVerletMatrix_def, Matrix.det_mul]; simp
@[simp] theorem combinedVerletMatrix_trace (τ : ℝ) : Matrix.trace (combinedVerletMatrix τ) =
    2 - τ ^ 2 + τ ^ 4 / 16 - τ ^ 6 / 1024 := by simp [Matrix.trace, Fin.sum_univ_two]; ring

/-- Factored form of `Matrix.trace (combinedVerletMatrix τ) + 2`. -/
theorem combinedVerletMatrix_trace_add_two (τ : ℝ) : Matrix.trace (combinedVerletMatrix τ) + 2 =
    -((τ - 4) * (τ + 4) * (τ ^ 2 - 4 * τ - 16) * (τ ^ 2 + 4 * τ - 16)) / 1024 := by
  rw [combinedVerletMatrix_trace]; ring

/-- Factored form of `Matrix.trace (combinedVerletMatrix τ) - 2`. -/
theorem combinedVerletMatrix_trace_sub_two (τ : ℝ) : Matrix.trace (combinedVerletMatrix τ) - 2 =
    -τ ^ 2 * (τ ^ 2 - 32) ^ 2 / 1024 := by rw [combinedVerletMatrix_trace]; ring

/-- All four Verlet and composite matrices lie in `Matrix.symplecticGroup Unit ℝ` for all `τ`. -/
theorem verlet_and_composite_mem_symplecticGroup (τ : ℝ) :
    let inSp := fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
      Matrix.reindex finTwoSumUnitEquiv finTwoSumUnitEquiv M ∈ Matrix.symplecticGroup Unit ℝ
    inSp (velocityVerletMatrix τ) ∧ inSp (positionVerletMatrix τ) ∧
      inSp (doubleEulerMatrix τ) ∧ inSp (combinedVerletMatrix τ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (mem_symplecticGroup_iff_det_eq_one _).mpr (by simp)

end MatrixDefinitions

section CategoryHelpers

private lemma map_ofReal_det {R : Matrix (Fin 2) (Fin 2) ℝ} (hdet : R.det = 1) :
    (R.map Complex.ofReal).det = 1 := by
  change (Complex.ofRealHom.mapMatrix R).det = 1; rw [← Complex.ofRealHom.map_det, hdet, map_one]
private lemma trace_sq_ne_four_ofReal {R : Matrix (Fin 2) (Fin 2) ℝ}
    (h : (R 0 0 + R 1 1) ^ 2 ≠ 4) :
    ((R.map Complex.ofReal) 0 0 + (R.map Complex.ofReal) 1 1) ^ 2 ≠ 4 :=
  fun h0 ↦ h <| Complex.ofReal_injective (by simpa using h0)

private lemma smallEigenvalue_props {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) :
    let y := symplecticEulerSmallEigenvalue τ
    y ≠ 0 ∧ y + y⁻¹ = ((2 - τ ^ 2 : ℝ) : ℂ) ∧
    (∀ m : ℤ, multivaluedLog y m = (symplecticEulerSmallLambda τ m : ℂ) * Complex.I) ∧
    y - y⁻¹ = ((τ * Real.sqrt (4 - τ ^ 2) : ℝ) : ℂ) * Complex.I := by
  set θ := Real.arccos (1 - τ ^ 2 / 2)
  have hcos : Real.cos θ = 1 - τ ^ 2 / 2 := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin θ = τ * Real.sqrt (4 - τ ^ 2) / 2 := by
    rw [Real.sin_arccos, show 1 - (1 - τ ^ 2 / 2) ^ 2 = (τ * Real.sqrt (4 - τ ^ 2) / 2) ^ 2
      by rw [div_pow, mul_pow, Real.sq_sqrt (by nlinarith)]; ring, Real.sqrt_sq (by positivity)]
  have hy : symplecticEulerSmallEigenvalue τ = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [symplecticEulerSmallEigenvalue_def, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hcos, hsin]
  have hyi : (symplecticEulerSmallEigenvalue τ)⁻¹ =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [hy, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I]; simp; ring
  refine ⟨hy ▸ Complex.exp_ne_zero _,
    by rw [hyi, symplecticEulerSmallEigenvalue_def, hcos, hsin]; push_cast; ring, fun m ↦ ?_,
    by rw [hyi, symplecticEulerSmallEigenvalue_def, hcos, hsin]; push_cast; ring⟩
  rw [multivaluedLog_def, hy, Complex.log_exp
    (by simp; linarith [Real.pi_pos, Real.arccos_pos.mpr (by nlinarith : 1 - τ ^ 2 / 2 < 1)])
    (by simp; linarith [Real.arccos_lt_pi.mpr (by nlinarith : -1 < 1 - τ ^ 2 / 2)]),
    symplecticEulerSmallLambda_def]; push_cast; ring
private lemma real_log_inj_of_ham_inj {R : Matrix (Fin 2) (Fin 2) ℝ} (hdet : R.det = 1)
    (htr : |R 0 0 + R 1 1| < 2) {y : ℂ} (hy0 : y ≠ 0)
    (hy_sum : y + y⁻¹ = (R 0 0 : ℂ) + (R 1 1 : ℂ)) : Function.Injective (fun m : ℤ ↦
      (categoryOneLogMatrix (R.map Complex.ofReal) y m).map Complex.re) := by
  obtain ⟨_, _, hinj⟩ := categoryOneHamiltonian_injective_int (map_ofReal_det hdet)
    (trace_sq_ne_four_ofReal (by nlinarith [abs_lt.mp htr])) hy0
    (by simpa [Matrix.map_apply] using hy_sum) one_ne_zero
  have hfl := categoryOneHamiltonian_case_ia_real_flow hdet htr hy0 hy_sum one_ne_zero
  exact fun m₁ m₂ hm ↦ hinj <| by
    dsimp only at hm ⊢; rw [← generalShadowHamiltonian_categoryOneLogMatrix,
      ← generalShadowHamiltonian_categoryOneLogMatrix, ← (hfl m₁).2.1, ← (hfl m₂).2.1, hm]
private lemma category_ia_real_properties {R : Matrix (Fin 2) (Fin 2) ℝ} (hdet : R.det = 1)
    (htr : |Matrix.trace R| < 2) (τ : ℝ) (hτ : τ ≠ 0) : let RC := R.map Complex.ofReal
    ∃ y : ℂ, y ≠ 0 ∧ y ≠ y⁻¹ ∧ y + y⁻¹ = RC 0 0 + RC 1 1 ∧
      Function.Injective (fun m : ℤ ↦ (categoryOneLogMatrix RC y m).map Complex.re) ∧
      (∀ m : ℤ, let Z_R := (categoryOneLogMatrix RC y m).map Complex.re
        let ZC := Z_R.map Complex.ofReal
        Matrix.trace Z_R = 0 ∧ NormedSpace.exp ZC = RC ∧
        (∀ q p : ℝ, (categoryOneHamiltonian RC y τ q p m).im = 0) ∧
        ∀ q₀ p₀ : ℝ, SatisfiesRealCanonicalEquations (realShadowHamiltonian Z_R τ)
          (fun t ↦ (expTrajectory ZC τ t q₀ p₀).1.re)
          (fun t ↦ (expTrajectory ZC τ t q₀ p₀).2.re) ∧ ∀ n : ℕ,
          ((expTrajectory ZC τ (n * τ) q₀ p₀).1.re, (expTrajectory ZC τ (n * τ) q₀ p₀).2.re) =
          discreteStep R n q₀ p₀) ∧
      (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ (categoryOneHamiltonian RC y τ q p m).re)) := by
  have htr_add : |R 0 0 + R 1 1| < 2 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hneC := trace_sq_ne_four_ofReal (by nlinarith [abs_lt.mp htr_add])
  obtain ⟨y, hy0, hy_sum, _, _, hy_ne⟩ := exists_eigenvalue_of_det_eq_one (map_ofReal_det hdet)
  have hy_sum' : y + y⁻¹ = (R 0 0 : ℂ) + (R 1 1 : ℂ) := by simpa [Matrix.map_apply] using hy_sum
  obtain ⟨q, p, hinj⟩ := categoryOneHamiltonian_injective_int (map_ofReal_det hdet) hneC hy0
    hy_sum (Complex.ofReal_ne_zero.mpr hτ)
  have him := categoryOneHamiltonian_im_eq_zero_of_abs_trace_lt_two htr_add hy0 hy_sum' hτ
  refine ⟨y, hy0, hy_ne hneC, hy_sum, real_log_inj_of_ham_inj hdet htr_add hy0 hy_sum',
    fun m ↦ let hf := categoryOneHamiltonian_case_ia_real_flow hdet htr_add hy0 hy_sum' hτ m
      ⟨hf.1, hf.2.2.1, fun q p ↦ him q p m,
        fun q₀ p₀ ↦ ⟨(hf.2.2.2.2 q₀ p₀).1, (hf.2.2.2.2 q₀ p₀).2.1⟩⟩,
    q, p, fun m₁ m₂ hre ↦ hinj (Complex.ext hre (by rw [him q p m₁, him q p m₂]))⟩
private lemma category_ic_properties (R : Matrix (Fin 2) (Fin 2) ℝ) (τ : ℝ) (hτ : τ ≠ 0)
    (hdet : R.det = 1) (htr : Matrix.trace R < -2) {y : ℂ} (hy0 : y ≠ 0)
    (hy_sum : y + y⁻¹ = (R.map Complex.ofReal) 0 0 + (R.map Complex.ofReal) 1 1) :
    let RC := R.map Complex.ofReal
    (¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, Matrix.trace Z = 0 ∧
      NormedSpace.exp (Z.map Complex.ofReal) = RC) ∧
    (∀ m : ℤ, Matrix.trace (categoryOneLogMatrix RC y m) = 0 ∧
      NormedSpace.exp (categoryOneLogMatrix RC y m) = RC ∧
      ∃ q p : ℝ, (categoryOneHamiltonian RC y τ q p m).im ≠ 0) ∧
    (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ categoryOneHamiltonian RC y τ q p m)) := by
  have hadd : R 0 0 + R 1 1 < -2 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hdetC := map_ofReal_det hdet; have hneC := trace_sq_ne_four_ofReal (by nlinarith)
  exact ⟨not_exists_real_traceless_log_of_trace_lt_neg_two hadd, fun m ↦
    ⟨trace_categoryOneLogMatrix _ _ _, exp_categoryOneLogMatrix hdetC hneC hy0 hy_sum m,
      categoryOneHamiltonian_case_ic hdet hadd (by simpa [Matrix.map_apply] using hy_sum) hτ m⟩,
    categoryOneHamiltonian_injective_int hdetC hneC hy0 hy_sum (Complex.ofReal_ne_zero.mpr hτ)⟩
private lemma category_iiib_properties {R : Matrix (Fin 2) (Fin 2) ℝ} (htr : Matrix.trace R = -2)
    (hne : R ≠ -1) (τ : ℝ) (hτ : (τ : ℂ) ≠ 0) : let RC := R.map Complex.ofReal
    (¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 ∧ NormedSpace.exp Z = RC) ∧
    (¬ ∃ (Z : Matrix (Fin 2) (Fin 2) ℂ) (H : ℂ → ℂ → ℂ), NormedSpace.exp Z = RC ∧
      ∀ q p : ℂ,
        HasDerivAt (H q) ((Z 0 0 * q + Z 0 1 * p) / (τ : ℂ)) p ∧
        HasDerivAt (fun x ↦ H x p) (-((Z 1 0 * q + Z 1 1 * p) / (τ : ℂ))) q) := by
  have htrC : Matrix.trace (R.map Complex.ofReal) = -2 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using congrArg Complex.ofReal htr
  have hneC : R.map Complex.ofReal ≠ -1 := fun h ↦ hne <| by
    ext i j; apply Complex.ofReal_injective
    have hij := congr_fun (congr_fun h i) j; fin_cases i <;> fin_cases j <;> simpa using hij
  exact ⟨not_exists_traceless_log_of_trace_eq_neg_two htrC hneC,
    not_exists_hamiltonian_of_trace_eq_neg_two htrC hneC hτ⟩

end CategoryHelpers

section Verlet

/-- Explicit small-step real shadow Hamiltonian for Velocity-Verlet (`0 < τ < 2`). -/
noncomputable def velocityVerletSmallHamiltonian (τ q p : ℝ) (m : ℤ) : ℝ :=
  symplecticEulerSmallLambda τ m *
    ((p ^ 2 + (1 - τ ^ 2 / 4) * q ^ 2) / (τ * Real.sqrt (4 - τ ^ 2)))
theorem velocityVerletSmallHamiltonian_def (τ q p : ℝ) (m : ℤ) :
    velocityVerletSmallHamiltonian τ q p m = symplecticEulerSmallLambda τ m *
      ((p ^ 2 + (1 - τ ^ 2 / 4) * q ^ 2) / (τ * Real.sqrt (4 - τ ^ 2))) := by rfl
@[simp] theorem velocityVerletSmallHamiltonian_apply (τ q p : ℝ) (m : ℤ) :
    velocityVerletSmallHamiltonian τ q p m = symplecticEulerSmallLambda τ m *
      ((p ^ 2 + (1 - τ ^ 2 / 4) * q ^ 2) / (τ * Real.sqrt (4 - τ ^ 2))) := by rfl

/-- Explicit small-step real shadow Hamiltonian for Position-Verlet (`0 < τ < 2`). -/
noncomputable def positionVerletSmallHamiltonian (τ q p : ℝ) (m : ℤ) : ℝ :=
  symplecticEulerSmallLambda τ m *
    (((1 - τ ^ 2 / 4) * p ^ 2 + q ^ 2) / (τ * Real.sqrt (4 - τ ^ 2)))
theorem positionVerletSmallHamiltonian_def (τ q p : ℝ) (m : ℤ) :
    positionVerletSmallHamiltonian τ q p m = symplecticEulerSmallLambda τ m *
      (((1 - τ ^ 2 / 4) * p ^ 2 + q ^ 2) / (τ * Real.sqrt (4 - τ ^ 2))) := by rfl
@[simp] theorem positionVerletSmallHamiltonian_apply (τ q p : ℝ) (m : ℤ) :
    positionVerletSmallHamiltonian τ q p m = symplecticEulerSmallLambda τ m *
      (((1 - τ ^ 2 / 4) * p ^ 2 + q ^ 2) / (τ * Real.sqrt (4 - τ ^ 2))) := by rfl

/-- Equivalence between `categoryOneHamiltonian` on `velocityVerletMatrix τ` and
`velocityVerletSmallHamiltonian` for `0 < τ < 2`. -/
theorem velocityVerletSmallHamiltonian_eq_categoryOne {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (q p : ℝ) (m : ℤ) : categoryOneHamiltonian ((velocityVerletMatrix τ).map Complex.ofReal)
      (symplecticEulerSmallEigenvalue τ) τ q p m =
      (velocityVerletSmallHamiltonian τ q p m : ℂ) := by
  obtain ⟨_, _, hlogm, hdiff⟩ := smallEigenvalue_props hτ0 hτ2
  have hsq := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith : 0 < 4 - τ ^ 2)).ne'
  simp [hlogm m, hdiff, Matrix.map_apply]
  field_simp [Complex.I_ne_zero, hsq, Complex.ofReal_ne_zero.mpr hτ0.ne']

/-- Equivalence between `categoryOneHamiltonian` on `positionVerletMatrix τ` and
`positionVerletSmallHamiltonian` for `0 < τ < 2`. -/
theorem positionVerletSmallHamiltonian_eq_categoryOne {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (q p : ℝ) (m : ℤ) : categoryOneHamiltonian ((positionVerletMatrix τ).map Complex.ofReal)
      (symplecticEulerSmallEigenvalue τ) τ q p m =
      (positionVerletSmallHamiltonian τ q p m : ℂ) := by
  obtain ⟨_, _, hlogm, hdiff⟩ := smallEigenvalue_props hτ0 hτ2
  have hsq := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith : 0 < 4 - τ ^ 2)).ne'
  simp [hlogm m, hdiff, Matrix.map_apply]
  field_simp [Complex.I_ne_zero, hsq, Complex.ofReal_ne_zero.mpr hτ0.ne']

/-- Coefficient decomposition of `velocityVerletSmallHamiltonian` for `0 < τ < 2`. -/
theorem velocityVerletSmallHamiltonian_eq_coeffs {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (q p : ℝ) (m : ℤ) : velocityVerletSmallHamiltonian τ q p m =
      (symplecticEulerSmallLambda τ m / (τ * Real.sqrt (4 - τ ^ 2))) * p ^ 2 +
      (symplecticEulerSmallLambda τ m * Real.sqrt (4 - τ ^ 2) / (4 * τ)) * q ^ 2 := by
  rw [velocityVerletSmallHamiltonian_apply]
  field_simp [hτ0.ne', (Real.sqrt_pos.mpr (by nlinarith) : 0 < Real.sqrt (4 - τ ^ 2)).ne']
  linear_combination -(symplecticEulerSmallLambda τ m * q ^ 2) *
    Real.sq_sqrt (by nlinarith : 0 ≤ 4 - τ ^ 2)

/-- Coefficient decomposition of `positionVerletSmallHamiltonian` for `0 < τ < 2`. -/
theorem positionVerletSmallHamiltonian_eq_coeffs {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (q p : ℝ) (m : ℤ) : positionVerletSmallHamiltonian τ q p m =
      (symplecticEulerSmallLambda τ m * Real.sqrt (4 - τ ^ 2) / (4 * τ)) * p ^ 2 +
      (symplecticEulerSmallLambda τ m / (τ * Real.sqrt (4 - τ ^ 2))) * q ^ 2 := by
  rw [positionVerletSmallHamiltonian_apply]
  field_simp [hτ0.ne', (Real.sqrt_pos.mpr (by nlinarith) : 0 < Real.sqrt (4 - τ ^ 2)).ne']
  linear_combination -(symplecticEulerSmallLambda τ m * p ^ 2) *
    Real.sq_sqrt (by nlinarith : 0 ≤ 4 - τ ^ 2)

/-- For `0 < τ < 2`, the `p^2` and `q^2` coefficients of the `m = 0` Velocity-Verlet and
Position-Verlet shadow Hamiltonians strictly differ from `1 / 2` (with opposite signs relative to
`1 / 2`), and for every `m : ℤ` the `p^2` coefficient of Velocity-Verlet and `q^2` coefficient of
Position-Verlet differ from `1 / 2`. -/
theorem verlet_small_coeffs_ne_half {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) :
    (1 / 2 < symplecticEulerSmallLambda τ 0 / (τ * Real.sqrt (4 - τ ^ 2))) ∧
    (symplecticEulerSmallLambda τ 0 * Real.sqrt (4 - τ ^ 2) / (4 * τ) < 1 / 2) ∧
    (∀ m : ℤ, symplecticEulerSmallLambda τ m / (τ * Real.sqrt (4 - τ ^ 2)) ≠ 1 / 2) ∧
    (velocityVerletSmallHamiltonian τ 0 1 0 > 1 / 2 ∧
     velocityVerletSmallHamiltonian τ 1 0 0 < 1 / 2 ∧
     ∀ m : ℤ, velocityVerletSmallHamiltonian τ 0 1 m ≠ 1 / 2) ∧
    (positionVerletSmallHamiltonian τ 0 1 0 < 1 / 2 ∧
     positionVerletSmallHamiltonian τ 1 0 0 > 1 / 2 ∧
     ∀ m : ℤ, positionVerletSmallHamiltonian τ 1 0 m ≠ 1 / 2) := by
  have h4 : 0 < 4 - τ ^ 2 := by nlinarith
  have hs_pos := Real.sqrt_pos.mpr h4; have hdenom := mul_pos hτ0 hs_pos
  have hlam0 : symplecticEulerSmallLambda τ 0 = Real.arccos (1 - τ ^ 2 / 2) := by
    simp [symplecticEulerSmallLambda_def]
  have hp_gt : 1 / 2 < symplecticEulerSmallLambda τ 0 / (τ * Real.sqrt (4 - τ ^ 2)) := by
    have hsin : Real.sin (symplecticEulerSmallLambda τ 0) = τ * Real.sqrt (4 - τ ^ 2) / 2 := by
      rw [hlam0, Real.sin_arccos, show 1 - (1 - τ ^ 2 / 2) ^ 2 =
        (τ * Real.sqrt (4 - τ ^ 2) / 2) ^ 2 by rw [div_pow, mul_pow, Real.sq_sqrt h4.le]; ring,
        Real.sqrt_sq (by positivity)]
    rw [lt_div_iff₀ hdenom]; linarith [Real.sin_lt (hlam0 ▸ Real.arccos_pos.mpr (by nlinarith))]
  have hq_lt : symplecticEulerSmallLambda τ 0 * Real.sqrt (4 - τ ^ 2) / (4 * τ) < 1 / 2 := by
    set x := Real.arcsin (τ / 2)
    have htan : Real.tan x = τ / Real.sqrt (4 - τ ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin (by linarith) (by linarith), Real.cos_arcsin,
        show 1 - (τ / 2) ^ 2 = (Real.sqrt (4 - τ ^ 2) / 2) ^ 2 by
          rw [div_pow, div_pow, Real.sq_sqrt h4.le]; ring, Real.sqrt_sq (by positivity)]; ring
    have hxt := Real.lt_tan (Real.arcsin_pos.mpr (by linarith : (0 : ℝ) < τ / 2))
      (Real.arcsin_lt_pi_div_two.mpr (by linarith : τ / 2 < 1))
    rw [htan, lt_div_iff₀ hs_pos] at hxt
    rw [symplecticEulerSmallLambda_zero_eq_two_arcsin hτ0.le hτ2.le, div_lt_iff₀ (by positivity)]
    change 2 * x * Real.sqrt (4 - τ ^ 2) < 1 / 2 * (4 * τ); linarith
  have hm_ne (m : ℤ) : symplecticEulerSmallLambda τ m / (τ * Real.sqrt (4 - τ ^ 2)) ≠ 1 / 2 := by
    rcases le_or_gt 0 m with hm | hm
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
      exact (lt_of_lt_of_le hp_gt (div_le_div_of_nonneg_right (by
        simp only [symplecticEulerSmallLambda_def]; nlinarith [Real.pi_pos]) hdenom.le)).ne'
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
      exact (lt_trans (div_neg_of_neg_of_pos (by
        simp only [symplecticEulerSmallLambda_def]
        nlinarith [Real.pi_pos, Real.arccos_lt_pi.mpr (by nlinarith : -1 < 1 - τ ^ 2 / 2)])
        hdenom) (by norm_num)).ne
  have hv := velocityVerletSmallHamiltonian_eq_coeffs hτ0 hτ2
  have hp := positionVerletSmallHamiltonian_eq_coeffs hτ0 hτ2
  exact ⟨hp_gt, hq_lt, hm_ne, ⟨by rw [hv]; simpa using hp_gt, by rw [hv]; simpa using hq_lt,
    fun m ↦ by rw [hv]; simpa using hm_ne m⟩, ⟨by rw [hp]; simpa using hq_lt,
    by rw [hp]; simpa using hp_gt, fun m ↦ by rw [hp]; simpa using hm_ne m⟩⟩

private lemma verlet_small_aux {R : Matrix (Fin 2) (Fin 2) ℝ} (H : ℝ → ℝ → ℤ → ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ2 : τ < 2) (hdet : R.det = 1) (htr : R 0 0 + R 1 1 = 2 - τ ^ 2)
    (hHeq : ∀ (q p : ℝ) (m : ℤ), categoryOneHamiltonian (R.map Complex.ofReal)
      (symplecticEulerSmallEigenvalue τ) τ q p m = (H q p m : ℂ)) :
    let y := symplecticEulerSmallEigenvalue τ; let RC := R.map Complex.ofReal
    (∀ m : ℤ, let Z_R := (categoryOneLogMatrix RC y m).map Complex.re
      let ZC := Z_R.map Complex.ofReal
      Matrix.trace Z_R = 0 ∧ NormedSpace.exp ZC = RC ∧
      (∀ q p : ℝ, realShadowHamiltonian Z_R τ q p = H q p m) ∧
      ∀ q₀ p₀ : ℝ, SatisfiesRealCanonicalEquations (H · · m)
        (fun t ↦ (expTrajectory ZC τ t q₀ p₀).1.re)
        (fun t ↦ (expTrajectory ZC τ t q₀ p₀).2.re) ∧
        (∀ n : ℕ, ((expTrajectory ZC τ (n * τ) q₀ p₀).1.re,
          (expTrajectory ZC τ (n * τ) q₀ p₀).2.re) = discreteStep R n q₀ p₀) ∧
        ∀ n : ℤ, ((expTrajectory ZC τ (n * τ) q₀ p₀).1.re,
          (expTrajectory ZC τ (n * τ) q₀ p₀).2.re) = discreteZStep R n q₀ p₀) ∧
    Function.Injective (fun m : ℤ ↦ (categoryOneLogMatrix RC y m).map Complex.re) ∧
    (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ H q p m)) := by
  obtain ⟨hy0, hy_sum, _, _⟩ := smallEigenvalue_props hτ0 hτ2
  have htr_abs : |R 0 0 + R 1 1| < 2 := by rw [htr, abs_lt]; constructor <;> nlinarith
  have hsum : symplecticEulerSmallEigenvalue τ + (symplecticEulerSmallEigenvalue τ)⁻¹ =
      (R.map Complex.ofReal) 0 0 + (R.map Complex.ofReal) 1 1 := by rw [hy_sum, ← htr]; simp
  have hflow := categoryOneHamiltonian_case_ia_real_flow hdet htr_abs hy0
    (by simpa [Matrix.map_apply] using hsum) hτ0.ne'
  obtain ⟨q, p, hinj⟩ := categoryOneHamiltonian_injective_int (map_ofReal_det hdet)
    (trace_sq_ne_four_ofReal (by nlinarith [abs_lt.mp htr_abs])) hy0 hsum
    (Complex.ofReal_ne_zero.mpr hτ0.ne')
  have heq (m : ℤ) (q p : ℝ) : realShadowHamiltonian ((categoryOneLogMatrix
      (R.map Complex.ofReal) (symplecticEulerSmallEigenvalue τ) m).map Complex.re) τ q p =
      H q p m := by rw [(hflow m).2.2.2.1 q p, hHeq q p m, Complex.ofReal_re]
  refine ⟨fun m ↦ ⟨(hflow m).1, (hflow m).2.2.1, heq m, fun q₀ p₀ ↦ ⟨(funext fun q ↦ funext
      (heq m q) : realShadowHamiltonian _ τ = fun q p ↦ H q p m) ▸ ((hflow m).2.2.2.2 q₀ p₀).1,
      ((hflow m).2.2.2.2 q₀ p₀).2.1, ((hflow m).2.2.2.2 q₀ p₀).2.2⟩⟩,
    real_log_inj_of_ham_inj hdet htr_abs hy0 (by simpa [Matrix.map_apply] using hsum),
    q, p, fun m₁ m₂ hm ↦ hinj (by dsimp only at hm ⊢; rw [hHeq, hHeq, hm])⟩

/-- Real canonical flow and discrete-time coincidence for both Velocity-Verlet and Position-Verlet
when `0 < τ < 2`. -/
theorem verlet_small_real_flow {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) (m : ℤ) :
    let y := symplecticEulerSmallEigenvalue τ
    let Rv := velocityVerletMatrix τ; let Rp := positionVerletMatrix τ
    let Z_v := (categoryOneLogMatrix (Rv.map Complex.ofReal) y m).map Complex.re
    let Z_p := (categoryOneLogMatrix (Rp.map Complex.ofReal) y m).map Complex.re
    let Z_vC := Z_v.map Complex.ofReal; let Z_pC := Z_p.map Complex.ofReal
    (Matrix.trace Z_v = 0 ∧ NormedSpace.exp Z_vC = Rv.map Complex.ofReal ∧
      (∀ q p : ℝ, realShadowHamiltonian Z_v τ q p = velocityVerletSmallHamiltonian τ q p m) ∧
      ∀ q₀ p₀ : ℝ, SatisfiesRealCanonicalEquations (velocityVerletSmallHamiltonian τ · · m)
        (fun t ↦ (expTrajectory Z_vC τ t q₀ p₀).1.re)
        (fun t ↦ (expTrajectory Z_vC τ t q₀ p₀).2.re) ∧
        (∀ n : ℕ, ((expTrajectory Z_vC τ (n * τ) q₀ p₀).1.re,
          (expTrajectory Z_vC τ (n * τ) q₀ p₀).2.re) = discreteStep Rv n q₀ p₀) ∧
        ∀ n : ℤ, ((expTrajectory Z_vC τ (n * τ) q₀ p₀).1.re,
          (expTrajectory Z_vC τ (n * τ) q₀ p₀).2.re) = discreteZStep Rv n q₀ p₀) ∧
    (Matrix.trace Z_p = 0 ∧ NormedSpace.exp Z_pC = Rp.map Complex.ofReal ∧
      (∀ q p : ℝ, realShadowHamiltonian Z_p τ q p = positionVerletSmallHamiltonian τ q p m) ∧
      ∀ q₀ p₀ : ℝ, SatisfiesRealCanonicalEquations (positionVerletSmallHamiltonian τ · · m)
        (fun t ↦ (expTrajectory Z_pC τ t q₀ p₀).1.re)
        (fun t ↦ (expTrajectory Z_pC τ t q₀ p₀).2.re) ∧
        (∀ n : ℕ, ((expTrajectory Z_pC τ (n * τ) q₀ p₀).1.re,
          (expTrajectory Z_pC τ (n * τ) q₀ p₀).2.re) = discreteStep Rp n q₀ p₀) ∧
        ∀ n : ℤ, ((expTrajectory Z_pC τ (n * τ) q₀ p₀).1.re,
          (expTrajectory Z_pC τ (n * τ) q₀ p₀).2.re) = discreteZStep Rp n q₀ p₀) :=
  ⟨(verlet_small_aux _ hτ0 hτ2 (velocityVerletMatrix_det τ) (by simp; ring)
      (velocityVerletSmallHamiltonian_eq_categoryOne hτ0 hτ2)).1 m,
   (verlet_small_aux _ hτ0 hτ2 (positionVerletMatrix_det τ) (by simp; ring)
      (positionVerletSmallHamiltonian_eq_categoryOne hτ0 hτ2)).1 m⟩

/-- Complete three-regime classification of Velocity-Verlet and Position-Verlet:
Category i-a (`0 < τ < 2`, zero `p q` cross term, infinitely many real traceless logarithms and
real Hamiltonians with `p^2` and `q^2` coefficients strictly differing from `1 / 2`),
Category iii-b (`τ = 2`, no traceless logarithm and no differentiable Hamiltonian), and Category i-c
(`τ > 2`, no real traceless logarithm and infinitely many non-real complex Hamiltonians). -/
theorem verlet_classification :
    (∀ τ : ℝ, 0 < τ → τ < 2 →
      |Matrix.trace (velocityVerletMatrix τ)| < 2 ∧ |Matrix.trace (positionVerletMatrix τ)| < 2 ∧
      velocityVerletMatrix τ 0 0 - velocityVerletMatrix τ 1 1 = 0 ∧
      positionVerletMatrix τ 0 0 - positionVerletMatrix τ 1 1 = 0 ∧
      (let y := symplecticEulerSmallEigenvalue τ
       let RvC := (velocityVerletMatrix τ).map Complex.ofReal
       let RpC := (positionVerletMatrix τ).map Complex.ofReal
       (∀ m : ℤ, let Z_v := (categoryOneLogMatrix RvC y m).map Complex.re
         let Z_p := (categoryOneLogMatrix RpC y m).map Complex.re
         Matrix.trace Z_v = 0 ∧ NormedSpace.exp (Z_v.map Complex.ofReal) = RvC ∧
         Matrix.trace Z_p = 0 ∧ NormedSpace.exp (Z_p.map Complex.ofReal) = RpC) ∧
       Function.Injective (fun m : ℤ ↦ (categoryOneLogMatrix RvC y m).map Complex.re) ∧
       Function.Injective (fun m : ℤ ↦ (categoryOneLogMatrix RpC y m).map Complex.re)) ∧
      (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ velocityVerletSmallHamiltonian τ q p m)) ∧
      (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ positionVerletSmallHamiltonian τ q p m)) ∧
      (velocityVerletSmallHamiltonian τ 0 1 0 > 1 / 2 ∧
       velocityVerletSmallHamiltonian τ 1 0 0 < 1 / 2 ∧
       ∀ m : ℤ, velocityVerletSmallHamiltonian τ 0 1 m ≠ 1 / 2) ∧
      (positionVerletSmallHamiltonian τ 0 1 0 < 1 / 2 ∧
       positionVerletSmallHamiltonian τ 1 0 0 > 1 / 2 ∧
       ∀ m : ℤ, positionVerletSmallHamiltonian τ 1 0 m ≠ 1 / 2)) ∧
    (Matrix.trace (velocityVerletMatrix 2) = -2 ∧ velocityVerletMatrix 2 ≠ -1 ∧
      Matrix.trace (positionVerletMatrix 2) = -2 ∧ positionVerletMatrix 2 ≠ -1 ∧
      (¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 ∧
        NormedSpace.exp Z = (velocityVerletMatrix 2).map Complex.ofReal) ∧
      (¬ ∃ (Z : Matrix (Fin 2) (Fin 2) ℂ) (H : ℂ → ℂ → ℂ),
        NormedSpace.exp Z = (velocityVerletMatrix 2).map Complex.ofReal ∧ ∀ q p : ℂ,
          HasDerivAt (H q) ((Z 0 0 * q + Z 0 1 * p) / 2) p ∧
          HasDerivAt (fun x ↦ H x p) (-((Z 1 0 * q + Z 1 1 * p) / 2)) q) ∧
      (¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 ∧
        NormedSpace.exp Z = (positionVerletMatrix 2).map Complex.ofReal) ∧
      (¬ ∃ (Z : Matrix (Fin 2) (Fin 2) ℂ) (H : ℂ → ℂ → ℂ),
        NormedSpace.exp Z = (positionVerletMatrix 2).map Complex.ofReal ∧ ∀ q p : ℂ,
          HasDerivAt (H q) ((Z 0 0 * q + Z 0 1 * p) / 2) p ∧
          HasDerivAt (fun x ↦ H x p) (-((Z 1 0 * q + Z 1 1 * p) / 2)) q)) ∧
    (∀ τ : ℝ, 2 < τ →
      let RvC := (velocityVerletMatrix τ).map Complex.ofReal
      let RpC := (positionVerletMatrix τ).map Complex.ofReal
      let y := symplecticEulerLargeEigenvalue τ
      Matrix.trace (velocityVerletMatrix τ) < -2 ∧ Matrix.trace (positionVerletMatrix τ) < -2 ∧
      (¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, Matrix.trace Z = 0 ∧
        NormedSpace.exp (Z.map Complex.ofReal) = RvC) ∧
      (¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, Matrix.trace Z = 0 ∧
        NormedSpace.exp (Z.map Complex.ofReal) = RpC) ∧
      (∀ m : ℤ, Matrix.trace (categoryOneLogMatrix RvC y m) = 0 ∧
        NormedSpace.exp (categoryOneLogMatrix RvC y m) = RvC ∧
        (∃ q p : ℝ, (categoryOneHamiltonian RvC y τ q p m).im ≠ 0) ∧
        Matrix.trace (categoryOneLogMatrix RpC y m) = 0 ∧
        NormedSpace.exp (categoryOneLogMatrix RpC y m) = RpC ∧
        (∃ q p : ℝ, (categoryOneHamiltonian RpC y τ q p m).im ≠ 0)) ∧
      (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ categoryOneHamiltonian RvC y τ q p m)) ∧
      (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ categoryOneHamiltonian RpC y τ q p m))) := by
  refine ⟨fun τ hτ0 hτ2 ↦ ?_, ?_, fun τ hτ2 ↦ ?_⟩
  · have hc := verlet_small_coeffs_ne_half hτ0 hτ2
    have hv := verlet_small_aux _ hτ0 hτ2 (velocityVerletMatrix_det τ) (by simp; ring)
      (velocityVerletSmallHamiltonian_eq_categoryOne hτ0 hτ2)
    have hp := verlet_small_aux _ hτ0 hτ2 (positionVerletMatrix_det τ) (by simp; ring)
      (positionVerletSmallHamiltonian_eq_categoryOne hτ0 hτ2)
    have htr : |2 - τ ^ 2| < 2 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    exact ⟨by simpa using htr, by simpa using htr, by simp, by simp,
      ⟨fun m ↦ ⟨(hv.1 m).1, (hv.1 m).2.1, (hp.1 m).1, (hp.1 m).2.1⟩, hv.2.1, hp.2.1⟩,
      hv.2.2, hp.2.2, hc.2.2.2.1, hc.2.2.2.2⟩
  · have hv2 : Matrix.trace (velocityVerletMatrix 2) = -2 := by simp; norm_num
    have hp2 : Matrix.trace (positionVerletMatrix 2) = -2 := by simp; norm_num
    have hvne : velocityVerletMatrix 2 ≠ -1 := fun h ↦ by simpa using congr_fun (congr_fun h 0) 1
    have hpne : positionVerletMatrix 2 ≠ -1 := fun h ↦ by simpa using congr_fun (congr_fun h 1) 0
    obtain ⟨hnv1, hnv2⟩ := category_iiib_properties hv2 hvne 2 (by norm_num)
    obtain ⟨hnp1, hnp2⟩ := category_iiib_properties hp2 hpne 2 (by norm_num)
    exact ⟨hv2, hvne, hp2, hpne, hnv1, by simpa using hnv2, hnp1, by simpa using hnp2⟩
  · let y' : ℂ := (((2 - τ ^ 2 - τ * Real.sqrt (τ ^ 2 - 4)) / 2 : ℝ) : ℂ)
    have hmul : symplecticEulerLargeEigenvalue τ * y' = 1 := by
      rw [symplecticEulerLargeEigenvalue_def]; dsimp only [y']; norm_cast
      linear_combination -(τ ^ 2 / 4) * Real.sq_sqrt (by nlinarith : 0 ≤ τ ^ 2 - 4)
    have hy0 := left_ne_zero_of_mul_eq_one hmul
    have hy_sum : symplecticEulerLargeEigenvalue τ + (symplecticEulerLargeEigenvalue τ)⁻¹ =
        ((2 - τ ^ 2 : ℝ) : ℂ) := by
      rw [inv_eq_of_mul_eq_one_right hmul, symplecticEulerLargeEigenvalue_def]
      dsimp only [y']; push_cast; ring
    have htrv : Matrix.trace (velocityVerletMatrix τ) < -2 := by simp; nlinarith
    have htrp : Matrix.trace (positionVerletMatrix τ) < -2 := by simp; nlinarith
    obtain ⟨hv_nr, hv_c, hv_i⟩ := category_ic_properties _ τ (by linarith)
      (velocityVerletMatrix_det τ) htrv hy0 (by rw [hy_sum]; simp; ring)
    obtain ⟨hp_nr, hp_c, hp_i⟩ := category_ic_properties _ τ (by linarith)
      (positionVerletMatrix_det τ) htrp hy0 (by rw [hy_sum]; simp; ring)
    exact ⟨htrv, htrp, hv_nr, hp_nr, fun m ↦ ⟨(hv_c m).1, (hv_c m).2.1, (hv_c m).2.2,
      (hp_c m).1, (hp_c m).2.1, (hp_c m).2.2⟩, hv_i, hp_i⟩

end Verlet

section DoubleEuler

/-- Complete four-regime classification of `doubleEulerMatrix τ = R_E(τ/2)^2`:
Category i-a (`0 < τ < 2√2` and `2√2 < τ < 4`), Category ii (`τ = 2√2`, `R_dE = -1`),
Category iii-a (`τ = 4`, unique traceless log `R_dE(4) - 1` and unique shadow Hamiltonian up to an
additive constant among differentiable Hamiltonians), and Category i-b (`τ > 4`). -/
theorem doubleEuler_classification :
    (∀ τ : ℝ, ((0 < τ ∧ τ < 2 * Real.sqrt 2) ∨ (2 * Real.sqrt 2 < τ ∧ τ < 4)) →
      let RC := (doubleEulerMatrix τ).map Complex.ofReal
      |Matrix.trace (doubleEulerMatrix τ)| < 2 ∧ ∃ y : ℂ, y ≠ 0 ∧ y ≠ y⁻¹ ∧
        y + y⁻¹ = RC 0 0 + RC 1 1 ∧
        Function.Injective (fun m : ℤ ↦ (categoryOneLogMatrix RC y m).map Complex.re) ∧
        (∀ m : ℤ, let Z_R := (categoryOneLogMatrix RC y m).map Complex.re
          let ZC := Z_R.map Complex.ofReal
          Matrix.trace Z_R = 0 ∧ NormedSpace.exp ZC = RC ∧
          (∀ q p : ℝ, (categoryOneHamiltonian RC y τ q p m).im = 0) ∧
          ∀ q₀ p₀ : ℝ, SatisfiesRealCanonicalEquations (realShadowHamiltonian Z_R τ)
            (fun t ↦ (expTrajectory ZC τ t q₀ p₀).1.re)
            (fun t ↦ (expTrajectory ZC τ t q₀ p₀).2.re) ∧ ∀ n : ℕ,
            ((expTrajectory ZC τ (n * τ) q₀ p₀).1.re, (expTrajectory ZC τ (n * τ) q₀ p₀).2.re) =
            discreteStep (doubleEulerMatrix τ) n q₀ p₀) ∧
        (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ (categoryOneHamiltonian RC y τ q p m).re))) ∧
    (doubleEulerMatrix (2 * Real.sqrt 2) = -1 ∧
      let R2 := (doubleEulerMatrix (2 * Real.sqrt 2)).map Complex.ofReal
      (∀ (m : ℤ) (C₁ C₂ C₃ : ℂ), C₁ ^ 2 + C₂ * C₃ = 1 →
        Matrix.trace (categoryTwoLogMatrix false C₁ C₂ C₃ m) = 0 ∧
        NormedSpace.exp (categoryTwoLogMatrix false C₁ C₂ C₃ m) = R2) ∧
      (∀ Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 → NormedSpace.exp Z = R2 → ∃ m : ℤ,
        ∃ C₁ C₂ C₃ : ℂ, C₁ ^ 2 + C₂ * C₃ = 1 ∧ Z = categoryTwoLogMatrix false C₁ C₂ C₃ m) ∧
      ((∃ H_real : ℕ → ℝ → ℝ → ℝ, (∀ n : ℕ, ∃ C₁ C₂ C₃ : ℂ, C₁ ^ 2 + C₂ * C₃ = 1 ∧ ∀ q p : ℝ,
          (H_real n q p : ℂ) = categoryTwoHamiltonian false C₁ C₂ C₃ (2 * Real.sqrt 2) q p 1) ∧
          Function.Injective (fun n : ℕ ↦ H_real n 1 0)) ∧
       (∃ H_cplx : ℕ → ℝ → ℝ → ℂ, (∀ n : ℕ, ∃ C₁ C₂ C₃ : ℂ, C₁ ^ 2 + C₂ * C₃ = 1 ∧ ∀ q p : ℝ,
          H_cplx n q p = categoryTwoHamiltonian false C₁ C₂ C₃ (2 * Real.sqrt 2) q p 1) ∧
          (∀ n : ℕ, (H_cplx n 1 0).im ≠ 0) ∧ Function.Injective (fun n : ℕ ↦ H_cplx n 1 0)))) ∧
    (Matrix.trace (doubleEulerMatrix 4) = 2 ∧ doubleEulerMatrix 4 ≠ 1 ∧
      let R4 := (doubleEulerMatrix 4).map Complex.ofReal
      (∃! Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 ∧ NormedSpace.exp Z = R4) ∧
      (∀ (Z : Matrix (Fin 2) (Fin 2) ℂ) (H : ℂ → ℂ → ℂ), NormedSpace.exp Z = R4 →
        (∀ q p : ℂ,
          HasDerivAt (H q) ((Z 0 0 * q + Z 0 1 * p) / 4) p ∧
          HasDerivAt (fun x ↦ H x p) (-((Z 1 0 * q + Z 1 1 * p) / 4)) q) →
        Matrix.trace Z = 0 ∧ Z = R4 - 1 ∧
        ∀ q p : ℂ, H q p = H 0 0 + categoryThreePlusHamiltonian R4 4 q p) ∧
      (let Z_R : Matrix (Fin 2) (Fin 2) ℝ := doubleEulerMatrix 4 - 1
       let ZC := Z_R.map Complex.ofReal
       Matrix.trace Z_R = 0 ∧ NormedSpace.exp ZC = R4 ∧
       ∀ q₀ p₀ : ℝ, SatisfiesRealCanonicalEquations (realShadowHamiltonian Z_R 4)
         (fun t ↦ (expTrajectory ZC 4 t q₀ p₀).1.re)
         (fun t ↦ (expTrajectory ZC 4 t q₀ p₀).2.re) ∧ ∀ n : ℕ,
         ((expTrajectory ZC 4 (n * 4) q₀ p₀).1.re, (expTrajectory ZC 4 (n * 4) q₀ p₀).2.re) =
           discreteStep (doubleEulerMatrix 4) n q₀ p₀)) ∧
    (∀ τ : ℝ, 4 < τ → let RC := (doubleEulerMatrix τ).map Complex.ofReal
      2 < Matrix.trace (doubleEulerMatrix τ) ∧ ∃ y : ℂ, y ≠ 0 ∧ y ≠ y⁻¹ ∧
        y + y⁻¹ = RC 0 0 + RC 1 1 ∧
        (∀ m : ℤ, Matrix.trace (categoryOneLogMatrix RC y m) = 0 ∧
          NormedSpace.exp (categoryOneLogMatrix RC y m) = RC) ∧
        (∀ Z : Matrix (Fin 2) (Fin 2) ℝ, Matrix.trace Z = 0 →
          NormedSpace.exp (Z.map Complex.ofReal) = RC →
            Z = (categoryOneLogMatrix RC y 0).map Complex.re) ∧
        (∀ q p : ℝ, (categoryOneHamiltonian RC y τ q p 0).im = 0) ∧
        (∀ m : ℤ, m ≠ 0 → ∃ q p : ℝ, (categoryOneHamiltonian RC y τ q p m).im ≠ 0) ∧
        (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ categoryOneHamiltonian RC y τ q p m))) := by
  have hsq8 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨fun τ hτ ↦ ?_, ?_, ?_, fun τ hτ4 ↦ ?_⟩
  · have h2nn := Real.sqrt_nonneg 2
    have htr : |Matrix.trace (doubleEulerMatrix τ)| < 2 := by
      rw [doubleEulerMatrix_trace, abs_lt]
      rcases hτ with ⟨_, _⟩ | ⟨_, _⟩
      · have : τ ^ 2 < 8 := by nlinarith [hsq8]
        constructor <;> nlinarith [sq_nonneg (2 - τ ^ 2 / 4)]
      · have : 8 < τ ^ 2 ∧ τ ^ 2 < 16 := ⟨by nlinarith [hsq8], by nlinarith⟩
        constructor <;> nlinarith
    exact ⟨htr, category_ia_real_properties (doubleEulerMatrix_det τ) htr τ
      (by rcases hτ with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith)⟩
  · have h4 : (2 * Real.sqrt 2) ^ 4 = 64 := by nlinarith [hsq8]
    have hde : doubleEulerMatrix (2 * Real.sqrt 2) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hsq8, h4] <;> norm_num
    have hmap : (doubleEulerMatrix (2 * Real.sqrt 2)).map Complex.ofReal = -1 := by
      rw [hde]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hinf := exists_infinitely_many_real_and_complex_categoryTwo false
      (τ := 2 * Real.sqrt 2) (by positivity)
    exact ⟨hde, fun m C₁ C₂ C₃ hC ↦ ⟨trace_categoryTwoLogMatrix false C₁ C₂ C₃ m,
        (exp_categoryTwoLogMatrix false hC m).trans hmap.symm⟩,
      fun Z htr hexp ↦ exists_categoryTwoLogMatrix_of_exp_eq_pm_one htr
        (by simpa [hmap] using hexp),
      by simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hinf⟩
  · have htr4 : Matrix.trace (doubleEulerMatrix 4) = 2 := by
      rw [doubleEulerMatrix_trace]; norm_num
    have hneC : (doubleEulerMatrix 4).map Complex.ofReal ≠ 1 := fun h ↦ by
      have h01 := congr_fun (congr_fun h 0) 1; simp at h01; norm_num at h01
    have hne4 : doubleEulerMatrix 4 ≠ 1 := fun h ↦ hneC <| by
      rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have htrC : Matrix.trace ((doubleEulerMatrix 4).map Complex.ofReal) = 2 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using congrArg Complex.ofReal htr4
    have hflow := categoryThreePlus_real_flow
      (doubleEulerMatrix_det 4) htr4 (τ := 4) (by norm_num)
    refine ⟨htr4, hne4, existsUnique_traceless_log_of_trace_eq_two
        (map_ofReal_det (doubleEulerMatrix_det 4)) htrC hneC,
      fun Z H hexp hH ↦ ?_, (hflow 0 0).1, (hflow 0 0).2.1,
      fun q₀ p₀ ↦ ⟨by simpa using (hflow q₀ p₀).2.2.1, by simpa using (hflow q₀ p₀).2.2.2.1⟩⟩
    simpa using categoryThreePlus_hamiltonian_unique_up_to_const htrC hneC hexp
      (by norm_num : (4 : ℂ) ≠ 0) H (by simpa using hH)
  · have htr : 2 < Matrix.trace (doubleEulerMatrix τ) := by
      rw [doubleEulerMatrix_trace]; nlinarith [(by nlinarith : (16 : ℝ) < τ ^ 2)]
    have htr_add : 2 < doubleEulerMatrix τ 0 0 + doubleEulerMatrix τ 1 1 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using htr
    have hdetC := map_ofReal_det (doubleEulerMatrix_det τ)
    have hneC := trace_sq_ne_four_ofReal (by nlinarith)
    obtain ⟨y, hy0, hy_sum, _, _, hy_ne⟩ := exists_eigenvalue_of_det_eq_one hdetC
    obtain ⟨h0, hm⟩ := categoryOneHamiltonian_case_ib (doubleEulerMatrix_det τ) htr_add
      (by simpa [Matrix.map_apply] using hy_sum) (τ := τ) (by linarith)
    exact ⟨htr, y, hy0, hy_ne hneC, hy_sum, fun m ↦ ⟨trace_categoryOneLogMatrix _ _ _,
        exp_categoryOneLogMatrix hdetC hneC hy0 hy_sum m⟩,
      (unique_real_traceless_log_of_two_lt_trace (doubleEulerMatrix_det τ) htr_add hy0
        (by simpa [Matrix.map_apply] using hy_sum)).2, h0, hm,
      categoryOneHamiltonian_injective_int hdetC hneC hy0 hy_sum
        (Complex.ofReal_ne_zero.mpr (by linarith))⟩

end DoubleEuler

section CombinedVerlet

private lemma crit_ordering : 2 < Real.sqrt 5 ∧ 0 < 2 * (Real.sqrt 5 - 1) ∧
    2 * (Real.sqrt 5 - 1) < 4 ∧ 4 < 4 * Real.sqrt 2 ∧
    4 * Real.sqrt 2 < 2 * (Real.sqrt 5 + 1) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5_lo : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  exact ⟨h5_lo, by linarith, by nlinarith [Real.sqrt_nonneg 5],
    by nlinarith [Real.sqrt_nonneg 2], by nlinarith [h5, h2, h5_lo, Real.sqrt_nonneg 2]⟩

private lemma combinedVerlet_trace_add_two_factored (τ : ℝ) :
    Matrix.trace (combinedVerletMatrix τ) + 2 =
      -((τ - 4) * (τ - 2 * (Real.sqrt 5 - 1)) * (τ - 2 * (Real.sqrt 5 + 1))) *
        ((τ + 4) * (τ + 2 + 2 * Real.sqrt 5) * (τ - 2 + 2 * Real.sqrt 5)) / 1024 := by
  rw [combinedVerletMatrix_trace_add_two,
    show τ ^ 2 + 4 * τ - 16 = (τ - 2 * (Real.sqrt 5 - 1)) * (τ + 2 + 2 * Real.sqrt 5) by
      linear_combination 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
    show τ ^ 2 - 4 * τ - 16 = (τ - 2 * (Real.sqrt 5 + 1)) * (τ - 2 + 2 * Real.sqrt 5) by
      linear_combination 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring

/-- Exact characterization of the positive critical steps `τ > 0` where
`Matrix.trace (combinedVerletMatrix τ) = -2`. -/
theorem combinedVerletMatrix_trace_eq_neg_two_iff {τ : ℝ} (hτ : 0 < τ) :
    Matrix.trace (combinedVerletMatrix τ) = -2 ↔
      τ = 2 * (Real.sqrt 5 - 1) ∨ τ = 4 ∨ τ = 2 * (Real.sqrt 5 + 1) := by
  obtain ⟨h5_lo, _⟩ := crit_ordering
  rw [← sub_eq_zero, sub_neg_eq_add, combinedVerlet_trace_add_two_factored]
  simp [(by linarith : τ + 4 ≠ 0), (by linarith : τ + 2 + 2 * Real.sqrt 5 ≠ 0),
    (by linarith : τ - 2 + 2 * Real.sqrt 5 ≠ 0), sub_eq_zero, or_comm, or_left_comm, or_assoc]

/-- Critical breakdown of Combined Verlet `R_vp(τ) = R_v(τ/2) R_p(τ/2)` at all three positive
critical time-increments `2 (√5 - 1)`, `4`, and `2 (√5 + 1)` (Category iii-b: no traceless
complex matrix logarithm and no differentiable shadow Hamiltonian). -/
theorem combinedVerlet_critical_breakdown {τ : ℝ} (hτ : 0 < τ)
    (hcrit : τ = 2 * (Real.sqrt 5 - 1) ∨ τ = 4 ∨ τ = 2 * (Real.sqrt 5 + 1)) :
    Matrix.trace (combinedVerletMatrix τ) = -2 ∧ combinedVerletMatrix τ ≠ -1 ∧
    (¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 ∧
      NormedSpace.exp Z = (combinedVerletMatrix τ).map Complex.ofReal) ∧
    (¬ ∃ (Z : Matrix (Fin 2) (Fin 2) ℂ) (H : ℂ → ℂ → ℂ),
      NormedSpace.exp Z = (combinedVerletMatrix τ).map Complex.ofReal ∧ ∀ q p : ℂ,
      HasDerivAt (H q) ((Z 0 0 * q + Z 0 1 * p) / (τ : ℂ)) p ∧
      HasDerivAt (fun x ↦ H x p) (-((Z 1 0 * q + Z 1 1 * p) / (τ : ℂ))) q) := by
  have htr := (combinedVerletMatrix_trace_eq_neg_two_iff hτ).mpr hcrit
  have hne : combinedVerletMatrix τ ≠ -1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp only [combinedVerletMatrix_apply_zero_one, Matrix.neg_apply, Matrix.one_apply,
      zero_ne_one, ↓reduceIte, neg_zero, mul_eq_zero] at h01
    have hsub := combinedVerletMatrix_trace_sub_two τ; rw [htr] at hsub
    rcases h01 with (h1 | h2) | h3
    · linarith
    · rw [show τ ^ 2 = 8 by linarith] at hsub; norm_num at hsub
    · rw [show τ ^ 2 = 32 by linarith] at hsub; norm_num at hsub
  exact ⟨htr, hne, category_iiib_properties htr hne τ (Complex.ofReal_ne_zero.mpr hτ.ne')⟩

/-- Complete category summary of Combined Verlet `R_vp(τ) = R_v(τ/2) R_p(τ/2)` across all
non-critical positive time-increments: Category i-a on `(0, 2(√5 - 1))`, `(4, 4√2)`, and
`(4√2, 2(√5 + 1))`, Category ii (`R_vp(4√2) = 1`) at `τ = 4√2`, and Category i-c on
`(2(√5 - 1), 4)` and `(2(√5 + 1), ∞)`. -/
theorem combinedVerlet_category_summary :
    (∀ τ : ℝ, ((0 < τ ∧ τ < 2 * (Real.sqrt 5 - 1)) ∨ (4 < τ ∧ τ < 4 * Real.sqrt 2) ∨
        (4 * Real.sqrt 2 < τ ∧ τ < 2 * (Real.sqrt 5 + 1))) →
      let RC := (combinedVerletMatrix τ).map Complex.ofReal
      |Matrix.trace (combinedVerletMatrix τ)| < 2 ∧ ∃ y : ℂ, y ≠ 0 ∧ y ≠ y⁻¹ ∧
        y + y⁻¹ = RC 0 0 + RC 1 1 ∧
        Function.Injective (fun m : ℤ ↦ (categoryOneLogMatrix RC y m).map Complex.re) ∧
        (∀ m : ℤ, let Z_R := (categoryOneLogMatrix RC y m).map Complex.re
          let ZC := Z_R.map Complex.ofReal
          Matrix.trace Z_R = 0 ∧ NormedSpace.exp ZC = RC ∧
          (∀ q p : ℝ, (categoryOneHamiltonian RC y τ q p m).im = 0) ∧
          ∀ q₀ p₀ : ℝ, SatisfiesRealCanonicalEquations (realShadowHamiltonian Z_R τ)
            (fun t ↦ (expTrajectory ZC τ t q₀ p₀).1.re)
            (fun t ↦ (expTrajectory ZC τ t q₀ p₀).2.re) ∧ ∀ n : ℕ,
            ((expTrajectory ZC τ (n * τ) q₀ p₀).1.re, (expTrajectory ZC τ (n * τ) q₀ p₀).2.re) =
            discreteStep (combinedVerletMatrix τ) n q₀ p₀) ∧
        (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ (categoryOneHamiltonian RC y τ q p m).re))) ∧
    (combinedVerletMatrix (4 * Real.sqrt 2) = 1 ∧
      let R2 := (combinedVerletMatrix (4 * Real.sqrt 2)).map Complex.ofReal
      (∀ (m : ℤ) (C₁ C₂ C₃ : ℂ), C₁ ^ 2 + C₂ * C₃ = 1 →
        Matrix.trace (categoryTwoLogMatrix true C₁ C₂ C₃ m) = 0 ∧
        NormedSpace.exp (categoryTwoLogMatrix true C₁ C₂ C₃ m) = R2) ∧
      (∀ Z : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace Z = 0 → NormedSpace.exp Z = R2 → ∃ m : ℤ,
        ∃ C₁ C₂ C₃ : ℂ, C₁ ^ 2 + C₂ * C₃ = 1 ∧ Z = categoryTwoLogMatrix true C₁ C₂ C₃ m) ∧
      ((∃ H_real : ℕ → ℝ → ℝ → ℝ, (∀ n : ℕ, ∃ C₁ C₂ C₃ : ℂ, C₁ ^ 2 + C₂ * C₃ = 1 ∧ ∀ q p : ℝ,
          (H_real n q p : ℂ) = categoryTwoHamiltonian true C₁ C₂ C₃ (4 * Real.sqrt 2) q p 1) ∧
          Function.Injective (fun n : ℕ ↦ H_real n 1 0)) ∧
       (∃ H_cplx : ℕ → ℝ → ℝ → ℂ, (∀ n : ℕ, ∃ C₁ C₂ C₃ : ℂ, C₁ ^ 2 + C₂ * C₃ = 1 ∧ ∀ q p : ℝ,
          H_cplx n q p = categoryTwoHamiltonian true C₁ C₂ C₃ (4 * Real.sqrt 2) q p 1) ∧
          (∀ n : ℕ, (H_cplx n 1 0).im ≠ 0) ∧ Function.Injective (fun n : ℕ ↦ H_cplx n 1 0)))) ∧
    (∀ τ : ℝ, ((2 * (Real.sqrt 5 - 1) < τ ∧ τ < 4) ∨ 2 * (Real.sqrt 5 + 1) < τ) →
      let RC := (combinedVerletMatrix τ).map Complex.ofReal
      Matrix.trace (combinedVerletMatrix τ) < -2 ∧
      (¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, Matrix.trace Z = 0 ∧
        NormedSpace.exp (Z.map Complex.ofReal) = RC) ∧
      ∃ y : ℂ, y ≠ 0 ∧ y ≠ y⁻¹ ∧ y + y⁻¹ = RC 0 0 + RC 1 1 ∧
        (∀ m : ℤ, Matrix.trace (categoryOneLogMatrix RC y m) = 0 ∧
          NormedSpace.exp (categoryOneLogMatrix RC y m) = RC ∧
          ∃ q p : ℝ, (categoryOneHamiltonian RC y τ q p m).im ≠ 0) ∧
        (∃ q p : ℝ, Function.Injective (fun m : ℤ ↦ categoryOneHamiltonian RC y τ q p m))) := by
  obtain ⟨h5_lo, hr1_pos, hr1_lt4, h4_lt_s, hs_lt_r2⟩ := crit_ordering
  have hsq32 : (4 * Real.sqrt 2) ^ 2 = 32 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨fun τ hτ ↦ ?_, ?_, fun τ hτ ↦ ?_⟩
  · have hτ_pos : 0 < τ := by rcases hτ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have htr_lt2 : Matrix.trace (combinedVerletMatrix τ) < 2 := by
      have hne32 : τ ^ 2 - 32 ≠ 0 := by
        rw [← hsq32, sq_sub_sq]; refine mul_ne_zero (by positivity) (sub_ne_zero.mpr ?_)
        rcases hτ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      linarith [combinedVerletMatrix_trace_sub_two τ,
        show (0 : ℝ) < τ ^ 2 * (τ ^ 2 - 32) ^ 2 / 1024 by positivity]
    have hadd_pos : 0 < Matrix.trace (combinedVerletMatrix τ) + 2 := by
      rw [combinedVerlet_trace_add_two_factored]; refine div_pos (mul_pos (neg_pos.mpr ?_)
        (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))) (by norm_num)
      exact mul_neg_of_pos_of_neg
        (by rcases hτ with ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith)
        (by rcases hτ with ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith)
    have htr := abs_lt.mpr ⟨by linarith, htr_lt2⟩
    exact ⟨htr, category_ia_real_properties (combinedVerletMatrix_det τ) htr τ hτ_pos.ne'⟩
  · have h4 : (4 * Real.sqrt 2) ^ 4 = 1024 := by nlinarith [hsq32]
    have h6 : (4 * Real.sqrt 2) ^ 6 = 32768 := by nlinarith [hsq32, h4]
    have hcv : combinedVerletMatrix (4 * Real.sqrt 2) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hsq32, h4, h6] <;> norm_num
    have hmap : (combinedVerletMatrix (4 * Real.sqrt 2)).map Complex.ofReal = 1 := by
      rw [hcv]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hinf := exists_infinitely_many_real_and_complex_categoryTwo true
      (τ := 4 * Real.sqrt 2) (by positivity)
    exact ⟨hcv, fun m C₁ C₂ C₃ hC ↦ ⟨trace_categoryTwoLogMatrix true C₁ C₂ C₃ m,
        (exp_categoryTwoLogMatrix true hC m).trans hmap.symm⟩,
      fun Z htr hexp ↦ exists_categoryTwoLogMatrix_of_exp_eq_pm_one htr
        (by simpa [hmap] using hexp),
      by simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hinf⟩
  · have hτ_pos : 0 < τ := by rcases hτ with ⟨h, _⟩ | h <;> linarith
    have htr : Matrix.trace (combinedVerletMatrix τ) < -2 := by
      suffices Matrix.trace (combinedVerletMatrix τ) + 2 < 0 by linarith
      rw [combinedVerlet_trace_add_two_factored]
      refine div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ?_)
        (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))) (by norm_num)
      rcases hτ with ⟨h1, h2⟩ | h1
      · exact mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    obtain ⟨y, hy0, hy_sum, _, _, hy_ne⟩ :=
      exists_eigenvalue_of_det_eq_one (map_ofReal_det (combinedVerletMatrix_det τ))
    obtain ⟨hnr, hcplx, hinj⟩ := category_ic_properties (combinedVerletMatrix τ) τ hτ_pos.ne'
      (combinedVerletMatrix_det τ) htr hy0 hy_sum
    exact ⟨htr, hnr, y, hy0, hy_ne (trace_sq_ne_four_ofReal (by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr; nlinarith)),
      hy_sum, hcplx, hinj⟩

end CombinedVerlet

end Papers.arxiv_2405_07410
