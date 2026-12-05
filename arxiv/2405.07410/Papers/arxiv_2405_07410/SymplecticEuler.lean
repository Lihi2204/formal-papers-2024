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

public import Papers.arxiv_2405_07410.Classification
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Symplectic Euler Shadow Hamiltonians and Continuous Trajectories

Breakdown at `τ = 2`, small-step real shadow Hamiltonians, `τ → 0⁺` limit and Maclaurin series
convergence (`0 < τ < 2`) vs divergence (`τ > 2`), rotation/periodicity, and large-step divergence
for symplectic Euler `R_E(τ)` on the 1D harmonic oscillator (`arXiv:2405.07410`, standard Lean
axioms).

## Source correspondence (`nonunique.tex`)

* `\label{eq:reuler}` (`122-123`): `symplecticEulerMatrix*`, `symplecticEuler_critical_two`.
* `\label{eq:h11}`, `note1` (`39-40,123-126,133,398-404`):
  `symplecticEulerSmall*`, `arccos_one_sub_sq_div_two_*`,
  `abs_symplecticEulerSmallLambda_zero_lt`, `tendsto_symplecticEulerSmallHamiltonian_zero`,
  `symplecticEulerKernelCoeff*`, `symplecticEulerSeriesCoeff*`,
  `hasSum_symplecticEulerSmallHamiltonian_series`, `not_summable_symplecticEuler_series_of_two_lt`.
* `\label{eq:h12}` (`128-132`): `symplecticEulerLargeLambda`, `symplecticEulerLargeHamiltonian`,
  `symplecticEulerLargeEigenvalue`, `symplecticEulerLargeLogMatrix`,
  `symplecticEulerLargeHamiltonian_*`, `not_exists_real_log_symplecticEuler_of_two_lt`.
* `\label{eq:ct}`, `\label{fig:1}` (`43-47,137-149`):
  `symplecticEulerSmallTrajectory*`, `symplecticEulerSmallPeriod*`,
  `symplecticEuler_fig1_instance`, `symplecticEulerLargeTrajectory*`.

## Formalization Notes: None.
-/

public section

namespace Papers.arxiv_2405_07410

open Matrix NormedSpace

private lemma expTrajectory_symplecticEuler_mat2 {Z : Matrix (Fin 2) (Fin 2) ℂ}
    {τ : ℝ} {t k ω s c : ℂ} (q₀ p₀ : ℝ)
    (hkZ : (t / (τ : ℂ)) • Z = k • mat2 (-(τ : ℂ)) 2 (-2) (τ : ℂ))
    (h0 : ω = 0 → k = 0 ∧ s = 0 ∧ c = 1)
    (hne : ω ≠ 0 → (k * -(τ : ℂ)) ^ 2 + (k * 2) * (k * -2) = ω ^ 2 ∧
      Complex.cosh ω = c ∧ Complex.sinh ω / ω * k = s) :
    expTrajectory Z τ t q₀ p₀ = ((2 * (p₀ : ℂ) - (τ : ℂ) * (q₀ : ℂ)) * s + (q₀ : ℂ) * c,
      ((τ : ℂ) * (p₀ : ℂ) - 2 * (q₀ : ℂ)) * s + (p₀ : ℂ) * c) := by
  rw [expTrajectory_def, expFlowMatrix_def, hkZ]; by_cases hω0 : ω = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0 hω0; rw [zero_smul, NormedSpace.exp_zero]; ext <;> simp
  · obtain ⟨hsq, rfl, rfl⟩ := hne hω0
    have hm : k • mat2 (-(τ : ℂ)) 2 (-2) (τ : ℂ) = mat2 (k * -(τ : ℂ)) (k * 2) (k * -2)
        (-(k * -(τ : ℂ))) := by ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hm, exp_traceless_eq_cosh_sinh hω0 hsq, ← hm]; ext <;> simp <;> ring

section SymplecticEulerMatrix

/-- Transition matrix `mat2 (1 - τ ^ 2) τ (-τ) 1` of the symplectic Euler integrator. -/
def symplecticEulerMatrix (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := mat2 (1 - τ ^ 2) τ (-τ) 1
theorem symplecticEulerMatrix_def (τ : ℝ) :
    symplecticEulerMatrix τ = mat2 (1 - τ ^ 2) τ (-τ) 1 := by rfl
@[simp] theorem symplecticEulerMatrix_apply_zero_zero (τ : ℝ) :
    symplecticEulerMatrix τ 0 0 = 1 - τ ^ 2 := by simp [symplecticEulerMatrix_def]
@[simp] theorem symplecticEulerMatrix_apply_zero_one (τ : ℝ) :
    symplecticEulerMatrix τ 0 1 = τ := by simp [symplecticEulerMatrix_def]
@[simp] theorem symplecticEulerMatrix_apply_one_zero (τ : ℝ) :
    symplecticEulerMatrix τ 1 0 = -τ := by simp [symplecticEulerMatrix_def]
@[simp] theorem symplecticEulerMatrix_apply_one_one (τ : ℝ) :
    symplecticEulerMatrix τ 1 1 = 1 := by simp [symplecticEulerMatrix_def]
@[simp] theorem symplecticEulerMatrix_det (τ : ℝ) : (symplecticEulerMatrix τ).det = 1 := by
  simp only [symplecticEulerMatrix_def, mat2_det]; ring
@[simp] theorem symplecticEulerMatrix_trace (τ : ℝ) : Matrix.trace (symplecticEulerMatrix τ) =
    2 - τ ^ 2 := by simp only [symplecticEulerMatrix_def, mat2_trace]; ring

/-- `symplecticEulerMatrix τ` lies in `Matrix.symplecticGroup Unit ℝ` for every `τ : ℝ`. -/
theorem symplecticEulerMatrix_mem_symplecticGroup (τ : ℝ) : Matrix.reindex finTwoSumUnitEquiv
    finTwoSumUnitEquiv (symplecticEulerMatrix τ) ∈ Matrix.symplecticGroup Unit ℝ :=
  (mem_symplecticGroup_iff_det_eq_one _).mpr (symplecticEulerMatrix_det τ)

private lemma symplecticEuler_det_and_trace_sq {τ : ℝ} (htr : (2 - τ ^ 2) ^ 2 ≠ 4) :
    ((symplecticEulerMatrix τ).map Complex.ofReal).det = 1 ∧
    (((symplecticEulerMatrix τ).map Complex.ofReal) 0 0 +
      ((symplecticEulerMatrix τ).map Complex.ofReal) 1 1) ^ 2 ≠ 4 :=
  ⟨by change (Complex.ofRealHom.mapMatrix (symplecticEulerMatrix τ)).det = 1
      rw [← Complex.ofRealHom.map_det, symplecticEulerMatrix_det, map_one],
   fun h0 ↦ htr <| Complex.ofReal_injective <| by
     simpa [Matrix.map_apply, show (1 - (τ : ℂ) ^ 2) + 1 = ((2 - τ ^ 2 : ℝ) : ℂ) by
       push_cast; ring] using h0⟩

/-- At `τ = 2`, neither a traceless complex logarithm nor a differentiable Hamiltonian exists. -/
theorem symplecticEuler_critical_two :
    (¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.trace Z = 0 ∧ NormedSpace.exp Z = (symplecticEulerMatrix 2).map Complex.ofReal) ∧
    (¬ ∃ (Z : Matrix (Fin 2) (Fin 2) ℂ) (H : ℂ → ℂ → ℂ),
      NormedSpace.exp Z = (symplecticEulerMatrix 2).map Complex.ofReal ∧
      ∀ q p : ℂ,
        HasDerivAt (H q) ((Z 0 0 * q + Z 0 1 * p) / (2 : ℂ)) p ∧
        HasDerivAt (fun x ↦ H x p) (-((Z 1 0 * q + Z 1 1 * p) / (2 : ℂ))) q) := by
  have htr : Matrix.trace ((symplecticEulerMatrix 2).map Complex.ofReal) = -2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  have hne : (symplecticEulerMatrix 2).map Complex.ofReal ≠ -1 := fun h ↦ by
    simpa using congr_fun (congr_fun h 0) 1
  exact ⟨not_exists_traceless_log_of_trace_eq_neg_two htr hne,
    not_exists_hamiltonian_of_trace_eq_neg_two htr hne (by norm_num)⟩

end SymplecticEulerMatrix

section SmallStepReal

/-- Real branch frequency `2 * m * π + arccos (1 - τ ^ 2 / 2)` for `0 < τ < 2`. -/
noncomputable def symplecticEulerSmallLambda (τ : ℝ) (m : ℤ) : ℝ :=
  2 * m * Real.pi + Real.arccos (1 - τ ^ 2 / 2)
theorem symplecticEulerSmallLambda_def (τ : ℝ) (m : ℤ) :
    symplecticEulerSmallLambda τ m = 2 * m * Real.pi + Real.arccos (1 - τ ^ 2 / 2) := by rfl

/-- Small-step real shadow Hamiltonian `λ_m (p^2 + q^2 - τ p q) / (τ √(4 - τ^2))`. -/
noncomputable def symplecticEulerSmallHamiltonian (τ q p : ℝ) (m : ℤ) : ℝ :=
  symplecticEulerSmallLambda τ m * ((p ^ 2 + q ^ 2 - τ * p * q) / (τ * Real.sqrt (4 - τ ^ 2)))
theorem symplecticEulerSmallHamiltonian_def (τ q p : ℝ) (m : ℤ) :
    symplecticEulerSmallHamiltonian τ q p m = symplecticEulerSmallLambda τ m *
      ((p ^ 2 + q ^ 2 - τ * p * q) / (τ * Real.sqrt (4 - τ ^ 2))) := by rfl
@[simp] theorem symplecticEulerSmallHamiltonian_apply (τ q p : ℝ) (m : ℤ) :
    symplecticEulerSmallHamiltonian τ q p m = symplecticEulerSmallLambda τ m *
      ((p ^ 2 + q ^ 2 - τ * p * q) / (τ * Real.sqrt (4 - τ ^ 2))) := by rfl

/-- Principal unit-circle eigenvalue `(1 - τ ^ 2 / 2) + i * (τ * √(4 - τ ^ 2) / 2)`. -/
noncomputable def symplecticEulerSmallEigenvalue (τ : ℝ) : ℂ :=
  ((1 - τ ^ 2 / 2 : ℝ) : ℂ) + ((τ * Real.sqrt (4 - τ ^ 2) / 2 : ℝ) : ℂ) * Complex.I
theorem symplecticEulerSmallEigenvalue_def (τ : ℝ) :
    symplecticEulerSmallEigenvalue τ = ((1 - τ ^ 2 / 2 : ℝ) : ℂ) +
      ((τ * Real.sqrt (4 - τ ^ 2) / 2 : ℝ) : ℂ) * Complex.I := by rfl

/-- Purely real traceless matrix logarithm `(λ_m / √(4 - τ ^ 2)) • mat2 (-τ) 2 (-2) τ`. -/
noncomputable def symplecticEulerSmallLogMatrix (τ : ℝ) (m : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (symplecticEulerSmallLambda τ m / Real.sqrt (4 - τ ^ 2)) • mat2 (-τ) 2 (-2) τ
theorem symplecticEulerSmallLogMatrix_def (τ : ℝ) (m : ℤ) : symplecticEulerSmallLogMatrix τ m =
    (symplecticEulerSmallLambda τ m / Real.sqrt (4 - τ ^ 2)) • mat2 (-τ) 2 (-2) τ := by rfl

private lemma arccos_bounds {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) :
    0 < Real.arccos (1 - τ ^ 2 / 2) ∧ Real.arccos (1 - τ ^ 2 / 2) < Real.pi :=
  ⟨Real.arccos_pos.mpr (by nlinarith), Real.arccos_lt_pi.mpr (by nlinarith)⟩
private lemma smallLambda_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) {m : ℤ} (hm : 0 ≤ m) :
    0 < symplecticEulerSmallLambda τ m := (symplecticEulerSmallLambda_def τ m).symm ▸ by
  nlinarith [(arccos_bounds hτ0 hτ2).1, Real.pi_pos, (by exact_mod_cast hm : (0 : ℝ) ≤ m)]
private lemma smallLambda_neg {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) {m : ℤ} (hm : m < 0) :
    symplecticEulerSmallLambda τ m < 0 := (symplecticEulerSmallLambda_def τ m).symm ▸ by
  nlinarith [(arccos_bounds hτ0 hτ2).2, Real.pi_pos,
    (by exact_mod_cast Int.le_sub_one_of_lt hm : (m : ℝ) ≤ -1)]
private lemma smallLambda_ne_zero {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) (m : ℤ) :
    symplecticEulerSmallLambda τ m ≠ 0 := (le_or_gt 0 m).elim
  (fun h ↦ (smallLambda_pos hτ0 hτ2 h).ne') fun h ↦ (smallLambda_neg hτ0 hτ2 h).ne
private lemma sin_arccos_one_sub {τ : ℝ} (hτ0 : 0 ≤ τ) (h4 : 0 ≤ 4 - τ ^ 2) :
    Real.sin (Real.arccos (1 - τ ^ 2 / 2)) = τ * Real.sqrt (4 - τ ^ 2) / 2 := by
  rw [Real.sin_arccos, show 1 - (1 - τ ^ 2 / 2) ^ 2 = (τ * Real.sqrt (4 - τ ^ 2) / 2) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt h4]; ring, Real.sqrt_sq (by positivity)]

private lemma symplecticEulerSmallEigenvalue_props {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) :
    let y := symplecticEulerSmallEigenvalue τ
    y ≠ 0 ∧ y + y⁻¹ = ((symplecticEulerMatrix τ).map Complex.ofReal) 0 0 +
      ((symplecticEulerMatrix τ).map Complex.ofReal) 1 1 ∧
    (∀ m : ℤ, multivaluedLog y m = (symplecticEulerSmallLambda τ m : ℂ) * Complex.I) ∧
    y - y⁻¹ = ((τ * Real.sqrt (4 - τ ^ 2) : ℝ) : ℂ) * Complex.I := by
  set θ := Real.arccos (1 - τ ^ 2 / 2)
  have hcos : Real.cos θ = 1 - τ ^ 2 / 2 := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin θ = τ * Real.sqrt (4 - τ ^ 2) / 2 :=
    sin_arccos_one_sub hτ0.le (by nlinarith)
  have hy : symplecticEulerSmallEigenvalue τ = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [symplecticEulerSmallEigenvalue_def, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hcos, hsin]
  have hyi : (symplecticEulerSmallEigenvalue τ)⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) *
      Complex.I := by rw [hy, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have ⟨hθ0, hθπ⟩ := arccos_bounds hτ0 hτ2
  refine ⟨hy ▸ Complex.exp_ne_zero _,
    by rw [hyi, symplecticEulerSmallEigenvalue_def, hcos, hsin]; simp [Matrix.map_apply]; ring,
    fun m ↦ by rw [multivaluedLog_def, hy, Complex.log_exp (by simp; linarith [Real.pi_pos])
      (by simp; linarith), symplecticEulerSmallLambda_def]; push_cast; ring,
    by rw [hyi, symplecticEulerSmallEigenvalue_def, hcos, hsin]; push_cast; ring⟩

/-- Every `symplecticEulerSmallLogMatrix τ m` is traceless. -/
theorem symplecticEulerSmallLogMatrix_trace_eq_zero (τ : ℝ) (m : ℤ) :
    Matrix.trace (symplecticEulerSmallLogMatrix τ m) = 0 := by
  simp [symplecticEulerSmallLogMatrix_def]

/-- `(symplecticEulerSmallLogMatrix τ m).map Complex.ofReal` equals `categoryOneLogMatrix`. -/
theorem symplecticEulerSmallLogMatrix_eq_categoryOne {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (m : ℤ) :
    (symplecticEulerSmallLogMatrix τ m).map Complex.ofReal =
      categoryOneLogMatrix ((symplecticEulerMatrix τ).map Complex.ofReal)
        (symplecticEulerSmallEigenvalue τ) m := by
  obtain ⟨_, _, hlogm, hdiff⟩ := symplecticEulerSmallEigenvalue_props hτ0 hτ2
  rw [symplecticEulerSmallLogMatrix_def, categoryOneLogMatrix_def, hlogm m, hdiff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply] <;> field_simp
    [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith)).ne',
      Complex.ofReal_ne_zero.mpr hτ0.ne', Complex.I_ne_zero] <;> ring

/-- `NormedSpace.exp ((symplecticEulerSmallLogMatrix τ m).map Complex.ofReal)` equals `R_E(τ)`. -/
theorem exp_symplecticEulerSmallLogMatrix {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) (m : ℤ) :
    NormedSpace.exp ((symplecticEulerSmallLogMatrix τ m).map Complex.ofReal) =
      (symplecticEulerMatrix τ).map Complex.ofReal := by
  obtain ⟨hy0, hy_sum, _, _⟩ := symplecticEulerSmallEigenvalue_props hτ0 hτ2
  obtain ⟨hdetC, hneC⟩ := symplecticEuler_det_and_trace_sq fun h ↦ by
    rcases mul_eq_zero.mp (by linear_combination h : τ ^ 2 * (τ ^ 2 - 4) = 0) <;> nlinarith
  exact (symplecticEulerSmallLogMatrix_eq_categoryOne hτ0 hτ2 m).symm ▸
    exp_categoryOneLogMatrix hdetC hneC hy0 hy_sum m

/-- `realShadowHamiltonian` on `symplecticEulerSmallLogMatrix` matches the small Hamiltonian. -/
theorem realShadowHamiltonian_symplecticEulerSmallLogMatrix (τ q p : ℝ) (m : ℤ) :
    realShadowHamiltonian (symplecticEulerSmallLogMatrix τ m) τ q p =
      symplecticEulerSmallHamiltonian τ q p m := by
  simp only [realShadowHamiltonian_def, symplecticEulerSmallLogMatrix_def,
    symplecticEulerSmallHamiltonian_def, Matrix.smul_apply, mat2_apply_zero_zero,
    mat2_apply_zero_one, mat2_apply_one_zero, smul_eq_mul]
  by_cases hτ : τ = 0; · simp [hτ]
  by_cases hs : Real.sqrt (4 - τ ^ 2) = 0; · simp [hs]
  field_simp [hτ, hs]; ring

/-- Equivalence between `categoryOneHamiltonian` and `symplecticEulerSmallHamiltonian`. -/
theorem symplecticEulerSmallHamiltonian_eq_categoryOne {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (q p : ℝ) (m : ℤ) :
    categoryOneHamiltonian ((symplecticEulerMatrix τ).map Complex.ofReal)
      (symplecticEulerSmallEigenvalue τ) τ q p m =
      (symplecticEulerSmallHamiltonian τ q p m : ℂ) := by
  rw [← generalShadowHamiltonian_categoryOneLogMatrix,
    ← symplecticEulerSmallLogMatrix_eq_categoryOne hτ0 hτ2 m,
    generalShadowHamiltonian_map_ofReal, realShadowHamiltonian_symplecticEulerSmallLogMatrix]

/-- For `0 < τ ≤ √2`, `arccos (1 - τ ^ 2 / 2) = arcsin (τ * √(1 - τ ^ 2 / 4)) ∈ (0, π / 2]`. -/
theorem arccos_one_sub_sq_div_two_eq_arcsin {τ : ℝ} (hτ0 : 0 < τ) (hτ_le : τ ≤ Real.sqrt 2) :
    Real.arccos (1 - τ ^ 2 / 2) = Real.arcsin (τ * Real.sqrt (1 - τ ^ 2 / 4)) ∧
      Real.arccos (1 - τ ^ 2 / 2) ∈ Set.Ioc 0 (Real.pi / 2) := by
  have h2 : τ ^ 2 ≤ 2 := (sq_le_sq' (by linarith) hτ_le).trans_eq (Real.sq_sqrt (by norm_num))
  exact ⟨by rw [Real.arccos_eq_arcsin (by linarith), show 1 - (1 - τ ^ 2 / 2) ^ 2 =
    (τ * Real.sqrt (1 - τ ^ 2 / 4)) ^ 2 by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring,
    Real.sqrt_sq (by positivity)], Real.arccos_pos.mpr (by nlinarith),
    Real.arccos_le_pi_div_two.mpr (by linarith)⟩

/-- For `√2 < τ < 2`, `arccos (1 - τ^2 / 2) = π - arcsin (τ √(1 - τ^2 / 4)) ∈ (π / 2, π)`. -/
theorem arccos_one_sub_sq_div_two_eq_pi_sub_arcsin {τ : ℝ} (hτ_gt : Real.sqrt 2 < τ)
    (hτ2 : τ < 2) :
    Real.arccos (1 - τ ^ 2 / 2) = Real.pi - Real.arcsin (τ * Real.sqrt (1 - τ ^ 2 / 4)) ∧
      Real.arccos (1 - τ ^ 2 / 2) ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  have hτ0 : 0 < τ := lt_of_le_of_lt (Real.sqrt_nonneg 2) hτ_gt
  have h2 : 2 < τ ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact ⟨by rw [show Real.arccos (1 - τ ^ 2 / 2) = Real.pi - Real.arccos (-(1 - τ ^ 2 / 2)) by
    linarith [Real.arccos_neg (1 - τ ^ 2 / 2)], Real.arccos_eq_arcsin (by linarith), neg_sq,
    show 1 - (1 - τ ^ 2 / 2) ^ 2 = (τ * Real.sqrt (1 - τ ^ 2 / 4)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring, Real.sqrt_sq (by positivity)],
    lt_of_not_ge fun hle ↦ by linarith [Real.arccos_le_pi_div_two.mp hle],
    Real.arccos_lt_pi.mpr (by nlinarith)⟩

/-- For `√2 < τ < 2`, `arccos (1 - τ ^ 2 / 2)` differs from `arcsin (τ * √(1 - τ ^ 2 / 4))`. -/
theorem arccos_one_sub_sq_div_two_ne_arcsin {τ : ℝ} (hτ_gt : Real.sqrt 2 < τ) (hτ2 : τ < 2) :
    Real.arccos (1 - τ ^ 2 / 2) ≠ Real.arcsin (τ * Real.sqrt (1 - τ ^ 2 / 4)) := by
  linarith [(arccos_one_sub_sq_div_two_eq_pi_sub_arcsin hτ_gt hτ2).2.1,
    Real.arcsin_le_pi_div_two (τ * Real.sqrt (1 - τ ^ 2 / 4))]

/-- For `0 < τ < 2`, `m = 0` strictly minimizes `|symplecticEulerSmallLambda τ m|`. -/
theorem abs_symplecticEulerSmallLambda_zero_lt {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) {m : ℤ}
    (hm : m ≠ 0) : |symplecticEulerSmallLambda τ 0| < |symplecticEulerSmallLambda τ m| := by
  rw [show |symplecticEulerSmallLambda τ 0| = Real.arccos (1 - τ ^ 2 / 2) by
    simp [symplecticEulerSmallLambda_def, abs_of_pos (arccos_bounds hτ0 hτ2).1]]
  rcases lt_or_gt_of_ne hm with hm | hm
  · rw [abs_of_neg (smallLambda_neg hτ0 hτ2 hm), symplecticEulerSmallLambda_def]
    nlinarith [Real.pi_pos, (arccos_bounds hτ0 hτ2).2,
      (by exact_mod_cast Int.le_sub_one_of_lt hm : (m : ℝ) ≤ -1)]
  · rw [abs_of_pos (smallLambda_pos hτ0 hτ2 hm.le), symplecticEulerSmallLambda_def]
    nlinarith [Real.pi_pos, (by exact_mod_cast hm : (1 : ℝ) ≤ m)]

/-- For `0 ≤ τ ≤ 2`, `symplecticEulerSmallLambda τ 0 = 2 * Real.arcsin (τ / 2)`. -/
theorem symplecticEulerSmallLambda_zero_eq_two_arcsin {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2) :
    symplecticEulerSmallLambda τ 0 = 2 * Real.arcsin (τ / 2) := by
  have hs := Real.sin_arcsin (by linarith : -1 ≤ τ / 2) (by linarith : τ / 2 ≤ 1)
  have hcos : 1 - τ ^ 2 / 2 = Real.cos (2 * Real.arcsin (τ / 2)) := by
    rw [Real.cos_two_mul', hs]; nlinarith [Real.sin_sq_add_cos_sq (Real.arcsin (τ / 2)), hs]
  rw [symplecticEulerSmallLambda_def, Int.cast_zero, mul_zero, zero_mul, zero_add, hcos,
    Real.arccos_cos (by linarith [Real.arcsin_nonneg.mpr (by linarith : 0 ≤ τ / 2)])
      (by linarith [Real.arcsin_le_pi_div_two (τ / 2)])]

/-- Limit of `symplecticEulerSmallHamiltonian τ q p 0` at `0⁺` is `harmonicOscillatorH0 q p`. -/
theorem tendsto_symplecticEulerSmallHamiltonian_zero (q p : ℝ) :
    Filter.Tendsto (fun τ ↦ symplecticEulerSmallHamiltonian τ q p 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (harmonicOscillatorH0 q p)) := by
  have hslope : Filter.Tendsto (fun h : ℝ ↦ Real.arcsin h / h) (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
    (by simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num) :
      HasDerivAt Real.arcsin 1 0).tendsto_slope_zero.congr fun h ↦ by
      simp [Real.arcsin_zero, div_eq_inv_mul]
  have hhalf : Filter.Tendsto (fun τ : ℝ ↦ τ / 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (((continuous_id : Continuous fun τ : ℝ ↦ τ).div_const 2).tendsto
        0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ h ↦
        div_ne_zero (Set.mem_Ioi.mp h).ne' two_ne_zero)
  have hrt : Real.sqrt 4 = 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hprod := (hslope.comp hhalf).mul (by simpa [hrt] using (ContinuousAt.div (by fun_prop)
    (by fun_prop) (by simp [hrt]) : ContinuousAt (fun τ : ℝ ↦ (p ^ 2 + q ^ 2 - τ * p * q) /
      Real.sqrt (4 - τ ^ 2)) 0).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  rw [one_mul] at hprod; rw [harmonicOscillatorH0_def, add_comm (q ^ 2)]
  refine hprod.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2))
    fun τ hτ ↦ by dsimp only; rw [Function.comp_apply, Pi.div_apply,
      symplecticEulerSmallHamiltonian_apply, symplecticEulerSmallLambda_zero_eq_two_arcsin
        hτ.1.le hτ.2.le]; field_simp [hτ.1.ne'])

/-- Taylor coefficients `c_k` of `Real.arcsin (τ / 2) / (τ * Real.sqrt (1 - (τ / 2) ^ 2))`
satisfying `c₀ = 1 / 2` and `c_{k+1} = ((k + 1) / (2 * (2 * k + 3))) * c_k`. -/
noncomputable def symplecticEulerKernelCoeff : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => ((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 3)) * symplecticEulerKernelCoeff k

@[simp] theorem symplecticEulerKernelCoeff_zero :
    symplecticEulerKernelCoeff 0 = 1 / 2 := by rfl

@[simp] theorem symplecticEulerKernelCoeff_succ (k : ℕ) :
    symplecticEulerKernelCoeff (k + 1) =
      ((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 3)) * symplecticEulerKernelCoeff k := by rfl

/-- Coefficient `H_n(q, p)` of `τ ^ n` in the power series expansion of
`symplecticEulerSmallHamiltonian τ q p 0`. -/
noncomputable def symplecticEulerSeriesCoeff (q p : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then symplecticEulerKernelCoeff (n / 2) * (q ^ 2 + p ^ 2)
  else -(symplecticEulerKernelCoeff (n / 2) * (q * p))

theorem symplecticEulerSeriesCoeff_def (q p : ℝ) (n : ℕ) :
    symplecticEulerSeriesCoeff q p n =
      if n % 2 = 0 then symplecticEulerKernelCoeff (n / 2) * (q ^ 2 + p ^ 2)
      else -(symplecticEulerKernelCoeff (n / 2) * (q * p)) := by rfl

@[simp] theorem symplecticEulerSeriesCoeff_zero (q p : ℝ) :
    symplecticEulerSeriesCoeff q p 0 = harmonicOscillatorH0 q p := by
  simp [symplecticEulerSeriesCoeff_def]
  ring

@[simp] theorem symplecticEulerSeriesCoeff_even (q p : ℝ) (k : ℕ) :
    symplecticEulerSeriesCoeff q p (2 * k) =
      symplecticEulerKernelCoeff k * (q ^ 2 + p ^ 2) := by
  simp [symplecticEulerSeriesCoeff_def]

@[simp] theorem symplecticEulerSeriesCoeff_odd (q p : ℝ) (k : ℕ) :
    symplecticEulerSeriesCoeff q p (2 * k + 1) =
      -(symplecticEulerKernelCoeff k * (q * p)) := by
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [symplecticEulerSeriesCoeff_def, hm, hd]

private noncomputable def scaledKernel (k : ℕ) : ℝ :=
  (4 : ℝ) ^ k * symplecticEulerKernelCoeff k

private lemma scaledKernel_zero : scaledKernel 0 = 1 / 2 := by
  simp [scaledKernel]

private lemma scaledKernel_succ (k : ℕ) :
    scaledKernel (k + 1) = (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) * scaledKernel k := by
  simp only [scaledKernel, pow_succ, symplecticEulerKernelCoeff_succ]
  have hne : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hne]
  ring

private lemma scaledKernel_nonneg (k : ℕ) : 0 ≤ scaledKernel k := by
  induction k with
  | zero => rw [scaledKernel_zero]; norm_num
  | succ k ih => rw [scaledKernel_succ]; positivity

private lemma summable_scaledKernel_deriv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ((2 * (k : ℝ) + 1) * scaledKernel k) * r ^ (2 * k)) := by
  let v : ℕ → ℝ := fun k ↦ ((2 * (k : ℝ) + 1) * scaledKernel k) * r ^ (2 * k)
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ by dsimp only [v]; have := scaledKernel_nonneg k; positivity
  let ρ : ℝ := (1 + r ^ 2) / 2
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by dsimp only [ρ]; nlinarith
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  obtain ⟨K, hK⟩ := exists_nat_ge (3 / (2 * (1 - r ^ 2)))
  have hK_ineq : 3 ≤ 2 * (K : ℝ) * (1 - r ^ 2) := by
    have := (div_le_iff₀ (by linarith : 0 < 2 * (1 - r ^ 2))).mp hK
    linarith
  have hv_step : ∀ k ≥ K, v (k + 1) ≤ ρ * v k := by
    intro k hk
    have hk_real : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h3 : 3 * r ^ 2 ≤ 2 * (k : ℝ) * (1 - r ^ 2) + 1 := by
      have h1 : 3 * r ^ 2 ≤ 3 := by nlinarith
      have h2 : 2 * (K : ℝ) * (1 - r ^ 2) ≤ 2 * (k : ℝ) * (1 - r ^ 2) := by gcongr
      linarith
    have h_ratio : (2 * (k : ℝ) + 2) * r ^ 2 ≤ ρ * (2 * (k : ℝ) + 1) := by
      dsimp only [ρ]
      nlinarith
    have hv_succ : v (k + 1) = ((2 * (k : ℝ) + 2) * r ^ 2) * scaledKernel k * r ^ (2 * k) := by
      dsimp only [v]
      rw [Nat.cast_add, Nat.cast_one, scaledKernel_succ, show 2 * (k + 1) = 2 * k + 2 by omega,
        pow_add]
      have hne : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hv_succ]
    dsimp only [v]
    have hsk := scaledKernel_nonneg k
    have hrk : 0 ≤ r ^ (2 * k) := by positivity
    calc
      ((2 * (k : ℝ) + 2) * r ^ 2) * scaledKernel k * r ^ (2 * k)
        ≤ (ρ * (2 * (k : ℝ) + 1)) * scaledKernel k * r ^ (2 * k) := by gcongr
      _ = ρ * (((2 * (k : ℝ) + 1) * scaledKernel k) * r ^ (2 * k)) := by ring
  have hv_geom : ∀ m : ℕ, v (K + m) ≤ v K * ρ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, pow_succ]
      calc
        v (K + m + 1) ≤ ρ * v (K + m) := hv_step (K + m) (Nat.le_add_right K m)
        _ ≤ ρ * (v K * ρ ^ m) := by gcongr
        _ = v K * (ρ ^ m * ρ) := by ring
  have hsum_tail : Summable (fun m : ℕ ↦ v (m + K)) :=
    Summable.of_nonneg_of_le (fun m ↦ hv_nn (m + K))
      (fun m ↦ by simpa only [Nat.add_comm K m] using hv_geom m)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (v K))
  exact (summable_nat_add_iff K).mp hsum_tail

private lemma tsum_scaledKernel_eq {u : ℝ} (hu : |u| < 1) :
    ∑' k : ℕ, scaledKernel k * u ^ (2 * k + 1) =
      Real.arcsin u / (2 * Real.sqrt (1 - u ^ 2)) := by
  let r : ℝ := (|u| + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hu_mem : u ∈ Set.Ioo (-r) r := by
    obtain ⟨h1, h2⟩ := abs_lt.mp hu
    exact ⟨by dsimp only [r]; linarith [neg_le_abs u, le_abs_self u],
      by dsimp only [r]; linarith [le_abs_self u]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr0⟩
  let g : ℕ → ℝ → ℝ := fun k x ↦ scaledKernel k * x ^ (2 * k + 1)
  let g' : ℕ → ℝ → ℝ := fun k x ↦ ((2 * (k : ℝ) + 1) * scaledKernel k) * x ^ (2 * k)
  let v : ℕ → ℝ := fun k ↦ ((2 * (k : ℝ) + 1) * scaledKernel k) * r ^ (2 * k)
  have hv_sum : Summable v := summable_scaledKernel_deriv hr0.le hr1
  have hg_deriv : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Ioo (-r) r → HasDerivAt (g k) (g' k x) x := by
    intro k x _
    have hp := (hasDerivAt_pow (2 * k + 1) x).const_mul (scaledKernel k)
    refine hp.congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_tsub_cancel_right]
    ring
  have hg'_bound : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Ioo (-r) r → ‖g' k x‖ ≤ v k := by
    intro k x hx
    have hax : |x| ≤ r := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    have hsk := scaledKernel_nonneg k
    have h_abs : |g' k x| = ((2 * (k : ℝ) + 1) * scaledKernel k) * |x| ^ (2 * k) := by
      dsimp only [g']
      rw [abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    rw [Real.norm_eq_abs, h_abs]
    dsimp only [v]
    gcongr
  have hg0_sum : Summable (fun k ↦ g k 0) := by
    have : (fun k ↦ g k 0) = fun _ ↦ (0 : ℝ) := by ext k; simp [g]
    rw [this]; exact summable_zero
  have hF_deriv : ∀ x ∈ Set.Ioo (-r) r,
      HasDerivAt (fun y ↦ ∑' k, g k y) (∑' k, g' k x) x := fun x hx ↦
    hasDerivAt_tsum_of_isPreconnected hv_sum isOpen_Ioo isPreconnected_Ioo hg_deriv hg'_bound
      h0_mem hg0_sum hx
  have hg'_sum : ∀ x ∈ Set.Ioo (-r) r, Summable (fun k ↦ g' k x) := fun x hx ↦
    Summable.of_norm_bounded hv_sum (fun k ↦ hg'_bound k x hx)
  have hg_sum : ∀ x ∈ Set.Ioo (-r) r, Summable (fun k ↦ g k x) := by
    intro x hx
    refine Summable.of_norm_bounded hv_sum (fun k ↦ ?_)
    have hax : |x| ≤ r := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    have hsk := scaledKernel_nonneg k
    rw [Real.norm_eq_abs]
    dsimp only [g, v]
    rw [abs_mul, abs_pow, abs_of_nonneg hsk, pow_succ]
    calc
      scaledKernel k * (|x| ^ (2 * k) * |x|)
        ≤ scaledKernel k * (r ^ (2 * k) * 1) := by gcongr; linarith
      _ ≤ ((2 * (k : ℝ) + 1) * scaledKernel k) * r ^ (2 * k) := by
        have : scaledKernel k * (r ^ (2 * k) * 1) = (1 * scaledKernel k) * r ^ (2 * k) := by ring
        rw [this]
        gcongr
        linarith
  have hODE : ∀ x ∈ Set.Ioo (-r) r,
      (1 - x ^ 2) * (∑' k, g' k x) - x * (∑' k, g k x) = 1 / 2 := by
    intro x hx
    have hs1 := hg'_sum x hx
    have hs2 := hg_sum x hx
    have hshift : (∑' k, g' k x) = g' 0 x + ∑' k, g' (k + 1) x := hs1.tsum_eq_zero_add
    have hg'0 : g' 0 x = 1 / 2 := by simp [g', scaledKernel_zero]
    have h_mul_x2 : x ^ 2 * (∑' k, g' k x) = ∑' k, x ^ 2 * g' k x := tsum_mul_left.symm
    have h_mul_x : x * (∑' k, g k x) = ∑' k, x * g k x := tsum_mul_left.symm
    have hs1_shift : Summable (fun k ↦ g' (k + 1) x) := (summable_nat_add_iff 1).mpr hs1
    have hs_x2 : Summable (fun k ↦ x ^ 2 * g' k x) := hs1.mul_left (x ^ 2)
    have hs_x : Summable (fun k ↦ x * g k x) := hs2.mul_left x
    have hterm : (fun k ↦ g' (k + 1) x - (x ^ 2 * g' k x + x * g k x)) = fun _ ↦ (0 : ℝ) := by
      ext k
      dsimp only [g', g]
      rw [Nat.cast_add, Nat.cast_one, scaledKernel_succ, show 2 * (k + 1) = 2 * k + 2 by omega]
      have hne : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hzero : (∑' k, g' (k + 1) x) - ((∑' k, x ^ 2 * g' k x) + (∑' k, x * g k x)) = 0 := by
      rw [← hs_x2.tsum_add hs_x, ← hs1_shift.tsum_sub (hs_x2.add hs_x), hterm, tsum_zero]
    linarith [hshift, hg'0, h_mul_x2, h_mul_x, hzero]
  let G : ℝ → ℝ := fun x ↦ Real.sqrt (1 - x ^ 2) * (∑' k, g k x) - Real.arcsin x / 2
  have hG_deriv : ∀ x ∈ Set.Ioo (-r) r, HasDerivAt G 0 x := by
    intro x hx
    have hx_abs : |x| < 1 := lt_trans (abs_lt.mpr hx) hr1
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx_abs]
    have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x2
    have h_inner : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
    have h_sqrt := (Real.hasDerivAt_sqrt h1x2.ne').comp x h_inner
    have h_asin := (Real.hasDerivAt_arcsin (x := x) (by linarith [(abs_lt.mp hx_abs).1])
      (by linarith [(abs_lt.mp hx_abs).2])).div_const 2
    have h_mul := h_sqrt.fun_mul (hF_deriv x hx)
    refine (h_mul.fun_sub h_asin).congr_deriv ?_
    have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 :=
      Real.sq_sqrt h1x2.le
    have h_ode := hODE x hx
    dsimp only [Function.comp_apply]
    field_simp [hsqrt_pos.ne']
    rw [hsq, mul_zero]
    linarith [h_ode]
  have hG_const : G u = G 0 :=
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (fun x hx ↦ (hG_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hG_deriv x hx).deriv) hu_mem h0_mem
  have hG0 : G 0 = 0 := by simp [G, g]
  have hu_abs : |u| < 1 := hu
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [abs_lt.mp hu_abs]
  have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u2
  rw [hG0] at hG_const
  dsimp only [G] at hG_const
  have h_eq : Real.sqrt (1 - u ^ 2) * (∑' k, g k u) = Real.arcsin u / 2 := sub_eq_zero.mp hG_const
  have h_res : (∑' k, g k u) = Real.arcsin u / (2 * Real.sqrt (1 - u ^ 2)) := by
    rw [eq_div_iff (by positivity : 2 * Real.sqrt (1 - u ^ 2) ≠ 0)]
    linarith
  simpa [g] using h_res

/-- Power-series expansion of `symplecticEulerSmallHamiltonian τ q p 0` on `0 < τ < 2`:
`H_E(τ, q, p | 0) = ∑_{n=0}^∞ τ ^ n * H_n(q, p)` with `H₀(q, p) = (q ^ 2 + p ^ 2) / 2`. -/
theorem hasSum_symplecticEulerSmallHamiltonian_series {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (q p : ℝ) :
    HasSum (fun n : ℕ ↦ τ ^ n * symplecticEulerSeriesCoeff q p n)
      (symplecticEulerSmallHamiltonian τ q p 0) := by
  let u : ℝ := τ / 2
  have hu_pos : 0 < u := by positivity
  have hu_abs : |u| < 1 := by dsimp only [u]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have htsum := tsum_scaledKernel_eq hu_abs
  have hr : (0 : ℝ) < (|u| + 1) / 2 := by positivity
  have hr1 : (|u| + 1) / 2 < 1 := by linarith
  have h_sum_u : Summable (fun k : ℕ ↦ scaledKernel k * u ^ (2 * k + 1)) := by
    refine Summable.of_norm_bounded (summable_scaledKernel_deriv hr.le hr1) (fun k ↦ ?_)
    have hsk := scaledKernel_nonneg k
    have h_le : |u| ≤ (|u| + 1) / 2 := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hsk, pow_succ]
    calc
      scaledKernel k * (|u| ^ (2 * k) * |u|)
        ≤ scaledKernel k * (((|u| + 1) / 2) ^ (2 * k) * 1) := by gcongr
      _ ≤ ((2 * (k : ℝ) + 1) * scaledKernel k) * ((|u| + 1) / 2) ^ (2 * k) := by
        have : scaledKernel k * (((|u| + 1) / 2) ^ (2 * k) * 1) =
            (1 * scaledKernel k) * ((|u| + 1) / 2) ^ (2 * k) := by ring
        rw [this]; gcongr; linarith
  let K : ℝ := Real.arcsin (τ / 2) / (τ * Real.sqrt (1 - (τ / 2) ^ 2))
  have hK_has : HasSum (fun k : ℕ ↦ τ ^ (2 * k) * symplecticEulerKernelCoeff k) K := by
    have h1 : HasSum (fun k : ℕ ↦ scaledKernel k * u ^ (2 * k + 1))
        (Real.arcsin u / (2 * Real.sqrt (1 - u ^ 2))) := by
      rw [← htsum]; exact h_sum_u.hasSum
    have h2 := h1.div_const u
    have hfun : (fun k : ℕ ↦ scaledKernel k * u ^ (2 * k + 1) / u) =
        fun k : ℕ ↦ τ ^ (2 * k) * symplecticEulerKernelCoeff k := by
      ext k
      dsimp only [scaledKernel, u]
      rw [pow_succ, div_pow, show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
      have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h4k, hτ0.ne']
    have hval : Real.arcsin u / (2 * Real.sqrt (1 - u ^ 2)) / u = K := by
      dsimp only [K, u]
      field_simp [hτ0.ne']
    rwa [hfun, hval] at h2
  have hEven : HasSum (fun n : ℕ ↦ if Even n then τ ^ n * symplecticEulerSeriesCoeff q p n else 0)
      ((q ^ 2 + p ^ 2) * K) := by
    have hbase : HasSum (fun k : ℕ ↦ τ ^ (2 * k) * symplecticEulerSeriesCoeff q p (2 * k))
        ((q ^ 2 + p ^ 2) * K) := by
      have hm := hK_has.mul_left (q ^ 2 + p ^ 2)
      refine hm.congr_fun ?_
      intro k
      rw [symplecticEulerSeriesCoeff_even]
      ring
    refine (Function.Injective.hasSum_iff
      (f := fun n : ℕ ↦ if Even n then τ ^ n * symplecticEulerSeriesCoeff q p n else 0)
      (g := fun k : ℕ ↦ 2 * k) (fun a b h ↦ by dsimp at h; omega) ?_).mp ?_
    · intro n hn
      have hne : ¬ Even n := fun hev ↦ by
        obtain ⟨k, hk⟩ := hev
        exact hn ⟨k, by dsimp; omega⟩
      simp [hne]
    · simpa [Function.comp_def] using hbase
  have hOdd : HasSum (fun n : ℕ ↦ if ¬ Even n then τ ^ n * symplecticEulerSeriesCoeff q p n else 0)
      (-(τ * (q * p)) * K) := by
    have hbase : HasSum (fun k : ℕ ↦ τ ^ (2 * k + 1) * symplecticEulerSeriesCoeff q p (2 * k + 1))
        (-(τ * (q * p)) * K) := by
      have hm := hK_has.mul_left (-(τ * (q * p)))
      refine hm.congr_fun ?_
      intro k
      rw [symplecticEulerSeriesCoeff_odd, pow_succ]
      ring
    refine (Function.Injective.hasSum_iff
      (f := fun n : ℕ ↦ if ¬ Even n then τ ^ n * symplecticEulerSeriesCoeff q p n else 0)
      (g := fun k : ℕ ↦ 2 * k + 1) (fun a b h ↦ by dsimp at h; omega) ?_).mp ?_
    · intro n hn
      have hev : Even n := by
        by_contra hodd
        obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hodd
        exact hn ⟨k, rfl⟩
      simp [hev]
    · refine hbase.congr_fun fun k ↦ ?_
      simp
  have hTotal := hEven.add hOdd
  have hsum_fun : (fun n : ℕ ↦
      (if Even n then τ ^ n * symplecticEulerSeriesCoeff q p n else 0) +
      (if ¬ Even n then τ ^ n * symplecticEulerSeriesCoeff q p n else 0)) =
      fun n : ℕ ↦ τ ^ n * symplecticEulerSeriesCoeff q p n := by
    ext n; by_cases hn : Even n <;> simp [hn]
  have hsum_val : (q ^ 2 + p ^ 2) * K + -(τ * (q * p)) * K =
      symplecticEulerSmallHamiltonian τ q p 0 := by
    rw [symplecticEulerSmallHamiltonian_apply,
      symplecticEulerSmallLambda_zero_eq_two_arcsin hτ0.le hτ2.le]
    have hsqrt : Real.sqrt (4 - τ ^ 2) = 2 * Real.sqrt (1 - (τ / 2) ^ 2) := by
      have h4 : (4 - τ ^ 2) = 2 ^ 2 * (1 - (τ / 2) ^ 2) := by ring
      rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    dsimp only [K]
    have hne : Real.sqrt (1 - (τ / 2) ^ 2) ≠ 0 := by
      apply ne_of_gt
      exact Real.sqrt_pos.mpr (by nlinarith)
    field_simp [hτ0.ne', hne]
    ring
  rwa [hsum_fun, hsum_val] at hTotal

/-- Divergence of the formal power series for `τ > 2` and `(q, p) ≠ (0, 0)`: the `2k`-th term
grows strictly above a positive lower bound beyond a finite threshold, so the series cannot be
summable. -/
theorem not_summable_symplecticEuler_series_of_two_lt {τ : ℝ} (hτ : 2 < τ) {q p : ℝ}
    (hqp : (q, p) ≠ (0, 0)) :
    ¬ Summable (fun n : ℕ ↦ τ ^ n * symplecticEulerSeriesCoeff q p n) := by
  intro hsum
  have hqp2 : 0 < q ^ 2 + p ^ 2 := by
    by_contra hle
    have hle' : q ^ 2 + p ^ 2 ≤ 0 := le_of_not_gt hle
    have hq0 : q = 0 := by nlinarith [sq_nonneg q, sq_nonneg p]
    have hp0 : p = 0 := by nlinarith [sq_nonneg q, sq_nonneg p]
    exact hqp (Prod.ext hq0 hp0)
  let b : ℕ → ℝ := fun k ↦ symplecticEulerKernelCoeff k * τ ^ (2 * k)
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k ↦ by
    induction k with
    | zero => simp [b]
    | succ k ih =>
      dsimp only [b]
      rw [symplecticEulerKernelCoeff_succ, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      have hbk : 0 < symplecticEulerKernelCoeff k * τ ^ (2 * k) := ih
      have hc : 0 < ((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 3)) := by positivity
      have ht : 0 < τ ^ 2 := by positivity
      calc
        0 < ((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 3)) *
            (symplecticEulerKernelCoeff k * τ ^ (2 * k)) * τ ^ 2 := by positivity
        _ = ((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 3)) * symplecticEulerKernelCoeff k *
            (τ ^ (2 * k) * τ ^ 2) := by ring
  obtain ⟨K, hK⟩ := exists_nat_ge (6 / (τ ^ 2 - 4))
  have hτ4 : 0 < τ ^ 2 - 4 := by nlinarith
  have hK_ge : 6 ≤ (K : ℝ) * (τ ^ 2 - 4) := (div_le_iff₀ hτ4).mp hK
  have hb_step : ∀ k ≥ K, b k ≤ b (k + 1) := by
    intro k hk
    have hk_real : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : 6 ≤ (k : ℝ) * (τ ^ 2 - 4) := by
      have : (K : ℝ) * (τ ^ 2 - 4) ≤ (k : ℝ) * (τ ^ 2 - 4) := by gcongr
      linarith
    have hnum : 2 * (2 * (k : ℝ) + 3) ≤ ((k : ℝ) + 1) * τ ^ 2 := by nlinarith
    have hden : 0 < 2 * (2 * (k : ℝ) + 3) := by positivity
    have hratio : 1 ≤ ((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 3)) * τ ^ 2 := by
      rw [mul_comm, ← mul_div_assoc, one_le_div hden]
      nlinarith
    have hb_succ : b (k + 1) =
        (((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 3)) * τ ^ 2) * b k := by
      dsimp only [b]
      rw [symplecticEulerKernelCoeff_succ, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      ring
    rw [hb_succ]
    nlinarith [hb_pos k]
  have hb_lower : ∀ k ≥ K, b K ≤ b k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc]
      exact (ih (Nat.le_add_right K m)).trans (hb_step (K + m) (Nat.le_add_right K m))
  have hlim := hsum.tendsto_atTop_zero.comp
    (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩ :
      Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop)
  have hbound : ∀ k ≥ K, b K * (q ^ 2 + p ^ 2) ≤
      τ ^ (2 * k) * symplecticEulerSeriesCoeff q p (2 * k) := by
    intro k hk
    rw [symplecticEulerSeriesCoeff_even]
    have : τ ^ (2 * k) * (symplecticEulerKernelCoeff k * (q ^ 2 + p ^ 2)) =
        b k * (q ^ 2 + p ^ 2) := by dsimp only [b]; ring
    rw [this]
    gcongr
    exact hb_lower k hk
  have hpos : 0 < b K * (q ^ 2 + p ^ 2) := mul_pos (hb_pos K) hqp2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (b K * (q ^ 2 + p ^ 2) / 2) (by linarith)
  have hlt1 := hN (max K N) (le_max_right K N)
  have hlt2 := hbound (max K N) (le_max_left K N)
  have hnonneg : 0 ≤ τ ^ (2 * max K N) * symplecticEulerSeriesCoeff q p (2 * max K N) :=
    le_trans hpos.le hlt2
  rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hlt1
  linarith

/-- Explicit trigonometric continuous trajectory `(q(t), p(t))` for `0 < τ < 2`. -/
noncomputable def symplecticEulerSmallTrajectory (τ t q₀ p₀ : ℝ) (m : ℤ) : ℝ × ℝ :=
  let tm := symplecticEulerSmallLambda τ m * t / τ
  ((2 * p₀ - τ * q₀) * (Real.sin tm / Real.sqrt (4 - τ ^ 2)) + q₀ * Real.cos tm,
   (τ * p₀ - 2 * q₀) * (Real.sin tm / Real.sqrt (4 - τ ^ 2)) + p₀ * Real.cos tm)
theorem symplecticEulerSmallTrajectory_def (τ t q₀ p₀ : ℝ) (m : ℤ) :
    symplecticEulerSmallTrajectory τ t q₀ p₀ m =
      let tm := symplecticEulerSmallLambda τ m * t / τ
      ((2 * p₀ - τ * q₀) * (Real.sin tm / Real.sqrt (4 - τ ^ 2)) + q₀ * Real.cos tm,
       (τ * p₀ - 2 * q₀) * (Real.sin tm / Real.sqrt (4 - τ ^ 2)) + p₀ * Real.cos tm) := by rfl
@[simp] theorem symplecticEulerSmallTrajectory_fst (τ t q₀ p₀ : ℝ) (m : ℤ) :
    (symplecticEulerSmallTrajectory τ t q₀ p₀ m).1 = (2 * p₀ - τ * q₀) *
      (Real.sin (symplecticEulerSmallLambda τ m * t / τ) / Real.sqrt (4 - τ ^ 2)) +
      q₀ * Real.cos (symplecticEulerSmallLambda τ m * t / τ) := by rfl
@[simp] theorem symplecticEulerSmallTrajectory_snd (τ t q₀ p₀ : ℝ) (m : ℤ) :
    (symplecticEulerSmallTrajectory τ t q₀ p₀ m).2 = (τ * p₀ - 2 * q₀) *
      (Real.sin (symplecticEulerSmallLambda τ m * t / τ) / Real.sqrt (4 - τ ^ 2)) +
      p₀ * Real.cos (symplecticEulerSmallLambda τ m * t / τ) := by rfl

/-- Coincidence between `symplecticEulerSmallTrajectory` and `expTrajectory` for `0 < τ < 2`. -/
theorem symplecticEulerSmallTrajectory_eq_expTrajectory {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (t q₀ p₀ : ℝ) (m : ℤ) :
    expTrajectory ((symplecticEulerSmallLogMatrix τ m).map Complex.ofReal) τ t q₀ p₀ =
      (((symplecticEulerSmallTrajectory τ t q₀ p₀ m).1 : ℂ),
       ((symplecticEulerSmallTrajectory τ t q₀ p₀ m).2 : ℂ)) := by
  have h4 : 0 < 4 - τ ^ 2 := by nlinarith
  set tm : ℝ := symplecticEulerSmallLambda τ m * t / τ
  refine (expTrajectory_symplecticEuler_mat2
    (Z := (symplecticEulerSmallLogMatrix τ m).map Complex.ofReal) (τ := τ) (t := t)
    (k := ((tm / Real.sqrt (4 - τ ^ 2) : ℝ) : ℂ)) (ω := (tm : ℂ) * Complex.I)
    (s := ((Real.sin tm / Real.sqrt (4 - τ ^ 2) : ℝ) : ℂ)) (c := (Real.cos tm : ℂ)) q₀ p₀
    (by rw [symplecticEulerSmallLogMatrix_def]; ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply, tm] <;> ring)
    (fun hω ↦ by simp [show tm = 0 by simpa using hω])
    fun hω ↦ ⟨?_, by rw [Complex.cosh_mul_I, ← Complex.ofReal_cos], ?_⟩).trans
    (by simp [symplecticEulerSmallTrajectory_def, tm])
  · push_cast; field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h4).ne']
    rw [Complex.I_sq, show ((Real.sqrt (4 - τ ^ 2) : ℝ) : ℂ) ^ 2 = 4 - (τ : ℂ) ^ 2 by
      exact_mod_cast Real.sq_sqrt h4.le]; ring
  · rw [Complex.sinh_mul_I, ← Complex.ofReal_sin]; push_cast
    field_simp [Complex.I_ne_zero, show (tm : ℂ) ≠ 0 from fun h ↦ hω (by simp [h])]

/-- Real canonical equations for `symplecticEulerSmallHamiltonian` along its trajectory. -/
theorem symplecticEulerSmallTrajectory_satisfiesRealCanonicalEquations {τ : ℝ} (hτ0 : 0 < τ)
    (hτ2 : τ < 2) (q₀ p₀ : ℝ) (m : ℤ) :
    SatisfiesRealCanonicalEquations (fun q p ↦ symplecticEulerSmallHamiltonian τ q p m)
      (fun t ↦ (symplecticEulerSmallTrajectory τ t q₀ p₀ m).1)
      (fun t ↦ (symplecticEulerSmallTrajectory τ t q₀ p₀ m).2) := by
  convert satisfiesRealCanonicalEquations_realShadowHamiltonian
    (symplecticEulerSmallLogMatrix_trace_eq_zero τ m) hτ0.ne' q₀ p₀ using 1
  · ext q p; exact (realShadowHamiltonian_symplecticEulerSmallLogMatrix τ q p m).symm
  all_goals (ext t; rw [symplecticEulerSmallTrajectory_eq_expTrajectory hτ0 hτ2]; rfl)

/-- Coincidence with `discreteZStep (symplecticEulerMatrix τ)` at all `n : ℤ`. -/
theorem symplecticEulerSmallTrajectory_int_mul {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (n : ℤ) (q₀ p₀ : ℝ) (m : ℤ) :
    symplecticEulerSmallTrajectory τ (n * τ) q₀ p₀ m =
      discreteZStep (symplecticEulerMatrix τ) n q₀ p₀ := by
  have h2 := expTrajectory_int_mul_ofReal (exp_symplecticEulerSmallLogMatrix hτ0 hτ2 m)
    hτ0.ne' n q₀ p₀
  rw [show (n : ℂ) * (τ : ℂ) = (((n : ℝ) * τ : ℝ) : ℂ) by push_cast; rfl,
    symplecticEulerSmallTrajectory_eq_expTrajectory hτ0 hτ2, Prod.ext_iff] at h2
  exact Prod.ext (Complex.ofReal_injective h2.1) (Complex.ofReal_injective h2.2)

/-- Coincidence with `discreteStep (symplecticEulerMatrix τ)` at all `n : ℕ`. -/
theorem symplecticEulerSmallTrajectory_nat_mul {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (n : ℕ) (q₀ p₀ : ℝ) (m : ℤ) :
    symplecticEulerSmallTrajectory τ (n * τ) q₀ p₀ m =
      discreteStep (symplecticEulerMatrix τ) n q₀ p₀ := by
  simpa [discreteZStep_natCast] using symplecticEulerSmallTrajectory_int_mul hτ0 hτ2 n q₀ p₀ m

private lemma smallTrajectory_deriv_formulas {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (q₀ p₀ : ℝ) (m : ℤ) (t : ℝ) :
    deriv (fun s ↦ (symplecticEulerSmallTrajectory τ s q₀ p₀ m).1) t =
      symplecticEulerSmallLambda τ m / (τ * Real.sqrt (4 - τ ^ 2)) *
        (2 * (symplecticEulerSmallTrajectory τ t q₀ p₀ m).2 -
          τ * (symplecticEulerSmallTrajectory τ t q₀ p₀ m).1) ∧
    deriv (fun s ↦ (symplecticEulerSmallTrajectory τ s q₀ p₀ m).2) t =
      symplecticEulerSmallLambda τ m / (τ * Real.sqrt (4 - τ ^ 2)) *
        (τ * (symplecticEulerSmallTrajectory τ t q₀ p₀ m).2 -
          2 * (symplecticEulerSmallTrajectory τ t q₀ p₀ m).1) := by
  have hcan := ((satisfiesRealCanonicalEquations_iff _ _ _).mp
    (symplecticEulerSmallTrajectory_satisfiesRealCanonicalEquations hτ0 hτ2 q₀ p₀ m)) t
  have hH (x y : ℝ) := (realShadowHamiltonian_symplecticEulerSmallLogMatrix τ x y m).symm
  refine ⟨?_, ?_⟩ <;> [rw [hcan.1.deriv, funext (hH _),
    (hasDerivAt_realShadowHamiltonian_p _ hτ0.ne' _ _).deriv]; rw [hcan.2.deriv,
    funext fun x ↦ hH x _, (hasDerivAt_realShadowHamiltonian_q _ hτ0.ne' _ _).deriv]] <;>
    · simp [symplecticEulerSmallLogMatrix_def]; ring

/-- Non-coincidence of velocity and generalized momentum (`dq/dt ≠ p`) for `0 < τ < 2`. -/
theorem symplecticEulerSmallTrajectory_dq_ne_p {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2) (m : ℤ) :
    2 * symplecticEulerSmallLambda τ m ≠ τ * Real.sqrt (4 - τ ^ 2) ∧
    (∃ q p : ℝ, deriv (fun y ↦ symplecticEulerSmallHamiltonian τ q y m) p ≠ p) ∧
    (∀ q₀ p₀ : ℝ, (q₀, p₀) ≠ (0, 0) → ¬ ∀ t : ℝ,
      deriv (fun s ↦ (symplecticEulerSmallTrajectory τ s q₀ p₀ m).1) t =
        (symplecticEulerSmallTrajectory τ t q₀ p₀ m).2) := by
  have h4 : 0 < 4 - τ ^ 2 := by nlinarith
  have hne_coeff : 2 * symplecticEulerSmallLambda τ m ≠ τ * Real.sqrt (4 - τ ^ 2) := by
    have hsin := sin_arccos_one_sub hτ0.le h4.le
    have hlt := Real.sin_lt (arccos_bounds hτ0 hτ2).1
    rw [symplecticEulerSmallLambda_def]; rcases lt_or_ge m 0 with hm | hm
    · nlinarith [Real.pi_pos, (arccos_bounds hτ0 hτ2).2, mul_pos hτ0 (Real.sqrt_pos.mpr h4),
        (by exact_mod_cast Int.le_sub_one_of_lt hm : (m : ℝ) ≤ -1)]
    · nlinarith [Real.pi_pos, (by exact_mod_cast hm : (0 : ℝ) ≤ m)]
  refine ⟨hne_coeff, ⟨0, 1, fun h0 ↦ hne_coeff ?_⟩, fun q₀ p₀ hqp hfa ↦ ?_⟩
  · rw [funext fun y ↦ (realShadowHamiltonian_symplecticEulerSmallLogMatrix τ 0 y m).symm,
      (hasDerivAt_realShadowHamiltonian_p _ hτ0.ne' 0 1).deriv,
      symplecticEulerSmallLogMatrix_def] at h0
    simp only [Matrix.smul_apply, mat2_apply_zero_zero, mat2_apply_zero_one, smul_eq_mul,
      mul_one, mul_zero] at h0
    exact (div_eq_one_iff_eq (mul_pos hτ0 (Real.sqrt_pos.mpr h4)).ne').mp
      (by linear_combination h0)
  · set c := symplecticEulerSmallLambda τ m / (τ * Real.sqrt (4 - τ ^ 2))
    have he1 := (smallTrajectory_deriv_formulas hτ0 hτ2 q₀ p₀ m 0).1
    have he2 := (smallTrajectory_deriv_formulas hτ0 hτ2 q₀ p₀ m ((1 : ℕ) * τ)).1
    have h0 : symplecticEulerSmallTrajectory τ 0 q₀ p₀ m = (q₀, p₀) := by ext <;> simp
    have h1 : symplecticEulerSmallTrajectory τ ((1 : ℕ) * τ) q₀ p₀ m =
        ((1 - τ ^ 2) * q₀ + τ * p₀, -τ * q₀ + p₀) := by
      rw [symplecticEulerSmallTrajectory_nat_mul hτ0 hτ2 1 q₀ p₀ m]; simp [discreteStep_def]
    rw [hfa 0, h0] at he1; rw [hfa ((1 : ℕ) * τ), h1] at he2
    have hdet : τ * (-(4 - τ ^ 2) * (c - 1 / 2) ^ 2 - τ ^ 2 / 4) < 0 :=
      mul_neg_of_pos_of_neg hτ0 (by nlinarith [sq_nonneg (c - 1 / 2)])
    refine hqp (Prod.ext ((mul_eq_zero.mp ?_).resolve_left hdet.ne)
      ((mul_eq_zero.mp ?_).resolve_left hdet.ne))
    · linear_combination (2 * c - 1) * (he2.symm - he1.symm) + c * τ ^ 2 * he1.symm
    · linear_combination (c * (τ ^ 2 - 2) + 1) * τ * he1.symm + c * τ * (he2.symm - he1.symm)

/-- Quadratic invariant `q^2 - τ q p + p^2 = q₀^2 - τ q₀ p₀ + p₀^2` for `0 < τ < 2`. -/
theorem symplecticEulerSmallTrajectory_invariant {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (t q₀ p₀ : ℝ) (m : ℤ) :
    let q := (symplecticEulerSmallTrajectory τ t q₀ p₀ m).1
    let p := (symplecticEulerSmallTrajectory τ t q₀ p₀ m).2
    q ^ 2 - τ * q * p + p ^ 2 = q₀ ^ 2 - τ * q₀ * p₀ + p₀ ^ 2 := by
  have h4 : 0 < 4 - τ ^ 2 := by nlinarith
  have hsc : Real.cos (symplecticEulerSmallLambda τ m * t / τ) ^ 2 + (4 - τ ^ 2) *
      (Real.sin (symplecticEulerSmallLambda τ m * t / τ) / Real.sqrt (4 - τ ^ 2)) ^ 2 = 1 := by
    rw [div_pow, Real.sq_sqrt h4.le, mul_div_cancel₀ _ h4.ne', Real.cos_sq_add_sin_sq]
  simp only [symplecticEulerSmallTrajectory_fst, symplecticEulerSmallTrajectory_snd]
  linear_combination (q₀ ^ 2 - τ * q₀ * p₀ + p₀ ^ 2) * hsc

private lemma smallTrajectory_angMom {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    {q₀ p₀ : ℝ} (hqp : (q₀, p₀) ≠ (0, 0)) (m : ℤ) (t : ℝ) :
    0 < q₀ ^ 2 - τ * q₀ * p₀ + p₀ ^ 2 ∧
    (symplecticEulerSmallTrajectory τ t q₀ p₀ m).1 *
        deriv (fun s ↦ (symplecticEulerSmallTrajectory τ s q₀ p₀ m).2) t -
      (symplecticEulerSmallTrajectory τ t q₀ p₀ m).2 *
        deriv (fun s ↦ (symplecticEulerSmallTrajectory τ s q₀ p₀ m).1) t =
      -(2 * symplecticEulerSmallLambda τ m / (τ * Real.sqrt (4 - τ ^ 2))) *
        (q₀ ^ 2 - τ * q₀ * p₀ + p₀ ^ 2) := by
  have h4 : 0 < 4 - τ ^ 2 := by nlinarith
  have z {a : ℝ} (h : a ^ 2 ≤ 0) : a = 0 := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg a))
  refine ⟨lt_of_not_ge fun hle ↦ hqp (Prod.ext (z (by nlinarith [sq_nonneg (p₀ - τ / 2 * q₀)]))
    (z (by nlinarith [sq_nonneg (q₀ - τ / 2 * p₀)]))), ?_⟩
  obtain ⟨hdq, hdp⟩ := smallTrajectory_deriv_formulas hτ0 hτ2 q₀ p₀ m t
  rw [hdq, hdp, ← symplecticEulerSmallTrajectory_invariant hτ0 hτ2 t q₀ p₀ m]; ring

/-- For `0 < τ < 2`, `0 ≤ m`, `(q₀, p₀) ≠ (0, 0)`, the trajectory rotates strictly clockwise. -/
theorem symplecticEulerSmallTrajectory_rotation_clockwise {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    {m : ℤ} (hm : 0 ≤ m) {q₀ p₀ : ℝ} (hqp : (q₀, p₀) ≠ (0, 0)) (t : ℝ) :
    let q := fun s ↦ (symplecticEulerSmallTrajectory τ s q₀ p₀ m).1
    let p := fun s ↦ (symplecticEulerSmallTrajectory τ s q₀ p₀ m).2
    q t * deriv p t - p t * deriv q t < 0 := by
  obtain ⟨hq, hang⟩ := smallTrajectory_angMom hτ0 hτ2 hqp m t
  simpa only [hang] using mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (mul_pos two_pos
    (smallLambda_pos hτ0 hτ2 hm)) (mul_pos hτ0 (Real.sqrt_pos.mpr (by nlinarith))))) hq

/-- For `0 < τ < 2`, `m < 0`, `(q₀, p₀) ≠ (0, 0)`, it rotates strictly counterclockwise. -/
theorem symplecticEulerSmallTrajectory_rotation_counterclockwise {τ : ℝ} (hτ0 : 0 < τ)
    (hτ2 : τ < 2) {m : ℤ} (hm : m < 0) {q₀ p₀ : ℝ} (hqp : (q₀, p₀) ≠ (0, 0)) (t : ℝ) :
    let q := fun s ↦ (symplecticEulerSmallTrajectory τ s q₀ p₀ m).1
    let p := fun s ↦ (symplecticEulerSmallTrajectory τ s q₀ p₀ m).2
    0 < q t * deriv p t - p t * deriv q t := by
  obtain ⟨hq, hang⟩ := smallTrajectory_angMom hτ0 hτ2 hqp m t
  simpa only [hang] using mul_pos (neg_pos_of_neg (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    two_pos (smallLambda_neg hτ0 hτ2 hm)) (mul_pos hτ0 (Real.sqrt_pos.mpr (by nlinarith))))) hq

/-- Period `2 * π * τ / |λ_m|` of `symplecticEulerSmallTrajectory` for `0 < τ < 2`. -/
noncomputable def symplecticEulerSmallPeriod (τ : ℝ) (m : ℤ) : ℝ :=
  2 * Real.pi * τ / |symplecticEulerSmallLambda τ m|
theorem symplecticEulerSmallPeriod_def (τ : ℝ) (m : ℤ) : symplecticEulerSmallPeriod τ m =
    2 * Real.pi * τ / |symplecticEulerSmallLambda τ m| := by rfl

/-- Periodicity `traj (t + T) = traj t` of `symplecticEulerSmallTrajectory` for `0 < τ < 2`. -/
theorem symplecticEulerSmallTrajectory_periodic {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    (t q₀ p₀ : ℝ) (m : ℤ) :
    symplecticEulerSmallTrajectory τ (t + symplecticEulerSmallPeriod τ m) q₀ p₀ m =
      symplecticEulerSmallTrajectory τ t q₀ p₀ m := by
  rcases lt_or_gt_of_ne (smallLambda_ne_zero hτ0 hτ2 m) with h | h
  · have hs : symplecticEulerSmallLambda τ m * (t + symplecticEulerSmallPeriod τ m) / τ =
        symplecticEulerSmallLambda τ m * t / τ - 2 * Real.pi := by
      rw [symplecticEulerSmallPeriod_def, abs_of_neg h]; field_simp [hτ0.ne', h.ne]; ring
    ext <;> simp [hs, Real.sin_sub_two_pi, Real.cos_sub_two_pi]
  · have hs : symplecticEulerSmallLambda τ m * (t + symplecticEulerSmallPeriod τ m) / τ =
        symplecticEulerSmallLambda τ m * t / τ + 2 * Real.pi := by
      rw [symplecticEulerSmallPeriod_def, abs_of_pos h]; field_simp [hτ0.ne', h.ne']
    ext <;> simp [hs, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- For `0 < τ < 2`, `symplecticEulerSmallPeriod τ m` is strictly decreasing in `m.natAbs`. -/
theorem symplecticEulerSmallPeriod_strictAnti_natAbs {τ : ℝ} (hτ0 : 0 < τ) (hτ2 : τ < 2)
    {m₁ m₂ : ℤ} (hm : m₁.natAbs < m₂.natAbs) :
    symplecticEulerSmallPeriod τ m₂ < symplecticEulerSmallPeriod τ m₁ := by
  obtain ⟨hpos, hlt⟩ := arccos_bounds hτ0 hτ2
  have h_abs (k : ℤ) : |(k : ℝ)| = k.natAbs := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h1 := abs_add_le (2 * (m₁ : ℝ) * Real.pi) (Real.arccos (1 - τ ^ 2 / 2))
  have h2 := abs_sub_abs_le_abs_sub (2 * (m₂ : ℝ) * Real.pi) (-Real.arccos (1 - τ ^ 2 / 2))
  simp only [sub_neg_eq_add, abs_neg, ← symplecticEulerSmallLambda_def, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, h_abs, abs_of_pos hpos] at h1 h2
  simp only [symplecticEulerSmallPeriod_def]
  exact div_lt_div_of_pos_left (mul_pos (mul_pos two_pos Real.pi_pos) hτ0)
    (abs_pos.mpr (smallLambda_ne_zero hτ0 hτ2 m₁))
    (by nlinarith [Real.pi_pos, (by exact_mod_cast hm : (m₁.natAbs : ℝ) + 1 ≤ m₂.natAbs)])

/-- Concrete small-step phase-space instance at `τ = 33 / 50` and `(q₀, p₀) = (1, 0)`. -/
theorem symplecticEuler_fig1_instance :
    let τ : ℝ := 33 / 50
    let rot := fun (m : ℤ) (t : ℝ) ↦
      (symplecticEulerSmallTrajectory τ t 1 0 m).1 *
          deriv (fun s ↦ (symplecticEulerSmallTrajectory τ s 1 0 m).2) t -
        (symplecticEulerSmallTrajectory τ t 1 0 m).2 *
          deriv (fun s ↦ (symplecticEulerSmallTrajectory τ s 1 0 m).1) t
    (∀ t : ℝ, rot 0 t < 0) ∧ (∀ t : ℝ, rot 1 t < 0) ∧ (∀ t : ℝ, 0 < rot (-1) t) ∧
    (symplecticEulerSmallPeriod τ 1 < symplecticEulerSmallPeriod τ (-1) ∧
      symplecticEulerSmallPeriod τ (-1) < symplecticEulerSmallPeriod τ 0) ∧
    (∀ m : ℤ, m = 0 ∨ m = 1 ∨ m = -1 → ∀ n : ℕ,
      symplecticEulerSmallTrajectory τ (n * τ) 1 0 m =
        discreteStep (symplecticEulerMatrix τ) n 1 0) ∧
    discreteStep (symplecticEulerMatrix τ) 1 1 0 = (1411 / 2500, -33 / 50) := by
  intro τ rot; have ⟨hτ0, hτ2⟩ : 0 < τ ∧ τ < 2 := by norm_num [τ]
  exact ⟨symplecticEulerSmallTrajectory_rotation_clockwise hτ0 hτ2 le_rfl (by norm_num),
    symplecticEulerSmallTrajectory_rotation_clockwise hτ0 hτ2 (by omega) (by norm_num),
    symplecticEulerSmallTrajectory_rotation_counterclockwise hτ0 hτ2 (by omega) (by norm_num),
    ⟨div_lt_div_of_pos_left (mul_pos (mul_pos two_pos Real.pi_pos) hτ0)
      (abs_pos.mpr (smallLambda_ne_zero hτ0 hτ2 (-1))) (by
        rw [abs_of_neg (smallLambda_neg hτ0 hτ2 (by omega)),
          abs_of_pos (smallLambda_pos hτ0 hτ2 (by omega))]
        simp [symplecticEulerSmallLambda_def]; linarith [(arccos_bounds hτ0 hτ2).1]),
      symplecticEulerSmallPeriod_strictAnti_natAbs hτ0 hτ2 (by decide)⟩,
    fun m _ n ↦ symplecticEulerSmallTrajectory_nat_mul hτ0 hτ2 n 1 0 m,
    by rw [discreteStep_def]; norm_num [τ]⟩

end SmallStepReal

section LargeStepComplex

/-- Large-step complex frequency `i(2m+1)π + log 2 - log(τ^2 - 2 + τ√(τ^2 - 4))`. -/
noncomputable def symplecticEulerLargeLambda (τ : ℝ) (m : ℤ) : ℂ :=
  Complex.I * (((2 * m + 1 : ℤ) : ℝ) * Real.pi) + (Real.log 2 : ℂ) -
    (Real.log (τ ^ 2 - 2 + τ * Real.sqrt (τ ^ 2 - 4)) : ℂ)
theorem symplecticEulerLargeLambda_def (τ : ℝ) (m : ℤ) :
    symplecticEulerLargeLambda τ m = Complex.I * (((2 * m + 1 : ℤ) : ℝ) * Real.pi) +
      (Real.log 2 : ℂ) - (Real.log (τ ^ 2 - 2 + τ * Real.sqrt (τ ^ 2 - 4)) : ℂ) := by rfl

/-- Large-step complex shadow Hamiltonian `λ_m * (p^2 + q^2 - τ p q) / (τ √(τ^2 - 4))`. -/
noncomputable def symplecticEulerLargeHamiltonian (τ q p : ℝ) (m : ℤ) : ℂ :=
  symplecticEulerLargeLambda τ m *
    (((p ^ 2 + q ^ 2 - τ * p * q) / (τ * Real.sqrt (τ ^ 2 - 4)) : ℝ) : ℂ)
theorem symplecticEulerLargeHamiltonian_def (τ q p : ℝ) (m : ℤ) :
    symplecticEulerLargeHamiltonian τ q p m = symplecticEulerLargeLambda τ m *
      (((p ^ 2 + q ^ 2 - τ * p * q) / (τ * Real.sqrt (τ ^ 2 - 4)) : ℝ) : ℂ) := by rfl
@[simp] theorem symplecticEulerLargeHamiltonian_apply (τ q p : ℝ) (m : ℤ) :
    symplecticEulerLargeHamiltonian τ q p m = symplecticEulerLargeLambda τ m *
      (((p ^ 2 + q ^ 2 - τ * p * q) / (τ * Real.sqrt (τ ^ 2 - 4)) : ℝ) : ℂ) := by rfl

/-- Real negative eigenvalue `(2 - τ ^ 2 + τ * √(τ ^ 2 - 4)) / 2` for `τ > 2` in `ℂ`. -/
noncomputable def symplecticEulerLargeEigenvalue (τ : ℝ) : ℂ :=
  ((2 - τ ^ 2 + τ * Real.sqrt (τ ^ 2 - 4)) / 2 : ℝ)
theorem symplecticEulerLargeEigenvalue_def (τ : ℝ) :
    symplecticEulerLargeEigenvalue τ = ((2 - τ ^ 2 + τ * Real.sqrt (τ ^ 2 - 4)) / 2 : ℝ) := by rfl

/-- Complex traceless matrix logarithm `(λ_m / √(τ ^ 2 - 4)) • mat2 (-τ) 2 (-2) τ`. -/
noncomputable def symplecticEulerLargeLogMatrix (τ : ℝ) (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (symplecticEulerLargeLambda τ m / ((Real.sqrt (τ ^ 2 - 4) : ℝ) : ℂ)) •
    mat2 (-(τ : ℂ)) 2 (-2) (τ : ℂ)
theorem symplecticEulerLargeLogMatrix_def (τ : ℝ) (m : ℤ) :
    symplecticEulerLargeLogMatrix τ m = (symplecticEulerLargeLambda τ m /
      ((Real.sqrt (τ ^ 2 - 4) : ℝ) : ℂ)) • mat2 (-(τ : ℂ)) 2 (-2) (τ : ℂ) := by rfl

private lemma largeLambda_re_im (τ : ℝ) (m : ℤ) :
    (symplecticEulerLargeLambda τ m).re = Real.log 2 -
      Real.log (τ ^ 2 - 2 + τ * Real.sqrt (τ ^ 2 - 4)) ∧
    (symplecticEulerLargeLambda τ m).im = ((2 * m + 1 : ℤ) : ℝ) * Real.pi := by
  simp only [symplecticEulerLargeLambda_def, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.sub_im, Complex.mul_im]; constructor <;> ring

private lemma symplecticEulerLargeEigenvalue_props {τ : ℝ} (hτ : 2 < τ) :
    let y := symplecticEulerLargeEigenvalue τ
    y ≠ 0 ∧ y + y⁻¹ = ((symplecticEulerMatrix τ).map Complex.ofReal) 0 0 +
      ((symplecticEulerMatrix τ).map Complex.ofReal) 1 1 ∧
    (∀ m : ℤ, multivaluedLog y m = symplecticEulerLargeLambda τ m) ∧
    y - y⁻¹ = ((τ * Real.sqrt (τ ^ 2 - 4) : ℝ) : ℂ) := by
  have h4 : 0 < τ ^ 2 - 4 := by nlinarith
  set α : ℝ := τ ^ 2 - 2 + τ * Real.sqrt (τ ^ 2 - 4)
  have hα : 0 < α := by nlinarith [Real.sqrt_pos.mpr h4]
  have hy_eq : symplecticEulerLargeEigenvalue τ = ((-(2 / α) : ℝ) : ℂ) := by
    have : α * (τ ^ 2 - 2 - τ * Real.sqrt (τ ^ 2 - 4)) = 4 := by
      dsimp [α]; linear_combination -τ ^ 2 * Real.sq_sqrt h4.le
    rw [symplecticEulerLargeEigenvalue_def]; congr 1; field_simp [hα.ne']; linarith
  have hy_inv : (symplecticEulerLargeEigenvalue τ)⁻¹ = ((-(α / 2) : ℝ) : ℂ) := by
    rw [hy_eq, ← Complex.ofReal_inv]; congr 1; field_simp [hα.ne']
  refine ⟨hy_eq ▸ Complex.ofReal_ne_zero.mpr (neg_lt_zero.mpr (div_pos two_pos hα)).ne,
    by rw [hy_inv, symplecticEulerLargeEigenvalue_def]; simp [Matrix.map_apply, α]; ring,
    fun m ↦ ?_,
    by rw [hy_inv, symplecticEulerLargeEigenvalue_def]; simp only [α]; push_cast; ring⟩
  have hlog := (multivaluedLog_eq_re_add_im (symplecticEulerLargeEigenvalue τ) m).1
  rw [hy_eq, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr (div_pos two_pos hα)), Complex.norm_real,
    Real.norm_eq_abs, abs_of_neg (neg_lt_zero.mpr (div_pos two_pos hα)), neg_neg,
    Real.log_div two_ne_zero hα.ne'] at hlog
  rw [hy_eq, hlog, symplecticEulerLargeLambda_def]; push_cast; ring

private lemma generalShadowHamiltonian_largeLogMatrix (τ q p : ℝ) (m : ℤ) :
    generalShadowHamiltonian (symplecticEulerLargeLogMatrix τ m) τ q p =
      symplecticEulerLargeHamiltonian τ q p m := by
  simp only [generalShadowHamiltonian_def, symplecticEulerLargeLogMatrix_def,
    symplecticEulerLargeHamiltonian_def, Matrix.smul_apply, mat2_apply_zero_zero,
    mat2_apply_zero_one, mat2_apply_one_zero, smul_eq_mul]
  by_cases h0 : (τ : ℂ) * ↑(Real.sqrt (τ ^ 2 - 4)) = 0
  · rcases mul_eq_zero.mp h0 with h | h <;> simp [h]
  push_cast; field_simp [mul_ne_zero_iff.mp h0]; ring

private lemma largeLogMatrix_eq_categoryOne {τ : ℝ} (hτ : 2 < τ) (m : ℤ) :
    symplecticEulerLargeLogMatrix τ m = categoryOneLogMatrix ((symplecticEulerMatrix τ).map
      Complex.ofReal) (symplecticEulerLargeEigenvalue τ) m := by
  obtain ⟨_, _, hlogm, hdiff⟩ := symplecticEulerLargeEigenvalue_props hτ
  rw [symplecticEulerLargeLogMatrix_def, categoryOneLogMatrix_def, hlogm m, hdiff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply] <;> field_simp
    [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith)).ne',
      Complex.ofReal_ne_zero.mpr (by linarith : τ ≠ 0)] <;> ring

/-- Equivalence between `categoryOneHamiltonian` and `symplecticEulerLargeHamiltonian`. -/
theorem symplecticEulerLargeHamiltonian_eq_categoryOne {τ : ℝ} (hτ : 2 < τ) (q p : ℝ) (m : ℤ) :
    categoryOneHamiltonian ((symplecticEulerMatrix τ).map Complex.ofReal)
      (symplecticEulerLargeEigenvalue τ) τ q p m = symplecticEulerLargeHamiltonian τ q p m := by
  rw [← generalShadowHamiltonian_categoryOneLogMatrix, ← largeLogMatrix_eq_categoryOne hτ m,
    generalShadowHamiltonian_largeLogMatrix]

/-- Validity of the large-step complex shadow Hamiltonians for `τ > 2`. -/
theorem symplecticEulerLargeHamiltonian_valid {τ : ℝ} (hτ : 2 < τ) (m : ℤ) :
    Matrix.trace (symplecticEulerLargeLogMatrix τ m) = 0 ∧
    NormedSpace.exp (symplecticEulerLargeLogMatrix τ m) =
      (symplecticEulerMatrix τ).map Complex.ofReal ∧
    (∀ q p : ℝ, generalShadowHamiltonian (symplecticEulerLargeLogMatrix τ m) τ q p =
      symplecticEulerLargeHamiltonian τ q p m) ∧
    (∀ q₀ p₀ : ℝ, SatisfiesCanonicalEquations
      (generalShadowHamiltonian (symplecticEulerLargeLogMatrix τ m) τ)
      (fun t ↦ (expTrajectory (symplecticEulerLargeLogMatrix τ m) τ t q₀ p₀).1)
      (fun t ↦ (expTrajectory (symplecticEulerLargeLogMatrix τ m) τ t q₀ p₀).2)) ∧
    (∀ (n : ℕ) (q₀ p₀ : ℝ), expTrajectory (symplecticEulerLargeLogMatrix τ m) τ (n * τ) q₀ p₀ =
      (((discreteStep (symplecticEulerMatrix τ) n q₀ p₀).1 : ℂ),
       ((discreteStep (symplecticEulerMatrix τ) n q₀ p₀).2 : ℂ))) ∧
    (∀ (n : ℤ) (q₀ p₀ : ℝ), expTrajectory (symplecticEulerLargeLogMatrix τ m) τ (n * τ) q₀ p₀ =
      (((discreteZStep (symplecticEulerMatrix τ) n q₀ p₀).1 : ℂ),
       ((discreteZStep (symplecticEulerMatrix τ) n q₀ p₀).2 : ℂ))) := by
  have htrZ : Matrix.trace (symplecticEulerLargeLogMatrix τ m) = 0 := by
    simp [symplecticEulerLargeLogMatrix_def]
  obtain ⟨hy0, hy_sum, _, _⟩ := symplecticEulerLargeEigenvalue_props hτ
  obtain ⟨hdetC, hneC⟩ := symplecticEuler_det_and_trace_sq fun h ↦ by
    rcases mul_eq_zero.mp (by linear_combination h : τ ^ 2 * (τ ^ 2 - 4) = 0) <;> nlinarith
  have hexpZ := (largeLogMatrix_eq_categoryOne hτ m).symm ▸
    exp_categoryOneLogMatrix hdetC hneC hy0 hy_sum m
  exact ⟨htrZ, hexpZ, fun q p ↦ generalShadowHamiltonian_largeLogMatrix τ q p m,
    fun q₀ p₀ ↦ satisfiesCanonicalEquations_generalShadowHamiltonian htrZ
      (Complex.ofReal_ne_zero.mpr (by linarith)) q₀ p₀,
    fun n q₀ p₀ ↦ expTrajectory_nat_mul_ofReal hexpZ (by linarith) n q₀ p₀,
    fun n q₀ p₀ ↦ expTrajectory_int_mul_ofReal hexpZ (by linarith) n q₀ p₀⟩

/-- Non-existence of any real traceless logarithm of `symplecticEulerMatrix τ` for `τ > 2`. -/
theorem not_exists_real_log_symplecticEuler_of_two_lt {τ : ℝ} (hτ : 2 < τ) :
    ¬ ∃ Z : Matrix (Fin 2) (Fin 2) ℝ, Matrix.trace Z = 0 ∧
      NormedSpace.exp (Z.map Complex.ofReal) = (symplecticEulerMatrix τ).map Complex.ofReal :=
  not_exists_real_traceless_log_of_trace_lt_neg_two (by simp; nlinarith)

/-- Explicit hyperbolic continuous trajectory `(q(t), p(t))` for `τ > 2`. -/
noncomputable def symplecticEulerLargeTrajectory (τ : ℝ) (t : ℂ) (q₀ p₀ : ℝ) (m : ℤ) : ℂ × ℂ :=
  let s := ((Real.sqrt (τ ^ 2 - 4) : ℝ) : ℂ)
  let tm := symplecticEulerLargeLambda τ m * t / (τ : ℂ)
  ((2 * ↑p₀ - ↑τ * ↑q₀) * (Complex.sinh tm / s) + ↑q₀ * Complex.cosh tm,
   (↑τ * ↑p₀ - 2 * ↑q₀) * (Complex.sinh tm / s) + ↑p₀ * Complex.cosh tm)
theorem symplecticEulerLargeTrajectory_def (τ : ℝ) (t : ℂ) (q₀ p₀ : ℝ) (m : ℤ) :
    symplecticEulerLargeTrajectory τ t q₀ p₀ m =
      let s := ((Real.sqrt (τ ^ 2 - 4) : ℝ) : ℂ)
      let tm := symplecticEulerLargeLambda τ m * t / (τ : ℂ)
      ((2 * ↑p₀ - ↑τ * ↑q₀) * (Complex.sinh tm / s) + ↑q₀ * Complex.cosh tm,
       (↑τ * ↑p₀ - 2 * ↑q₀) * (Complex.sinh tm / s) + ↑p₀ * Complex.cosh tm) := by rfl
@[simp] theorem symplecticEulerLargeTrajectory_fst (τ : ℝ) (t : ℂ) (q₀ p₀ : ℝ) (m : ℤ) :
    (symplecticEulerLargeTrajectory τ t q₀ p₀ m).1 = (2 * ↑p₀ - ↑τ * ↑q₀) *
      (Complex.sinh (symplecticEulerLargeLambda τ m * t / ↑τ) / ↑(Real.sqrt (τ ^ 2 - 4))) +
      ↑q₀ * Complex.cosh (symplecticEulerLargeLambda τ m * t / ↑τ) := by rfl
@[simp] theorem symplecticEulerLargeTrajectory_snd (τ : ℝ) (t : ℂ) (q₀ p₀ : ℝ) (m : ℤ) :
    (symplecticEulerLargeTrajectory τ t q₀ p₀ m).2 = (↑τ * ↑p₀ - 2 * ↑q₀) *
      (Complex.sinh (symplecticEulerLargeLambda τ m * t / ↑τ) / ↑(Real.sqrt (τ ^ 2 - 4))) +
      ↑p₀ * Complex.cosh (symplecticEulerLargeLambda τ m * t / ↑τ) := by rfl

/-- Coincidence between `symplecticEulerLargeTrajectory` and `expTrajectory` for `τ > 2`. -/
theorem symplecticEulerLargeTrajectory_eq_expTrajectory {τ : ℝ} (hτ : 2 < τ)
    (t : ℂ) (q₀ p₀ : ℝ) (m : ℤ) :
    expTrajectory (symplecticEulerLargeLogMatrix τ m) τ t q₀ p₀ =
      symplecticEulerLargeTrajectory τ t q₀ p₀ m := by
  have h4 : 0 < τ ^ 2 - 4 := by nlinarith
  have hs : ↑(Real.sqrt (τ ^ 2 - 4)) ≠ (0 : ℂ) :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h4).ne'
  set tm : ℂ := symplecticEulerLargeLambda τ m * t / ↑τ
  refine (expTrajectory_symplecticEuler_mat2 (Z := symplecticEulerLargeLogMatrix τ m)
    (τ := τ) (t := t) (k := tm / ↑(Real.sqrt (τ ^ 2 - 4))) (ω := tm)
    (s := Complex.sinh tm / ↑(Real.sqrt (τ ^ 2 - 4))) (c := Complex.cosh tm) q₀ p₀
    (by rw [symplecticEulerLargeLogMatrix_def, smul_smul]; congr 1; simp only [tm]; ring)
    (fun h ↦ by simp [h]) fun h ↦ ⟨?_, rfl, by field_simp [h, hs]⟩).trans
    (by simp [symplecticEulerLargeTrajectory_def, tm])
  field_simp [hs]; rw [show (↑(Real.sqrt (τ ^ 2 - 4)) : ℂ) ^ 2 = ↑τ ^ 2 - 4 by
    exact_mod_cast Real.sq_sqrt h4.le]; ring

/-- Complex canonical equations for `generalShadowHamiltonian` along large trajectories. -/
theorem symplecticEulerLargeTrajectory_satisfiesCanonicalEquations {τ : ℝ} (hτ : 2 < τ)
    (q₀ p₀ : ℝ) (m : ℤ) :
    SatisfiesCanonicalEquations
      (generalShadowHamiltonian (symplecticEulerLargeLogMatrix τ m) τ)
      (fun t ↦ (symplecticEulerLargeTrajectory τ t q₀ p₀ m).1)
      (fun t ↦ (symplecticEulerLargeTrajectory τ t q₀ p₀ m).2) := by
  convert (symplecticEulerLargeHamiltonian_valid hτ m).2.2.2.1 q₀ p₀ using 1
  all_goals (ext t; rw [symplecticEulerLargeTrajectory_eq_expTrajectory hτ])

/-- Coincidence of `symplecticEulerLargeTrajectory` with `discreteZStep` at all `n : ℤ`. -/
theorem symplecticEulerLargeTrajectory_int_mul {τ : ℝ} (hτ : 2 < τ)
    (n : ℤ) (q₀ p₀ : ℝ) (m : ℤ) :
    symplecticEulerLargeTrajectory τ (n * τ) q₀ p₀ m =
      (((discreteZStep (symplecticEulerMatrix τ) n q₀ p₀).1 : ℂ),
       ((discreteZStep (symplecticEulerMatrix τ) n q₀ p₀).2 : ℂ)) := by
  rw [← symplecticEulerLargeTrajectory_eq_expTrajectory hτ]
  exact (symplecticEulerLargeHamiltonian_valid hτ m).2.2.2.2.2 n q₀ p₀

private lemma large_deriv_p {τ : ℝ} (hτ : 2 < τ) (q p : ℝ) (m : ℤ) :
    deriv (fun y : ℂ ↦ generalShadowHamiltonian (symplecticEulerLargeLogMatrix τ m) τ q y) p =
      symplecticEulerLargeLambda τ m *
        (((2 * p - τ * q) / (τ * Real.sqrt (τ ^ 2 - 4)) : ℝ) : ℂ) := by
  rw [(hasDerivAt_generalShadowHamiltonian_p _ (Complex.ofReal_ne_zero.mpr (by linarith))
    q p).deriv, symplecticEulerLargeLogMatrix_def]; simp; ring

/-- Non-coincidence of velocity and generalized momentum (`dq/dt ≠ p`) for `τ > 2`. -/
theorem symplecticEulerLargeTrajectory_dq_ne_p {τ : ℝ} (hτ : 2 < τ) (m : ℤ) :
    (∃ q p : ℝ, deriv (fun y : ℂ ↦
      generalShadowHamiltonian (symplecticEulerLargeLogMatrix τ m) τ q y) p ≠ p) ∧
    (∀ q₀ p₀ : ℝ, (q₀, p₀) ≠ (0, 0) → ¬ ∀ t : ℂ,
      deriv (fun s : ℂ ↦ (symplecticEulerLargeTrajectory τ s q₀ p₀ m).1) t =
        (symplecticEulerLargeTrajectory τ t q₀ p₀ m).2) := by
  have him_zero {x y : ℝ} (h : symplecticEulerLargeLambda τ m *
      ((x / (τ * Real.sqrt (τ ^ 2 - 4)) : ℝ) : ℂ) = (y : ℂ)) : x = 0 ∧ y = 0 := by
    have him : (symplecticEulerLargeLambda τ m).im * (x / (τ * Real.sqrt (τ ^ 2 - 4))) = 0 := by
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_add] using congr_arg Complex.im h
    have hx := (div_eq_zero_iff.mp ((mul_eq_zero.mp him).resolve_left <|
      (largeLambda_re_im τ m).2 ▸ mul_ne_zero
        (by exact_mod_cast (by omega : (2 * m + 1 : ℤ) ≠ 0)) Real.pi_ne_zero)).resolve_right
      (mul_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))).ne'
    rw [hx, zero_div, Complex.ofReal_zero, mul_zero] at h
    exact ⟨hx, Complex.ofReal_injective h.symm⟩
  refine ⟨⟨1, 0, fun h0 ↦ by rw [large_deriv_p hτ 1 0 m] at h0; linarith [(him_zero h0).1]⟩,
    fun q₀ p₀ hqp hfa ↦ ?_⟩
  have h0 : symplecticEulerLargeTrajectory τ 0 q₀ p₀ m = (↑q₀, ↑p₀) := by ext <;> simp
  have hd := (((satisfiesCanonicalEquations_iff _ _ _).mp
    (symplecticEulerLargeTrajectory_satisfiesCanonicalEquations hτ q₀ p₀ m)) 0).1.deriv
  have hp0 : deriv (fun y : ℂ ↦ generalShadowHamiltonian (symplecticEulerLargeLogMatrix τ m)
      τ q₀ y) p₀ = (p₀ : ℂ) := by simpa only [h0, hfa 0] using hd.symm
  rw [large_deriv_p hτ q₀ p₀ m] at hp0
  obtain ⟨hl, hp⟩ := him_zero hp0
  exact hqp (Prod.ext (by nlinarith) hp)

private lemma tendsto_norm_exp_combo_atTop {z : ℂ} (hz : z.re < 0) (c₁ c₂ : ℝ) (hc₂ : c₂ ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ ‖↑c₁ * Complex.exp (z * ↑t) + ↑c₂ * Complex.exp (-(z * ↑t))‖)
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun t ↦ ?_) (((Real.tendsto_exp_atTop.comp
    (Filter.Tendsto.const_mul_atTop (neg_pos.mpr hz) Filter.tendsto_id)).const_mul_atTop
    (abs_pos.mpr hc₂)).atTop_add ((tendsto_const_nhds (x := -|c₁|)).mul
    (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hz Filter.tendsto_id))))
  have h := norm_sub_norm_le ((c₂ : ℂ) * Complex.exp (-(z * ↑t)))
    (-((c₁ : ℂ) * Complex.exp (z * ↑t)))
  simp only [sub_neg_eq_add, add_comm ((c₂ : ℂ) * Complex.exp (-(z * ↑t))), norm_neg, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul, Function.comp_apply,
    id_eq] at h ⊢; linarith

private lemma largeTrajectory_exp_form (τ t q₀ p₀ : ℝ) (m : ℤ) :
    let s := Real.sqrt (τ ^ 2 - 4); let z := symplecticEulerLargeLambda τ m / ↑τ
    (symplecticEulerLargeTrajectory τ t q₀ p₀ m).1 =
      ↑((q₀ + (2 * p₀ - τ * q₀) / s) / 2) * Complex.exp (z * ↑t) +
      ↑((q₀ - (2 * p₀ - τ * q₀) / s) / 2) * Complex.exp (-(z * ↑t)) ∧
    (symplecticEulerLargeTrajectory τ t q₀ p₀ m).2 =
      ↑((p₀ + (τ * p₀ - 2 * q₀) / s) / 2) * Complex.exp (z * ↑t) +
      ↑((p₀ - (τ * p₀ - 2 * q₀) / s) / 2) * Complex.exp (-(z * ↑t)) := by
  simp only [symplecticEulerLargeTrajectory_fst, symplecticEulerLargeTrajectory_snd, Complex.sinh,
    Complex.cosh, show symplecticEulerLargeLambda τ m * ↑t / ↑τ =
      (symplecticEulerLargeLambda τ m / ↑τ) * ↑t by ring]; constructor <;> push_cast <;> ring

/-- Divergence of large-step complex trajectories for `τ > 2`. -/
theorem symplecticEulerLargeTrajectory_unbounded {τ : ℝ} (hτ : 2 < τ) (m : ℤ) :
    (∀ q₀ p₀ : ℝ, (q₀, p₀) ≠ (0, 0) →
      Filter.Tendsto (fun t : ℝ ↦ ‖(symplecticEulerLargeTrajectory τ t q₀ p₀ m).1‖ +
        ‖(symplecticEulerLargeTrajectory τ t q₀ p₀ m).2‖) Filter.atTop Filter.atTop ∨
      Filter.Tendsto (fun t : ℝ ↦ ‖(symplecticEulerLargeTrajectory τ t q₀ p₀ m).1‖ +
        ‖(symplecticEulerLargeTrajectory τ t q₀ p₀ m).2‖) Filter.atBot Filter.atTop) ∧
    Filter.Tendsto (fun t : ℝ ↦ ‖(symplecticEulerLargeTrajectory τ t 1 0 m).1‖)
      Filter.atTop Filter.atTop := by
  set s := Real.sqrt (τ ^ 2 - 4); set z := symplecticEulerLargeLambda τ m / ↑τ
  have hz : z.re < 0 := (div_neg_of_neg_of_pos (sub_neg.mpr (Real.log_lt_log two_pos
    (show (2 : ℝ) < τ ^ 2 - 2 + τ * Real.sqrt (τ ^ 2 - 4) by
      nlinarith [Real.sqrt_nonneg (τ ^ 2 - 4)]))) (by linarith)).trans_eq' <| by
        simp [z, Complex.div_ofReal_re, (largeLambda_re_im τ m).1]
  have heither (f g : ℝ → ℂ) {a b : ℝ} (hf : ∀ t : ℝ, f t = ↑a * Complex.exp (z * ↑t) +
      ↑b * Complex.exp (-(z * ↑t))) (hab : a ≠ 0 ∨ b ≠ 0) :
      Filter.Tendsto (fun t : ℝ ↦ ‖f t‖ + ‖g t‖) Filter.atTop Filter.atTop ∨
        Filter.Tendsto (fun t : ℝ ↦ ‖f t‖ + ‖g t‖) Filter.atBot Filter.atTop := by
    have hm {F} (hF : Filter.Tendsto (fun t : ℝ ↦ ‖f t‖) F Filter.atTop) :=
      Filter.tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (norm_nonneg (g t))) hF
    exact (em (b ≠ 0)).elim (fun hb ↦ Or.inl (hm ((tendsto_norm_exp_combo_atTop hz a b hb).congr
      fun t ↦ congrArg norm (hf t).symm))) fun hb ↦ Or.inr (hm (((tendsto_norm_exp_combo_atTop
      hz b a (hab.resolve_right hb)).comp Filter.tendsto_neg_atBot_atTop).congr fun t ↦ by
      rw [hf t, add_comm]; simp))
  refine ⟨fun q₀ p₀ hqp ↦ ?_, (tendsto_norm_exp_combo_atTop hz _ _ (by
    rw [show ((1 : ℝ) - (2 * 0 - τ * 1) / s) / 2 = (1 + τ / s) / 2 by ring]; positivity)).congr
    fun t ↦ congrArg norm (largeTrajectory_exp_form τ t 1 0 m).1.symm⟩
  have hnz : ((q₀ + (2 * p₀ - τ * q₀) / s) / 2 ≠ 0 ∨ (q₀ - (2 * p₀ - τ * q₀) / s) / 2 ≠ 0) ∨
      ((p₀ + (τ * p₀ - 2 * q₀) / s) / 2 ≠ 0 ∨ (p₀ - (τ * p₀ - 2 * q₀) / s) / 2 ≠ 0) := by
    by_contra h; push Not at h; exact hqp (Prod.ext (by linarith) (by linarith))
  rcases hnz with ha | hb
  · exact heither _ (fun t ↦ (symplecticEulerLargeTrajectory τ t q₀ p₀ m).2)
      (fun t ↦ (largeTrajectory_exp_form τ t q₀ p₀ m).1) ha
  · simpa only [add_comm] using heither _
      (fun t ↦ (symplecticEulerLargeTrajectory τ t q₀ p₀ m).1)
      (fun t ↦ (largeTrajectory_exp_form τ t q₀ p₀ m).2) hb

end LargeStepComplex

end Papers.arxiv_2405_07410
