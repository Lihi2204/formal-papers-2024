module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.PeriodicCovariance

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Harmonically Excited Damped Linear Oscillator Example

Second analytical periodic-orbit example from Section 2.2 of Ahsan, Dankowicz, and Kuehn
(`arXiv:2404.13429v1`, lines 616–659 of `AhsanDankowiczKuehn.tex`) under standard Lean axioms:

- Non-autonomous `1`-periodic orbit `excitedOscillatorGamma`, exact fundamental matrix
  `excitedOscillatorFundMat` with double monodromy eigenvalue $e^{-2\pi}$, and non-invariance of
  $X^{-1}(t) f(t, \gamma(t))$ (`excitedOscillator_nonautonomous_tangent_not_invariant`).
- Exact periodic covariance `excitedOscillatorCov` (`(636)` and `(eq:ex2pred)`) solving the
  $Q = I_2$ periodic Lyapunov ODE, variation-of-constants integral, and convergent infinite-series
  representation (`excitedOscillatorCov_zero_eq_tsum`).
- Exact positive eigenvalues `excitedOscillatorEigPlus` and `excitedOscillatorEigMinus`
  (`(eq:eigslinper)`) and `MultiWienerSpace (Fin 1)` Brownian OU covariance instantiation
  (`rescaledCov_excitedOscillatorOUProcess_wiener`).

## Main declarations

* `Papers.«arxiv-2404.13429».excitedOscillatorGamma`,
  `Papers.«arxiv-2404.13429».excitedOscillatorFundMat`,
  `Papers.«arxiv-2404.13429».excitedOscillatorCov`,
  `Papers.«arxiv-2404.13429».excitedOscillatorCov_zero`,
  `Papers.«arxiv-2404.13429».excitedOscillatorCov_eq_integral`,
  `Papers.«arxiv-2404.13429».excitedOscillatorCov_zero_eq_tsum`,
  `Papers.«arxiv-2404.13429».excitedOscillatorCov_eigenvalue_iff`,
  `Papers.«arxiv-2404.13429».rescaledCov_excitedOscillatorOUProcess_wiener`.

## Source correspondence

- `arXiv:2404.13429v1`, Section 2.2 Example 2 (lines 616–659 of `AhsanDankowiczKuehn.tex`):
  `(618)–(636)`, `\label{eq:ex2pred}`, `\label{eq:eigslinper}`.

-/

public section

open Filter Set MeasureTheory ProbabilityTheory intervalIntegral
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2404_13429

section Helpers

/-- First standard basis vector `(1, 0)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def oscE2₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Second standard basis vector `(0, 1)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def oscE2₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- First coordinate continuous linear projection on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def oscP2₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0

/-- Second coordinate continuous linear projection on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def oscP2₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1

private noncomputable def E₀₀' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
private noncomputable def E₀₁' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
private noncomputable def E₁₀' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
private noncomputable def E₁₁' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]

private noncomputable def matrixPiCLEOsc (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] (Fin a → Fin b → ℝ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def matrixEntryCLMOsc (a b : ℕ) (i : Fin a) (j : Fin b) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a ↦ Fin b → ℝ) i)).comp
    (matrixPiCLEOsc a b).toContinuousLinearMap

private theorem continuous_matrix_iff_osc {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {M : X → Matrix (Fin a) (Fin b) ℝ} : Continuous M ↔ ∀ i j, Continuous (fun x ↦ M x i j) :=
  ⟨fun hM i j ↦ (matrixEntryCLMOsc a b i j).continuous.comp hM,
    fun h ↦ (matrixPiCLEOsc a b).symm.continuous.comp (continuous_pi fun i ↦ continuous_pi (h i))⟩

private theorem intervalIntegral_matrix_apply_osc {a b : ℕ} {φ : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hφ : Continuous φ) (u v : ℝ) (i : Fin a) (k : Fin b) :
    (∫ s in u..v, φ s) i k = ∫ s in u..v, φ s i k :=
  ((matrixEntryCLMOsc a b i k).intervalIntegral_comp_comm (hφ.intervalIntegrable u v)).symm

private theorem integral_matrix_apply_osc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a b : ℕ} {φ : Ω → Matrix (Fin a) (Fin b) ℝ}
    (hφ : ∀ i k, Integrable (fun ω ↦ φ ω i k) P) (i : Fin a) (k : Fin b) :
    (∫ ω, φ ω ∂P) i k = ∫ ω, φ ω i k ∂P :=
  have hpi := integrable_pi_iff.mpr fun r ↦ integrable_pi_iff.mpr (hφ r)
  ((matrixEntryCLMOsc a b i k).integral_comp_comm
    ((matrixPiCLEOsc a b).symm.integrable_comp_iff.mpr hpi)).symm

private theorem hasDerivAt_cos_mul_osc (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (c * s)) (-c * Real.sin (c * t)) t := by
  have hlin : HasDerivAt (fun s ↦ c * s) c t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul c
  exact ((Real.hasDerivAt_cos (c * t)).comp t hlin).congr_deriv (by ring)

private theorem hasDerivAt_sin_mul_osc (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (c * s)) (c * Real.cos (c * t)) t := by
  have hlin : HasDerivAt (fun s ↦ c * s) c t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul c
  exact ((Real.hasDerivAt_sin (c * t)).comp t hlin).congr_deriv (by ring)

private theorem hasDerivAt_exp_mul_osc (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have hlin : HasDerivAt (fun s ↦ c * s) c t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul c
  exact ((Real.hasDerivAt_exp (c * t)).comp t hlin).congr_deriv (by ring)

private theorem hasDerivAt_matrix_of_entries_osc {M M' : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (h00 : HasDerivAt (fun s ↦ M s 0 0) (M' t 0 0) t)
    (h01 : HasDerivAt (fun s ↦ M s 0 1) (M' t 0 1) t)
    (h10 : HasDerivAt (fun s ↦ M s 1 0) (M' t 1 0) t)
    (h11 : HasDerivAt (fun s ↦ M s 1 1) (M' t 1 1) t) : HasDerivAt M (M' t) t := by
  have hM : M = fun s ↦ M s 0 0 • E₀₀' + M s 0 1 • E₀₁' + M s 1 0 • E₁₀' + M s 1 1 • E₁₁' := by
    ext s i j; fin_cases i <;> fin_cases j <;> simp [E₀₀', E₀₁', E₁₀', E₁₁']
  have hM' : M' t = M' t 0 0 • E₀₀' + M' t 0 1 • E₀₁' + M' t 1 0 • E₁₀' + M' t 1 1 • E₁₁' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀₀', E₀₁', E₁₀', E₁₁']
  rw [hM, hM']
  exact (((h00.smul_const E₀₀').add (h01.smul_const E₀₁')).add (h10.smul_const E₁₀')).add
    (h11.smul_const E₁₁')

private theorem linfty_opNorm_fin2_le_osc {M : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h0 : |M 0 0| + |M 0 1| ≤ B) (h1 : |M 1 0| + |M 1 1| ≤ B) : ‖M‖ ≤ B := by
  have hnn : ‖M‖₊ ≤ ⟨B, hB⟩ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Fin.sum_univ_two]
    fin_cases i
    · exact Subtype.mk_le_mk.mpr (by simpa [coe_nnNorm, Real.norm_eq_abs] using h0)
    · exact Subtype.mk_le_mk.mpr (by simpa [coe_nnNorm, Real.norm_eq_abs] using h1)
  exact NNReal.coe_le_coe.mpr hnn

private theorem norm_transpose_fin2_le_osc (M : Matrix (Fin 2) (Fin 2) ℝ) : ‖Mᵀ‖ ≤ 2 * ‖M‖ := by
  have hnn : ‖Mᵀ‖₊ ≤ 2 • ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]; refine Finset.sup_le fun i _ ↦ ?_
    exact (Finset.sum_le_sum fun j _ ↦ Matrix.nnNorm_apply_le_linfty_opNNNorm M j i).trans_eq
      (by simp)
  simpa [nsmul_eq_mul] using NNReal.coe_le_coe.mpr hnn

end Helpers

/-! ### Part 3: Example 2 — Harmonically Excited Damped Linear Oscillator -/

section ExcitedOscillatorExample

/-- Non-autonomous `1`-periodic vector field `(622)` of Example 2:
$f(t, x) = (x_2,\, -2 x_2 - x_1 + 2\cos 2\pi t)$. -/
noncomputable def excitedOscillatorVecField (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  oscP2₁ x • oscE2₀ + (-2 * oscP2₁ x - oscP2₀ x + 2 * Real.cos (2 * Real.pi * t)) • oscE2₁

/-- Explicit definition of `excitedOscillatorVecField`. -/
theorem excitedOscillatorVecField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    excitedOscillatorVecField t x =
      oscP2₁ x • oscE2₀ +
        (-2 * oscP2₁ x - oscP2₀ x + 2 * Real.cos (2 * Real.pi * t)) • oscE2₁ := by rfl

/-- Exact `1`-periodic solution `(618)` of Example 2: $\gamma(t) = (\sin 2\pi t, \cos 2\pi t)$. -/
noncomputable def excitedOscillatorGamma (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.sin (2 * Real.pi * t) • oscE2₀ + Real.cos (2 * Real.pi * t) • oscE2₁

/-- Explicit definition of `excitedOscillatorGamma`. -/
theorem excitedOscillatorGamma_def (t : ℝ) :
    excitedOscillatorGamma t =
      Real.sin (2 * Real.pi * t) • oscE2₀ + Real.cos (2 * Real.pi * t) • oscE2₁ := by rfl

/-- Unit periodicity of `excitedOscillatorGamma`. -/
theorem excitedOscillatorGamma_periodic : Function.Periodic excitedOscillatorGamma 1 := fun t ↦ by
  rw [excitedOscillatorGamma_def, excitedOscillatorGamma_def,
    show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Evaluation `(626)`: $f(t, \gamma(t)) = (\cos 2\pi t, -\sin 2\pi t)$. -/
theorem excitedOscillatorVecField_gamma (t : ℝ) :
    excitedOscillatorVecField t (excitedOscillatorGamma t) =
      Real.cos (2 * Real.pi * t) • oscE2₀ + (-Real.sin (2 * Real.pi * t)) • oscE2₁ := by
  ext i; fin_cases i <;>
    simp [excitedOscillatorVecField_def, excitedOscillatorGamma_def, oscE2₀, oscE2₁, oscP2₀,
      oscP2₁]; ring

/-- Non-autonomous differential equation `(622)`: $\dot{\gamma}(t) = 2\pi f(t, \gamma(t))$. -/
theorem hasDerivAt_excitedOscillatorGamma (t : ℝ) :
    HasDerivAt excitedOscillatorGamma
      ((2 * Real.pi) • excitedOscillatorVecField t (excitedOscillatorGamma t)) t := by
  refine ((((hasDerivAt_sin_mul_osc (2 * Real.pi) t).smul_const oscE2₀).add
    ((hasDerivAt_cos_mul_osc (2 * Real.pi) t).smul_const oscE2₁)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (excitedOscillatorGamma_def s).symm)).congr_deriv ?_
  rw [excitedOscillatorVecField_gamma]
  ext i; fin_cases i <;> simp [oscE2₀, oscE2₁]

/-- Scaled variational coefficient matrix $A = 2\pi \mathrm{D}_x f(t, x)$ of Example 2. -/
noncomputable def excitedOscillatorVarCoeff : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * Real.pi) • Matrix.of ![![0, 1], ![-1, -2]]

/-- Explicit definition of `excitedOscillatorVarCoeff`. -/
theorem excitedOscillatorVarCoeff_def :
    excitedOscillatorVarCoeff = (2 * Real.pi) • Matrix.of ![![0, 1], ![-1, -2]] := by rfl

/-- Spatial Fréchet derivative identity $2\pi\,\mathrm{D}_x f(t, x) = A$. -/
theorem toEuclideanCLM_excitedOscillatorVarCoeff (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) excitedOscillatorVarCoeff =
      (2 * Real.pi) • fderiv ℝ (excitedOscillatorVecField t) x := by
  have hdf : HasFDerivAt (excitedOscillatorVecField t)
      (oscP2₁.smulRight oscE2₀ + ((-2 : ℝ) • oscP2₁ - oscP2₀).smulRight oscE2₁) x := by
    rw [show excitedOscillatorVecField t = fun z ↦
        oscP2₁ z • oscE2₀ +
          (-2 * oscP2₁ z - oscP2₀ z + 2 * Real.cos (2 * Real.pi * t)) • oscE2₁ from
      funext (excitedOscillatorVecField_def t)]
    exact (oscP2₁.hasFDerivAt.smul_const oscE2₀).add
      ((((((-2 : ℝ) • oscP2₁).hasFDerivAt).sub oscP2₀.hasFDerivAt).add_const _).smul_const oscE2₁)
  rw [hdf.fderiv]
  ext h i; fin_cases i <;>
    simp [excitedOscillatorVarCoeff_def, oscE2₀, oscE2₁, oscP2₀, oscP2₁, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]; ring

/-- Exact fundamental matrix `(630)` of Example 2:
$X(t) = e^{-2\pi t} \begin{pmatrix} 1 + 2\pi t & 2\pi t \\ -2\pi t & 1 - 2\pi t \end{pmatrix}$. -/
noncomputable def excitedOscillatorFundMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (-2 * Real.pi * t) •
    Matrix.of ![![1 + 2 * Real.pi * t, 2 * Real.pi * t],
      ![-2 * Real.pi * t, 1 - 2 * Real.pi * t]]

/-- Explicit definition of `excitedOscillatorFundMat`. -/
theorem excitedOscillatorFundMat_def (t : ℝ) :
    excitedOscillatorFundMat t =
      Real.exp (-2 * Real.pi * t) •
        Matrix.of ![![1 + 2 * Real.pi * t, 2 * Real.pi * t],
          ![-2 * Real.pi * t, 1 - 2 * Real.pi * t]] := by rfl

/-- Exact inverse fundamental matrix $X^{-1}(t) = X(-t)$ of Example 2. -/
noncomputable def excitedOscillatorFundMatInv (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  excitedOscillatorFundMat (-t)

/-- Explicit definition of `excitedOscillatorFundMatInv`. -/
theorem excitedOscillatorFundMatInv_def (t : ℝ) :
    excitedOscillatorFundMatInv t = excitedOscillatorFundMat (-t) := by rfl

/-- Initial value $X(0) = I_2$. -/
@[simp] theorem excitedOscillatorFundMat_zero : excitedOscillatorFundMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [excitedOscillatorFundMat_def]

/-- Variational ODE $\dot{X}(t) = A X(t)$ for `excitedOscillatorFundMat`. -/
theorem hasDerivAt_excitedOscillatorFundMat (t : ℝ) :
    HasDerivAt excitedOscillatorFundMat
      (excitedOscillatorVarCoeff * excitedOscillatorFundMat t) t := by
  have he := hasDerivAt_exp_mul_osc (-2 * Real.pi) t
  have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (2 * Real.pi)
  refine hasDerivAt_matrix_of_entries_osc (M := excitedOscillatorFundMat)
    (M' := fun u ↦ excitedOscillatorVarCoeff * excitedOscillatorFundMat u) ?_ ?_ ?_ ?_
  · refine (he.mul (hlin.const_add 1)).congr_deriv ?_
    simp [excitedOscillatorVarCoeff_def, excitedOscillatorFundMat_def, Matrix.mul_apply,
      Fin.sum_univ_two]; ring
  · refine (he.mul hlin).congr_deriv ?_
    simp [excitedOscillatorVarCoeff_def, excitedOscillatorFundMat_def, Matrix.mul_apply,
      Fin.sum_univ_two]; ring
  · have hlin_neg : HasDerivAt (fun s ↦ -(2 * Real.pi * s)) (-(2 * Real.pi)) t := hlin.neg
    refine ((he.mul hlin_neg).congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp [excitedOscillatorFundMat_def])).congr_deriv ?_
    simp [excitedOscillatorVarCoeff_def, excitedOscillatorFundMat_def, Matrix.mul_apply,
      Fin.sum_univ_two]; ring
  · refine (he.mul ((hasDerivAt_const t (1 : ℝ)).sub hlin)).congr_deriv ?_
    simp [excitedOscillatorVarCoeff_def, excitedOscillatorFundMat_def, Matrix.mul_apply,
      Fin.sum_univ_two]; ring

/-- Fundamental matrix identification `excitedOscillatorFundMat t = dysonSeriesLeft A t`. -/
theorem excitedOscillatorFundMat_eq_dysonSeriesLeft (t : ℝ) :
    excitedOscillatorFundMat t =
      TauCeti.dysonSeriesLeft (fun _ ↦ excitedOscillatorVarCoeff) t := by
  have h := TauCeti.eq_dysonSeriesLeft_mul continuous_const hasDerivAt_excitedOscillatorFundMat t
  simpa [excitedOscillatorFundMat_zero] using h

/-- Group property $X(t + s) = X(t) X(s)$ of `excitedOscillatorFundMat`. -/
theorem excitedOscillatorFundMat_add (t s : ℝ) :
    excitedOscillatorFundMat (t + s) =
      excitedOscillatorFundMat t * excitedOscillatorFundMat s := by
  have hexp : Real.exp (-2 * Real.pi * t) * Real.exp (-2 * Real.pi * s) =
      Real.exp (-2 * Real.pi * (t + s)) := by
    rw [← Real.exp_add]; congr 1; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, excitedOscillatorFundMat_def,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul]
  · linear_combination -(1 + 2 * Real.pi * (t + s)) * hexp
  · linear_combination -(2 * Real.pi * (t + s)) * hexp
  · linear_combination (2 * Real.pi * (t + s)) * hexp
  · linear_combination -(1 - 2 * Real.pi * (t + s)) * hexp

/-- Right-inverse identity $X(t) X^{-1}(t) = I_2$. -/
@[simp] theorem excitedOscillatorFundMat_mul_inv (t : ℝ) :
    excitedOscillatorFundMat t * excitedOscillatorFundMatInv t = 1 := by
  rw [excitedOscillatorFundMatInv_def, ← excitedOscillatorFundMat_add, add_neg_cancel,
    excitedOscillatorFundMat_zero]

/-- Left-inverse identity $X^{-1}(t) X(t) = I_2$. -/
@[simp] theorem excitedOscillatorFundMatInv_mul (t : ℝ) :
    excitedOscillatorFundMatInv t * excitedOscillatorFundMat t = 1 := by
  rw [excitedOscillatorFundMatInv_def, ← excitedOscillatorFundMat_add, neg_add_cancel,
    excitedOscillatorFundMat_zero]

/-- Inverse variational ODE $\frac{\mathrm{d}}{\mathrm{d}t} X^{-1}(t) = -X^{-1}(t) A$. -/
theorem hasDerivAt_excitedOscillatorFundMatInv (t : ℝ) :
    HasDerivAt excitedOscillatorFundMatInv
      (-(excitedOscillatorFundMatInv t * excitedOscillatorVarCoeff)) t := by
  have hcomm : excitedOscillatorVarCoeff * excitedOscillatorFundMat (-t) =
      excitedOscillatorFundMat (-t) * excitedOscillatorVarCoeff := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [excitedOscillatorVarCoeff_def, excitedOscillatorFundMat_def, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  have hcomp : HasDerivAt (fun s ↦ excitedOscillatorFundMat (-s))
      ((-1 : ℝ) • (excitedOscillatorVarCoeff * excitedOscillatorFundMat (-t))) t :=
    (hasDerivAt_excitedOscillatorFundMat (-t)).scomp t (hasDerivAt_neg t)
  refine (hcomp.congr_of_eventuallyEq
    (.of_forall fun s ↦ (excitedOscillatorFundMatInv_def s).symm)).congr_deriv ?_
  rw [neg_one_smul, hcomm, excitedOscillatorFundMatInv_def]

/-- Monodromy eigenvalue characterization `(632)`: the sole eigenvalue of $X(1)$ is $e^{-2\pi}$. -/
theorem excitedOscillatorFundMat_one_eigenvalue_iff (μ : ℝ) :
    (excitedOscillatorFundMat 1 - μ • 1).det = 0 ↔ μ = Real.exp (-2 * Real.pi) := by
  rw [Matrix.det_fin_two]
  have hdet : (excitedOscillatorFundMat 1 - μ • 1) 0 0 *
      (excitedOscillatorFundMat 1 - μ • 1) 1 1 -
      (excitedOscillatorFundMat 1 - μ • 1) 0 1 *
      (excitedOscillatorFundMat 1 - μ • 1) 1 0 = (Real.exp (-2 * Real.pi) - μ) ^ 2 := by
    simp [excitedOscillatorFundMat_def]; ring
  rw [hdet, sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- Exponential decay bound $\|X(k)\| \le 4 e^{-\pi k}$ for all $k \in \mathbb{N}$. -/
theorem norm_excitedOscillatorFundMat_natCast_le (k : ℕ) :
    ‖excitedOscillatorFundMat k‖ ≤ 4 * Real.exp (-Real.pi * k) := by
  have hk0 : (0 : ℝ) ≤ 2 * Real.pi * k := by positivity
  have hexp_le : 1 + 4 * Real.pi * k ≤ 4 * Real.exp (Real.pi * k) := by
    have h1 := Real.add_one_le_exp (Real.pi * k)
    linarith
  have hmul_exp : Real.exp (-2 * Real.pi * k) * Real.exp (Real.pi * k) =
      Real.exp (-Real.pi * k) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrow0 : |excitedOscillatorFundMat k 0 0| + |excitedOscillatorFundMat k 0 1| ≤
      4 * Real.exp (-Real.pi * k) := by
    simp only [excitedOscillatorFundMat_def, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg hk0,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * Real.pi * k)]
    nlinarith [Real.exp_pos (-2 * Real.pi * k), hmul_exp]
  have hrow1 : |excitedOscillatorFundMat k 1 0| + |excitedOscillatorFundMat k 1 1| ≤
      4 * Real.exp (-Real.pi * k) := by
    have he10 : |excitedOscillatorFundMat k 1 0| =
        Real.exp (-2 * Real.pi * k) * (2 * Real.pi * k) := by
      simp only [excitedOscillatorFundMat_def, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        show -2 * Real.pi * (k : ℝ) = -(2 * Real.pi * (k : ℝ)) by ring]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_neg, abs_of_nonneg hk0]
    have he11 : |excitedOscillatorFundMat k 1 1| ≤
        Real.exp (-2 * Real.pi * k) * (1 + 2 * Real.pi * k) := by
      simp only [excitedOscillatorFundMat_def, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_one, smul_eq_mul]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have habs : |1 - 2 * Real.pi * k| ≤ 1 + 2 * Real.pi * k :=
        (abs_sub 1 (2 * Real.pi * k)).trans (by simp [abs_of_nonneg hk0])
      exact mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    rw [he10]
    nlinarith [he11, Real.exp_pos (-2 * Real.pi * k), hmul_exp]
  exact linfty_opNorm_fin2_le_osc (by positivity) hrow0 hrow1

/-- Non-autonomous remark (line 632): $X^{-1}(t) f(t, \gamma(t)) \not\equiv f(0, \gamma(0))$. -/
theorem excitedOscillator_nonautonomous_tangent_not_invariant :
    excitedOscillatorFundMatInv 1 *ᵥ
      (excitedOscillatorVecField 1 (excitedOscillatorGamma 1)).ofLp ≠
      (excitedOscillatorVecField 0 (excitedOscillatorGamma 0)).ofLp := by
  intro heq
  have h1 := congrFun heq 1
  simp only [excitedOscillatorFundMatInv_def, excitedOscillatorFundMat_def,
    excitedOscillatorVecField_gamma, oscE2₀, oscE2₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_one, mul_zero, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero,
    neg_zero, zero_mul, add_zero] at h1
  rw [show -2 * Real.pi * -1 = 2 * Real.pi by ring] at h1
  have hpos : 0 < Real.exp (2 * Real.pi) * (2 * Real.pi) := by positivity
  linarith

/-- Noise matrix `(634)` for Example 2: $F(x) = (0, x_1)^{\mathsf{T}}$. -/
noncomputable def excitedOscillatorNoiseF (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![oscP2₀ x]]

/-- Explicit definition of `excitedOscillatorNoiseF`. -/
theorem excitedOscillatorNoiseF_def (x : EuclideanSpace ℝ (Fin 2)) :
    excitedOscillatorNoiseF x = Matrix.of ![![0], ![oscP2₀ x]] := by rfl

/-- Back-propagated diffusion $G(s) = X^{-1}(s) F(\gamma(s))$ for Example 2. -/
noncomputable def excitedOscillatorNoiseG (s : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  excitedOscillatorFundMatInv s * excitedOscillatorNoiseF (excitedOscillatorGamma s)

/-- Explicit definition of `excitedOscillatorNoiseG`. -/
theorem excitedOscillatorNoiseG_def (s : ℝ) :
    excitedOscillatorNoiseG s =
      excitedOscillatorFundMatInv s * excitedOscillatorNoiseF (excitedOscillatorGamma s) := by rfl

/-- Continuity of `excitedOscillatorNoiseG`. -/
theorem continuous_excitedOscillatorNoiseG : Continuous excitedOscillatorNoiseG := by
  rw [continuous_matrix_iff_osc]
  intro i j; fin_cases i <;> fin_cases j <;>
    simp only [excitedOscillatorNoiseG_def, excitedOscillatorFundMatInv_def,
      excitedOscillatorFundMat_def, excitedOscillatorNoiseF_def, excitedOscillatorGamma_def,
      oscE2₀, oscE2₁, oscP2₀, PiLp.proj_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two] <;> fun_prop

/-- Single-period noise Gramian $\mathcal{I} = \int_0^1 G(s) G^{\mathsf{T}}(s)\,\mathrm{d}s$
for Example 2. -/
noncomputable def excitedOscillatorPeriodNoiseGram : Matrix (Fin 2) (Fin 2) ℝ :=
  ∫ s in (0 : ℝ)..1, excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ

/-- Explicit definition of `excitedOscillatorPeriodNoiseGram`. -/
theorem excitedOscillatorPeriodNoiseGram_def :
    excitedOscillatorPeriodNoiseGram =
      ∫ s in (0 : ℝ)..1, excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ := by rfl

/-- Exact periodic covariance `(eq:ex2pred)` (line 641) of Example 2:
$C(t) = \frac{1}{32}\begin{pmatrix}4 + \cos 4\pi t - \sin 4\pi t & -\cos 4\pi t - \sin 4\pi t \\
-\cos 4\pi t - \sin 4\pi t & 4 - 3\cos 4\pi t - \sin 4\pi t\end{pmatrix}$. -/
noncomputable def excitedOscillatorCov (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 32 : ℝ) • Matrix.of
    ![![4 + Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t),
        -Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t)],
      ![-Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t),
        4 - 3 * Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t)]]

/-- Explicit definition of `excitedOscillatorCov`. -/
theorem excitedOscillatorCov_def (t : ℝ) :
    excitedOscillatorCov t =
      (1 / 32 : ℝ) • Matrix.of
        ![![4 + Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t),
            -Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t)],
          ![-Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t),
            4 - 3 * Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t)]] := by rfl

/-- Exact initial covariance `(636)`:
$C(0) = \frac{1}{32}\begin{pmatrix} 5 & -1 \\ -1 & 1 \end{pmatrix}$. -/
theorem excitedOscillatorCov_zero :
    excitedOscillatorCov 0 = (1 / 32 : ℝ) • Matrix.of ![![5, -1], ![-1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [excitedOscillatorCov_def] <;> ring

/-- Unit periodicity of `excitedOscillatorCov`. -/
theorem excitedOscillatorCov_periodic : Function.Periodic excitedOscillatorCov 1 := fun t ↦ by
  have hc : Real.cos (4 * Real.pi * (t + 1)) = Real.cos (4 * Real.pi * t) := by
    rw [show 4 * Real.pi * (t + 1) = 4 * Real.pi * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  have hs : Real.sin (4 * Real.pi * (t + 1)) = Real.sin (4 * Real.pi * t) := by
    rw [show 4 * Real.pi * (t + 1) = 4 * Real.pi * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  simp only [excitedOscillatorCov_def, hc, hs]

/-- Periodic Lyapunov differential equation for Example 2 with $Q = I_2$:
$\dot{C}(t) = A C(t) + C(t) A^{\mathsf{T}} + 2\pi F(\gamma(t)) F(\gamma(t))^{\mathsf{T}}$. -/
theorem hasDerivAt_excitedOscillatorCov (t : ℝ) :
    HasDerivAt excitedOscillatorCov
      (excitedOscillatorVarCoeff * excitedOscillatorCov t +
        excitedOscillatorCov t * excitedOscillatorVarCoeffᵀ +
        (2 * Real.pi) • (excitedOscillatorNoiseF (excitedOscillatorGamma t) *
          (excitedOscillatorNoiseF (excitedOscillatorGamma t))ᵀ)) t := by
  have hc := hasDerivAt_cos_mul_osc (4 * Real.pi) t
  have hs := hasDerivAt_sin_mul_osc (4 * Real.pi) t
  have hcos4 : Real.cos (4 * Real.pi * t) = 1 - 2 * Real.sin (2 * Real.pi * t) ^ 2 := by
    rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul']
    linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  refine hasDerivAt_matrix_of_entries_osc (M := excitedOscillatorCov)
    (M' := fun u ↦ excitedOscillatorVarCoeff * excitedOscillatorCov u +
      excitedOscillatorCov u * excitedOscillatorVarCoeffᵀ +
      (2 * Real.pi) • (excitedOscillatorNoiseF (excitedOscillatorGamma u) *
        (excitedOscillatorNoiseF (excitedOscillatorGamma u))ᵀ)) ?_ ?_ ?_ ?_
  · refine ((((hasDerivAt_const t (4 : ℝ)).add hc).sub hs).const_mul
      (1 / 32 : ℝ)).congr_deriv ?_
    simp only [excitedOscillatorVarCoeff_def, excitedOscillatorCov_def, excitedOscillatorNoiseF_def,
      excitedOscillatorGamma_def, oscE2₀, oscE2₁, oscP2₀, PiLp.proj_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.sum_univ_one]
    ring
  · refine (((hc.neg).sub hs).const_mul (1 / 32 : ℝ)).congr_deriv ?_
    simp only [excitedOscillatorVarCoeff_def, excitedOscillatorCov_def, excitedOscillatorNoiseF_def,
      excitedOscillatorGamma_def, oscE2₀, oscE2₁, oscP2₀, PiLp.proj_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.sum_univ_one]
    ring
  · refine (((hc.neg).sub hs).const_mul (1 / 32 : ℝ)).congr_deriv ?_
    simp only [excitedOscillatorVarCoeff_def, excitedOscillatorCov_def, excitedOscillatorNoiseF_def,
      excitedOscillatorGamma_def, oscE2₀, oscE2₁, oscP2₀, PiLp.proj_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.sum_univ_one]
    ring
  · refine ((((hasDerivAt_const t (4 : ℝ)).sub (hc.const_mul 3)).sub hs).const_mul
      (1 / 32 : ℝ)).congr_deriv ?_
    simp only [excitedOscillatorVarCoeff_def, excitedOscillatorCov_def, excitedOscillatorNoiseF_def,
      excitedOscillatorGamma_def, oscE2₀, oscE2₁, oscP2₀, PiLp.proj_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.sum_univ_one]
    linear_combination (-Real.pi) * hcos4

/-- Variation-of-constants integral identity `(eq:Ctr_integral)` with $Q = I_2$ for Example 2:
$C(t) = X(t) C(0) X^{\mathsf{T}}(t) + 2\pi X(t)\left(\int_0^t G(s) G^{\mathsf{T}}(s)\,
\mathrm{d}s\right) X^{\mathsf{T}}(t)$. -/
theorem excitedOscillatorCov_eq_integral (t : ℝ) :
    excitedOscillatorCov t =
      excitedOscillatorFundMat t * excitedOscillatorCov 0 * (excitedOscillatorFundMat t)ᵀ +
        (2 * Real.pi) • (excitedOscillatorFundMat t *
          (∫ s in (0 : ℝ)..t, excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ) *
          (excitedOscillatorFundMat t)ᵀ) := by
  let D (s : ℝ) := excitedOscillatorFundMatInv s * excitedOscillatorCov s *
    (excitedOscillatorFundMatInv s)ᵀ
  have hD_deriv (s : ℝ) : HasDerivAt D
      ((2 * Real.pi) • (excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ)) s := by
    refine (((hasDerivAt_excitedOscillatorFundMatInv s).mul
      (hasDerivAt_excitedOscillatorCov s)).mul
      (hasDerivAt_transpose_mat (hasDerivAt_excitedOscillatorFundMatInv s))).congr_deriv ?_
    have hGG : excitedOscillatorFundMatInv s *
        (excitedOscillatorNoiseF (excitedOscillatorGamma s) *
          (excitedOscillatorNoiseF (excitedOscillatorGamma s))ᵀ) *
        (excitedOscillatorFundMatInv s)ᵀ =
        excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ := by
      simp only [excitedOscillatorNoiseG_def, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← hGG, Matrix.transpose_neg, Matrix.transpose_mul]
    ext i j
    simp only [Pi.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, smul_eq_mul]
    ring
  have hGG_cont :
      Continuous (fun s ↦ excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ) := by
    rw [continuous_matrix_iff_osc]; intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
    exact (continuous_matrix_iff_osc.mp continuous_excitedOscillatorNoiseG i 0).mul
      (continuous_matrix_iff_osc.mp continuous_excitedOscillatorNoiseG j 0)
  have hD_eq : D t - D 0 =
      (2 * Real.pi) •
        ∫ s in (0 : ℝ)..t, excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ := by
    ext i j
    have hcomp (s : ℝ) : HasDerivAt (fun u ↦ D u i j)
        ((2 * Real.pi) * (excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ) i j) s := by
      refine (((matrixEntryCLMOsc 2 2 i j).hasFDerivAt.comp_hasDerivAt s
        (hD_deriv s)).congr_of_eventuallyEq (.of_forall fun u ↦ rfl)).congr_deriv rfl
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hcomp s)
      ((continuous_const.mul (continuous_matrix_iff_osc.mp hGG_cont i j)).intervalIntegrable 0 t)
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      intervalIntegral_matrix_apply_osc hGG_cont 0 t i j, ← intervalIntegral.integral_const_mul]
    exact hftc.symm
  have hD0 : D 0 = excitedOscillatorCov 0 := by
    simp [D, excitedOscillatorFundMatInv_def]
  have hDt : D t = excitedOscillatorCov 0 +
      (2 * Real.pi) •
        ∫ s in (0 : ℝ)..t, excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ := by
    rw [← hD0, ← hD_eq]; abel
  calc excitedOscillatorCov t
      = (excitedOscillatorFundMat t * excitedOscillatorFundMatInv t) * excitedOscillatorCov t *
          (excitedOscillatorFundMat t * excitedOscillatorFundMatInv t)ᵀ := by simp
    _ = excitedOscillatorFundMat t * D t * (excitedOscillatorFundMat t)ᵀ := by
        simp only [D, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hDt]; simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Summability of the stationary covariance series `(eq:C0explicit)` with $Q = I_2$ for
Example 2. -/
theorem summable_excitedOscillator_series :
    Summable fun k : ℕ ↦ excitedOscillatorFundMat (k + 1 : ℕ) *
      excitedOscillatorPeriodNoiseGram * (excitedOscillatorFundMat (k + 1 : ℕ))ᵀ := by
  let r : ℝ := Real.exp (-2 * Real.pi)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (Real.exp_pos (-2 * Real.pi)).le
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left
      (32 * ‖excitedOscillatorPeriodNoiseGram‖ * r)) fun k ↦ ?_
  have hX := norm_excitedOscillatorFundMat_natCast_le (k + 1)
  have hXt := (norm_transpose_fin2_le_osc (excitedOscillatorFundMat (k + 1 : ℕ))).trans
    (mul_le_mul_of_nonneg_left hX (by norm_num))
  have hexp : Real.exp (-Real.pi * (k + 1 : ℕ)) * Real.exp (-Real.pi * (k + 1 : ℕ)) =
      r * r ^ k := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hbd : ‖excitedOscillatorFundMat (k + 1 : ℕ) * excitedOscillatorPeriodNoiseGram *
      (excitedOscillatorFundMat (k + 1 : ℕ))ᵀ‖ ≤
      (4 * Real.exp (-Real.pi * (k + 1 : ℕ))) * ‖excitedOscillatorPeriodNoiseGram‖ *
        (2 * (4 * Real.exp (-Real.pi * (k + 1 : ℕ)))) :=
    (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _)))
      hXt (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)))
  exact hbd.trans_eq (by
    dsimp [r] at hexp ⊢
    linear_combination 32 * ‖excitedOscillatorPeriodNoiseGram‖ * hexp)

/-- Stationary infinite-series representation `(636)` = `(eq:C0explicit)` with $Q = I_2$ for
Example 2:
$C(0) = 2\pi \sum_{k=1}^{\infty} X(k) \mathcal{I} X^{\mathsf{T}}(k)$. -/
theorem excitedOscillatorCov_zero_eq_tsum :
    excitedOscillatorCov 0 =
      (2 * Real.pi) • ∑' k : ℕ, excitedOscillatorFundMat (k + 1 : ℕ) *
        excitedOscillatorPeriodNoiseGram * (excitedOscillatorFundMat (k + 1 : ℕ))ᵀ := by
  have hstep : excitedOscillatorCov 0 =
      excitedOscillatorFundMat 1 * excitedOscillatorCov 0 * (excitedOscillatorFundMat 1)ᵀ +
        (2 * Real.pi) • (excitedOscillatorFundMat 1 * excitedOscillatorPeriodNoiseGram *
          (excitedOscillatorFundMat 1)ᵀ) := by
    have h1 := excitedOscillatorCov_eq_integral 1
    rw [show excitedOscillatorCov 1 = excitedOscillatorCov 0 by
      simpa using excitedOscillatorCov_periodic 0] at h1
    simpa [excitedOscillatorPeriodNoiseGram_def] using h1
  have hiter : ∀ N : ℕ, excitedOscillatorCov 0 =
      excitedOscillatorFundMat N * excitedOscillatorCov 0 * (excitedOscillatorFundMat N)ᵀ +
        (2 * Real.pi) • ∑ k ∈ Finset.range N, excitedOscillatorFundMat (k + 1 : ℕ) *
          excitedOscillatorPeriodNoiseGram * (excitedOscillatorFundMat (k + 1 : ℕ))ᵀ := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, smul_add, ← add_assoc]
      have hconj : excitedOscillatorFundMat N * excitedOscillatorCov 0 *
          (excitedOscillatorFundMat N)ᵀ =
          excitedOscillatorFundMat (N + 1 : ℕ) * excitedOscillatorCov 0 *
            (excitedOscillatorFundMat (N + 1 : ℕ))ᵀ +
          (2 * Real.pi) • (excitedOscillatorFundMat (N + 1 : ℕ) *
            excitedOscillatorPeriodNoiseGram * (excitedOscillatorFundMat (N + 1 : ℕ))ᵀ) := by
        nth_rw 1 [hstep]
        have hXN1 : excitedOscillatorFundMat N * excitedOscillatorFundMat 1 =
            excitedOscillatorFundMat (N + 1 : ℕ) := by
          rw [← excitedOscillatorFundMat_add]; push_cast; rfl
        simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        · calc excitedOscillatorFundMat N *
                (excitedOscillatorFundMat 1 * excitedOscillatorCov 0 *
                  (excitedOscillatorFundMat 1)ᵀ) * (excitedOscillatorFundMat N)ᵀ
              = (excitedOscillatorFundMat N * excitedOscillatorFundMat 1) *
                  excitedOscillatorCov 0 *
                  (excitedOscillatorFundMat N * excitedOscillatorFundMat 1)ᵀ := by
                simp only [Matrix.transpose_mul, mul_assoc]
            _ = _ := by rw [hXN1]
        · congr 1
          calc excitedOscillatorFundMat N *
                (excitedOscillatorFundMat 1 * excitedOscillatorPeriodNoiseGram *
                  (excitedOscillatorFundMat 1)ᵀ) * (excitedOscillatorFundMat N)ᵀ
              = (excitedOscillatorFundMat N * excitedOscillatorFundMat 1) *
                  excitedOscillatorPeriodNoiseGram *
                  (excitedOscillatorFundMat N * excitedOscillatorFundMat 1)ᵀ := by
                simp only [Matrix.transpose_mul, mul_assoc]
            _ = _ := by rw [hXN1]
      nth_rw 1 [ih]
      rw [hconj]; abel
  have hrem_zero : Tendsto (fun N : ℕ ↦ excitedOscillatorFundMat N * excitedOscillatorCov 0 *
      (excitedOscillatorFundMat N)ᵀ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun N : ℕ ↦ (32 * ‖excitedOscillatorCov 0‖) *
          Real.exp (-2 * Real.pi) ^ N)
        (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_)
    · have hX := norm_excitedOscillatorFundMat_natCast_le N
      have hXt := (norm_transpose_fin2_le_osc (excitedOscillatorFundMat N)).trans
        (mul_le_mul_of_nonneg_left hX (by norm_num))
      have hexpN : Real.exp (-Real.pi * (N : ℝ)) * Real.exp (-Real.pi * (N : ℝ)) =
          Real.exp (-2 * Real.pi) ^ N := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      exact ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _)))
        hXt (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)))).trans_eq
        (by linear_combination 32 * ‖excitedOscillatorCov 0‖ * hexpN)
    · have hpow : Tendsto (fun N : ℕ ↦ Real.exp (-2 * Real.pi) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-2 * Real.pi)).le
          (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
      simpa using hpow.const_mul (32 * ‖excitedOscillatorCov 0‖)
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      excitedOscillatorFundMat N * excitedOscillatorCov 0 * (excitedOscillatorFundMat N)ᵀ +
        (2 * Real.pi) • ∑ k ∈ Finset.range N, excitedOscillatorFundMat (k + 1 : ℕ) *
          excitedOscillatorPeriodNoiseGram * (excitedOscillatorFundMat (k + 1 : ℕ))ᵀ) atTop
      (𝓝 (0 + (2 * Real.pi) • ∑' k : ℕ, excitedOscillatorFundMat (k + 1 : ℕ) *
        excitedOscillatorPeriodNoiseGram * (excitedOscillatorFundMat (k + 1 : ℕ))ᵀ)) :=
    hrem_zero.add (summable_excitedOscillator_series.hasSum.tendsto_sum_nat.const_smul _)
  rw [zero_add] at hlim_rhs
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun N ↦ hiter N) hlim_rhs

/-- Larger positive eigenvalue `(eq:eigslinper)` (line 646) of `excitedOscillatorCov t`. -/
noncomputable def excitedOscillatorEigPlus (t : ℝ) : ℝ :=
  (4 - Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t) +
    Real.sqrt (3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t))) / 32

/-- Explicit definition of `excitedOscillatorEigPlus`. -/
theorem excitedOscillatorEigPlus_def (t : ℝ) :
    excitedOscillatorEigPlus t =
      (4 - Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t) +
        Real.sqrt (3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t))) / 32 := by
  rfl

/-- Smaller positive eigenvalue `(eq:eigslinper)` (line 646) of `excitedOscillatorCov t`. -/
noncomputable def excitedOscillatorEigMinus (t : ℝ) : ℝ :=
  (4 - Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t) -
    Real.sqrt (3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t))) / 32

/-- Explicit definition of `excitedOscillatorEigMinus`. -/
theorem excitedOscillatorEigMinus_def (t : ℝ) :
    excitedOscillatorEigMinus t =
      (4 - Real.cos (4 * Real.pi * t) - Real.sin (4 * Real.pi * t) -
        Real.sqrt (3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t))) / 32 := by
  rfl

private theorem excitedOscillator_radicand_eq (t : ℝ) :
    3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t) =
      4 * Real.cos (4 * Real.pi * t) ^ 2 +
        (Real.cos (4 * Real.pi * t) + Real.sin (4 * Real.pi * t)) ^ 2 := by
  have hcos8 : Real.cos (8 * Real.pi * t) =
      Real.cos (4 * Real.pi * t) ^ 2 - Real.sin (4 * Real.pi * t) ^ 2 := by
    rw [show 8 * Real.pi * t = 2 * (4 * Real.pi * t) by ring, Real.cos_two_mul']
  have hsin8 : Real.sin (8 * Real.pi * t) =
      2 * Real.sin (4 * Real.pi * t) * Real.cos (4 * Real.pi * t) := by
    rw [show 8 * Real.pi * t = 2 * (4 * Real.pi * t) by ring, Real.sin_two_mul]
  rw [hcos8, hsin8]
  linear_combination -3 * Real.cos_sq_add_sin_sq (4 * Real.pi * t)

/-- Strict positivity of the smaller eigenvalue `excitedOscillatorEigMinus t`. -/
theorem excitedOscillatorEigMinus_pos (t : ℝ) : 0 < excitedOscillatorEigMinus t := by
  rw [excitedOscillatorEigMinus_def]
  set c := Real.cos (4 * Real.pi * t)
  set s := Real.sin (4 * Real.pi * t)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (4 * Real.pi * t)
  have hrad_nn : 0 ≤ 3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t) := by
    rw [excitedOscillator_radicand_eq]; positivity
  have hdiff : (4 - c - s) ^ 2 -
      (3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t)) =
      4 * (s - 1) ^ 2 + 8 * (1 - c) := by
    rw [excitedOscillator_radicand_eq]; linear_combination -4 * hcs
  have hpos_diff : 0 < 4 * (s - 1) ^ 2 + 8 * (1 - c) := by
    have hc_le : c ≤ 1 := Real.cos_le_one _
    rcases eq_or_lt_of_le hc_le with hc1 | hclt
    · have hs0 : s = 0 := by nlinarith
      rw [hc1, hs0]; norm_num
    · nlinarith [sq_nonneg (s - 1)]
  have htr_pos : 0 < 4 - c - s := by
    linarith [Real.cos_le_one (4 * Real.pi * t), Real.sin_le_one (4 * Real.pi * t)]
  have hsq_lt : Real.sqrt (3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t)) <
      4 - c - s := by
    nlinarith [Real.sq_sqrt hrad_nn, Real.sqrt_nonneg
      (3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t))]
  linarith

/-- Strict positivity of the larger eigenvalue `excitedOscillatorEigPlus t`. -/
theorem excitedOscillatorEigPlus_pos (t : ℝ) : 0 < excitedOscillatorEigPlus t := by
  have hle : excitedOscillatorEigMinus t ≤ excitedOscillatorEigPlus t := by
    rw [excitedOscillatorEigMinus_def, excitedOscillatorEigPlus_def]
    linarith [Real.sqrt_nonneg (3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t))]
  exact (excitedOscillatorEigMinus_pos t).trans_le hle

/-- Exact eigenvalue characterization `(eq:eigslinper)` (line 646) of `excitedOscillatorCov t`. -/
theorem excitedOscillatorCov_eigenvalue_iff (t μ : ℝ) :
    (excitedOscillatorCov t - μ • 1).det = 0 ↔
      μ = excitedOscillatorEigPlus t ∨ μ = excitedOscillatorEigMinus t := by
  have hrad_nn : 0 ≤ 3 + 2 * Real.cos (8 * Real.pi * t) + Real.sin (8 * Real.pi * t) := by
    rw [excitedOscillator_radicand_eq]; positivity
  have hdet : (excitedOscillatorCov t - μ • 1).det =
      (μ - excitedOscillatorEigPlus t) * (μ - excitedOscillatorEigMinus t) := by
    rw [Matrix.det_fin_two, excitedOscillatorEigPlus_def, excitedOscillatorEigMinus_def]
    simp only [excitedOscillatorCov_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul, mul_one, mul_zero,
      sub_zero]
    have hsq := Real.sq_sqrt hrad_nn
    have hrad := excitedOscillator_radicand_eq t
    linear_combination (1 / 1024 : ℝ) * hsq + (1 / 1024 : ℝ) * hrad
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Non-autonomous $Q = I_2$ variation-of-constants Brownian Ornstein–Uhlenbeck process for
Example 2. -/
noncomputable def excitedOscillatorOUProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (σ : ℝ) (x₀ : Ω → EuclideanSpace ℝ (Fin 2))
    (τ : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (excitedOscillatorFundMat τ) (x₀ ω) +
    (σ * Real.sqrt (2 * Real.pi)) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (excitedOscillatorFundMat τ)
        (detMatrixIto hW excitedOscillatorNoiseG τ ω)

/-- Explicit definition of `excitedOscillatorOUProcess`. -/
theorem excitedOscillatorOUProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (σ : ℝ) (x₀ : Ω → EuclideanSpace ℝ (Fin 2))
    (τ : ℝ≥0) (ω : Ω) :
    excitedOscillatorOUProcess hW σ x₀ τ ω =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (excitedOscillatorFundMat τ) (x₀ ω) +
        (σ * Real.sqrt (2 * Real.pi)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (excitedOscillatorFundMat τ)
            (detMatrixIto hW excitedOscillatorNoiseG τ ω) := by rfl

/-- Instantiation on `MultiWienerSpace (Fin 1)` for Example 2: starting from $x_0 \equiv 0$, the
rescaled OU covariance equals the $Q = I_2$ integral formula and approaches
`excitedOscillatorCov τ` up to the exponentially decaying transient
$X(\tau) C(0) X^{\mathsf{T}}(\tau)$. -/
theorem rescaledCov_excitedOscillatorOUProcess_wiener {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ≥0) :
    (1 / σ ^ 2) • (∫ ω : MultiWienerSpace (Fin 1),
      Matrix.vecMulVec
        (excitedOscillatorOUProcess (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1))
          σ (fun _ ↦ 0) τ ω).ofLp
        (excitedOscillatorOUProcess (isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1))
          σ (fun _ ↦ 0) τ ω).ofLp ∂(piGluedWienerMeasure (Fin 1))) =
      excitedOscillatorCov τ -
        excitedOscillatorFundMat τ * excitedOscillatorCov 0 * (excitedOscillatorFundMat τ)ᵀ := by
  let hW := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 1)
  have hc : ∀ j : Fin 1, ∀ᵐ ω ∂(piGluedWienerMeasure (Fin 1)),
      Continuous (fun t ↦ piGluedWienerProcess (Fin 1) j t ω) :=
    (isIndepBrownian_piGluedWienerProcess (Fin 1)).ae_continuous
  let c := σ * Real.sqrt (2 * Real.pi)
  let M := excitedOscillatorFundMat τ
  let I_ω (ω : MultiWienerSpace (Fin 1)) := detMatrixIto hW excitedOscillatorNoiseG τ ω
  have hI_lp (r : Fin 2) := memLp_detMatrixIto_coord hW hc continuous_excitedOscillatorNoiseG τ r
  have hY_eq (ω : MultiWienerSpace (Fin 1)) :
      excitedOscillatorOUProcess hW σ (fun _ ↦ 0) τ ω =
        c • Matrix.toEuclideanCLM (𝕜 := ℝ) M (I_ω ω) := by
    simp [excitedOscillatorOUProcess_def, c, M, I_ω]
  have hM_lp (r : Fin 2) : MemLp (fun ω ↦ (c • Matrix.toEuclideanCLM (𝕜 := ℝ) M (I_ω ω)).ofLp r)
      2 (piGluedWienerMeasure (Fin 1)) := by
    have hcoord : (fun ω ↦ (c • Matrix.toEuclideanCLM (𝕜 := ℝ) M (I_ω ω)).ofLp r) =
        fun ω ↦ ∑ l : Fin 2, (c * M r l) • (I_ω ω).ofLp l := by
      ext ω
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hcoord]
    exact memLp_finsetSum Finset.univ fun l _ ↦ (hI_lp l).const_smul (c * M r l)
  have hsq : c * c = σ ^ 2 * (2 * Real.pi) := by
    dsimp only [c]
    rw [show σ * Real.sqrt (2 * Real.pi) * (σ * Real.sqrt (2 * Real.pi)) =
        σ ^ 2 * Real.sqrt (2 * Real.pi) ^ 2 by ring, Real.sq_sqrt (by positivity)]
  have hcov_sub : excitedOscillatorCov τ -
      excitedOscillatorFundMat τ * excitedOscillatorCov 0 * (excitedOscillatorFundMat τ)ᵀ =
      (2 * Real.pi) • (M * (∫ s in (0 : ℝ)..(τ : ℝ),
        excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ) * Mᵀ) := by
    rw [excitedOscillatorCov_eq_integral τ]; abel
  rw [hcov_sub]
  ext i k
  simp_rw [hY_eq]
  rw [Matrix.smul_apply, smul_eq_mul, integral_matrix_apply_osc
    (φ := fun ω ↦ Matrix.vecMulVec (c • Matrix.toEuclideanCLM (𝕜 := ℝ) M (I_ω ω)).ofLp
      (c • Matrix.toEuclideanCLM (𝕜 := ℝ) M (I_ω ω)).ofLp)
    (fun r l ↦ (hM_lp r).integrable_mul (hM_lp l))]
  have hprod : (fun ω ↦ Matrix.vecMulVec (c • Matrix.toEuclideanCLM (𝕜 := ℝ) M (I_ω ω)).ofLp
      (c • Matrix.toEuclideanCLM (𝕜 := ℝ) M (I_ω ω)).ofLp i k) =
      fun ω ↦ ∑ r : Fin 2, ∑ l : Fin 2,
        (c * c * M i l * M k r) * ((I_ω ω).ofLp l * (I_ω ω).ofLp r) := by
    ext ω
    simp only [Matrix.vecMulVec_apply, WithLp.ofLp_smul, Pi.smul_apply,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
    ring
  have hint_lr (l r : Fin 2) :
      Integrable (fun ω ↦ (c * c * M i l * M k r) * ((I_ω ω).ofLp l * (I_ω ω).ofLp r))
        (piGluedWienerMeasure (Fin 1)) :=
    (((hI_lp l).integrable_mul (hI_lp r)).const_mul (c * c * M i l * M k r)).congr
      (.of_forall fun _ ↦ rfl)
  rw [hprod, integral_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint_lr l r]
  have hinner (r : Fin 2) : (∫ ω, ∑ l : Fin 2,
      (c * c * M i l * M k r) * ((I_ω ω).ofLp l * (I_ω ω).ofLp r)
      ∂(piGluedWienerMeasure (Fin 1))) =
      ∑ l : Fin 2, (c * c * M i l * M k r) *
        (∫ s in (0 : ℝ)..(τ : ℝ),
          excitedOscillatorNoiseG s * (excitedOscillatorNoiseG s)ᵀ) l r := by
    rw [integral_finsetSum Finset.univ fun l _ ↦ hint_lr l r]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hito := integral_vecMulVec_detMatrixIto hW hc continuous_excitedOscillatorNoiseG
      continuous_excitedOscillatorNoiseG τ
    have hlr := congrFun (congrFun hito l) r
    rw [integral_matrix_apply_osc (φ := fun ω ↦ Matrix.vecMulVec (I_ω ω).ofLp (I_ω ω).ofLp)
      (fun a b ↦ ((hI_lp a).integrable_mul (hI_lp b)).congr (.of_forall fun _ ↦ rfl)) l r] at hlr
    simpa [Matrix.vecMulVec_apply, I_ω] using hlr
  simp_rw [hinner, hsq]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Fin.sum_univ_two]
  field_simp [hσ]

end ExcitedOscillatorExample

end Papers.arxiv_2404_13429
