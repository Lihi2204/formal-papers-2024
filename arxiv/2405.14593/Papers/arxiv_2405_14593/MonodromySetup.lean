module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.CircularEigenvalues
public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.ParametricLinear
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Monodromy Variational Setup, Perturbation Matrices, and Block-Diagonal 4D Jacobian

Variational equations around the circular periodic orbits of `\mathcal{H}_{\CP}`, explicit
`2 × 2` trace-free `2\pi`-periodic perturbation matrices `\widetilde{B}` and `\widehat{B}`, and
the full 4D block-diagonal Jacobian of the coplanar Poincaré vector field along the invariant
circular manifold `\Pi = \{\xi = \eta = 0\}` for `arXiv:2405.14593v1` (Section 5.2.2 and
Appendix A).

## Main declarations

* `tildeBHat`, `hatBMat`: normalized `2 × 2` trace-free `2\pi`-periodic perturbation matrices,
  with `hatBMat_trace_zero`, `hatBMat_periodic`, `contDiffOn_hatBMat`, `norm_hatBMat_le`,
  `norm_hatBMat_sub_le`, and `hatBMat_integral_eq_zero`.
* `calHCPFin4`, `calHCPFullField`, `calHCPPoincareField`, `blockDiagMat`, `circJac`: full 4D
  coplanar Poincaré vector field and its block-diagonal Jacobian along `\Pi = \{\xi = \eta = 0\}`
  (`calHCPFullField_circ`, `hasFDerivAt_calHCP_xi_eta`, `hasFDerivAt_calHCPFullField_circ`,
  `circJac_trace_zero`).

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Section 5.2.2
  (`\eqref{def:fundamentalmatrix_1}`, `\eqref{tildebij}`, `\eqref{first_variational_epsilon}`) and
  Appendix A (`\ref{tab:functionsPoincare}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_14593

open Real Filter Set intervalIntegral
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

/-! ### Section 1: Matrix Integrals, Operator Norms, and Trigonometric Orthogonality -/

private lemma norm_matrix_le_of_row_sum {A : Matrix (Fin 2) (Fin 2) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h0 : |A 0 0| + |A 0 1| ≤ C) (h1 : |A 1 0| + |A 1 1| ≤ C) : ‖A‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun r : Fin 2 ↦ ∑ k : Fin 2, ‖A r k‖₊) ≤ C.toNNReal := by
    refine Finset.sup_le fun r _ ↦ ?_
    fin_cases r <;> rw [Fin.sum_univ_two, ← NNReal.coe_le_coe] <;> push_cast <;>
      simp [Real.coe_toNNReal C hC, h0, h1]
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq (Real.coe_toNNReal C hC)

private noncomputable def finTwoEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by change |A i j| ≤ 1 * ‖A‖; simpa using Matrix.norm_apply_le_linfty_opNorm A i j)

lemma integral_finTwo_apply {a b : ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ContinuousOn M (Set.uIcc a b)) (i j : Fin 2) :
    (∫ t in a..b, M t) i j = ∫ t in a..b, M t i j := by
  let _ : ENormedAddMonoid (Matrix (Fin 2) (Fin 2) ℝ) := NormedAddGroup.toENormedAddMonoid
  exact ((finTwoEntryCLM i j).intervalIntegral_comp_comm hM.intervalIntegrable).symm

lemma integral_finTwo_trace {a b : ℝ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ContinuousOn M (Set.uIcc a b)) :
    (∫ t in a..b, M t).trace = ∫ t in a..b, (M t).trace := by
  simp only [Matrix.trace_fin_two, integral_finTwo_apply hM]
  exact (intervalIntegral.integral_add
    ((finTwoEntryCLM 0 0).continuous.comp_continuousOn hM).intervalIntegrable
    ((finTwoEntryCLM 1 1).continuous.comp_continuousOn hM).intervalIntegrable).symm

private lemma integral_sin_int_mul (k : ℤ) :
    ∫ h in (0 : ℝ)..2 * Real.pi, Real.sin ((k : ℝ) * h) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hd : ∀ h : ℝ, HasDerivAt (fun t ↦ -(Real.cos ((k : ℝ) * t)) / (k : ℝ))
        (Real.sin ((k : ℝ) * h)) h := fun h ↦ by
      have hi : HasDerivAt (fun t ↦ (k : ℝ) * t) (k : ℝ) h := by
        simpa using (hasDerivAt_id' h).const_mul (k : ℝ)
      exact (((Real.hasDerivAt_cos _).comp h hi).neg.div_const (k : ℝ)).congr_deriv
        (by field_simp [hk'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ ↦ hd h)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
    simp

private lemma integral_cos_int_mul_ne_zero (k : ℤ) (hk : k ≠ 0) :
    ∫ h in (0 : ℝ)..2 * Real.pi, Real.cos ((k : ℝ) * h) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hd : ∀ h : ℝ, HasDerivAt (fun t ↦ Real.sin ((k : ℝ) * t) / (k : ℝ))
      (Real.cos ((k : ℝ) * h)) h := fun h ↦ by
    have hi : HasDerivAt (fun t ↦ (k : ℝ) * t) (k : ℝ) h := by
      simpa using (hasDerivAt_id' h).const_mul (k : ℝ)
    exact (((Real.hasDerivAt_sin _).comp h hi).div_const (k : ℝ)).congr_deriv (by field_simp [hk'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ ↦ hd h)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_zero]
  simp

private lemma integral_sin_mul_cos_two_pi (j k : ℤ) :
    ∫ h in (0 : ℝ)..2 * Real.pi, Real.sin ((j : ℝ) * h) * Real.cos ((k : ℝ) * h) = 0 := by
  have hf : (fun h : ℝ ↦ Real.sin ((j : ℝ) * h) * Real.cos ((k : ℝ) * h)) =
      fun h ↦ (1 / 2 : ℝ) * Real.sin (((j + k : ℤ) : ℝ) * h) +
        (1 / 2 : ℝ) * Real.sin (((j - k : ℤ) : ℝ) * h) := funext fun h ↦ by
    have h1 := Real.sin_add ((j : ℝ) * h) ((k : ℝ) * h)
    have h2 := Real.sin_sub ((j : ℝ) * h) ((k : ℝ) * h)
    rw [show (j : ℝ) * h + (k : ℝ) * h = ((j + k : ℤ) : ℝ) * h by push_cast; ring] at h1
    rw [show (j : ℝ) * h - (k : ℝ) * h = ((j - k : ℤ) : ℝ) * h by push_cast; ring] at h2
    linarith
  rw [hf, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_int_mul, integral_sin_int_mul]; ring

private lemma integral_cos_combo_two_pi {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (sgn : ℝ) :
    ∫ h in (0 : ℝ)..2 * Real.pi, ((1 / 2 : ℝ) * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * h) +
      sgn * ((1 / 2 : ℝ) * Real.cos ((((j : ℤ) + k : ℤ) : ℝ) * h))) =
      if j = k then Real.pi else 0 := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_int_mul_ne_zero ((j : ℤ) + k) (by omega)]
  split_ifs with hjk
  · subst hjk; simp [sub_self]
  · rw [integral_cos_int_mul_ne_zero ((j : ℤ) - k) (by omega)]; ring

private lemma integral_sin_mul_sin_two_pi {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ h in (0 : ℝ)..2 * Real.pi, Real.sin ((j : ℝ) * h) * Real.sin ((k : ℝ) * h) =
      if j = k then Real.pi else 0 := by
  rw [show (fun h : ℝ ↦ Real.sin ((j : ℝ) * h) * Real.sin ((k : ℝ) * h)) =
      fun h ↦ (1 / 2 : ℝ) * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * h) +
        (-1 : ℝ) * ((1 / 2 : ℝ) * Real.cos ((((j : ℤ) + k : ℤ) : ℝ) * h)) from funext fun h ↦ by
    have h1 := Real.cos_sub ((j : ℝ) * h) ((k : ℝ) * h)
    have h2 := Real.cos_add ((j : ℝ) * h) ((k : ℝ) * h)
    rw [show (j : ℝ) * h - (k : ℝ) * h = (((j : ℤ) - k : ℤ) : ℝ) * h by push_cast; ring] at h1
    rw [show (j : ℝ) * h + (k : ℝ) * h = (((j : ℤ) + k : ℤ) : ℝ) * h by push_cast; ring] at h2
    linarith]
  exact integral_cos_combo_two_pi hj hk (-1)

private lemma integral_cos_mul_cos_two_pi {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ h in (0 : ℝ)..2 * Real.pi, Real.cos ((j : ℝ) * h) * Real.cos ((k : ℝ) * h) =
      if j = k then Real.pi else 0 := by
  rw [show (fun h : ℝ ↦ Real.cos ((j : ℝ) * h) * Real.cos ((k : ℝ) * h)) =
      fun h ↦ (1 / 2 : ℝ) * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * h) +
        (1 : ℝ) * ((1 / 2 : ℝ) * Real.cos ((((j : ℤ) + k : ℤ) : ℝ) * h)) from funext fun h ↦ by
    have h1 := Real.cos_sub ((j : ℝ) * h) ((k : ℝ) * h)
    have h2 := Real.cos_add ((j : ℝ) * h) ((k : ℝ) * h)
    rw [show (j : ℝ) * h - (k : ℝ) * h = (((j : ℤ) - k : ℤ) : ℝ) * h by push_cast; ring] at h1
    rw [show (j : ℝ) * h + (k : ℝ) * h = (((j : ℤ) + k : ℤ) : ℝ) * h by push_cast; ring] at h2
    linarith]
  exact integral_cos_combo_two_pi hj hk 1

/-! ### Section 2: Perturbation Matrices `tildeBHat` and `hatBMat` -/

/-- First cosine Fourier coefficient `\alpha_1(\sigma)` in `\widetilde{B}(\sigma, h)`. -/
noncomputable def tildeBAlpha1 (s : ℝ) : ℝ :=
  -(15 / 32 : ℝ) * U2_00 * ((1 - 2 * s) * (3 + 2 * s)) -
    (5 / 64 : ℝ) * U2_20 * (3 + 2 * s) ^ 2

/-- First sine Fourier coefficient `\beta_1(\sigma)` in `\widetilde{B}(\sigma, h)`. -/
noncomputable def tildeBBeta1 (s : ℝ) : ℝ :=
  -(15 / 32 : ℝ) * U2_00 * ((1 - 2 * s) * (3 + 2 * s)) +
    (5 / 64 : ℝ) * U2_20 * (3 + 2 * s) ^ 2

/-- Second Fourier coefficient `\alpha_2(\sigma) = \beta_2(\sigma)` in `\widetilde{B}`. -/
noncomputable def tildeBAlpha2 (s : ℝ) : ℝ :=
  -(5 / 16 : ℝ) * U2_10 * (1 - 2 * s) * Real.sqrt ((1 - 2 * s) * (3 + 2 * s))

/-- Third Fourier coefficient `\alpha_3(\sigma) = \beta_3(\sigma)` in `\widetilde{B}`. -/
noncomputable def tildeBAlpha3 (s : ℝ) : ℝ :=
  -(5 / 64 : ℝ) * U2_20 * (1 - 2 * s) ^ 2

/-- First skew-symmetric coefficient `\gamma_1(\sigma)` in `\widetilde{B}(\sigma, h)`. -/
noncomputable def tildeBGamma1 (s : ℝ) : ℝ :=
  -(1 / 16 : ℝ) * U2_10 * (9 + 10 * s - 52 * s ^ 2 - 40 * s ^ 3) /
    Real.sqrt ((1 - 2 * s) * (3 + 2 * s))

/-- Second skew-symmetric coefficient `\gamma_2(\sigma)` in `\widetilde{B}(\sigma, h)`. -/
noncomputable def tildeBGamma2 (s : ℝ) : ℝ :=
  -(1 / 64 : ℝ) * U2_20 * (9 - 16 * s - 20 * s ^ 2)

/-- `L^3`-normalized `2 × 2` perturbation matrix `\widetilde{B}(\sigma, h)` of
`\partial_{\xi,\eta}(X_{\CP} - X_{\AV})` along `\Pi = \{\xi = \eta = 0\}`. -/
noncomputable def tildeBHat (s h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then
        -(tildeBBeta1 s * Real.sin h + tildeBAlpha2 s * Real.sin (2 * h) +
          tildeBAlpha3 s * Real.sin (3 * h))
      else
        (tildeBAlpha1 s - 2 * tildeBGamma1 s) * Real.cos h +
          (tildeBAlpha2 s - 2 * tildeBGamma2 s) * Real.cos (2 * h) +
          tildeBAlpha3 s * Real.cos (3 * h)
    else
      if j = 0 then
        (tildeBAlpha1 s + 2 * tildeBGamma1 s) * Real.cos h +
          (tildeBAlpha2 s + 2 * tildeBGamma2 s) * Real.cos (2 * h) +
          tildeBAlpha3 s * Real.cos (3 * h)
      else
        tildeBBeta1 s * Real.sin h + tildeBAlpha2 s * Real.sin (2 * h) +
          tildeBAlpha3 s * Real.sin (3 * h)

/-- Time-rescaled `2 × 2` perturbation matrix `\widehat{B}(\sigma, h) = (4 / 3) \widetilde{B}`. -/
noncomputable def hatBMat (s h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (4 / 3 : ℝ) • tildeBHat s h

lemma tildeBAlpha1_def (s : ℝ) :
    tildeBAlpha1 s = -(15 / 32 : ℝ) * U2_00 * ((1 - 2 * s) * (3 + 2 * s)) -
      (5 / 64 : ℝ) * U2_20 * (3 + 2 * s) ^ 2 := by rfl

lemma tildeBBeta1_def (s : ℝ) :
    tildeBBeta1 s = -(15 / 32 : ℝ) * U2_00 * ((1 - 2 * s) * (3 + 2 * s)) +
      (5 / 64 : ℝ) * U2_20 * (3 + 2 * s) ^ 2 := by rfl

lemma tildeBAlpha2_def (s : ℝ) :
    tildeBAlpha2 s =
      -(5 / 16 : ℝ) * U2_10 * (1 - 2 * s) * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) := by rfl

lemma tildeBAlpha3_def (s : ℝ) :
    tildeBAlpha3 s = -(5 / 64 : ℝ) * U2_20 * (1 - 2 * s) ^ 2 := by rfl

lemma tildeBGamma1_def (s : ℝ) :
    tildeBGamma1 s = -(1 / 16 : ℝ) * U2_10 * (9 + 10 * s - 52 * s ^ 2 - 40 * s ^ 3) /
      Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) := by rfl

lemma tildeBGamma2_def (s : ℝ) :
    tildeBGamma2 s = -(1 / 64 : ℝ) * U2_20 * (9 - 16 * s - 20 * s ^ 2) := by rfl

lemma tildeBHat_def (s h : ℝ) :
    tildeBHat s h = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then
          -(tildeBBeta1 s * Real.sin h + tildeBAlpha2 s * Real.sin (2 * h) +
            tildeBAlpha3 s * Real.sin (3 * h))
        else
          (tildeBAlpha1 s - 2 * tildeBGamma1 s) * Real.cos h +
            (tildeBAlpha2 s - 2 * tildeBGamma2 s) * Real.cos (2 * h) +
            tildeBAlpha3 s * Real.cos (3 * h)
      else
        if j = 0 then
          (tildeBAlpha1 s + 2 * tildeBGamma1 s) * Real.cos h +
            (tildeBAlpha2 s + 2 * tildeBGamma2 s) * Real.cos (2 * h) +
            tildeBAlpha3 s * Real.cos (3 * h)
        else
          tildeBBeta1 s * Real.sin h + tildeBAlpha2 s * Real.sin (2 * h) +
            tildeBAlpha3 s * Real.sin (3 * h) := by rfl

@[simp] lemma tildeBHat_apply (s h : ℝ) (i j : Fin 2) :
    tildeBHat s h i j =
      if i = 0 then
        if j = 0 then
          -(tildeBBeta1 s * Real.sin h + tildeBAlpha2 s * Real.sin (2 * h) +
            tildeBAlpha3 s * Real.sin (3 * h))
        else
          (tildeBAlpha1 s - 2 * tildeBGamma1 s) * Real.cos h +
            (tildeBAlpha2 s - 2 * tildeBGamma2 s) * Real.cos (2 * h) +
            tildeBAlpha3 s * Real.cos (3 * h)
      else
        if j = 0 then
          (tildeBAlpha1 s + 2 * tildeBGamma1 s) * Real.cos h +
            (tildeBAlpha2 s + 2 * tildeBGamma2 s) * Real.cos (2 * h) +
            tildeBAlpha3 s * Real.cos (3 * h)
        else
          tildeBBeta1 s * Real.sin h + tildeBAlpha2 s * Real.sin (2 * h) +
            tildeBAlpha3 s * Real.sin (3 * h) := by rfl

lemma hatBMat_def (s h : ℝ) : hatBMat s h = (4 / 3 : ℝ) • tildeBHat s h := by rfl

@[simp] lemma hatBMat_apply (s h : ℝ) (i j : Fin 2) :
    hatBMat s h i j = (4 / 3 : ℝ) * tildeBHat s h i j := by rfl

/-- `tildeBHat s h` is identically traceless. -/
theorem tildeBHat_trace (s h : ℝ) : (tildeBHat s h).trace = 0 := by
  rw [Matrix.trace_fin_two]; simp; ring

/-- `hatBMat s h` is identically traceless. -/
theorem hatBMat_trace_zero (s h : ℝ) : (hatBMat s h).trace = 0 := by
  rw [hatBMat_def, Matrix.trace_smul, tildeBHat_trace, smul_zero]

/-- `tildeBHat s` is `2\pi`-periodic in `h`. -/
theorem tildeBHat_periodic (s : ℝ) : Function.Periodic (tildeBHat s) (2 * Real.pi) := fun h ↦ by
  have hs (k : ℤ) : Real.sin ((k : ℝ) * (h + 2 * Real.pi)) = Real.sin ((k : ℝ) * h) := by
    rw [show (k : ℝ) * (h + 2 * Real.pi) = (k : ℝ) * h + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  have hc (k : ℤ) : Real.cos ((k : ℝ) * (h + 2 * Real.pi)) = Real.cos ((k : ℝ) * h) := by
    rw [show (k : ℝ) * (h + 2 * Real.pi) = (k : ℝ) * h + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  have s2 := hs 2; have s3 := hs 3; have c2 := hc 2; have c3 := hc 3
  norm_num at s2 s3 c2 c3
  ext i j; fin_cases i <;> fin_cases j <;> simp [s2, s3, c2, c3]

/-- `hatBMat s` is `2\pi`-periodic in `h`. -/
theorem hatBMat_periodic (s : ℝ) : Function.Periodic (hatBMat s) (2 * Real.pi) := fun h ↦ by
  rw [hatBMat_def, hatBMat_def, tildeBHat_periodic s h]

private lemma tildeB_entry_contDiffOn (i j : Fin 2) :
    ContDiffOn ℝ ω (fun p : ℝ × ℝ ↦ tildeBHat p.1 p.2 i j)
      (Set.Ioo (-(3 / 2 : ℝ)) (1 / 2) ×ˢ Set.univ) := fun p hp ↦ by
  have hrad : 0 < (1 - 2 * p.1) * (3 + 2 * p.1) :=
    mul_pos (by linarith [hp.1.2]) (by linarith [hp.1.1])
  have hsq : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.sqrt ((1 - 2 * q.1) * (3 + 2 * q.1))) p :=
    (by fun_prop : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ (1 - 2 * q.1) * (3 + 2 * q.1)) p).sqrt
      hrad.ne'
  have ha1 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ tildeBAlpha1 q.1) p := by
    simp_rw [tildeBAlpha1_def]; fun_prop
  have hb1 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ tildeBBeta1 q.1) p := by
    simp_rw [tildeBBeta1_def]; fun_prop
  have ha2 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ tildeBAlpha2 q.1) p := by
    simp_rw [tildeBAlpha2_def]
    exact (by fun_prop : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦
      -(5 / 16 : ℝ) * U2_10 * (1 - 2 * q.1)) p).mul hsq
  have ha3 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ tildeBAlpha3 q.1) p := by
    simp_rw [tildeBAlpha3_def]; fun_prop
  have hg1 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ tildeBGamma1 q.1) p := by
    simp_rw [tildeBGamma1_def]
    exact (by fun_prop : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦
      -(1 / 16 : ℝ) * U2_10 * (9 + 10 * q.1 - 52 * q.1 ^ 2 - 40 * q.1 ^ 3)) p).div hsq
      (Real.sqrt_pos.mpr hrad).ne'
  have hg2 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ tildeBGamma2 q.1) p := by
    simp_rw [tildeBGamma2_def]; fun_prop
  have hs1 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.sin q.2) p := by fun_prop
  have hs2 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.sin (2 * q.2)) p := by fun_prop
  have hs3 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.sin (3 * q.2)) p := by fun_prop
  have hc1 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.cos q.2) p := by fun_prop
  have hc2 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.cos (2 * q.2)) p := by fun_prop
  have hc3 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.cos (3 * q.2)) p := by fun_prop
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, tildeBHat_apply, ↓reduceIte, one_ne_zero]
  · exact (((hb1.mul hs1).add (ha2.mul hs2)).add (ha3.mul hs3)).neg.contDiffWithinAt
  · exact ((((ha1.sub (contDiffAt_const.mul hg1)).mul hc1).add
      ((ha2.sub (contDiffAt_const.mul hg2)).mul hc2)).add (ha3.mul hc3)).contDiffWithinAt
  · exact ((((ha1.add (contDiffAt_const.mul hg1)).mul hc1).add
      ((ha2.add (contDiffAt_const.mul hg2)).mul hc2)).add (ha3.mul hc3)).contDiffWithinAt
  · exact (((hb1.mul hs1).add (ha2.mul hs2)).add (ha3.mul hs3)).contDiffWithinAt

/-- Real-analyticity (`ContDiffOn ℝ \omega`) of `tildeBHat` on `(-3/2, 1/2) × \mathbb{R}`. -/
theorem contDiffOn_tildeBHat :
    ContDiffOn ℝ ω (fun p : ℝ × ℝ ↦ tildeBHat p.1 p.2)
      (Set.Ioo (-(3 / 2 : ℝ)) (1 / 2) ×ˢ Set.univ) := by
  let e : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun a b ↦
    Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else 0
  have heq : (fun p : ℝ × ℝ ↦ tildeBHat p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∑ i : Fin 2, ∑ j : Fin 2, tildeBHat p.1 p.2 i j • e i j := by
    funext p; ext a b; fin_cases a <;> fin_cases b <;> simp [e, Fin.sum_univ_two]
  rw [heq]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    (tildeB_entry_contDiffOn i j).smul contDiffOn_const

/-- Real-analyticity (`ContDiffOn ℝ \omega`) of `hatBMat` on `(-3/2, 1/2) × \mathbb{R}`. -/
theorem contDiffOn_hatBMat :
    ContDiffOn ℝ ω (fun p : ℝ × ℝ ↦ hatBMat p.1 p.2)
      (Set.Ioo (-(3 / 2 : ℝ)) (1 / 2) ×ˢ Set.univ) := by
  simpa only [hatBMat_def] using contDiffOn_tildeBHat.const_smul (4 / 3 : ℝ)

theorem continuous_tildeBHat (s : ℝ) : Continuous (tildeBHat s) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, tildeBHat_apply, ↓reduceIte, one_ne_zero] <;>
    fun_prop

theorem continuous_hatBMat (s : ℝ) : Continuous (hatBMat s) := by
  rw [show hatBMat s = (4 / 3 : ℝ) • tildeBHat s from funext fun h ↦ hatBMat_def s h]
  exact continuous_const.smul (continuous_tildeBHat s)

private lemma tildeB_rad_bounds {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.49) :
    0.06 ≤ (1 - 2 * s) * (3 + 2 * s) ∧
      0.24 < Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ∧
      Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ≤ 2 := by
  have hrad : (0.06 : ℝ) ≤ (1 - 2 * s) * (3 + 2 * s) := by nlinarith [hs.1, hs.2]
  have hup : (1 - 2 * s) * (3 + 2 * s) ≤ 3 := by nlinarith [hs.1, hs.2]
  exact ⟨hrad, Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith),
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)⟩

private lemma tildeB_coeff_bounds {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.49) :
    |tildeBAlpha1 s| ≤ 1.4 ∧ |tildeBBeta1 s| ≤ 1.4 ∧ |tildeBAlpha2 s| ≤ 0.4 ∧
      |tildeBAlpha3 s| ≤ 0.05 ∧ |2 * tildeBGamma1 s| ≤ 4.5 ∧ |2 * tildeBGamma2 s| ≤ 0.1 := by
  obtain ⟨_, hsq_lo, hsq_hi⟩ := tildeB_rad_bounds hs
  have hU0 := U2_00_def; have hU1 := U2_10_def; have hU2 := U2_20_def
  have hr2 : 0 ≤ (1 - 2 * s) * (3 + 2 * s) ∧ (1 - 2 * s) * (3 + 2 * s) ≤ 3 :=
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have h3s : 9 ≤ (3 + 2 * s) ^ 2 ∧ (3 + 2 * s) ^ 2 ≤ 16 :=
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have h1s : 0 ≤ (1 - 2 * s) ^ 2 ∧ (1 - 2 * s) ^ 2 ≤ 1 :=
    ⟨sq_nonneg _, by nlinarith [hs.1, hs.2]⟩
  have h1r : 0 ≤ (1 - 2 * s) * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ∧
      (1 - 2 * s) * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ≤ 2 :=
    ⟨mul_nonneg (by linarith [hs.2]) (by linarith), by nlinarith [hs.1, hs.2]⟩
  have hpoly1 : |9 + 10 * s - 52 * s ^ 2 - 40 * s ^ 3| ≤ 14 := by
    have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs.1 3
    rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
  refine ⟨by rw [tildeBAlpha1_def, abs_le]; constructor <;> nlinarith,
    by rw [tildeBBeta1_def, abs_le]; constructor <;> nlinarith,
    by rw [tildeBAlpha2_def, abs_le]; constructor <;> nlinarith,
    by rw [tildeBAlpha3_def, abs_le]; constructor <;> nlinarith, ?_,
    by rw [tildeBGamma2_def, abs_le]; constructor <;> nlinarith [hs.1, hs.2]⟩
  rw [tildeBGamma1_def, show 2 * (-(1 / 16 : ℝ) * U2_10 *
      (9 + 10 * s - 52 * s ^ 2 - 40 * s ^ 3) / Real.sqrt ((1 - 2 * s) * (3 + 2 * s))) =
    -((1 / 8 : ℝ) * U2_10 * (9 + 10 * s - 52 * s ^ 2 - 40 * s ^ 3)) /
      Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) by ring,
    abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos U2_10_pos,
    abs_of_pos (by linarith : 0 < Real.sqrt _), div_le_iff₀ (by linarith)]
  nlinarith [hpoly1]

private lemma abs_trig3_le {a1 a2 a3 f1 f2 f3 b1 b2 b3 : ℝ}
    (hf1 : |f1| ≤ 1) (hf2 : |f2| ≤ 1) (hf3 : |f3| ≤ 1)
    (h1 : |a1| ≤ b1) (h2 : |a2| ≤ b2) (h3 : |a3| ≤ b3) :
    |a1 * f1 + a2 * f2 + a3 * f3| ≤ b1 + b2 + b3 := by
  have hp {a f b : ℝ} (hf : |f| ≤ 1) (ha : |a| ≤ b) : |a * f| ≤ b := by
    rw [abs_mul]; exact (mul_le_mul ha hf (abs_nonneg _) ((abs_nonneg _).trans ha)).trans_eq
      (mul_one _)
  linarith [abs_add_le (a1 * f1 + a2 * f2) (a3 * f3), abs_add_le (a1 * f1) (a2 * f2),
    hp hf1 h1, hp hf2 h2, hp hf3 h3]

/-- Uniform operator-norm bound `‖tildeBHat s h‖ \le 9` on `[0, 0.49] × \mathbb{R}`. -/
theorem norm_tildeBHat_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.49) (h : ℝ) :
    ‖tildeBHat s h‖ ≤ 9 := by
  obtain ⟨ha1, hb1, ha2, ha3, hg1, hg2⟩ := tildeB_coeff_bounds hs
  have hdiag : |tildeBHat s h 0 0| ≤ 1.85 := by
    rw [tildeBHat_apply]; simp only [↓reduceIte, abs_neg]
    exact (abs_trig3_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _) hb1 ha2 ha3).trans (by norm_num)
  have hoff (sgn : ℝ) (hsgn : |sgn| = 1) :
      |(tildeBAlpha1 s + sgn * (2 * tildeBGamma1 s)) * Real.cos h +
        (tildeBAlpha2 s + sgn * (2 * tildeBGamma2 s)) * Real.cos (2 * h) +
        tildeBAlpha3 s * Real.cos (3 * h)| ≤ 6.45 := by
    have b1 : |tildeBAlpha1 s + sgn * (2 * tildeBGamma1 s)| ≤ 5.9 := by
      have := abs_add_le (tildeBAlpha1 s) (sgn * (2 * tildeBGamma1 s))
      rw [abs_mul, hsgn, one_mul] at this; linarith
    have b2 : |tildeBAlpha2 s + sgn * (2 * tildeBGamma2 s)| ≤ 0.5 := by
      have := abs_add_le (tildeBAlpha2 s) (sgn * (2 * tildeBGamma2 s))
      rw [abs_mul, hsgn, one_mul] at this; linarith
    exact (abs_trig3_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _) b1 b2 ha3).trans (by norm_num)
  have h01 : |tildeBHat s h 0 1| ≤ 6.45 := by
    simpa [tildeBHat_apply, sub_eq_add_neg, neg_mul] using hoff (-1) (by norm_num)
  have h10 : |tildeBHat s h 1 0| ≤ 6.45 := by simpa [tildeBHat_apply] using hoff 1 (by norm_num)
  have h11 : |tildeBHat s h 1 1| ≤ 1.85 := by
    rw [show tildeBHat s h 1 1 = -tildeBHat s h 0 0 by
      simp only [tildeBHat_apply, ↓reduceIte, one_ne_zero, neg_neg], abs_neg]; exact hdiag
  exact norm_matrix_le_of_row_sum (by norm_num) (by linarith) (by linarith)

/-- Uniform operator-norm bound `‖hatBMat s h‖ \le 12` on `[0, 0.49] × \mathbb{R}`. -/
theorem norm_hatBMat_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.49) (h : ℝ) :
    ‖hatBMat s h‖ ≤ 12 := by
  rw [hatBMat_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith [norm_tildeBHat_le hs h]

private lemma tildeB_coeffs_lipschitz {s₁ s₂ : ℝ} (h₁ : s₁ ∈ Set.Icc (0 : ℝ) 0.49)
    (h₂ : s₂ ∈ Set.Icc (0 : ℝ) 0.49) :
    |tildeBAlpha1 s₁ - tildeBAlpha1 s₂| ≤ 3.5 * |s₁ - s₂| ∧
      |tildeBBeta1 s₁ - tildeBBeta1 s₂| ≤ 3.5 * |s₁ - s₂| ∧
      |tildeBAlpha2 s₁ - tildeBAlpha2 s₂| ≤ 9 * |s₁ - s₂| ∧
      |tildeBAlpha3 s₁ - tildeBAlpha3 s₂| ≤ 0.1 * |s₁ - s₂| ∧
      |2 * tildeBGamma1 s₁ - 2 * tildeBGamma1 s₂| ≤ 600 * |s₁ - s₂| ∧
      |2 * tildeBGamma2 s₁ - 2 * tildeBGamma2 s₂| ≤ 0.5 * |s₁ - s₂| := by
  obtain ⟨hrd1, hr1_lo, hr1_hi⟩ := tildeB_rad_bounds h₁
  obtain ⟨hrd2, hr2_lo, hr2_hi⟩ := tildeB_rad_bounds h₂
  set r1 := Real.sqrt ((1 - 2 * s₁) * (3 + 2 * s₁))
  set r2 := Real.sqrt ((1 - 2 * s₂) * (3 + 2 * s₂))
  have hU0 := U2_00_def; have hU1 := U2_10_def; have hU2 := U2_20_def
  have hlin {a b c : ℝ} (hfac : a = b * (s₁ - s₂)) (hb : |b| ≤ c) : |a| ≤ c * |s₁ - s₂| := by
    rw [hfac, abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hsum : 0 ≤ s₁ + s₂ ∧ s₁ + s₂ ≤ 0.98 := ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  have hr_lip : |r1 - r2| ≤ 17 * |s₁ - s₂| := by
    have hsq : r1 ^ 2 - r2 ^ 2 = -4 * (1 + s₁ + s₂) * (s₁ - s₂) := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    have hmul : |r1 - r2| * (r1 + r2) = 4 * (1 + s₁ + s₂) * |s₁ - s₂| := by
      rw [← abs_of_pos (show 0 < r1 + r2 by linarith), ← abs_mul,
        show (r1 - r2) * (r1 + r2) = r1 ^ 2 - r2 ^ 2 by ring, hsq, abs_mul, abs_mul,
        abs_of_pos (by linarith : 0 < 1 + s₁ + s₂)]; norm_num
    nlinarith [abs_nonneg (r1 - r2), abs_nonneg (s₁ - s₂)]
  have ha2 : |tildeBAlpha2 s₁ - tildeBAlpha2 s₂| ≤ 9 * |s₁ - s₂| := by
    rw [tildeBAlpha2_def, tildeBAlpha2_def, show -(5 / 16 : ℝ) * U2_10 * (1 - 2 * s₁) * r1 -
      -(5 / 16 : ℝ) * U2_10 * (1 - 2 * s₂) * r2 =
      (-(5 / 16 : ℝ) * U2_10) * ((1 - 2 * s₁) * (r1 - r2) - 2 * r2 * (s₁ - s₂)) by ring,
      abs_mul, abs_of_neg (by linarith [U2_10_pos] : -(5 / 16 : ℝ) * U2_10 < 0)]
    have h1' : |(1 - 2 * s₁) * (r1 - r2)| ≤ 1 * (17 * |s₁ - s₂|) := by
      rw [abs_mul, abs_of_nonneg (by linarith [h₁.2])]
      exact mul_le_mul (by linarith [h₁.1]) hr_lip (abs_nonneg _) (by norm_num)
    have h2' : |2 * r2 * (s₁ - s₂)| ≤ 4 * |s₁ - s₂| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * r2)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have htri : |(1 - 2 * s₁) * (r1 - r2) - 2 * r2 * (s₁ - s₂)| ≤ 21 * |s₁ - s₂| := by
      linarith [abs_sub ((1 - 2 * s₁) * (r1 - r2)) (2 * r2 * (s₁ - s₂))]
    rw [hU1]; nlinarith [htri, abs_nonneg (s₁ - s₂)]
  have hg1 : |2 * tildeBGamma1 s₁ - 2 * tildeBGamma1 s₂| ≤ 600 * |s₁ - s₂| := by
    let p1 := 9 + 10 * s₁ - 52 * s₁ ^ 2 - 40 * s₁ ^ 3
    let p2 := 9 + 10 * s₂ - 52 * s₂ ^ 2 - 40 * s₂ ^ 3
    have hp2_bd : |p2| ≤ 14 := by
      have hs3 : 0 ≤ s₂ ^ 3 := pow_nonneg h₂.1 3
      rw [abs_le]; constructor <;> nlinarith [h₂.1, h₂.2]
    have hp_diff : |p1 - p2| ≤ 72 * |s₁ - s₂| := by
      refine hlin (b := 10 - 52 * (s₁ + s₂) - 40 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2))
        (by dsimp [p1, p2]; ring) ?_
      have hq_nn : 0 ≤ s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 := by nlinarith [h₁.1, h₂.1]
      have hq_hi : s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2 ≤ 0.75 := by nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
      rw [abs_le]; constructor <;> nlinarith
    have hnum : |p1 * r2 - p2 * r1| ≤ 382 * |s₁ - s₂| := by
      rw [show p1 * r2 - p2 * r1 = (p1 - p2) * r2 + p2 * (r2 - r1) by ring]
      have ht1 : |(p1 - p2) * r2| ≤ 144 * |s₁ - s₂| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < r2)]
        nlinarith [hp_diff, hr2_hi, abs_nonneg (s₁ - s₂)]
      have ht2 : |p2 * (r2 - r1)| ≤ 238 * |s₁ - s₂| := by
        rw [abs_mul, abs_sub_comm r2 r1]
        nlinarith [hp2_bd, hr_lip, abs_nonneg p2, abs_nonneg (s₁ - s₂)]
      linarith [abs_add_le ((p1 - p2) * r2) (p2 * (r2 - r1))]
    have hr12_pos : 0 < r1 * r2 := mul_pos (by linarith) (by linarith)
    rw [tildeBGamma1_def, tildeBGamma1_def, show 2 * (-(1 / 16 : ℝ) * U2_10 * p1 / r1) -
      2 * (-(1 / 16 : ℝ) * U2_10 * p2 / r2) =
      -((1 / 8 : ℝ) * U2_10 * (p1 * r2 - p2 * r1)) / (r1 * r2) by
      field_simp [show r1 ≠ 0 by linarith, show r2 ≠ 0 by linarith]; ring,
      abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
      abs_of_pos U2_10_pos, abs_of_pos hr12_pos, div_le_iff₀ hr12_pos]
    have hmul : (0.0576 : ℝ) ≤ r1 * r2 := by nlinarith only [hr1_lo, hr2_lo]
    have hds := abs_nonneg (s₁ - s₂)
    nlinarith [hnum, hmul]
  refine ⟨hlin (b := (15 / 8 : ℝ) * U2_00 * (1 + s₁ + s₂) - (5 / 16 : ℝ) * U2_20 * (3 + s₁ + s₂))
      (by simp_rw [tildeBAlpha1_def]; ring) (by rw [abs_le]; constructor <;> nlinarith),
    hlin (b := (15 / 8 : ℝ) * U2_00 * (1 + s₁ + s₂) + (5 / 16 : ℝ) * U2_20 * (3 + s₁ + s₂))
      (by simp_rw [tildeBBeta1_def]; ring) (by rw [abs_le]; constructor <;> nlinarith),
    ha2, hlin (b := (5 / 16 : ℝ) * U2_20 * (1 - s₁ - s₂))
      (by simp_rw [tildeBAlpha3_def]; ring) (by rw [abs_le]; constructor <;> nlinarith),
    hg1, hlin (b := (1 / 32 : ℝ) * U2_20 * (16 + 20 * (s₁ + s₂)))
      (by simp_rw [tildeBGamma2_def]; ring) (by rw [abs_le]; constructor <;> nlinarith)⟩

private lemma abs_trig3_sub_le {a1 a2 a3 b1 b2 b3 f1 f2 f3 g1 g2 g3 : ℝ}
    {C1 C2 C3 L1 L2 L3 ds dh : ℝ}
    (hf1 : |f1| ≤ 1) (hf2 : |f2| ≤ 1) (hf3 : |f3| ≤ 1)
    (hd1 : |f1 - g1| ≤ 1 * dh) (hd2 : |f2 - g2| ≤ 2 * dh) (hd3 : |f3 - g3| ≤ 3 * dh)
    (hb1 : |b1| ≤ C1) (hb2 : |b2| ≤ C2) (hb3 : |b3| ≤ C3)
    (hl1 : |a1 - b1| ≤ L1 * ds) (hl2 : |a2 - b2| ≤ L2 * ds) (hl3 : |a3 - b3| ≤ L3 * ds) :
    |(a1 * f1 + a2 * f2 + a3 * f3) - (b1 * g1 + b2 * g2 + b3 * g3)| ≤
      (L1 + L2 + L3) * ds + (C1 + 2 * C2 + 3 * C3) * dh := by
  have hp (a b f g C L k : ℝ) (hf : |f| ≤ 1) (hfg : |f - g| ≤ k * dh)
      (hb : |b| ≤ C) (hl : |a - b| ≤ L * ds) : |a * f - b * g| ≤ L * ds + C * k * dh := by
    have ht1 : |(a - b) * f| ≤ L * ds := by
      rw [abs_mul]; exact (mul_le_mul hl hf (abs_nonneg _) ((abs_nonneg _).trans hl)).trans_eq
        (mul_one _)
    have ht2 : |b * (f - g)| ≤ C * k * dh := by
      rw [abs_mul]; exact (mul_le_mul hb hfg (abs_nonneg _) ((abs_nonneg _).trans hb)).trans_eq
        (by ring)
    rw [show a * f - b * g = (a - b) * f + b * (f - g) by ring]
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  have p1 := hp a1 b1 f1 g1 C1 L1 1 hf1 hd1 hb1 hl1
  have p2 := hp a2 b2 f2 g2 C2 L2 2 hf2 hd2 hb2 hl2
  have p3 := hp a3 b3 f3 g3 C3 L3 3 hf3 hd3 hb3 hl3
  rw [show (a1 * f1 + a2 * f2 + a3 * f3) - (b1 * g1 + b2 * g2 + b3 * g3) =
    (a1 * f1 - b1 * g1 + (a2 * f2 - b2 * g2)) + (a3 * f3 - b3 * g3) by ring]
  linarith [abs_add_le (a1 * f1 - b1 * g1 + (a2 * f2 - b2 * g2)) (a3 * f3 - b3 * g3),
    abs_add_le (a1 * f1 - b1 * g1) (a2 * f2 - b2 * g2)]

/-- Global Lipschitz bound for `tildeBHat` on `[0, 0.49] × \mathbb{R}`. -/
theorem norm_tildeBHat_sub_le {s₁ s₂ : ℝ} (h₁ : s₁ ∈ Set.Icc (0 : ℝ) 0.49)
    (h₂ : s₂ ∈ Set.Icc (0 : ℝ) 0.49) (h1 h2 : ℝ) :
    ‖tildeBHat s₁ h1 - tildeBHat s₂ h2‖ ≤ 630 * |s₁ - s₂| + 10 * |h1 - h2| := by
  obtain ⟨ha1, hb1, ha2, ha3, hg1, hg2⟩ := tildeB_coeffs_lipschitz h₁ h₂
  obtain ⟨ca1, cb1, ca2, ca3, cg1, cg2⟩ := tildeB_coeff_bounds h₂
  have hds := abs_nonneg (s₁ - s₂); have hdh := abs_nonneg (h1 - h2)
  have hs_k (k : ℝ) (hk : 0 ≤ k) : |Real.sin (k * h1) - Real.sin (k * h2)| ≤ k * |h1 - h2| :=
    (Real.abs_sin_sub_sin_le _ _).trans_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg hk])
  have hc_k (k : ℝ) (hk : 0 ≤ k) : |Real.cos (k * h1) - Real.cos (k * h2)| ≤ k * |h1 - h2| :=
    (Real.abs_cos_sub_cos_le _ _).trans_eq (by rw [← mul_sub, abs_mul, abs_of_nonneg hk])
  have hdiag : |(tildeBHat s₁ h1 - tildeBHat s₂ h2) 0 0| ≤
      12.6 * |s₁ - s₂| + 2.35 * |h1 - h2| := by
    simp only [Matrix.sub_apply, tildeBHat_apply, ↓reduceIte, neg_sub_neg]
    conv_lhs => rw [abs_sub_comm]
    linarith [abs_trig3_sub_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _) (by simpa using hs_k 1 zero_le_one)
      (hs_k 2 (by norm_num)) (hs_k 3 (by norm_num)) cb1 ca2 ca3 hb1 ha2 ha3]
  have hoff (sgn : ℝ) (hsgn : |sgn| = 1) :
      |((tildeBAlpha1 s₁ + sgn * (2 * tildeBGamma1 s₁)) * Real.cos h1 +
          (tildeBAlpha2 s₁ + sgn * (2 * tildeBGamma2 s₁)) * Real.cos (2 * h1) +
          tildeBAlpha3 s₁ * Real.cos (3 * h1)) -
        ((tildeBAlpha1 s₂ + sgn * (2 * tildeBGamma1 s₂)) * Real.cos h2 +
          (tildeBAlpha2 s₂ + sgn * (2 * tildeBGamma2 s₂)) * Real.cos (2 * h2) +
          tildeBAlpha3 s₂ * Real.cos (3 * h2))| ≤ 614 * |s₁ - s₂| + 7.1 * |h1 - h2| := by
    have htri (x y C1 C2 : ℝ) (hx : |x| ≤ C1) (hy : |y| ≤ C2) : |x + sgn * y| ≤ C1 + C2 := by
      have := abs_add_le x (sgn * y); rw [abs_mul, hsgn, one_mul] at this; linarith
    have b1 := htri _ (2 * tildeBGamma1 s₂) _ _ ca1 cg1
    have b2 := htri _ (2 * tildeBGamma2 s₂) _ _ ca2 cg2
    have l1 : |(tildeBAlpha1 s₁ + sgn * (2 * tildeBGamma1 s₁)) -
        (tildeBAlpha1 s₂ + sgn * (2 * tildeBGamma1 s₂))| ≤ 603.5 * |s₁ - s₂| := by
      rw [show (tildeBAlpha1 s₁ + sgn * (2 * tildeBGamma1 s₁)) -
        (tildeBAlpha1 s₂ + sgn * (2 * tildeBGamma1 s₂)) =
        (tildeBAlpha1 s₁ - tildeBAlpha1 s₂) + sgn * (2 * tildeBGamma1 s₁ - 2 * tildeBGamma1 s₂)
        by ring]
      exact (htri _ _ _ _ ha1 hg1).trans (by linarith)
    have l2 : |(tildeBAlpha2 s₁ + sgn * (2 * tildeBGamma2 s₁)) -
        (tildeBAlpha2 s₂ + sgn * (2 * tildeBGamma2 s₂))| ≤ 9.5 * |s₁ - s₂| := by
      rw [show (tildeBAlpha2 s₁ + sgn * (2 * tildeBGamma2 s₁)) -
        (tildeBAlpha2 s₂ + sgn * (2 * tildeBGamma2 s₂)) =
        (tildeBAlpha2 s₁ - tildeBAlpha2 s₂) + sgn * (2 * tildeBGamma2 s₁ - 2 * tildeBGamma2 s₂)
        by ring]
      exact (htri _ _ _ _ ha2 hg2).trans (by linarith)
    linarith [abs_trig3_sub_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _) (by simpa using hc_k 1 zero_le_one) (hc_k 2 (by norm_num))
      (hc_k 3 (by norm_num)) b1 b2 ca3 l1 l2 ha3]
  have h01 : |(tildeBHat s₁ h1 - tildeBHat s₂ h2) 0 1| ≤ 614 * |s₁ - s₂| + 7.1 * |h1 - h2| := by
    simpa [Matrix.sub_apply, tildeBHat_apply, sub_eq_add_neg, neg_mul] using hoff (-1) (by norm_num)
  have h10 : |(tildeBHat s₁ h1 - tildeBHat s₂ h2) 1 0| ≤ 614 * |s₁ - s₂| + 7.1 * |h1 - h2| := by
    simpa [Matrix.sub_apply, tildeBHat_apply] using hoff 1 (by norm_num)
  have h11 : |(tildeBHat s₁ h1 - tildeBHat s₂ h2) 1 1| ≤ 12.6 * |s₁ - s₂| + 2.35 * |h1 - h2| := by
    rw [show (tildeBHat s₁ h1 - tildeBHat s₂ h2) 1 1 = -((tildeBHat s₁ h1 - tildeBHat s₂ h2) 0 0) by
      simp only [Matrix.sub_apply, tildeBHat_apply, ↓reduceIte, one_ne_zero]; ring, abs_neg]
    exact hdiag
  exact norm_matrix_le_of_row_sum (by positivity) (by linarith) (by linarith)

/-- Global Lipschitz bound for `hatBMat` on `[0, 0.49] × \mathbb{R}`. -/
theorem norm_hatBMat_sub_le {s₁ s₂ : ℝ} (h₁ : s₁ ∈ Set.Icc (0 : ℝ) 0.49)
    (h₂ : s₂ ∈ Set.Icc (0 : ℝ) 0.49) (h1 h2 : ℝ) :
    ‖hatBMat s₁ h1 - hatBMat s₂ h2‖ ≤ 840 * |s₁ - s₂| + 14 * |h1 - h2| := by
  rw [hatBMat_def, hatBMat_def, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hdh := abs_nonneg (h1 - h2); linarith [norm_tildeBHat_sub_le h₁ h₂ h1 h2]

/-- Zero `2\pi`-average `\int_0^{2\pi} \widetilde{B}(\sigma, h)\, dh = 0`. -/
theorem tildeBHat_integral_eq_zero (s : ℝ) :
    ∫ h in (0 : ℝ)..2 * Real.pi, tildeBHat s h = 0 := by
  ext i j
  rw [integral_finTwo_apply (continuous_tildeBHat s).continuousOn i j, Matrix.zero_apply]
  have hz (f : ℝ → ℝ) (hf1 : ∫ h in (0 : ℝ)..2 * Real.pi, f h = 0)
      (hf2 : ∫ h in (0 : ℝ)..2 * Real.pi, f (2 * h) = 0)
      (hf3 : ∫ h in (0 : ℝ)..2 * Real.pi, f (3 * h) = 0) (hc : Continuous f) (a b c : ℝ) :
      ∫ h in (0 : ℝ)..2 * Real.pi, (a * f h + b * f (2 * h) + c * f (3 * h)) = 0 := by
    have hi (k : ℝ) : IntervalIntegrable (fun h ↦ f (k * h)) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hi1 : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) := by simpa using hi 1
    rw [intervalIntegral.integral_add ((hi1.const_mul _).add ((hi 2).const_mul _))
        ((hi 3).const_mul _),
      intervalIntegral.integral_add (hi1.const_mul _) ((hi 2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hf1, hf2, hf3]; ring
  have hzS := hz Real.sin (by simp)
    (by simpa using integral_sin_int_mul 2) (by simpa using integral_sin_int_mul 3)
    Real.continuous_sin
  have hzC := hz Real.cos (by simp)
    (integral_cos_int_mul_ne_zero 2 (by decide))
    (integral_cos_int_mul_ne_zero 3 (by decide)) Real.continuous_cos
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, tildeBHat_apply, ↓reduceIte, one_ne_zero]
  · rw [intervalIntegral.integral_neg, hzS, neg_zero]
  · exact hzC _ _ _
  · exact hzC _ _ _
  · exact hzS _ _ _

/-- Zero `2\pi`-average `\int_0^{2\pi} \widehat{B}(\sigma, h)\, dh = 0`. -/
theorem hatBMat_integral_eq_zero (s : ℝ) :
    ∫ h in (0 : ℝ)..2 * Real.pi, hatBMat s h = 0 := by
  simp_rw [hatBMat_def, intervalIntegral.integral_smul, tildeBHat_integral_eq_zero, smul_zero]

/-! ### Section 3: Full 4D Coplanar Field and Block Variational Linearization -/

/-- Open admissibility domain for `calHCP` in coordinates `(\xi, \eta, \Gamma, h)`. -/
def calHCPAdmissible (L : ℝ) : Set (Fin 4 → ℝ) :=
  {p | 0 < 2 * L - (p 0 ^ 2 + p 1 ^ 2) ∧ 0 < 2 * L - (p 0 ^ 2 + p 1 ^ 2) - 4 * p 2 ∧
    0 < 3 * (2 * L - (p 0 ^ 2 + p 1 ^ 2)) + 4 * p 2}

/-- 4D Poincaré coplanar Hamiltonian `\mathcal{H}_{\CP}` in coordinates `(\xi, \eta, \Gamma, h)`. -/
noncomputable def calHCPFin4 (L : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  calHCP L (p 1) (p 2) (p 0) (p 3)

/-- Full 4D coplanar Hamiltonian vector field `X_{\CP}(\xi, \eta, \Gamma, h)`. -/
noncomputable def calHCPFullField (L : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let df := fderiv ℝ (calHCPFin4 L) p
  ![-(df (Pi.single 1 1)), df (Pi.single 0 1), -(df (Pi.single 3 1)), df (Pi.single 2 1)]

/-- `(\xi, \eta)`-plane projection of `calHCPFullField` at fixed `(\Gamma, h)`. -/
noncomputable def calHCPPoincareField (L Γ h : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (calHCPFullField L ![q.1, q.2, Γ, h] 0, calHCPFullField L ![q.1, q.2, Γ, h] 1)

/-- `2 × 2` circular `(\Gamma, h)` Jacobian block along `\Pi = \{\xi = \eta = 0\}`. -/
noncomputable def circJac (L Γ h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let f : ℝ × ℝ → ℝ × ℝ := fun q ↦ (calHCPCircDotGamma L q.1 q.2, calHCPCircDotH L q.1 q.2)
  let df := fderiv ℝ f (Γ, h)
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (df (1, 0)).1 else (df (0, 1)).1)
    else (if j = 0 then (df (1, 0)).2 else (df (0, 1)).2)

/-- Block-diagonal `4 × 4` matrix `\mathrm{diag}(A, B)` on `Fin 4 → ℝ`. -/
def blockDiagMat (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if hj : j.val < 2 then 0
      else B ⟨i.val - 2, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
        ⟨j.val - 2, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩

lemma calHCPAdmissible_def (L : ℝ) :
    calHCPAdmissible L = {p : Fin 4 → ℝ | 0 < 2 * L - (p 0 ^ 2 + p 1 ^ 2) ∧
      0 < 2 * L - (p 0 ^ 2 + p 1 ^ 2) - 4 * p 2 ∧
      0 < 3 * (2 * L - (p 0 ^ 2 + p 1 ^ 2)) + 4 * p 2} := by rfl

lemma calHCPFin4_def (L : ℝ) (p : Fin 4 → ℝ) :
    calHCPFin4 L p = calHCP L (p 1) (p 2) (p 0) (p 3) := by rfl

lemma calHCPFullField_def (L : ℝ) (p : Fin 4 → ℝ) :
    calHCPFullField L p =
      ![-(fderiv ℝ (calHCPFin4 L) p (Pi.single 1 1)),
        fderiv ℝ (calHCPFin4 L) p (Pi.single 0 1),
        -(fderiv ℝ (calHCPFin4 L) p (Pi.single 3 1)),
        fderiv ℝ (calHCPFin4 L) p (Pi.single 2 1)] := by rfl

lemma calHCPPoincareField_def (L Γ h : ℝ) (q : ℝ × ℝ) :
    calHCPPoincareField L Γ h q =
      (calHCPFullField L ![q.1, q.2, Γ, h] 0, calHCPFullField L ![q.1, q.2, Γ, h] 1) := by rfl

lemma circJac_def (L Γ h : ℝ) :
    circJac L Γ h =
      let f : ℝ × ℝ → ℝ × ℝ := fun q ↦ (calHCPCircDotGamma L q.1 q.2, calHCPCircDotH L q.1 q.2)
      let df := fderiv ℝ f (Γ, h)
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (df (1, 0)).1 else (df (0, 1)).1)
        else (if j = 0 then (df (1, 0)).2 else (df (0, 1)).2) := by rfl

lemma blockDiagMat_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiagMat A B = Matrix.of fun i j ↦
      if hi : i.val < 2 then
        if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < 2 then 0
        else B ⟨i.val - 2, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
          ⟨j.val - 2, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩ := by rfl

@[simp] lemma blockDiagMat_apply (A B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 4) :
    blockDiagMat A B i j =
      if hi : i.val < 2 then
        if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < 2 then 0
        else B ⟨i.val - 2, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hi) i.isLt⟩
          ⟨j.val - 2, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hj) j.isLt⟩ := by rfl

private lemma isOpen_calHCPAdmissible (L : ℝ) : IsOpen (calHCPAdmissible L) := by
  rw [calHCPAdmissible_def]
  exact (isOpen_lt continuous_const (by fun_prop : Continuous fun p : Fin 4 → ℝ ↦
      2 * L - (p 0 ^ 2 + p 1 ^ 2))).inter
    ((isOpen_lt continuous_const (by fun_prop : Continuous fun p : Fin 4 → ℝ ↦
        2 * L - (p 0 ^ 2 + p 1 ^ 2) - 4 * p 2)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun p : Fin 4 → ℝ ↦
        3 * (2 * L - (p 0 ^ 2 + p 1 ^ 2)) + 4 * p 2)))

private lemma circ_mem_calHCPAdmissible {L Γ h : ℝ} (hL : 0 < L)
    (h1 : 0 < 2 * L - 4 * Γ) (h2 : 0 < 6 * L + 4 * Γ) :
    ![0, 0, Γ, h] ∈ calHCPAdmissible L := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals linarith

private noncomputable def calD_M (L : ℝ) (m p : ℕ) (M Γ : ℝ) : ℝ :=
  let W := 2 * L - M
  match m, p with
  | 0, 0 => -(15 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ) * (4 * L - M)
  | 0, 1 => (1 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W ^ 2 - 24 * W * Γ - 48 * Γ ^ 2)
  | 0, 2 => -(15 / 128) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ) * (4 * L - M)
  | 1, 0 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * Real.sqrt (W - 4 * Γ) * (3 * W + 4 * Γ) *
      Real.sqrt (3 * W + 4 * Γ) * (4 * L - M)
  | 1, 1 => -(3 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * Real.sqrt ((W - 4 * Γ) * (3 * W + 4 * Γ)) *
      (W + 4 * Γ)
  | 1, 2 => -(15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * Real.sqrt (W - 4 * Γ) *
      Real.sqrt (3 * W + 4 * Γ) * (4 * L - M)
  | 2, 0 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (3 * W + 4 * Γ) ^ 2 * (4 * L - M)
  | 2, 1 => (3 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) * (3 * W + 4 * Γ)
  | 2, 2 => (15 / 64) * L⁻¹ ^ 2 * W⁻¹ ^ 2 * (W - 4 * Γ) ^ 2 * (4 * L - M)
  | _, _ => 0

private lemma calDPoincare_eq_calD_M (L : ℝ) (m p : ℕ) (η Γ ξ : ℝ) :
    calDPoincare L m p η Γ ξ = calD_M L m p (ξ ^ 2 + η ^ 2) Γ := by
  rw [calDPoincare_def]; rcases m with _ | _ | _ | m <;> rcases p with _ | _ | _ | p <;> rfl

private lemma contDiffAt_calD_M {L : ℝ} (m k : ℕ) {q : ℝ × ℝ × ℝ}
    (hq : 0 < 2 * L - q.1 ∧ 0 < 2 * L - q.1 - 4 * q.2.1 ∧ 0 < 3 * (2 * L - q.1) + 4 * q.2.1) :
    ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦ calD_M L m k x.1 x.2.1) q := by
  have hW_inv : ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦ (2 * L - x.1)⁻¹ ^ 2) q :=
    ((by fun_prop : ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦ 2 * L - x.1) q).inv hq.1.ne').pow 2
  have hsq1 : ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦ Real.sqrt (2 * L - x.1 - 4 * x.2.1)) q :=
    (by fun_prop : ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦ 2 * L - x.1 - 4 * x.2.1) q).sqrt hq.2.1.ne'
  have hsq2 :
      ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦ Real.sqrt (3 * (2 * L - x.1) + 4 * x.2.1)) q :=
    (by fun_prop : ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦ 3 * (2 * L - x.1) + 4 * x.2.1) q).sqrt
      hq.2.2.ne'
  have hsq12 : ContDiffAt ℝ ω
      (fun x : ℝ × ℝ × ℝ ↦ Real.sqrt ((2 * L - x.1 - 4 * x.2.1) * (3 * (2 * L - x.1) + 4 * x.2.1)))
      q :=
    (by fun_prop : ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦
      (2 * L - x.1 - 4 * x.2.1) * (3 * (2 * L - x.1) + 4 * x.2.1)) q).sqrt
      (mul_pos hq.2.1 hq.2.2).ne'
  dsimp [calD_M]; rcases m with _ | _ | _ | m <;> rcases k with _ | _ | _ | k
  · exact ((((contDiffAt_const.mul hW_inv).mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop))
  · exact (contDiffAt_const.mul hW_inv).mul (by fun_prop)
  · exact ((((contDiffAt_const.mul hW_inv).mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop))
  · exact contDiffAt_const
  · exact (((((contDiffAt_const.mul hW_inv).mul hsq1).mul (by fun_prop)).mul hsq2).mul
      (by fun_prop))
  · exact ((contDiffAt_const.mul hW_inv).mul hsq12).mul (by fun_prop)
  · exact (((((contDiffAt_const.mul hW_inv).mul (by fun_prop)).mul hsq1).mul hsq2).mul
      (by fun_prop))
  · exact contDiffAt_const
  · exact ((contDiffAt_const.mul hW_inv).mul (by fun_prop)).mul (by fun_prop)
  · exact ((contDiffAt_const.mul hW_inv).mul (by fun_prop)).mul (by fun_prop)
  · exact ((contDiffAt_const.mul hW_inv).mul (by fun_prop)).mul (by fun_prop)
  all_goals exact contDiffAt_const

private noncomputable def remM (L M Γ h : ℝ) : ℝ :=
  cHat 1 * U2_10 * calD_M L 1 1 M Γ * (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) * Real.cos h +
    cHat 2 * U2_20 * calD_M L 2 1 M Γ * (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) * Real.cos (2 * h)

private noncomputable def remU (L M Γ h : ℝ) : ℝ :=
  cHat 0 * U2_00 * (calD_M L 0 0 M Γ * Real.cos h + calD_M L 0 2 M Γ * Real.cos h) +
    cHat 1 * U2_10 * calD_M L 1 2 M Γ * Real.cos (2 * h) +
    cHat 2 * U2_20 * (calD_M L 2 0 M Γ * Real.cos (-h) + calD_M L 2 2 M Γ * Real.cos (3 * h))

private noncomputable def remV (L M Γ h : ℝ) : ℝ :=
  cHat 0 * U2_00 * (calD_M L 0 0 M Γ * Real.sin h + calD_M L 0 2 M Γ * Real.sin h) +
    cHat 1 * U2_10 * calD_M L 1 2 M Γ * Real.sin (2 * h) +
    cHat 2 * U2_20 * (calD_M L 2 0 M Γ * Real.sin (-h) + calD_M L 2 2 M Γ * Real.sin (3 * h))

private lemma calHCPFin4_eq_hav_add_rem (L : ℝ) (p : Fin 4 → ℝ) :
    calHCPFin4 L p = calHAV L (p 1) (p 2) (p 0) +
      (alpha L) ^ 3 * (rho1Model / L ^ 2) *
        (remM L (p 0 ^ 2 + p 1 ^ 2) (p 2) (p 3) +
          ((p 0 ^ 2 - p 1 ^ 2) / 2) * remU L (p 0 ^ 2 + p 1 ^ 2) (p 2) (p 3) +
          (p 0 * p 1) * remV L (p 0 ^ 2 + p 1 ^ 2) (p 2) (p 3)) := by
  rw [calHCPFin4_def, calHCP_def, calHAV_def, calHCP1_def, calHAV1_def,
    calHCP1With_def, calHAV1With_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp_rw [calDPoincare_eq_calD_M, cHat_zero, cHat_one, cHat_two, U2m0_zero, U2m0_one, U2m0_two]
  simp only [Nat.cast_zero, sub_zero, add_zero, one_mul, zero_mul, Real.cos_zero, Real.sin_zero,
    mul_zero, Nat.cast_one, sub_self, mul_one, show (1 + 1 : ℝ) = 2 by norm_num, Nat.cast_ofNat]
  dsimp [remM, remU, remV]; rw [cHat_zero, cHat_one, cHat_two]; norm_num; ring

private lemma contDiffAt_comp_quad {f : ℝ × ℝ × ℝ → ℝ} {p : Fin 4 → ℝ}
    (hf : ContDiffAt ℝ ω f (p 0 ^ 2 + p 1 ^ 2, p 2, p 3)) :
    ContDiffAt ℝ ω (fun x : Fin 4 → ℝ ↦ f (x 0 ^ 2 + x 1 ^ 2, x 2, x 3)) p :=
  hf.comp p (by fun_prop : ContDiffAt ℝ ω (fun x : Fin 4 → ℝ ↦ (x 0 ^ 2 + x 1 ^ 2, x 2, x 3)) p)

private lemma contDiffAt_rem_triples {L : ℝ} {q : ℝ × ℝ × ℝ}
    (hq : 0 < 2 * L - q.1 ∧ 0 < 2 * L - q.1 - 4 * q.2.1 ∧ 0 < 3 * (2 * L - q.1) + 4 * q.2.1) :
    ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦ remM L x.1 x.2.1 x.2.2) q ∧
      ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦ remU L x.1 x.2.1 x.2.2) q ∧
      ContDiffAt ℝ ω (fun x : ℝ × ℝ × ℝ ↦ remV L x.1 x.2.1 x.2.2) q := by
  have d00 := contDiffAt_calD_M 0 0 hq; have d02 := contDiffAt_calD_M 0 2 hq
  have d11 := contDiffAt_calD_M 1 1 hq; have d12 := contDiffAt_calD_M 1 2 hq
  have d20 := contDiffAt_calD_M 2 0 hq; have d21 := contDiffAt_calD_M 2 1 hq
  have d22 := contDiffAt_calD_M 2 2 hq
  refine ⟨(((contDiffAt_const.mul d11).mul (by fun_prop)).mul (by fun_prop)).add
      (((contDiffAt_const.mul d21).mul (by fun_prop)).mul (by fun_prop)),
    ((contDiffAt_const.mul ((d00.mul (by fun_prop)).add (d02.mul (by fun_prop)))).add
      ((contDiffAt_const.mul d12).mul (by fun_prop))).add
      (contDiffAt_const.mul ((d20.mul (by fun_prop)).add (d22.mul (by fun_prop)))),
    ((contDiffAt_const.mul ((d00.mul (by fun_prop)).add (d02.mul (by fun_prop)))).add
      ((contDiffAt_const.mul d12).mul (by fun_prop))).add
      (contDiffAt_const.mul ((d20.mul (by fun_prop)).add (d22.mul (by fun_prop))))⟩

private lemma contDiffAt_calHAVFin4 {L : ℝ} (hL : L ≠ 0) {p : Fin 4 → ℝ}
    (hp : p ∈ calHCPAdmissible L) :
    ContDiffAt ℝ ω (fun x : Fin 4 → ℝ ↦ calHAV L (x 1) (x 2) (x 0)) p := by
  have heq : (fun x : Fin 4 → ℝ ↦ calHAV L (x 1) (x 2) (x 0)) = fun x : Fin 4 → ℝ ↦
      (rho0 / 2) * ((2 * L - (x 0 ^ 2 + x 1 ^ 2)) ^ 2 -
          24 * (2 * L - (x 0 ^ 2 + x 1 ^ 2)) * x 2 - 48 * x 2 ^ 2) /
        (L ^ 3 * (2 * L - (x 0 ^ 2 + x 1 ^ 2)) ^ 5) +
      (alpha L) ^ 3 * (rho1Model / L ^ 2) *
        ((1 / 2 : ℝ) * U2_00 * calD_M L 0 1 (x 0 ^ 2 + x 1 ^ 2) (x 2) *
            (8 * L ^ 2 + 12 * L * (x 0 ^ 2 + x 1 ^ 2) - 3 * (x 0 ^ 2 + x 1 ^ 2) ^ 2) +
          (1 / 6 : ℝ) * U2_10 * calD_M L 1 0 (x 0 ^ 2 + x 1 ^ 2) (x 2) *
            (x 0 ^ 2 - x 1 ^ 2)) := by
    funext x; rw [calHAV_def, calH0_def, calHAV1_def, calHAV1With_def]
    simp_rw [calDPoincare_eq_calD_M]; ring_nf
  rw [heq]
  have h0_den : L ^ 3 * (2 * L - (p 0 ^ 2 + p 1 ^ 2)) ^ 5 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hL) (pow_ne_zero 5 hp.1.ne')
  have h0 : ContDiffAt ℝ ω (fun x : Fin 4 → ℝ ↦
      (rho0 / 2) * ((2 * L - (x 0 ^ 2 + x 1 ^ 2)) ^ 2 -
        24 * (2 * L - (x 0 ^ 2 + x 1 ^ 2)) * x 2 - 48 * x 2 ^ 2) /
      (L ^ 3 * (2 * L - (x 0 ^ 2 + x 1 ^ 2)) ^ 5)) p :=
    (by fun_prop : ContDiffAt ℝ ω (fun x : Fin 4 → ℝ ↦
      (rho0 / 2) * ((2 * L - (x 0 ^ 2 + x 1 ^ 2)) ^ 2 -
        24 * (2 * L - (x 0 ^ 2 + x 1 ^ 2)) * x 2 - 48 * x 2 ^ 2)) p).div (by fun_prop) h0_den
  exact h0.add (contDiffAt_const.mul
    (((contDiffAt_const.mul (contDiffAt_comp_quad (contDiffAt_calD_M 0 1 hp))).mul
      (by fun_prop)).add ((contDiffAt_const.mul
      (contDiffAt_comp_quad (contDiffAt_calD_M 1 0 hp))).mul (by fun_prop))))

private lemma contDiffAt_calHCPFin4 {L : ℝ} (hL : L ≠ 0) {p : Fin 4 → ℝ}
    (hp : p ∈ calHCPAdmissible L) : ContDiffAt ℝ ω (calHCPFin4 L) p := by
  rw [show calHCPFin4 L = fun x : Fin 4 → ℝ ↦ calHAV L (x 1) (x 2) (x 0) +
      (alpha L) ^ 3 * (rho1Model / L ^ 2) *
        (remM L (x 0 ^ 2 + x 1 ^ 2) (x 2) (x 3) +
          ((x 0 ^ 2 - x 1 ^ 2) / 2) * remU L (x 0 ^ 2 + x 1 ^ 2) (x 2) (x 3) +
          (x 0 * x 1) * remV L (x 0 ^ 2 + x 1 ^ 2) (x 2) (x 3)) from
    funext (calHCPFin4_eq_hav_add_rem L)]
  have ⟨hm, hu, hv⟩ := contDiffAt_rem_triples (L := L) (q := (p 0 ^ 2 + p 1 ^ 2, p 2, p 3)) hp
  exact (contDiffAt_calHAVFin4 hL hp).add (contDiffAt_const.mul
    (((contDiffAt_comp_quad hm).add ((by fun_prop : ContDiffAt ℝ ω (fun x : Fin 4 → ℝ ↦
      (x 0 ^ 2 - x 1 ^ 2) / 2) p).mul (contDiffAt_comp_quad hu))).add
      ((by fun_prop : ContDiffAt ℝ ω (fun x : Fin 4 → ℝ ↦ x 0 * x 1) p).mul
        (contDiffAt_comp_quad hv))))

private lemma hasDerivAt_remM_zero {L Γ h : ℝ} (hL : 0 < L)
    (h1 : 0 < 2 * L - 4 * Γ) (h2 : 0 < 6 * L + 4 * Γ) :
    HasDerivAt (fun M ↦ remM L M Γ h)
      ((tildeBGamma1 (Γ / L) * Real.cos h + tildeBGamma2 (Γ / L) * Real.cos (2 * h)) / L) 0 := by
  set s := Γ / L
  have hΓ_eq : Γ = L * s := by dsimp [s]; field_simp [hL.ne']
  have hW1 : 2 * L - 4 * Γ = 2 * L * (1 - 2 * s) := by rw [hΓ_eq]; ring
  have hW2 : 6 * L + 4 * Γ = 2 * L * (3 + 2 * s) := by rw [hΓ_eq]; ring
  have hs_rad : 0 < (1 - 2 * s) * (3 + 2 * s) := mul_pos (by nlinarith) (by nlinarith)
  set r := Real.sqrt ((1 - 2 * s) * (3 + 2 * s))
  have hr2 : Real.sqrt ((2 * L - 4 * Γ) * (3 * (2 * L) + 4 * Γ)) = 2 * L * r := by
    rw [show (2 * L - 4 * Γ) * (3 * (2 * L) + 4 * Γ) = (2 * L) ^ 2 * ((1 - 2 * s) * (3 + 2 * s)) by
      rw [hW1, show 3 * (2 * L) + 4 * Γ = 6 * L + 4 * Γ by ring, hW2]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hW_inv : HasDerivAt (fun M : ℝ ↦ (2 * L - M)⁻¹ ^ 2) (1 / (4 * L ^ 3)) 0 :=
    (((hasDerivAt_const (0 : ℝ) (2 * L)).fun_sub (hasDerivAt_id' 0)).inv
      (by simpa using (by linarith : (2 * L : ℝ) ≠ 0))).pow 2 |>.congr_deriv
      (by simp; field_simp [hL.ne']; ring)
  have ha : HasDerivAt (fun M : ℝ ↦ 2 * L - M - 4 * Γ) (-1) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (2 * L)).fun_sub (hasDerivAt_id' 0)).sub_const (4 * Γ)
  have hb : HasDerivAt (fun M : ℝ ↦ 3 * (2 * L - M) + 4 * Γ) (-3) 0 := by
    simpa using ((((hasDerivAt_const (0 : ℝ) (2 * L)).fun_sub (hasDerivAt_id' 0)).const_mul
      3).add_const (4 * Γ)).congr_deriv (by ring)
  have hab : HasDerivAt (fun M : ℝ ↦ (2 * L - M - 4 * Γ) * (3 * (2 * L - M) + 4 * Γ))
      (-12 * L + 8 * Γ) 0 := by
    simpa only [sub_zero, mul_zero, add_zero] using (ha.fun_mul hb).congr_deriv (by ring)
  have hsq12 : HasDerivAt
      (fun M : ℝ ↦ Real.sqrt ((2 * L - M - 4 * Γ) * (3 * (2 * L - M) + 4 * Γ)))
      ((-12 * L + 8 * Γ) / (2 * Real.sqrt ((2 * L - 4 * Γ) * (3 * (2 * L) + 4 * Γ)))) 0 := by
    simpa only [sub_zero] using
      hab.sqrt (by simp only [sub_zero]; exact (mul_pos h1 (by linarith)).ne')
  have hpoly8 : HasDerivAt (fun M : ℝ ↦ 8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) (12 * L) 0 :=
    (((hasDerivAt_const (0 : ℝ) (8 * L ^ 2)).fun_add
      ((hasDerivAt_id' 0).const_mul (12 * L))).fun_sub
      ((hasDerivAt_pow 2 0).const_mul 3)).congr_deriv (by norm_num)
  have hlin1 : HasDerivAt (fun M : ℝ ↦ 2 * L - M + 4 * Γ) (-1) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (2 * L)).fun_sub (hasDerivAt_id' 0)).add_const (4 * Γ)
  have ht1 : HasDerivAt (fun M : ℝ ↦ cHat 1 * U2_10 * calD_M L 1 1 M Γ *
      (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) * Real.cos h) ((tildeBGamma1 s * Real.cos h) / L) 0 := by
    rw [show (fun M : ℝ ↦ cHat 1 * U2_10 * calD_M L 1 1 M Γ *
        (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) * Real.cos h) =
        fun M ↦ (cHat 1 * U2_10 * -(3 / 64) * L⁻¹ ^ 2 * Real.cos h) *
          (((2 * L - M)⁻¹ ^ 2 *
              Real.sqrt ((2 * L - M - 4 * Γ) * (3 * (2 * L - M) + 4 * Γ)) *
            (2 * L - M + 4 * Γ)) * (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2)) from funext fun M ↦ by
      rw [show calD_M L 1 1 M Γ = -(3 / 64) * L⁻¹ ^ 2 * (2 * L - M)⁻¹ ^ 2 *
        Real.sqrt ((2 * L - M - 4 * Γ) * (3 * (2 * L - M) + 4 * Γ)) * (2 * L - M + 4 * Γ) from rfl]
      ring]
    refine ((((hW_inv.fun_mul hsq12).fun_mul hlin1).fun_mul hpoly8).const_mul _).congr_deriv ?_
    simp only [sub_zero, mul_zero, add_zero, zero_pow two_ne_zero]
    rw [hr2, cHat_one, tildeBGamma1_def,
      ← show r = Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) from rfl, hΓ_eq]
    field_simp [hL.ne', (Real.sqrt_pos.mpr hs_rad).ne']
    dsimp [r]; rw [Real.sq_sqrt hs_rad.le]; ring
  have ht2 : HasDerivAt (fun M : ℝ ↦ cHat 2 * U2_20 * calD_M L 2 1 M Γ *
      (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) * Real.cos (2 * h))
      ((tildeBGamma2 s * Real.cos (2 * h)) / L) 0 := by
    rw [show (fun M : ℝ ↦ cHat 2 * U2_20 * calD_M L 2 1 M Γ *
        (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2) * Real.cos (2 * h)) =
        fun M ↦ (cHat 2 * U2_20 * (3 / 64 : ℝ) * L⁻¹ ^ 2 * Real.cos (2 * h)) *
          ((2 * L - M)⁻¹ ^ 2 * (2 * L - M - 4 * Γ) * (3 * (2 * L - M) + 4 * Γ) *
            (8 * L ^ 2 + 12 * L * M - 3 * M ^ 2)) from funext fun M ↦ by
      simp only [calD_M]; ring]
    refine ((((hW_inv.fun_mul ha).fun_mul hb).fun_mul hpoly8).const_mul _).congr_deriv ?_
    simp only [sub_zero, mul_zero, add_zero, zero_pow two_ne_zero]
    rw [cHat_two, tildeBGamma2_def, hΓ_eq]; field_simp [hL.ne']; ring
  exact (ht1.add ht2).congr_deriv (by ring)

private lemma calD_M_zero_eval {L Γ : ℝ} (hL : 0 < L) (h1 : 0 < 2 * L - 4 * Γ) :
    let s := Γ / L
    let r := Real.sqrt ((1 - 2 * s) * (3 + 2 * s))
    calD_M L 0 0 0 Γ = -(15 / 32 : ℝ) * (1 - 2 * s) * (3 + 2 * s) / L ∧
      calD_M L 0 2 0 Γ = -(15 / 32 : ℝ) * (1 - 2 * s) * (3 + 2 * s) / L ∧
      calD_M L 1 2 0 Γ = -(15 / 16 : ℝ) * (1 - 2 * s) * r / L ∧
      calD_M L 2 0 0 Γ = (15 / 16 : ℝ) * (3 + 2 * s) ^ 2 / L ∧
      calD_M L 2 2 0 Γ = (15 / 16 : ℝ) * (1 - 2 * s) ^ 2 / L := by
  intro s r
  have hW1 : 2 * L - 4 * Γ = 2 * L * (1 - 2 * s) := by dsimp [s]; field_simp [hL.ne']; ring
  have hW2 : 3 * (2 * L) + 4 * Γ = 2 * L * (3 + 2 * s) := by dsimp [s]; field_simp [hL.ne']; ring
  have h1s : 0 < 1 - 2 * s := by nlinarith
  have hd12 : calD_M L 1 2 0 Γ = -(15 / 16 : ℝ) * (1 - 2 * s) * r / L := by
    have hr1 : Real.sqrt (2 * L - 4 * Γ) = Real.sqrt (2 * L) * Real.sqrt (1 - 2 * s) := by
      rw [hW1, Real.sqrt_mul (by linarith)]
    have hr2 : Real.sqrt (6 * L + 4 * Γ) = Real.sqrt (2 * L) * Real.sqrt (3 + 2 * s) := by
      rw [show 6 * L + 4 * Γ = 3 * (2 * L) + 4 * Γ from by ring, hW2, Real.sqrt_mul (by linarith)]
    dsimp [calD_M]; simp only [sub_zero]
    rw [show 3 * (2 * L) + 4 * Γ = 6 * L + 4 * Γ by ring, hr1, hr2, hW1]
    calc -(15 / 64 : ℝ) * L⁻¹ ^ 2 * (2 * L)⁻¹ ^ 2 * (2 * L * (1 - 2 * s)) *
          (Real.sqrt (2 * L) * Real.sqrt (1 - 2 * s)) *
          (Real.sqrt (2 * L) * Real.sqrt (3 + 2 * s)) * (4 * L)
        = -(15 / 64 : ℝ) * L⁻¹ ^ 2 * (2 * L)⁻¹ ^ 2 * (2 * L * (1 - 2 * s)) *
            (Real.sqrt (2 * L) * Real.sqrt (2 * L)) *
            (Real.sqrt (1 - 2 * s) * Real.sqrt (3 + 2 * s)) * (4 * L) := by ring
      _ = -(15 / 16 : ℝ) * (1 - 2 * s) * r / L := by
          rw [Real.mul_self_sqrt (by linarith), (Real.sqrt_mul h1s.le (3 + 2 * s)).symm]
          field_simp [hL.ne']; ring
  refine ⟨?_, ?_, hd12, ?_, ?_⟩
  all_goals dsimp [calD_M, s]; simp only [sub_zero]; field_simp [hL.ne']; ring

private lemma remU_zero {L Γ h : ℝ} (hL : 0 < L) (h1 : 0 < 2 * L - 4 * Γ) :
    remU L 0 Γ h = (tildeBAlpha1 (Γ / L) * Real.cos h + tildeBAlpha2 (Γ / L) * Real.cos (2 * h) +
      tildeBAlpha3 (Γ / L) * Real.cos (3 * h)) / L := by
  obtain ⟨d00, d02, d12, d20, d22⟩ := calD_M_zero_eval hL h1
  dsimp [remU]; rw [d00, d02, d12, d20, d22, cHat_zero, cHat_one, cHat_two,
    tildeBAlpha1_def, tildeBAlpha2_def, tildeBAlpha3_def, Real.cos_neg]; ring

private lemma remV_zero {L Γ h : ℝ} (hL : 0 < L) (h1 : 0 < 2 * L - 4 * Γ) :
    remV L 0 Γ h = (tildeBBeta1 (Γ / L) * Real.sin h + tildeBAlpha2 (Γ / L) * Real.sin (2 * h) +
      tildeBAlpha3 (Γ / L) * Real.sin (3 * h)) / L := by
  obtain ⟨d00, d02, d12, d20, d22⟩ := calD_M_zero_eval hL h1
  dsimp [remV]; rw [d00, d02, d12, d20, d22, cHat_zero, cHat_one, cHat_two,
    tildeBBeta1_def, tildeBAlpha2_def, tildeBAlpha3_def, Real.sin_neg]; ring

/-- On the invariant circular plane `\Pi = \{\xi = \eta = 0\}`, `calHCPFullField` equals
`(0, 0, \dot\Gamma_{\circ}, \dot h_{\circ})`. -/
theorem calHCPFullField_circ {L Γ h : ℝ} (hL : 0 < L)
    (h1 : 0 < 2 * L - 4 * Γ) (h2 : 0 < 6 * L + 4 * Γ) :
    calHCPFullField L ![0, 0, Γ, h] =
      ![0, 0, calHCPCircDotGamma L Γ h, calHCPCircDotH L Γ h] := by
  have hd := (contDiffAt_calHCPFin4 hL.ne'
    (circ_mem_calHCPAdmissible (h := h) hL h1 h2)).differentiableAt (by simp)
  have hpi (γ : ℝ → Fin 4 → ℝ) {g : ℝ → ℝ} (j : Fin 4) {t v : ℝ} (hγ0 : γ t = ![0, 0, Γ, h])
      (heq : calHCPFin4 L ∘ γ = g) (hgd : HasDerivAt g v t)
      (hγd : HasDerivAt γ (Pi.single j 1) t) :
      fderiv ℝ (calHCPFin4 L) ![0, 0, Γ, h] (Pi.single j 1) = v := by
    have hc := hd.hasFDerivAt; rw [← hγ0] at hc
    have hres := (hc.comp_hasDerivAt t hγd).unique (heq ▸ hgd); rwa [hγ0] at hres
  have h0 := hpi (fun t : ℝ ↦ ![0, t, Γ, h]) 1 (t := 0) (by ext i; fin_cases i <;> rfl)
    (funext fun _ ↦ rfl) (hasDerivAt_calHCP_eta_zero hL.ne' h1 h2)
    (hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> dsimp [Pi.single] <;>
      first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _)
  have h0_xi := hpi (fun t : ℝ ↦ ![t, 0, Γ, h]) 0 (t := 0) (by ext i; fin_cases i <;> rfl)
    (funext fun _ ↦ rfl) (hasDerivAt_calHCP_xi_zero hL.ne' h1 h2)
    (hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> dsimp [Pi.single] <;>
      first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _)
  have hh := hpi (fun t : ℝ ↦ ![0, 0, Γ, t]) 3 (t := h) (by ext i; fin_cases i <;> rfl)
    (funext fun _ ↦ rfl) (hasDerivAt_calHCPCirc_h hL.ne')
    (hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> dsimp [Pi.single] <;>
      first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _)
  have hG := hpi (fun t : ℝ ↦ ![0, 0, t, h]) 2 (t := Γ) (by ext i; fin_cases i <;> rfl)
    (funext fun _ ↦ rfl) (hasDerivAt_calHCPCirc_Gamma hL.ne' (mul_pos (by linarith) (by linarith)))
    (hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> dsimp [Pi.single] <;>
      first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _)
  ext i; fin_cases i <;> simp [calHCPFullField_def, h0, h0_xi, hh, hG]

private lemma hasDerivAt_quad_comp {f : ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x ^ 2 + y ^ 2)) :
    HasDerivAt (fun t ↦ f (t ^ 2 + y ^ 2)) (deriv f (x ^ 2 + y ^ 2) * (2 * x)) x ∧
      HasDerivAt (fun t ↦ f (x ^ 2 + t ^ 2)) (deriv f (x ^ 2 + y ^ 2) * (2 * y)) y := by
  have dMx : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have dMy : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_const y (x ^ 2)).fun_add (hasDerivAt_pow 2 y)
  exact ⟨(hasDerivAt_deriv_iff.mpr hf).comp x dMx, (hasDerivAt_deriv_iff.mpr hf).comp y dMy⟩

private lemma hasDerivAt_rem_xy {L Γ h ξ η : ℝ}
    (hq : 0 < 2 * L - (ξ ^ 2 + η ^ 2) ∧ 0 < 2 * L - (ξ ^ 2 + η ^ 2) - 4 * Γ ∧
      0 < 3 * (2 * L - (ξ ^ 2 + η ^ 2)) + 4 * Γ) :
    let M := ξ ^ 2 + η ^ 2; let u := (ξ ^ 2 - η ^ 2) / 2; let v := ξ * η
    let rem (x y : ℝ) := remM L (x ^ 2 + y ^ 2) Γ h + ((x ^ 2 - y ^ 2) / 2) *
      remU L (x ^ 2 + y ^ 2) Γ h + (x * y) * remV L (x ^ 2 + y ^ 2) Γ h
    HasDerivAt (fun t ↦ rem t η)
      (deriv (fun t ↦ remM L t Γ h) M * (2 * ξ) +
        (ξ * remU L M Γ h + u * (deriv (fun t ↦ remU L t Γ h) M * (2 * ξ))) +
        (η * remV L M Γ h + v * (deriv (fun t ↦ remV L t Γ h) M * (2 * ξ)))) ξ ∧
    HasDerivAt (fun t ↦ rem ξ t)
      (deriv (fun t ↦ remM L t Γ h) M * (2 * η) +
        (-η * remU L M Γ h + u * (deriv (fun t ↦ remU L t Γ h) M * (2 * η))) +
        (ξ * remV L M Γ h + v * (deriv (fun t ↦ remV L t Γ h) M * (2 * η)))) η := by
  intro M u v rem
  have ⟨hm3, hu3, hv3⟩ := contDiffAt_rem_triples (L := L) (q := (M, Γ, h)) hq
  have ht0 : ContDiffAt ℝ ω (fun t : ℝ ↦ (t, Γ, h)) M := by fun_prop
  have hm1 : DifferentiableAt ℝ (fun t : ℝ ↦ remM L t Γ h) M :=
    (hm3.comp (g := fun x : ℝ × ℝ × ℝ ↦ remM L x.1 x.2.1 x.2.2) (f := fun t : ℝ ↦ (t, Γ, h))
      M ht0).differentiableAt (by simp)
  have hu1 : DifferentiableAt ℝ (fun t : ℝ ↦ remU L t Γ h) M :=
    (hu3.comp (g := fun x : ℝ × ℝ × ℝ ↦ remU L x.1 x.2.1 x.2.2) (f := fun t : ℝ ↦ (t, Γ, h))
      M ht0).differentiableAt (by simp)
  have hv1 : DifferentiableAt ℝ (fun t : ℝ ↦ remV L t Γ h) M :=
    (hv3.comp (g := fun x : ℝ × ℝ × ℝ ↦ remV L x.1 x.2.1 x.2.2) (f := fun t : ℝ ↦ (t, Γ, h))
      M ht0).differentiableAt (by simp)
  have ⟨hm2, hm3'⟩ := hasDerivAt_quad_comp (f := fun t ↦ remM L t Γ h) (x := ξ) (y := η) hm1
  have ⟨hu2, hu3'⟩ := hasDerivAt_quad_comp (f := fun t ↦ remU L t Γ h) (x := ξ) (y := η) hu1
  have ⟨hv2, hv3'⟩ := hasDerivAt_quad_comp (f := fun t ↦ remV L t Γ h) (x := ξ) (y := η) hv1
  have dUx : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - η ^ 2) / 2) ξ ξ := by
    simpa using (((hasDerivAt_pow 2 ξ).sub_const (η ^ 2)).div_const 2).congr_deriv (by ring)
  have dUy : HasDerivAt (fun t : ℝ ↦ (ξ ^ 2 - t ^ 2) / 2) (-η) η := by
    simpa using (((hasDerivAt_const η (ξ ^ 2)).fun_sub (hasDerivAt_pow 2 η)).div_const
      2).congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · convert (hm2.fun_add (dUx.fun_mul hu2)).fun_add
      ((((hasDerivAt_id' ξ).mul_const η).congr_deriv (one_mul η)).fun_mul hv2) using 2
  · convert (hm3'.fun_add (dUy.fun_mul hu3')).fun_add
      ((((hasDerivAt_id' η).const_mul ξ).congr_deriv (mul_one ξ)).fun_mul hv3') using 2

private lemma calHCPPoincareField_near_zero {L Γ h : ℝ} (hL : 0 < L) (hΓ : Γ < L / 2)
    (hΓ0 : 0 ≤ Γ) :
    ∃ s ∈ 𝓝 (0, 0), ∀ q ∈ s,
      calHCPPoincareField L Γ h q = calHAVField L Γ q + ((alpha L) ^ 3 * (rho1Model / L ^ 2)) •
        (q.1 * -remV L (q.1 ^ 2 + q.2 ^ 2) Γ h +
          q.2 * (-2 * deriv (fun M ↦ remM L M Γ h) (q.1 ^ 2 + q.2 ^ 2) +
            remU L (q.1 ^ 2 + q.2 ^ 2) Γ h -
            2 * ((q.1 ^ 2 - q.2 ^ 2) / 2) * deriv (fun M ↦ remU L M Γ h) (q.1 ^ 2 + q.2 ^ 2) -
            2 * (q.1 * q.2) * deriv (fun M ↦ remV L M Γ h) (q.1 ^ 2 + q.2 ^ 2)),
         q.1 * (2 * deriv (fun M ↦ remM L M Γ h) (q.1 ^ 2 + q.2 ^ 2) +
            remU L (q.1 ^ 2 + q.2 ^ 2) Γ h +
            2 * ((q.1 ^ 2 - q.2 ^ 2) / 2) * deriv (fun M ↦ remU L M Γ h) (q.1 ^ 2 + q.2 ^ 2) +
            2 * (q.1 * q.2) * deriv (fun M ↦ remV L M Γ h) (q.1 ^ 2 + q.2 ^ 2)) +
          q.2 * remV L (q.1 ^ 2 + q.2 ^ 2) Γ h) := by
  let emb : (ℝ × ℝ) → (Fin 4 → ℝ) := fun q ↦ ![q.1, q.2, Γ, h]
  have hopen : emb ⁻¹' calHCPAdmissible L ∈ 𝓝 (0, 0) :=
    ((isOpen_calHCPAdmissible L).preimage (continuous_pi fun i ↦ by
      fin_cases i <;> dsimp [emb] <;> fun_prop)).mem_nhds
      (circ_mem_calHCPAdmissible hL (by linarith) (by linarith))
  refine ⟨emb ⁻¹' calHCPAdmissible L, hopen, fun q hmem ↦ ?_⟩
  have hd_hcp := (contDiffAt_calHCPFin4 hL.ne' hmem).differentiableAt (by simp)
  rw [Set.mem_preimage, calHCPAdmissible_def] at hmem
  simp only [Set.mem_ofPred_eq, emb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at hmem
  have hy_pos : 0 < yPoincare L q.2 q.1 := by rw [yPoincare_def]; linarith [hmem.1]
  have hp1_pos : 0 < P1 (yPoincare L q.2 q.1) Γ := by
    rw [P1_def, yPoincare_def]; exact mul_pos (by linarith [hmem.2.1]) (by linarith [hmem.2.2])
  obtain ⟨hr_xi, hr_eta⟩ := hasDerivAt_rem_xy (L := L) (h := h) hmem
  have hx_curve : HasDerivAt (fun t : ℝ ↦ ![t, q.2, Γ, h]) (Pi.single 0 1) q.1 :=
    hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> dsimp [Pi.single] <;>
      first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
  have hy_curve : HasDerivAt (fun t : ℝ ↦ ![q.1, t, Γ, h]) (Pi.single 1 1) q.2 :=
    hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> dsimp [Pi.single] <;>
      first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _
  have hx_full := (hd_hcp.hasFDerivAt.comp_hasDerivAt q.1 hx_curve).unique (by
    rw [Function.comp_def, show (fun t : ℝ ↦ calHCPFin4 L ![t, q.2, Γ, h]) =
        fun t ↦ calHAV L q.2 Γ t + (alpha L) ^ 3 * (rho1Model / L ^ 2) *
          (remM L (t ^ 2 + q.2 ^ 2) Γ h + ((t ^ 2 - q.2 ^ 2) / 2) * remU L (t ^ 2 + q.2 ^ 2) Γ h +
            (t * q.2) * remV L (t ^ 2 + q.2 ^ 2) Γ h) from
        funext fun t ↦ calHCPFin4_eq_hav_add_rem L ![t, q.2, Γ, h]]
    exact (hasDerivAt_calHAV_xi hL.ne' hy_pos hp1_pos).fun_add
      (hr_xi.const_mul ((alpha L) ^ 3 * (rho1Model / L ^ 2))))
  have hy_full := (hd_hcp.hasFDerivAt.comp_hasDerivAt q.2 hy_curve).unique (by
    rw [Function.comp_def, show (fun t : ℝ ↦ calHCPFin4 L ![q.1, t, Γ, h]) =
        fun t ↦ calHAV L t Γ q.1 + (alpha L) ^ 3 * (rho1Model / L ^ 2) *
          (remM L (q.1 ^ 2 + t ^ 2) Γ h + ((q.1 ^ 2 - t ^ 2) / 2) * remU L (q.1 ^ 2 + t ^ 2) Γ h +
            (q.1 * t) * remV L (q.1 ^ 2 + t ^ 2) Γ h) from
        funext fun t ↦ calHCPFin4_eq_hav_add_rem L ![q.1, t, Γ, h]]
    exact (hasDerivAt_calHAV_eta hL.ne' hy_pos hp1_pos).fun_add
      (hr_eta.const_mul ((alpha L) ^ 3 * (rho1Model / L ^ 2))))
  rw [calHCPPoincareField_def, calHCPFullField_def, calHAVField_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx_full hy_full ⊢
  rw [hx_full, hy_full]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, neg_add, neg_neg, Prod.mk.injEq]
  refine ⟨congrArg (calHAVFieldXi L q.2 Γ q.1 + ·) ?_,
    congrArg (calHAVFieldEta L q.2 Γ q.1 + ·)
      (congrArg ((alpha L ^ 3 * (rho1Model / L ^ 2)) * ·) ?_)⟩
  all_goals
    generalize remU L (q.1 ^ 2 + q.2 ^ 2) Γ h = U0
    generalize remV L (q.1 ^ 2 + q.2 ^ 2) Γ h = V0
    generalize deriv (fun t : ℝ ↦ remM L t Γ h) (q.1 ^ 2 + q.2 ^ 2) = dF
    generalize deriv (fun t : ℝ ↦ remU L t Γ h) (q.1 ^ 2 + q.2 ^ 2) = dU
    generalize deriv (fun t : ℝ ↦ remV L t Γ h) (q.1 ^ 2 + q.2 ^ 2) = dV
    ring

private lemma differentiableAt_quad_and_deriv {f : ℝ → ℝ} (hf : ContDiffAt ℝ ω f 0) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f (q.1 ^ 2 + q.2 ^ 2)) (0, 0) ∧
      DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ deriv f (q.1 ^ 2 + q.2 ^ 2)) (0, 0) := by
  have hM : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) (0, 0) := by fun_prop
  have hf0 : DifferentiableAt ℝ f ((0, 0).1 ^ 2 + (0, 0).2 ^ 2) := by
    simpa using hf.differentiableAt (by simp)
  have hdf0 : DifferentiableAt ℝ (deriv f) ((0, 0).1 ^ 2 + (0, 0).2 ^ 2) := by
    simpa using (hf.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
  exact ⟨hf0.comp (g := f) (0, 0) hM, hdf0.comp (g := deriv f) (0, 0) hM⟩

/-- Exact linearization of the Poincaré `(\xi, \eta)`-field `calHCPPoincareField` at `(0, 0)` in
terms of `originJac` and `tildeBHat`. -/
theorem hasFDerivAt_calHCP_xi_eta {L Γ h : ℝ} (hL : 0 < L)
    (hΓ0 : 0 ≤ Γ) (hΓ : Γ < L / 2) :
    HasFDerivAt (calHCPPoincareField L Γ h)
      (ODE.prodMatrixCLM
        (originJac L Γ + ((alpha L) ^ 3 * rho1Model / L ^ 3) • tildeBHat (Γ / L) h))
      (0, 0) := by
  have h1 : 0 < 2 * L - 4 * Γ := by linarith
  have h2 : 0 < 6 * L + 4 * Γ := by linarith
  have ⟨hm3, hu3, hv3⟩ := contDiffAt_rem_triples (L := L) (q := (0, Γ, h))
    ⟨by linarith, by linarith, by linarith⟩
  have ht0 : ContDiffAt ℝ ω (fun t : ℝ ↦ (t, Γ, h)) 0 := by fun_prop
  have hm1 : ContDiffAt ℝ ω (fun t : ℝ ↦ remM L t Γ h) 0 :=
    hm3.comp (g := fun x : ℝ × ℝ × ℝ ↦ remM L x.1 x.2.1 x.2.2) (f := fun t : ℝ ↦ (t, Γ, h)) 0 ht0
  have hu1 : ContDiffAt ℝ ω (fun t : ℝ ↦ remU L t Γ h) 0 :=
    hu3.comp (g := fun x : ℝ × ℝ × ℝ ↦ remU L x.1 x.2.1 x.2.2) (f := fun t : ℝ ↦ (t, Γ, h)) 0 ht0
  have hv1 : ContDiffAt ℝ ω (fun t : ℝ ↦ remV L t Γ h) 0 :=
    hv3.comp (g := fun x : ℝ × ℝ × ℝ ↦ remV L x.1 x.2.1 x.2.2) (f := fun t : ℝ ↦ (t, Γ, h)) 0 ht0
  have ⟨_, hdF_c⟩ := differentiableAt_quad_and_deriv hm1
  have ⟨hu_c, hdU_c⟩ := differentiableAt_quad_and_deriv hu1
  have ⟨hd_D, hdV_c⟩ := differentiableAt_quad_and_deriv hv1
  have hd_BC (c : ℝ) : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦
      c * deriv (fun t ↦ remM L t Γ h) (q.1 ^ 2 + q.2 ^ 2) + remU L (q.1 ^ 2 + q.2 ^ 2) Γ h +
        c * ((q.1 ^ 2 - q.2 ^ 2) / 2) * deriv (fun t ↦ remU L t Γ h) (q.1 ^ 2 + q.2 ^ 2) +
        c * (q.1 * q.2) * deriv (fun t ↦ remV L t Γ h) (q.1 ^ 2 + q.2 ^ 2)) (0, 0) :=
    (((hdF_c.const_mul c).add hu_c).add
      ((by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ c * ((q.1 ^ 2 - q.2 ^ 2) / 2))
        (0, 0)).mul hdU_c)).add
      ((by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ c * (q.1 * q.2)) (0, 0)).mul hdV_c)
  have hd_B : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦
      -2 * deriv (fun t ↦ remM L t Γ h) (q.1 ^ 2 + q.2 ^ 2) + remU L (q.1 ^ 2 + q.2 ^ 2) Γ h -
        2 * ((q.1 ^ 2 - q.2 ^ 2) / 2) * deriv (fun t ↦ remU L t Γ h) (q.1 ^ 2 + q.2 ^ 2) -
        2 * (q.1 * q.2) * deriv (fun t ↦ remV L t Γ h) (q.1 ^ 2 + q.2 ^ 2)) (0, 0) := by
    convert hd_BC (-2) using 2; ring
  have hprod_rule {A B : (ℝ × ℝ) → ℝ} (hA : DifferentiableAt ℝ A (0, 0))
      (hB : DifferentiableAt ℝ B (0, 0)) :
      HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * A q + q.2 * B q)
        (A (0, 0) • ContinuousLinearMap.fst ℝ ℝ ℝ + B (0, 0) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (0, 0) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hA.hasFDerivAt).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.mul hB.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp)
  have htot := (hasFDerivAt_calHAVField_zero hL hΓ0 hΓ).1.add
    (((hprod_rule hd_D.fun_neg hd_B).prodMk (hprod_rule (hd_BC 2) hd_D)).const_smul
      ((alpha L) ^ 3 * (rho1Model / L ^ 2)))
  obtain ⟨s, hs_nhds, hseq⟩ := calHCPPoincareField_near_zero hL hΓ hΓ0
  refine (htot.congr_of_eventuallyEq (Filter.eventually_of_mem hs_nhds hseq)).congr_fderiv
    (ContinuousLinearMap.ext fun q ↦ ?_)
  have hm0 := (hasDerivAt_remM_zero (h := h) hL h1 h2).deriv
  have hu0 := remU_zero (h := h) hL h1; have hv0 := remV_zero (h := h) hL h1
  simp only [add_apply, smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ODE.prodMatrixCLM_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, zero_pow two_ne_zero, add_zero, sub_self, mul_zero, zero_div, hm0, hu0, hv0]
  ext <;> (simp [tildeBHat_apply]; ring)

/-- Tracelessness of the circular `(\Gamma, h)` Jacobian `circJac L \Gamma h` by Clairaut
symmetry. -/
theorem circJac_trace_zero {L Γ h : ℝ} (hL : 0 < L)
    (h1 : 0 < 2 * L - 4 * Γ) (h2 : 0 < 6 * L + 4 * Γ) :
    (circJac L Γ h).trace = 0 := by
  let g : ℝ × ℝ → ℝ := fun q ↦
    rho0 / (16 * L ^ 8) * (L ^ 2 - 12 * L * q.1 - 12 * q.1 ^ 2) +
      (alpha L) ^ 3 * (rho1Model / L ^ 4) *
        (U2_00 / 32 * (L ^ 2 - 12 * L * q.1 - 12 * q.1 ^ 2) -
          U2_10 / 8 * (L + 2 * q.1) * Real.sqrt ((L - 2 * q.1) * (3 * L + 2 * q.1)) *
            Real.cos q.2 -
          U2_20 / 32 * (L - 2 * q.1) * (3 * L + 2 * q.1) * Real.cos (2 * q.2))
  let Ω : Set (ℝ × ℝ) := {q | 0 < (L - 2 * q.1) * (3 * L + 2 * q.1)}
  have hg_cd_on : ∀ q ∈ Ω, ContDiffAt ℝ ω g q := fun q hq ↦ by
    have hsq : ContDiffAt ℝ ω (fun x : ℝ × ℝ ↦ Real.sqrt ((L - 2 * x.1) * (3 * L + 2 * x.1))) q :=
      (by fun_prop : ContDiffAt ℝ ω (fun x : ℝ × ℝ ↦ (L - 2 * x.1) * (3 * L + 2 * x.1)) q).sqrt
        hq.ne'
    dsimp [g]
    exact (by fun_prop : ContDiffAt ℝ ω (fun x : ℝ × ℝ ↦
      rho0 / (16 * L ^ 8) * (L ^ 2 - 12 * L * x.1 - 12 * x.1 ^ 2)) q).add
      (contDiffAt_const.mul ((((by fun_prop : ContDiffAt ℝ ω (fun x : ℝ × ℝ ↦
        U2_00 / 32 * (L ^ 2 - 12 * L * x.1 - 12 * x.1 ^ 2)) q).sub
        (((by fun_prop : ContDiffAt ℝ ω (fun x : ℝ × ℝ ↦ U2_10 / 8 * (L + 2 * x.1)) q).mul
          hsq).mul (by fun_prop))).sub (by fun_prop))))
  have heq : ∀ q ∈ Ω, (calHCPCircDotGamma L q.1 q.2, calHCPCircDotH L q.1 q.2) =
      (-(fderiv ℝ g q (0, 1)), fderiv ℝ g q (1, 0)) := fun q hq ↦ by
    have hq_cd := (hg_cd_on q hq).differentiableAt (by simp)
    have hd1 := hq_cd.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
    have hd2 := hq_cd.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
    rw [show (g ∘ fun x ↦ (x, q.2)) = fun a ↦ calHCPCirc L a q.2 from
      funext fun a ↦ (calHCPCirc_eq hL.ne').symm] at hd1
    rw [show (g ∘ fun x ↦ (q.1, x)) = fun b ↦ calHCPCirc L q.1 b from
      funext fun b ↦ (calHCPCirc_eq hL.ne').symm] at hd2
    ext
    · linarith [hd2.unique (hasDerivAt_calHCPCirc_h hL.ne')]
    · exact (hd1.unique (hasDerivAt_calHCPCirc_Gamma hL.ne' hq)).symm
  have hmem : (Γ, h) ∈ Ω :=
    mul_pos (show 0 < L - 2 * Γ by linarith) (show 0 < 3 * L + 2 * Γ by linarith)
  have hg_cd := hg_cd_on (Γ, h) hmem
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) (Γ, h) :=
    (hg_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hev : (fun q : ℝ × ℝ ↦ (calHCPCircDotGamma L q.1 q.2, calHCPCircDotH L q.1 q.2)) =ᶠ[𝓝 (Γ, h)]
      fun q ↦ (-(fderiv ℝ g q (0, 1)), fderiv ℝ g q (1, 0)) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const (by fun_prop : Continuous fun x : ℝ × ℝ ↦
      (L - 2 * x.1) * (3 * L + 2 * x.1))).mem_nhds hmem) heq
  have hfd_eq := ((((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp (Γ, h)
      hdf.hasFDerivAt).neg).prodMk ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp
      (Γ, h) hdf.hasFDerivAt)).congr_of_eventuallyEq hev |>.fderiv
  have hsymm := (hg_cd.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  rw [Matrix.trace_fin_two, circJac_def]
  simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, hfd_eq, ContinuousLinearMap.prod_apply,
    neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  linarith

/-- Full 4D block-diagonal Jacobian of `calHCPFullField L` along the invariant circular manifold
`\Pi = \{\xi = \eta = 0\}`. -/
theorem hasFDerivAt_calHCPFullField_circ {L Γ h : ℝ} (hL : 0 < L)
    (hΓ0 : 0 ≤ Γ) (hΓ : Γ < L / 2) :
    HasFDerivAt (calHCPFullField L)
      (blockDiagMat
        (originJac L Γ + ((alpha L) ^ 3 * rho1Model / L ^ 3) • tildeBHat (Γ / L) h)
        (circJac L Γ h)).mulVecLin.toContinuousLinearMap
      ![0, 0, Γ, h] := by
  have h1 : 0 < 2 * L - 4 * Γ := by linarith
  have h2 : 0 < 6 * L + 4 * Γ := by linarith
  set p0 : Fin 4 → ℝ := ![0, 0, Γ, h]
  have hcd0 : ContDiffAt ℝ ω (calHCPFin4 L) p0 :=
    contDiffAt_calHCPFin4 hL.ne' (circ_mem_calHCPAdmissible hL h1 h2)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ (calHCPFin4 L)) p0 :=
    (hcd0.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  set H2 := fderiv ℝ (fderiv ℝ (calHCPFin4 L)) p0
  let ev (k : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).comp H2
  let D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi ![-ev 1, ev 0, -ev 3, ev 2]
  have hF_fd : HasFDerivAt (calHCPFullField L) D p0 := by
    rw [show calHCPFullField L = fun p ↦ ![-(fderiv ℝ (calHCPFin4 L) p (Pi.single 1 1)),
        fderiv ℝ (calHCPFin4 L) p (Pi.single 0 1), -(fderiv ℝ (calHCPFin4 L) p (Pi.single 3 1)),
        fderiv ℝ (calHCPFin4 L) p (Pi.single 2 1)] from funext (calHCPFullField_def L)]
    have hev_fd (k : Fin 4) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).hasFDerivAt.comp p0 hdf_diff.hasFDerivAt
    refine hasFDerivAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact (hev_fd 1).neg
    · exact hev_fd 0
    · exact (hev_fd 3).neg
    · exact hev_fd 2
  have hsymm : ∀ u v, H2 u v = H2 v u := (hcd0.isSymmSndFDerivAt (by simp)).eq
  let L01 : (ℝ × ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pi.single 1 1)
  let L23 : (ℝ × ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single 2 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Pi.single 3 1)
  let P01 : (Fin 4 → ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).prod (ContinuousLinearMap.proj 1)
  let P23 : (Fin 4 → ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2).prod (ContinuousLinearMap.proj 3)
  let emb01 : (ℝ × ℝ) → (Fin 4 → ℝ) := fun q ↦ ![q.1, q.2, Γ, h]
  let emb23 : (ℝ × ℝ) → (Fin 4 → ℝ) := fun q ↦ ![0, 0, q.1, q.2]
  have hemb01 : HasFDerivAt emb01 L01 (0, 0) := by
    rw [show emb01 = fun q ↦ L01 q + p0 from funext fun q ↦ by
      ext i; fin_cases i <;> simp [emb01, L01, p0]]
    exact L01.hasFDerivAt.add_const p0
  have hemb23 : HasFDerivAt emb23 L23 (Γ, h) := by
    rw [show emb23 = fun q ↦ L23 q from funext fun q ↦ by ext i; fin_cases i <;> simp [emb23, L23]]
    exact L23.hasFDerivAt
  set A := originJac L Γ + ((alpha L) ^ 3 * rho1Model / L ^ 3) • tildeBHat (Γ / L) h
  set B := circJac L Γ h; set M := blockDiagMat A B
  have h11 : P01.comp (D.comp L01) = ODE.prodMatrixCLM A := by
    have hc : (P01 ∘ calHCPFullField L ∘ emb01) = calHCPPoincareField L Γ h := by
      funext q; simp [P01, emb01, calHCPPoincareField_def]
    exact (P01.hasFDerivAt.comp (0, 0) (hF_fd.comp (0, 0) hemb01)).unique
      (hc ▸ hasFDerivAt_calHCP_xi_eta hL hΓ0 hΓ)
  have hΩ : {q : ℝ × ℝ | 0 < 2 * L - 4 * q.1 ∧ 0 < 6 * L + 4 * q.1} ∈ 𝓝 (Γ, h) :=
    ((isOpen_lt continuous_const (by fun_prop : Continuous fun q : ℝ × ℝ ↦ 2 * L - 4 * q.1)).inter
      (isOpen_lt continuous_const
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦ 6 * L + 4 * q.1))).mem_nhds ⟨h1, h2⟩
  have hev_circ : ∀ᶠ q in 𝓝 (Γ, h), calHCPFullField L (emb23 q) =
      ![0, 0, calHCPCircDotGamma L q.1 q.2, calHCPCircDotH L q.1 q.2] := by
    filter_upwards [hΩ] with q ⟨hq1, hq2⟩; exact calHCPFullField_circ hL hq1 hq2
  have h12 : P01.comp (D.comp L23) = 0 := by
    have h0 : (P01 ∘ calHCPFullField L ∘ emb23) =ᶠ[𝓝 (Γ, h)] fun _ ↦ (0, 0) := by
      filter_upwards [hev_circ] with q hq; simp [P01, hq]
    exact ((P01.hasFDerivAt.comp (Γ, h) (hF_fd.comp (Γ, h) hemb23)).congr_of_eventuallyEq
      h0.symm).unique (hasFDerivAt_const (0, 0) (Γ, h))
  have h22 : P23.comp (D.comp L23) =
      fderiv ℝ (fun q : ℝ × ℝ ↦ (calHCPCircDotGamma L q.1 q.2, calHCPCircDotH L q.1 q.2))
        (Γ, h) := by
    have heq : (P23 ∘ calHCPFullField L ∘ emb23) =ᶠ[𝓝 (Γ, h)]
        fun q : ℝ × ℝ ↦ (calHCPCircDotGamma L q.1 q.2, calHCPCircDotH L q.1 q.2) := by
      filter_upwards [hev_circ] with q hq; simp [P23, hq]
    exact ((P23.hasFDerivAt.comp (Γ, h) (hF_fd.comp (Γ, h) hemb23)).congr_of_eventuallyEq
      heq.symm).fderiv.symm
  have hL01_0 : L01 (1, 0) = Pi.single 0 1 := by ext i; fin_cases i <;> simp [L01]
  have hL01_1 : L01 (0, 1) = Pi.single 1 1 := by ext i; fin_cases i <;> simp [L01]
  have hL23_0 : L23 (1, 0) = Pi.single 2 1 := by ext i; fin_cases i <;> simp [L23]
  have hL23_1 : L23 (0, 1) = Pi.single 3 1 := by ext i; fin_cases i <;> simp [L23]
  have hbasis : ∀ i j : Fin 4, D (Pi.single j 1) i = M i j := by
    have h01 := fun q ↦ DFunLike.congr_fun h11 q
    have h02 := fun q ↦ DFunLike.congr_fun h12 q
    have h22' := fun q ↦ DFunLike.congr_fun h22 q
    have h10_2 : H2 (Pi.single 2 1) (Pi.single 1 1) = 0 := by
      simpa [P01, hL23_0, D, ev] using congrArg Prod.fst (h02 (1, 0))
    have h10_3 : H2 (Pi.single 3 1) (Pi.single 1 1) = 0 := by
      simpa [P01, hL23_1, D, ev] using congrArg Prod.fst (h02 (0, 1))
    have h10_02 : H2 (Pi.single 2 1) (Pi.single 0 1) = 0 := by
      simpa [P01, hL23_0, D, ev] using congrArg Prod.snd (h02 (1, 0))
    have h10_03 : H2 (Pi.single 3 1) (Pi.single 0 1) = 0 := by
      simpa [P01, hL23_1, D, ev] using congrArg Prod.snd (h02 (0, 1))
    intro i j; fin_cases i <;> fin_cases j
    · simpa [P01, hL01_0, M, blockDiagMat_apply, ODE.prodMatrixCLM_apply] using
        congrArg Prod.fst (h01 (1, 0))
    · simpa [P01, hL01_1, M, blockDiagMat_apply, ODE.prodMatrixCLM_apply] using
        congrArg Prod.fst (h01 (0, 1))
    · simpa [P01, hL23_0, M, blockDiagMat_apply] using congrArg Prod.fst (h02 (1, 0))
    · simpa [P01, hL23_1, M, blockDiagMat_apply] using congrArg Prod.fst (h02 (0, 1))
    · simpa [P01, hL01_0, M, blockDiagMat_apply, ODE.prodMatrixCLM_apply] using
        congrArg Prod.snd (h01 (1, 0))
    · simpa [P01, hL01_1, M, blockDiagMat_apply, ODE.prodMatrixCLM_apply] using
        congrArg Prod.snd (h01 (0, 1))
    · simpa [P01, hL23_0, M, blockDiagMat_apply] using congrArg Prod.snd (h02 (1, 0))
    · simpa [P01, hL23_1, M, blockDiagMat_apply] using congrArg Prod.snd (h02 (0, 1))
    · simp [D, ev, M, blockDiagMat_apply, hsymm (Pi.single 0 1) (Pi.single 3 1), h10_03]
    · simp [D, ev, M, blockDiagMat_apply, hsymm (Pi.single 1 1) (Pi.single 3 1), h10_3]
    · simpa [P23, hL23_0, M, blockDiagMat_apply, B, circJac_def] using
        congrArg Prod.fst (h22' (1, 0))
    · simpa [P23, hL23_1, M, blockDiagMat_apply, B, circJac_def] using
        congrArg Prod.fst (h22' (0, 1))
    · simp [D, ev, M, blockDiagMat_apply, hsymm (Pi.single 0 1) (Pi.single 2 1), h10_02]
    · simp [D, ev, M, blockDiagMat_apply, hsymm (Pi.single 1 1) (Pi.single 2 1), h10_2]
    · simpa [P23, hL23_0, M, blockDiagMat_apply, B, circJac_def] using
        congrArg Prod.snd (h22' (1, 0))
    · simpa [P23, hL23_1, M, blockDiagMat_apply, B, circJac_def] using
        congrArg Prod.snd (h22' (0, 1))
  refine hF_fd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [show v = ∑ j : Fin 4, v j • Pi.single j (1 : ℝ) from by
    ext i; simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hbasis i j]

end Papers.arxiv_2405_14593

end
