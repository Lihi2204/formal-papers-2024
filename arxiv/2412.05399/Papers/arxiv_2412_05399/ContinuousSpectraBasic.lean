module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_05399.LaplaceSpectralODE

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Continuous Spectra for Hyperbolic Systems: Case 1 and Case 3 (Diagonal Coupling)

Formalization of the analytic continuous spectra for Case 1 (constant coefficients, diagonal
coupling) and Case 3 (variable coefficients, diagonal coupling), together with Robin boundary decay
and the exact `0 < a + d` positivity criterion, from Sections 4.1 and 4.3 of Brittany A. Erickson,
`arXiv:2412.05399v3`.

## Main declarations

- Case 1 (Section 4.1):
  `Papers.«arxiv-2412.05399».case1Eig1`, `Papers.«arxiv-2412.05399».case1Eig2`,
  `Papers.«arxiv-2412.05399».case1Sol`, `Papers.«arxiv-2412.05399».case1BCMatrix`,
  `Papers.«arxiv-2412.05399».case1BCMatrix_det_eq`, `Papers.«arxiv-2412.05399».case1Eigenvalue`,
  `Papers.«arxiv-2412.05399».isContinuousEigenmode_case1_iff`,
  `Papers.«arxiv-2412.05399».not_isContinuousEigenmode_case1_of_mul_eq_zero`,
  `Papers.«arxiv-2412.05399».re_case1Eigenvalue`,
  `Papers.«arxiv-2412.05399».re_case1Eigenvalue_refl_pos_iff`,
  `Papers.«arxiv-2412.05399».re_case1Eigenvalue_neg_of_robin_damping`,
  `Papers.«arxiv-2412.05399».robin_decay_case1_witness`,
  `Papers.«arxiv-2412.05399».not_re_case1Eigenvalue_pos_of_pos_left`.
- Case 3 (Section 4.3):
  `Papers.«arxiv-2412.05399».coeffTravelIntegral`,
  `Papers.«arxiv-2412.05399».travelTimeIntegral`, `Papers.«arxiv-2412.05399».case3Sol`,
  `Papers.«arxiv-2412.05399».case3BCMatrix`, `Papers.«arxiv-2412.05399».case3BCMatrix_det_eq`,
  `Papers.«arxiv-2412.05399».case3Eigenvalue`,
  `Papers.«arxiv-2412.05399».isContinuousEigenmode_case3_iff`,
  `Papers.«arxiv-2412.05399».not_isContinuousEigenmode_case3_of_mul_eq_zero`,
  `Papers.«arxiv-2412.05399».re_case3Eigenvalue`,
  `Papers.«arxiv-2412.05399».case3Eigenvalue_const_eq_case1`.

## Source correspondence

- `main.tex` (`arXiv:2412.05399v3`):
  - Section 4.1 (Case 1): `case1Eig1`, `case1Eig2`, `\eqref{eqn: sol}` (`case1Sol`),
    `case1BCMatrix`, `\eqref{eqn: cond}` (`case1BCMatrix_det_eq`), `\eqref{eqn: s_n}`
    (`case1Eigenvalue`, using `Complex.log ((R₀ * R_L : ℝ) : ℂ)` for negative `R₀ * R_L`),
    `isContinuousEigenmode_case1_iff`, `not_isContinuousEigenmode_case1_of_mul_eq_zero`,
    `re_case1Eigenvalue_refl_pos_iff`, `re_case1Eigenvalue_neg_of_robin_damping`, and
    `not_re_case1Eigenvalue_pos_of_pos_left` (showing `a > 0 ∨ d > 0` alone does not suffice).
  - Section 4.3 (Case 3): `coeffTravelIntegral`, `travelTimeIntegral`, `case3Sol`,
    `case3BCMatrix`, `case3BCMatrix_det_eq`, `case3Eigenvalue`, `isContinuousEigenmode_case3_iff`
    (under `0 < cBar x` and continuity of `a, d, cBar` on `[0, L]`),
    `case3Eigenvalue_const_eq_case1`.
-/

public section

namespace Papers.arxiv_2412_05399

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Case 1: Constant Coefficients and Diagonal Coupling -/

section Case1

/-- First eigenvalue `λ₁(s) = -(a - s) / cBar` of `M(x, s)` in Case 1. -/
noncomputable def case1Eig1 (a cBar : ℝ) (s : ℂ) : ℂ :=
  -((a : ℂ) - s) / (cBar : ℂ)

/-- Definitional unfolding of `case1Eig1`. -/
theorem case1Eig1_def (a cBar : ℝ) (s : ℂ) :
    case1Eig1 a cBar s = -((a : ℂ) - s) / (cBar : ℂ) := by rfl

/-- Second eigenvalue `λ₂(s) = (d - s) / cBar` of `M(x, s)` in Case 1. -/
noncomputable def case1Eig2 (d cBar : ℝ) (s : ℂ) : ℂ :=
  ((d : ℂ) - s) / (cBar : ℂ)

/-- Definitional unfolding of `case1Eig2`. -/
theorem case1Eig2_def (d cBar : ℝ) (s : ℂ) :
    case1Eig2 d cBar s = ((d : ℂ) - s) / (cBar : ℂ) := by rfl

/-- In Case 1 (`b = c = 0`, constant `a, d, cBar`), `charSystemMatrix` is diagonal with entries
`case1Eig1 a cBar s` and `case1Eig2 d cBar s`. -/
theorem charSystemMatrix_case1_eq_diagonal (a d cBar : ℝ) (x : ℝ) (s : ℂ) :
    charSystemMatrix (fun _ ↦ a) 0 0 (fun _ ↦ d) (fun _ ↦ cBar) x s =
      Matrix.diagonal ![case1Eig1 a cBar s, case1Eig2 d cBar s] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [case1Eig1_def, case1Eig2_def]

/-- General solution `\eqref{eqn: sol}` for Case 1 with constants `C₁, C₂`. -/
noncomputable def case1Sol (a d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![C₁ * Complex.exp (case1Eig1 a cBar s * x), C₂ * Complex.exp (case1Eig2 d cBar s * x)]

/-- Definitional unfolding of `case1Sol`. -/
theorem case1Sol_def (a d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case1Sol a d cBar s C₁ C₂ x =
      ![C₁ * Complex.exp (case1Eig1 a cBar s * x),
        C₂ * Complex.exp (case1Eig2 d cBar s * x)] := by rfl

/-- Coordinate evaluation of `case1Sol` at index `0`. -/
@[simp] theorem case1Sol_apply_zero (a d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case1Sol a d cBar s C₁ C₂ x 0 = C₁ * Complex.exp (case1Eig1 a cBar s * x) := by rfl

/-- Coordinate evaluation of `case1Sol` at index `1`. -/
@[simp] theorem case1Sol_apply_one (a d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case1Sol a d cBar s C₁ C₂ x 1 = C₂ * Complex.exp (case1Eig2 d cBar s * x) := by rfl

/-- Initial value of `case1Sol` at `x = 0`. -/
@[simp] theorem case1Sol_zero (a d cBar : ℝ) (s C₁ C₂ : ℂ) :
    case1Sol a d cBar s C₁ C₂ 0 = ![C₁, C₂] := by
  ext i
  fin_cases i <;> simp

/-- `case1Sol` satisfies the Case 1 spatial ODE everywhere on `ℝ`. -/
theorem hasDerivAt_case1Sol (a d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    HasDerivAt (case1Sol a d cBar s C₁ C₂)
      (charSystemMatrix (fun _ ↦ a) 0 0 (fun _ ↦ d) (fun _ ↦ cBar) x s *ᵥ
        case1Sol a d cBar s C₁ C₂ x) x := by
  rw [charSystemMatrix_case1_eq_diagonal, hasDerivAt_pi]
  intro i
  fin_cases i
  · have hlin : HasDerivAt (fun y : ℝ ↦ case1Eig1 a cBar s * y) (case1Eig1 a cBar s) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (case1Eig1 a cBar s)
    simpa [case1Sol_def, Matrix.mulVec_diagonal] using
      (hlin.cexp.const_mul C₁).congr_deriv (by ring)
  · have hlin : HasDerivAt (fun y : ℝ ↦ case1Eig2 d cBar s * y) (case1Eig2 d cBar s) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (case1Eig2 d cBar s)
    simpa [case1Sol_def, Matrix.mulVec_diagonal] using
      (hlin.cexp.const_mul C₂).congr_deriv (by ring)

/-- The `2 × 2` boundary-condition matrix `A(s)` for Case 1 (line 234 of `main.tex`). -/
noncomputable def case1BCMatrix (a d cBar L R₀ R_L : ℝ) (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-(R₀ : ℂ), 1],
    ![Complex.exp (-((a : ℂ) - s) * L / cBar),
      -(R_L : ℂ) * Complex.exp (((d : ℂ) - s) * L / cBar)]]

/-- Definitional unfolding of `case1BCMatrix`. -/
theorem case1BCMatrix_def (a d cBar L R₀ R_L : ℝ) (s : ℂ) :
    case1BCMatrix a d cBar L R₀ R_L s =
      Matrix.of ![![-(R₀ : ℂ), 1],
        ![Complex.exp (-((a : ℂ) - s) * L / cBar),
          -(R_L : ℂ) * Complex.exp (((d : ℂ) - s) * L / cBar)]] := by rfl

/-- Determinant formula `\eqref{eqn: cond}` for `case1BCMatrix`. -/
theorem case1BCMatrix_det_eq (a d cBar L R₀ R_L : ℝ) (s : ℂ) :
    (case1BCMatrix a d cBar L R₀ R_L s).det =
      (R₀ : ℂ) * (R_L : ℂ) * Complex.exp ((L : ℂ) * case1Eig2 d cBar s) -
        Complex.exp ((L : ℂ) * case1Eig1 a cBar s) := by
  simp only [case1BCMatrix_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, case1Eig1_def, case1Eig2_def]
  have h1 : (L : ℂ) * (-((a : ℂ) - s) / (cBar : ℂ)) = -((a : ℂ) - s) * L / cBar := by ring
  have h2 : (L : ℂ) * (((d : ℂ) - s) / (cBar : ℂ)) = ((d : ℂ) - s) * L / cBar := by ring
  rw [h1, h2]
  ring

/-- Analytic continuous spectrum eigenvalues `\eqref{eqn: s_n}` in Case 1. -/
noncomputable def case1Eigenvalue (a d cBar L R₀ R_L : ℝ) (n : ℤ) : ℂ :=
  (((a + d : ℝ) : ℂ) * L + cBar * Complex.log ((R₀ * R_L : ℝ) : ℂ) +
    2 * cBar * Real.pi * Complex.I * n) / (2 * (L : ℂ))

/-- Definitional unfolding of `case1Eigenvalue`. -/
theorem case1Eigenvalue_def (a d cBar L R₀ R_L : ℝ) (n : ℤ) :
    case1Eigenvalue a d cBar L R₀ R_L n =
      (((a + d : ℝ) : ℂ) * L + cBar * Complex.log ((R₀ * R_L : ℝ) : ℂ) +
        2 * cBar * Real.pi * Complex.I * n) / (2 * (L : ℂ)) := by rfl

/-- Determinant vanishing for `case1BCMatrix` characterizes the Case 1 spectrum
`case1Eigenvalue`. -/
theorem case1BCMatrix_det_eq_zero_iff (a d cBar L R₀ R_L : ℝ) (hL : 0 < L)
    (hcBar : cBar ≠ 0) (s : ℂ) :
    (case1BCMatrix a d cBar L R₀ R_L s).det = 0 ↔
      R₀ * R_L ≠ 0 ∧ ∃ n : ℤ, s = case1Eigenvalue a d cBar L R₀ R_L n := by
  rw [case1BCMatrix_det_eq, sub_eq_zero]
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hc_ne : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  by_cases hR : R₀ * R_L = 0
  · have hRC : (R₀ : ℂ) * (R_L : ℂ) = 0 := by exact_mod_cast hR
    simp only [hR, hRC, zero_mul, ne_eq, not_true_eq_false, false_and, iff_false]
    exact (Complex.exp_ne_zero _).symm
  · have hRC : ((R₀ * R_L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
    have hexp_eq :
        ((R₀ : ℂ) * (R_L : ℂ) * Complex.exp ((L : ℂ) * case1Eig2 d cBar s) =
          Complex.exp ((L : ℂ) * case1Eig1 a cBar s)) ↔
        Complex.exp ((L : ℂ) * case1Eig1 a cBar s - (L : ℂ) * case1Eig2 d cBar s) =
          ((R₀ * R_L : ℝ) : ℂ) := by
      rw [Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _), Complex.ofReal_mul]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    rw [hexp_eq, ← Complex.exp_log hRC, Complex.exp_eq_exp_iff_exists_int]
    simp only [hR, ne_eq, not_false_eq_true, true_and]
    refine exists_congr fun n ↦ ?_
    have hexp_simpl : (L : ℂ) * case1Eig1 a cBar s - (L : ℂ) * case1Eig2 d cBar s =
        ((L : ℂ) * (2 * s - ((a + d : ℝ) : ℂ))) / (cBar : ℂ) := by
      simp only [case1Eig1_def, case1Eig2_def, Complex.ofReal_add]
      ring
    rw [hexp_simpl]
    constructor
    · intro hn
      have hmul := congrArg (· * (cBar : ℂ)) hn
      have hdiv : ((L : ℂ) * (2 * s - ((a + d : ℝ) : ℂ))) / (cBar : ℂ) * (cBar : ℂ) =
          (L : ℂ) * (2 * s - ((a + d : ℝ) : ℂ)) := div_mul_cancel₀ _ hc_ne
      rw [hdiv] at hmul
      apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) hL_ne)
      calc (2 * (L : ℂ)) * s
          = (L : ℂ) * (2 * s - ((a + d : ℝ) : ℂ)) + ((a + d : ℝ) : ℂ) * L := by ring
        _ = (Complex.log ((R₀ * R_L : ℝ) : ℂ) +
              (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (cBar : ℂ) +
              ((a + d : ℝ) : ℂ) * L := by rw [hmul]
        _ = (2 * (L : ℂ)) * case1Eigenvalue a d cBar L R₀ R_L n := by
            simp only [case1Eigenvalue_def]
            field_simp [hL_ne]
            ring
    · intro hs
      rw [hs, case1Eigenvalue_def]
      field_simp [hL_ne, hc_ne]
      ring

/-- Characterization of Case 1 continuous eigenmodes (`\eqref{eqn: s_n}`): `s` admits a Case 1
continuous eigenmode on `[0, L]` (`0 < L`, `cBar ≠ 0`) if and only if `R₀ * R_L ≠ 0` and
`s = case1Eigenvalue a d cBar L R₀ R_L n` for some `n : ℤ`. Uses `TauCeti`'s
`AbsolutelyContinuousOnInterval.eq_exp_smul_of_ae_hasDerivAt_smul`. -/
theorem isContinuousEigenmode_case1_iff (a d cBar L R₀ R_L : ℝ) (hL : 0 < L)
    (hcBar : cBar ≠ 0) (s : ℂ) :
    (∃ What, IsContinuousEigenmode (fun _ ↦ a) 0 0 (fun _ ↦ d) (fun _ ↦ cBar)
        L R₀ R_L s What) ↔
      (R₀ * R_L ≠ 0 ∧ ∃ n : ℤ, s = case1Eigenvalue a d cBar L R₀ R_L n) := by
  rw [← case1BCMatrix_det_eq_zero_iff a d cBar L R₀ R_L hL hcBar s]
  constructor
  · rintro ⟨What, hmode⟩
    rw [isContinuousEigenmode_iff] at hmode
    rcases hmode with ⟨⟨x₀, hx₀, hne⟩, hderiv, hbc0, hbcL⟩
    have hcomp0 : ∀ x ∈ Icc 0 L,
        HasDerivWithinAt (fun y ↦ What y 0) (case1Eig1 a cBar s * What x 0) (Icc 0 L) x := by
      intro x hx
      have hd := (hasDerivWithinAt_pi.mp (hderiv x hx)) 0
      simpa [charSystemMatrix_case1_eq_diagonal, Matrix.mulVec_diagonal] using hd
    have hcomp1 : ∀ x ∈ Icc 0 L,
        HasDerivWithinAt (fun y ↦ What y 1) (case1Eig2 d cBar s * What x 1) (Icc 0 L) x := by
      intro x hx
      have hd := (hasDerivWithinAt_pi.mp (hderiv x hx)) 1
      simpa [charSystemMatrix_case1_eq_diagonal, Matrix.mulVec_diagonal] using hd
    have hexp_coord : ∀ (k : ℂ) (f : ℝ → ℂ),
        (∀ x ∈ Icc 0 L, HasDerivWithinAt f (k * f x) (Icc 0 L) x) →
        ∀ x ∈ Icc 0 L, f x = f 0 * Complex.exp (k * x) := by
      intro k f hf x hx
      have hf_cont : ContinuousOn f (Icc 0 L) := fun y hy ↦ (hf y hy).continuousWithinAt
      obtain ⟨xm, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hL.le⟩ hf_cont.norm
      let B : ℝ := ‖k‖ * ‖f xm‖
      have hlip : LipschitzOnWith (Real.nnabs B) f (Icc 0 L) := by
        refine (convex_Icc 0 L).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hf fun y hy ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs]
        calc ‖k * f y‖ = ‖k‖ * ‖f y‖ := norm_mul k (f y)
          _ ≤ ‖k‖ * ‖f xm‖ := mul_le_mul_of_nonneg_left (hmax hy) (norm_nonneg _)
          _ ≤ |B| := le_abs_self B
      have hac : AbsolutelyContinuousOnInterval f 0 L := by
        rw [← uIcc_of_le hL.le] at hlip
        exact hlip.absolutelyContinuousOnInterval
      have hae : ∀ᵐ y, y ∈ uIoc 0 L → HasDerivAt f (k • f y) y := by
        filter_upwards [volume.ae_ne L] with y hy_ne hy_mem
        rw [uIoc_of_le hL.le] at hy_mem
        have hy_oo : y ∈ Ioo 0 L := ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy_ne⟩
        exact (hf y (Ioo_subset_Icc_self hy_oo)).hasDerivAt (Icc_mem_nhds hy_oo.1 hy_oo.2)
      have hsol := hac.eq_exp_smul_of_ae_hasDerivAt_smul hae (t := x)
        (by rw [uIcc_of_le hL.le]; exact hx)
      simpa [sub_zero, smul_eq_mul, mul_comm] using hsol
    have hw0 : ∀ x ∈ Icc 0 L, What x 0 = What 0 0 * Complex.exp (case1Eig1 a cBar s * x) :=
      hexp_coord (case1Eig1 a cBar s) (fun y ↦ What y 0) hcomp0
    have hw1 : ∀ x ∈ Icc 0 L, What x 1 = What 0 1 * Complex.exp (case1Eig2 d cBar s * x) :=
      hexp_coord (case1Eig2 d cBar s) (fun y ↦ What y 1) hcomp1
    have h0_ne : What 0 0 ≠ 0 ∨ What 0 1 ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hne
      ext i
      fin_cases i
      · simp [hw0 x₀ hx₀, hzero.1]
      · simp [hw1 x₀ hx₀, hzero.2]
    have hL_mem : L ∈ Icc 0 L := right_mem_Icc.mpr hL.le
    have h1_L := hw0 L hL_mem
    have h2_L := hw1 L hL_mem
    rw [hbc0] at h2_L
    rw [h1_L, h2_L] at hbcL
    have hw00_ne : What 0 0 ≠ 0 := by
      rcases h0_ne with h0 | h1
      · exact h0
      · intro h0
        rw [h0, mul_zero] at hbc0
        exact h1 hbc0
    have heq_det : Complex.exp (case1Eig1 a cBar s * L) * What 0 0 =
        (R₀ : ℂ) * (R_L : ℂ) * Complex.exp (case1Eig2 d cBar s * L) * What 0 0 := by
      calc Complex.exp (case1Eig1 a cBar s * L) * What 0 0
          = What 0 0 * Complex.exp (case1Eig1 a cBar s * L) := mul_comm _ _
        _ = (R_L : ℂ) * ((R₀ : ℂ) * What 0 0 * Complex.exp (case1Eig2 d cBar s * L)) := hbcL
        _ = (R₀ : ℂ) * (R_L : ℂ) * Complex.exp (case1Eig2 d cBar s * L) * What 0 0 := by ring
    have heq' := mul_right_cancel₀ hw00_ne heq_det
    rw [case1BCMatrix_det_eq]
    calc (R₀ : ℂ) * (R_L : ℂ) * Complex.exp ((L : ℂ) * case1Eig2 d cBar s) -
          Complex.exp ((L : ℂ) * case1Eig1 a cBar s)
        = (R₀ : ℂ) * (R_L : ℂ) * Complex.exp (case1Eig2 d cBar s * L) -
          Complex.exp (case1Eig1 a cBar s * L) := by simp only [mul_comm]
      _ = 0 := sub_eq_zero.mpr heq'.symm
  · intro hdet
    refine ⟨case1Sol a d cBar s 1 (R₀ : ℂ), ?_⟩
    rw [isContinuousEigenmode_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨0, left_mem_Icc.mpr hL.le, ?_⟩
      intro h0
      have h00 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0
      simp at h00
    · intro x _
      exact (hasDerivAt_case1Sol a d cBar s 1 (R₀ : ℂ) x).hasDerivWithinAt
    · simp
    · rw [case1BCMatrix_det_eq, sub_eq_zero] at hdet
      simp only [case1Sol_apply_zero, case1Sol_apply_one, one_mul]
      rw [mul_comm (case1Eig1 a cBar s) (L : ℂ), mul_comm (case1Eig2 d cBar s) (L : ℂ), ← hdet]
      ring

/-- Non-reflecting boundaries (`R₀ * R_L = 0`) yield an empty continuous spectrum in Case 1. -/
theorem not_isContinuousEigenmode_case1_of_mul_eq_zero (a d cBar L R₀ R_L : ℝ) (hL : 0 < L)
    (hcBar : cBar ≠ 0) (hR : R₀ * R_L = 0) (s : ℂ) (What : ℝ → Fin 2 → ℂ) :
    ¬ IsContinuousEigenmode (fun _ ↦ a) 0 0 (fun _ ↦ d) (fun _ ↦ cBar) L R₀ R_L s What := by
  intro hWhat
  have hex := (isContinuousEigenmode_case1_iff a d cBar L R₀ R_L hL hcBar s).mp ⟨What, hWhat⟩
  exact hex.1 hR

/-- Real part of `case1Eigenvalue a d cBar L R₀ R_L n`. -/
theorem re_case1Eigenvalue (a d cBar L R₀ R_L : ℝ) (n : ℤ) :
    (case1Eigenvalue a d cBar L R₀ R_L n).re =
      ((a + d) * L + cBar * Real.log |R₀ * R_L|) / (2 * L) := by
  simp only [case1Eigenvalue_def]
  have hnum : ((((a + d : ℝ) : ℂ) * L + cBar * Complex.log ((R₀ * R_L : ℝ) : ℂ) +
      2 * cBar * Real.pi * Complex.I * n) / ((2 * L : ℝ) : ℂ)).re =
      (((a + d : ℝ) : ℂ) * L + cBar * Complex.log ((R₀ * R_L : ℝ) : ℂ) +
        2 * cBar * Real.pi * Complex.I * n).re / (2 * L) := by
    rw [Complex.div_ofReal_re]
  have hpush : (2 * (L : ℂ)) = ((2 * L : ℝ) : ℂ) := by push_cast; ring
  rw [hpush, hnum]
  congr 1
  have him : (2 * (cBar : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ)).re = 0 := by
    have heq : 2 * (cBar : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
        ((2 * cBar * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_mul, him, add_zero, Complex.log_re, Complex.norm_real, Real.norm_eq_abs]

/-- For symmetric reflection coefficients `R₀ = R_L ∈ {-1, 1}`, `Re(s_n) > 0 ↔ 0 < a + d`
(holds for all `cBar : ℝ`, repairing the claim in line 244 of `main.tex`). -/
theorem re_case1Eigenvalue_refl_pos_iff (a d cBar L R₀ R_L : ℝ) (hL : 0 < L)
    (hEq : R₀ = R_L) (hR : R₀ = 1 ∨ R₀ = -1) (n : ℤ) :
    (case1Eigenvalue a d cBar L R₀ R_L n).re > 0 ↔ 0 < a + d := by
  have hmul : R₀ * R_L = 1 := by
    rw [← hEq]
    rcases hR with rfl | rfl <;> norm_num
  rw [re_case1Eigenvalue a d cBar L R₀ R_L n, hmul, abs_one, Real.log_one, mul_zero,
    add_zero, mul_div_mul_right _ _ hL.ne']
  constructor <;> intro h <;> linarith

/-- For symmetric reflection coefficients `R₀ = R_L ∈ {-1, 1}`, any Case 1 continuous eigenmode
at frequency `s` (`0 < L`, `cBar ≠ 0`) has `s.re > 0 ↔ 0 < a + d`. -/
theorem isContinuousEigenmode_case1_refl_re_pos_iff (a d cBar L R₀ R_L : ℝ) (hL : 0 < L)
    (hcBar : cBar ≠ 0) (hEq : R₀ = R_L) (hR : R₀ = 1 ∨ R₀ = -1) {s : ℂ}
    {What : ℝ → Fin 2 → ℂ}
    (hmode : IsContinuousEigenmode (fun _ ↦ a) 0 0 (fun _ ↦ d) (fun _ ↦ cBar) L R₀ R_L s What) :
    s.re > 0 ↔ 0 < a + d := by
  obtain ⟨_, n, rfl⟩ :=
    (isContinuousEigenmode_case1_iff a d cBar L R₀ R_L hL hcBar s).mp ⟨What, hmode⟩
  exact re_case1Eigenvalue_refl_pos_iff a d cBar L R₀ R_L hL hEq hR n

/-- Robin boundary damping (`line 244`): if `0 < L`, `0 < cBar`, `R₀ * R_L ≠ 0`, and
`|R₀ * R_L| < exp (-(a + d) * L / cBar)`, then `Re(s_n) < 0` for all `n : ℤ` even when `a > 0`
and `d > 0`. -/
theorem re_case1Eigenvalue_neg_of_robin_damping (a d cBar L R₀ R_L : ℝ) (hL : 0 < L)
    (hcBar : 0 < cBar) (hR : R₀ * R_L ≠ 0)
    (hdam : |R₀ * R_L| < Real.exp (-((a + d) * L / cBar))) (n : ℤ) :
    (case1Eigenvalue a d cBar L R₀ R_L n).re < 0 := by
  rw [re_case1Eigenvalue]
  have hlog : Real.log |R₀ * R_L| < -((a + d) * L / cBar) := by
    rw [Real.log_lt_iff_lt_exp (abs_pos.mpr hR)]
    exact hdam
  have hnum : (a + d) * L + cBar * Real.log |R₀ * R_L| < 0 := by
    have hmul := mul_lt_mul_of_pos_left hlog hcBar
    have hcancel : cBar * -((a + d) * L / cBar) = -((a + d) * L) := by
      field_simp [hcBar.ne']
    linarith
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- Concrete witness for Robin boundary damping (line 244): with positive interior growth rates
`a = 1`, `d = 1`, wave speed `cBar = 1`, `L = 1`, and Robin coefficients `R₀ = R_L = 1 / 4`,
every Case 1 continuous eigenvalue has `Re(s_n) < 0`. -/
theorem robin_decay_case1_witness (n : ℤ) :
    0 < (1 : ℝ) ∧ (1 : ℝ) / 4 * (1 / 4) ≠ 0 ∧
      (case1Eigenvalue 1 1 1 1 (1 / 4) (1 / 4) n).re < 0 := by
  refine ⟨one_pos, by norm_num, re_case1Eigenvalue_neg_of_robin_damping 1 1 1 1 (1 / 4) (1 / 4)
    one_pos one_pos (by norm_num) ?_ n⟩
  have hexp_gt : Real.exp 2 < (16 : ℝ) := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hinv : Real.exp (-((1 + 1) * 1 / 1)) = (Real.exp 2)⁻¹ := by
    rw [Real.exp_neg]; norm_num
  rw [hinv]
  have h16inv : |(1 : ℝ) / 4 * (1 / 4)| = (16 : ℝ)⁻¹ := by norm_num
  rw [h16inv]
  exact inv_strictAnti₀ (Real.exp_pos 2) hexp_gt

/-- Counterexample to the claim on line 244 of `main.tex` (`a > 0` does not imply `Re(s_n) > 0`
when `R₀ = R_L = 1`): for `a = 1`, `d = -3`, `R₀ = R_L = 1`, `a > 0` yet `Re(s_n) = -1 < 0`. -/
theorem not_re_case1Eigenvalue_pos_of_pos_left (cBar L : ℝ) (hL : 0 < L) (n : ℤ) :
    (case1Eigenvalue 1 (-3) cBar L 1 1 n).re < 0 := by
  rw [re_case1Eigenvalue 1 (-3) cBar L 1 1 n]
  simp only [mul_one, abs_one, Real.log_one, mul_zero, add_zero]
  have h : (1 + (-3 : ℝ)) * L / (2 * L) = -1 := by
    field_simp [hL.ne']
    ring
  linarith

/-- Negation of the universal claim from line 244 of `main.tex`: having `0 < a ∨ 0 < d` with
`R₀ = R_L ∈ {-1, 1}` does not force `Re(s_n) > 0`. -/
theorem not_forall_re_case1Eigenvalue_pos_of_pos_left :
    ¬ ∀ a d cBar L R₀ R_L : ℝ, 0 < L → 0 < cBar → R₀ = R_L → (R₀ = 1 ∨ R₀ = -1) →
      (0 < a ∨ 0 < d) → ∀ n : ℤ, 0 < (case1Eigenvalue a d cBar L R₀ R_L n).re := by
  intro h
  have hpos := h 1 (-3) 1 1 1 1 one_pos one_pos rfl (Or.inl rfl) (Or.inl one_pos) 0
  exact absurd hpos (not_lt.mpr (not_re_case1Eigenvalue_pos_of_pos_left 1 1 one_pos 0).le)

end Case1

/-! ### 2. Case 3: Variable Coefficients and Diagonal Coupling -/

section Case3

/-- Weighted travel integral `I_{cBar/δ}(x) = ∫ y in 0..x, δ y / cBar y` (line 331 of
`main.tex`). -/
noncomputable def coeffTravelIntegral (cBar δ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, δ y / cBar y

/-- Definitional unfolding of `coeffTravelIntegral`. -/
theorem coeffTravelIntegral_def (cBar δ : ℝ → ℝ) (x : ℝ) :
    coeffTravelIntegral cBar δ x = ∫ y in (0 : ℝ)..x, δ y / cBar y := by rfl

/-- Evaluation of `coeffTravelIntegral` at `0`. -/
@[simp] theorem coeffTravelIntegral_zero (cBar δ : ℝ → ℝ) :
    coeffTravelIntegral cBar δ 0 = 0 := by
  simp [coeffTravelIntegral_def]

/-- Travel time integral `I_{cBar}(x) = ∫ y in 0..x, 1 / cBar y` (line 333 of `main.tex`). -/
noncomputable def travelTimeIntegral (cBar : ℝ → ℝ) (x : ℝ) : ℝ :=
  coeffTravelIntegral cBar 1 x

/-- Definitional unfolding of `travelTimeIntegral`. -/
theorem travelTimeIntegral_def (cBar : ℝ → ℝ) (x : ℝ) :
    travelTimeIntegral cBar x = coeffTravelIntegral cBar 1 x := by rfl

/-- Evaluation of `travelTimeIntegral` at `0`. -/
@[simp] theorem travelTimeIntegral_zero (cBar : ℝ → ℝ) :
    travelTimeIntegral cBar 0 = 0 := by
  simp [travelTimeIntegral_def]

/-- Derivative of `coeffTravelIntegral cBar δ` within `[0, L]`. -/
theorem hasDerivWithinAt_coeffTravelIntegral {cBar δ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hδ : ContinuousOn δ (Icc 0 L)) (hcBar : ContinuousOn cBar (Icc 0 L))
    (hcBar0 : ∀ y ∈ Icc 0 L, cBar y ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (coeffTravelIntegral cBar δ) (δ x / cBar x) (Icc 0 L) x := by
  let g : ℝ → ℝ := fun y ↦ δ y / cBar y
  have hg : ContinuousOn g (Icc 0 L) := hδ.div hcBar hcBar0
  let gExt : ℝ → ℝ := fun y ↦ g (projIcc 0 L hL y)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun y ↦ Subtype.mem _
  have hggExt : ∀ y ∈ Icc 0 L, gExt y = g y := fun y hy ↦ by simp only [gExt, projIcc_of_mem hL hy]
  have hderiv : HasDerivAt (fun y ↦ ∫ τ in (0 : ℝ)..y, gExt τ) (gExt x) x :=
    (hgExt.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hderivWithin : HasDerivWithinAt (fun y ↦ ∫ τ in (0 : ℝ)..y, gExt τ) (g x) (Icc 0 L) x := by
    rw [← hggExt x hx]
    exact hderiv.hasDerivWithinAt
  change HasDerivWithinAt (fun y ↦ ∫ τ in (0 : ℝ)..y, g τ) (g x) (Icc 0 L) x
  refine hderivWithin.congr (fun y hy ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hsub : uIcc 0 y ⊆ Icc 0 L := (convex_Icc 0 L).ordConnected.uIcc_subset
      (left_mem_Icc.mpr hL) hy
    exact (hggExt τ (hsub hτ)).symm
  · refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hsub : uIcc 0 x ⊆ Icc 0 L := (convex_Icc 0 L).ordConnected.uIcc_subset
      (left_mem_Icc.mpr hL) hx
    exact (hggExt τ (hsub hτ)).symm

/-- Positivity of `travelTimeIntegral cBar L` when `0 < L` and `0 < cBar` continuously on `[0, L]`.
-/
theorem travelTimeIntegral_pos {cBar : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hcBar : ContinuousOn cBar (Icc 0 L)) (hcBar_pos : ∀ y ∈ Icc 0 L, 0 < cBar y) :
    0 < travelTimeIntegral cBar L := by
  have hg : ContinuousOn (fun y ↦ (1 : ℝ) / cBar y) (Icc 0 L) :=
    continuousOn_const.div hcBar fun y hy ↦ (hcBar_pos y hy).ne'
  rw [travelTimeIntegral_def, coeffTravelIntegral_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hg.intervalIntegrable_of_Icc hL.le)
    (fun y hy ↦ div_pos one_pos (hcBar_pos y (Ioo_subset_Icc_self hy))) hL

/-- Constant-coefficient evaluation of `coeffTravelIntegral`. -/
theorem coeffTravelIntegral_const (cBar δ x : ℝ) :
    coeffTravelIntegral (fun _ ↦ cBar) (fun _ ↦ δ) x = x * (δ / cBar) := by
  simp only [coeffTravelIntegral_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- Constant-coefficient evaluation of `travelTimeIntegral`. -/
theorem travelTimeIntegral_const (cBar x : ℝ) :
    travelTimeIntegral (fun _ ↦ cBar) x = x / cBar := by
  simp [travelTimeIntegral_def, coeffTravelIntegral_def, div_eq_mul_inv]

/-- General solution for Case 3 (lines 334–335 of `main.tex`). -/
noncomputable def case3Sol (a d cBar : ℝ → ℝ) (s C₁ C₂ : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  ![C₁ * Complex.exp (-(coeffTravelIntegral cBar a x : ℂ) +
      s * (travelTimeIntegral cBar x : ℂ)),
    C₂ * Complex.exp ((coeffTravelIntegral cBar d x : ℂ) -
      s * (travelTimeIntegral cBar x : ℂ))]

/-- Definitional unfolding of `case3Sol`. -/
theorem case3Sol_def (a d cBar : ℝ → ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case3Sol a d cBar s C₁ C₂ x =
      ![C₁ * Complex.exp (-(coeffTravelIntegral cBar a x : ℂ) +
          s * (travelTimeIntegral cBar x : ℂ)),
        C₂ * Complex.exp ((coeffTravelIntegral cBar d x : ℂ) -
          s * (travelTimeIntegral cBar x : ℂ))] := by rfl

/-- Coordinate evaluation of `case3Sol` at index `0`. -/
@[simp] theorem case3Sol_apply_zero (a d cBar : ℝ → ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case3Sol a d cBar s C₁ C₂ x 0 =
      C₁ * Complex.exp (-(coeffTravelIntegral cBar a x : ℂ) +
        s * (travelTimeIntegral cBar x : ℂ)) := by rfl

/-- Coordinate evaluation of `case3Sol` at index `1`. -/
@[simp] theorem case3Sol_apply_one (a d cBar : ℝ → ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case3Sol a d cBar s C₁ C₂ x 1 =
      C₂ * Complex.exp ((coeffTravelIntegral cBar d x : ℂ) -
        s * (travelTimeIntegral cBar x : ℂ)) := by rfl

/-- Initial value of `case3Sol` at `x = 0`. -/
@[simp] theorem case3Sol_zero (a d cBar : ℝ → ℝ) (s C₁ C₂ : ℂ) :
    case3Sol a d cBar s C₁ C₂ 0 = ![C₁, C₂] := by
  ext i
  fin_cases i <;> simp

/-- `case3Sol` satisfies the Case 3 spatial ODE within `[0, L]`. -/
theorem hasDerivWithinAt_case3Sol {a d cBar : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ha : ContinuousOn a (Icc 0 L)) (hd : ContinuousOn d (Icc 0 L))
    (hcBar : ContinuousOn cBar (Icc 0 L)) (hcBar0 : ∀ y ∈ Icc 0 L, cBar y ≠ 0)
    (s C₁ C₂ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (case3Sol a d cBar s C₁ C₂)
      (charSystemMatrix a 0 0 d cBar x s *ᵥ case3Sol a d cBar s C₁ C₂ x) (Icc 0 L) x := by
  have hIa := hasDerivWithinAt_coeffTravelIntegral hL ha hcBar hcBar0 hx
  have hId := hasDerivWithinAt_coeffTravelIntegral hL hd hcBar hcBar0 hx
  have hI1 := hasDerivWithinAt_coeffTravelIntegral hL
    (show ContinuousOn (1 : ℝ → ℝ) (Icc 0 L) from continuousOn_const) hcBar hcBar0 hx
  have hIaC : HasDerivWithinAt (fun y ↦ (coeffTravelIntegral cBar a y : ℂ))
      ((a x / cBar x : ℝ) : ℂ) (Icc 0 L) x := hIa.ofReal_comp
  have hIdC : HasDerivWithinAt (fun y ↦ (coeffTravelIntegral cBar d y : ℂ))
      ((d x / cBar x : ℝ) : ℂ) (Icc 0 L) x := hId.ofReal_comp
  have hI1_def : travelTimeIntegral cBar = coeffTravelIntegral cBar 1 := by
    funext y
    exact travelTimeIntegral_def cBar y
  have hI1C : HasDerivWithinAt (fun y ↦ (travelTimeIntegral cBar y : ℂ))
      ((1 / cBar x : ℝ) : ℂ) (Icc 0 L) x := by
    rw [hI1_def]
    exact hI1.ofReal_comp
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · have hexp1 : HasDerivWithinAt
        (fun y ↦ -(coeffTravelIntegral cBar a y : ℂ) + s * (travelTimeIntegral cBar y : ℂ))
        (-((a x / cBar x : ℝ) : ℂ) + s * ((1 / cBar x : ℝ) : ℂ)) (Icc 0 L) x :=
      hIaC.neg.add (hI1C.const_mul s)
    have hcoeff : -((a x / cBar x : ℝ) : ℂ) + s * ((1 / cBar x : ℝ) : ℂ) =
        -((a x : ℂ) - s) / (cBar x : ℂ) := by
      push_cast
      ring
    rw [hcoeff] at hexp1
    simpa [case3Sol_def, charSystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (hexp1.cexp.const_mul C₁).congr_deriv (by ring)
  · have hexp2 : HasDerivWithinAt
        (fun y ↦ (coeffTravelIntegral cBar d y : ℂ) - s * (travelTimeIntegral cBar y : ℂ))
        (((d x / cBar x : ℝ) : ℂ) - s * ((1 / cBar x : ℝ) : ℂ)) (Icc 0 L) x :=
      hIdC.sub (hI1C.const_mul s)
    have hcoeff : ((d x / cBar x : ℝ) : ℂ) - s * ((1 / cBar x : ℝ) : ℂ) =
        ((d x : ℂ) - s) / (cBar x : ℂ) := by
      push_cast
      ring
    rw [hcoeff] at hexp2
    simpa [case3Sol_def, charSystemMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      (hexp2.cexp.const_mul C₂).congr_deriv (by ring)

/-- Boundary-condition matrix `A(s)` for Case 3 (lines 338–340 of `main.tex`). -/
noncomputable def case3BCMatrix (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-(R₀ : ℂ), 1],
    ![Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) +
        s * (travelTimeIntegral cBar L : ℂ)),
      -(R_L : ℂ) * Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
        s * (travelTimeIntegral cBar L : ℂ))]]

/-- Definitional unfolding of `case3BCMatrix`. -/
theorem case3BCMatrix_def (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) :
    case3BCMatrix a d cBar L R₀ R_L s =
      Matrix.of ![![-(R₀ : ℂ), 1],
        ![Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) +
            s * (travelTimeIntegral cBar L : ℂ)),
          -(R_L : ℂ) * Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
            s * (travelTimeIntegral cBar L : ℂ))]] := by rfl

/-- Determinant formula (line 340 of `main.tex`) for `case3BCMatrix`. -/
theorem case3BCMatrix_det_eq (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (s : ℂ) :
    (case3BCMatrix a d cBar L R₀ R_L s).det =
      (R₀ : ℂ) * (R_L : ℂ) *
          Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
            s * (travelTimeIntegral cBar L : ℂ)) -
        Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) +
          s * (travelTimeIntegral cBar L : ℂ)) := by
  simp only [case3BCMatrix_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Analytic continuous spectrum eigenvalues (line 344 of `main.tex`) in Case 3. -/
noncomputable def case3Eigenvalue (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (n : ℤ) : ℂ :=
  (Complex.log ((R₀ * R_L : ℝ) : ℂ) + coeffTravelIntegral cBar d L +
    coeffTravelIntegral cBar a L + 2 * Real.pi * Complex.I * n) /
    (2 * travelTimeIntegral cBar L)

/-- Definitional unfolding of `case3Eigenvalue`. -/
theorem case3Eigenvalue_def (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (n : ℤ) :
    case3Eigenvalue a d cBar L R₀ R_L n =
      (Complex.log ((R₀ * R_L : ℝ) : ℂ) + coeffTravelIntegral cBar d L +
        coeffTravelIntegral cBar a L + 2 * Real.pi * Complex.I * n) /
        (2 * travelTimeIntegral cBar L) := by rfl

/-- Determinant vanishing for `case3BCMatrix` characterizes the Case 3 spectrum
`case3Eigenvalue`. -/
theorem case3BCMatrix_det_eq_zero_iff (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (hL : 0 < L)
    (hcBar : ContinuousOn cBar (Icc 0 L)) (hcBar_pos : ∀ y ∈ Icc 0 L, 0 < cBar y) (s : ℂ) :
    (case3BCMatrix a d cBar L R₀ R_L s).det = 0 ↔
      R₀ * R_L ≠ 0 ∧ ∃ n : ℤ, s = case3Eigenvalue a d cBar L R₀ R_L n := by
  rw [case3BCMatrix_det_eq, sub_eq_zero]
  have hI_pos : 0 < travelTimeIntegral cBar L := travelTimeIntegral_pos hL hcBar hcBar_pos
  have hI_ne : (travelTimeIntegral cBar L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI_pos.ne'
  by_cases hR : R₀ * R_L = 0
  · have hRC : (R₀ : ℂ) * (R_L : ℂ) = 0 := by exact_mod_cast hR
    simp only [hR, hRC, zero_mul, ne_eq, not_true_eq_false, false_and, iff_false]
    exact (Complex.exp_ne_zero _).symm
  · have hRC : ((R₀ * R_L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
    have hexp_eq :
        ((R₀ : ℂ) * (R_L : ℂ) *
            Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
              s * (travelTimeIntegral cBar L : ℂ)) =
          Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) +
            s * (travelTimeIntegral cBar L : ℂ))) ↔
        Complex.exp ((-(coeffTravelIntegral cBar a L : ℂ) +
            s * (travelTimeIntegral cBar L : ℂ)) -
          ((coeffTravelIntegral cBar d L : ℂ) -
            s * (travelTimeIntegral cBar L : ℂ))) = ((R₀ * R_L : ℝ) : ℂ) := by
      nth_rw 2 [Complex.exp_sub]
      rw [div_eq_iff (Complex.exp_ne_zero _), Complex.ofReal_mul]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    rw [hexp_eq, ← Complex.exp_log hRC, Complex.exp_eq_exp_iff_exists_int]
    simp only [hR, ne_eq, not_false_eq_true, true_and]
    refine exists_congr fun n ↦ ?_
    have hdiff : (-(coeffTravelIntegral cBar a L : ℂ) + s * (travelTimeIntegral cBar L : ℂ)) -
        ((coeffTravelIntegral cBar d L : ℂ) - s * (travelTimeIntegral cBar L : ℂ)) =
        2 * (travelTimeIntegral cBar L : ℂ) * s -
          (coeffTravelIntegral cBar d L : ℂ) - (coeffTravelIntegral cBar a L : ℂ) := by ring
    rw [hdiff]
    constructor
    · intro hn
      apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) hI_ne)
      calc (2 * (travelTimeIntegral cBar L : ℂ)) * s
          = (2 * (travelTimeIntegral cBar L : ℂ) * s -
              (coeffTravelIntegral cBar d L : ℂ) - (coeffTravelIntegral cBar a L : ℂ)) +
              (coeffTravelIntegral cBar d L : ℂ) + (coeffTravelIntegral cBar a L : ℂ) := by ring
        _ = (Complex.log ((R₀ * R_L : ℝ) : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) +
              (coeffTravelIntegral cBar d L : ℂ) + (coeffTravelIntegral cBar a L : ℂ) := by
            rw [hn]
        _ = (2 * (travelTimeIntegral cBar L : ℂ)) * case3Eigenvalue a d cBar L R₀ R_L n := by
            simp only [case3Eigenvalue_def]
            field_simp [hI_ne]
            ring
    · intro hs
      rw [hs, case3Eigenvalue_def]
      field_simp [hI_ne]
      ring

/-- Characterization of Case 3 continuous eigenmodes (line 344 of `main.tex`): `s` admits a
continuous eigenmode on `[0, L]` (`0 < L`, `a, d, cBar` continuous on `[0, L]` with `0 < cBar`)
if and only if `R₀ * R_L ≠ 0` and `s = case3Eigenvalue a d cBar L R₀ R_L n` for some `n : ℤ`. -/
theorem isContinuousEigenmode_case3_iff (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (hL : 0 < L)
    (ha : ContinuousOn a (Icc 0 L)) (hd : ContinuousOn d (Icc 0 L))
    (hcBar : ContinuousOn cBar (Icc 0 L)) (hcBar_pos : ∀ x ∈ Icc 0 L, 0 < cBar x) (s : ℂ) :
    (∃ What, IsContinuousEigenmode a 0 0 d cBar L R₀ R_L s What) ↔
      (R₀ * R_L ≠ 0 ∧ ∃ n : ℤ, s = case3Eigenvalue a d cBar L R₀ R_L n) := by
  have hcBar0 : ∀ x ∈ Icc 0 L, cBar x ≠ 0 := fun x hx ↦ (hcBar_pos x hx).ne'
  rw [← case3BCMatrix_det_eq_zero_iff a d cBar L R₀ R_L hL hcBar hcBar_pos s]
  constructor
  · rintro ⟨What, hmode⟩
    rw [isContinuousEigenmode_iff] at hmode
    rcases hmode with ⟨⟨x₀, hx₀, hne⟩, hderiv, hbc0, hbcL⟩
    have hsol_deriv : ∀ x ∈ Icc 0 L,
        HasDerivWithinAt (case3Sol a d cBar s (What 0 0) (What 0 1))
          (charSystemMatrix a 0 0 d cBar x s *ᵥ
            case3Sol a d cBar s (What 0 0) (What 0 1) x) (Icc 0 L) x :=
      fun x hx ↦ hasDerivWithinAt_case3Sol hL.le ha hd hcBar hcBar0 s (What 0 0) (What 0 1) hx
    have hinit : What 0 = case3Sol a d cBar s (What 0 0) (What 0 1) 0 := by
      ext i
      fin_cases i <;> simp
    have heq := eq_of_hasDerivWithinAt_charSystemMatrix ha continuousOn_const continuousOn_const
      hd hcBar hcBar0 hderiv hsol_deriv (left_mem_Icc.mpr hL.le) hinit
    have h0_ne : What 0 0 ≠ 0 := by
      intro h0
      have h1 : What 0 1 = 0 := by simp [hbc0, h0]
      apply hne
      rw [heq x₀ hx₀]
      ext i
      fin_cases i <;> simp [h0, h1]
    have hL_eq := heq L (right_mem_Icc.mpr hL.le)
    have h1_L := congrArg (fun v : Fin 2 → ℂ ↦ v 0) hL_eq
    have h2_L := congrArg (fun v : Fin 2 → ℂ ↦ v 1) hL_eq
    simp only [case3Sol_apply_zero, case3Sol_apply_one, hbc0] at h1_L h2_L
    rw [h1_L, h2_L] at hbcL
    have heq_det : Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) +
          s * (travelTimeIntegral cBar L : ℂ)) * What 0 0 =
        (R₀ : ℂ) * (R_L : ℂ) *
          Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
            s * (travelTimeIntegral cBar L : ℂ)) * What 0 0 := by
      calc Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) +
            s * (travelTimeIntegral cBar L : ℂ)) * What 0 0
          = What 0 0 * Complex.exp (-(coeffTravelIntegral cBar a L : ℂ) +
              s * (travelTimeIntegral cBar L : ℂ)) := mul_comm _ _
        _ = (R_L : ℂ) * ((R₀ : ℂ) * What 0 0 *
              Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
                s * (travelTimeIntegral cBar L : ℂ))) := hbcL
        _ = (R₀ : ℂ) * (R_L : ℂ) *
              Complex.exp ((coeffTravelIntegral cBar d L : ℂ) -
                s * (travelTimeIntegral cBar L : ℂ)) * What 0 0 := by ring
    have heq' := mul_right_cancel₀ h0_ne heq_det
    rw [case3BCMatrix_det_eq]
    exact sub_eq_zero.mpr heq'.symm
  · intro hdet
    refine ⟨case3Sol a d cBar s 1 (R₀ : ℂ), ?_⟩
    rw [isContinuousEigenmode_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨0, left_mem_Icc.mpr hL.le, ?_⟩
      intro h0
      have h00 := congrArg (fun v : Fin 2 → ℂ ↦ v 0) h0
      simp at h00
    · intro x hx
      exact hasDerivWithinAt_case3Sol hL.le ha hd hcBar hcBar0 s 1 (R₀ : ℂ) hx
    · simp
    · rw [case3BCMatrix_det_eq, sub_eq_zero] at hdet
      simp only [case3Sol_apply_zero, case3Sol_apply_one, one_mul]
      rw [← hdet]
      ring

/-- Non-reflecting boundaries (`R₀ * R_L = 0`) yield an empty continuous spectrum in Case 3. -/
theorem not_isContinuousEigenmode_case3_of_mul_eq_zero (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ)
    (hL : 0 < L) (ha : ContinuousOn a (Icc 0 L)) (hd : ContinuousOn d (Icc 0 L))
    (hcBar : ContinuousOn cBar (Icc 0 L)) (hcBar_pos : ∀ x ∈ Icc 0 L, 0 < cBar x)
    (hR : R₀ * R_L = 0) (s : ℂ) (What : ℝ → Fin 2 → ℂ) :
    ¬ IsContinuousEigenmode a 0 0 d cBar L R₀ R_L s What := by
  intro hWhat
  have hex := (isContinuousEigenmode_case3_iff a d cBar L R₀ R_L hL ha hd hcBar hcBar_pos s).mp
    ⟨What, hWhat⟩
  exact hex.1 hR

/-- Real part of `case3Eigenvalue a d cBar L R₀ R_L n`. -/
theorem re_case3Eigenvalue (a d cBar : ℝ → ℝ) (L R₀ R_L : ℝ) (n : ℤ) :
    (case3Eigenvalue a d cBar L R₀ R_L n).re =
      (Real.log |R₀ * R_L| + coeffTravelIntegral cBar d L +
        coeffTravelIntegral cBar a L) / (2 * travelTimeIntegral cBar L) := by
  simp only [case3Eigenvalue_def]
  have hpush : (2 * (travelTimeIntegral cBar L : ℂ)) =
      ((2 * travelTimeIntegral cBar L : ℝ) : ℂ) := by push_cast; ring
  rw [hpush, Complex.div_ofReal_re]
  congr 1
  have him : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)).re = 0 := by
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
        ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  simp only [Complex.add_re, Complex.ofReal_re, him, add_zero, Complex.log_re,
    Complex.norm_real, Real.norm_eq_abs]

/-- Reduction of the Case 3 eigenvalue formula to Case 1 when `a, d, cBar` are constant
(line 346 of `main.tex`). -/
theorem case3Eigenvalue_const_eq_case1 (a d cBar L R₀ R_L : ℝ) (hL : 0 < L)
    (hcBar : cBar ≠ 0) (n : ℤ) :
    case3Eigenvalue (fun _ ↦ a) (fun _ ↦ d) (fun _ ↦ cBar) L R₀ R_L n =
      case1Eigenvalue a d cBar L R₀ R_L n := by
  simp only [case3Eigenvalue_def, case1Eigenvalue_def, coeffTravelIntegral_const,
    travelTimeIntegral_const, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add]
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hc_ne : (cBar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcBar
  field_simp [hL_ne, hc_ne]
  ring

/-- Reduction of the Case 3 solution formula `case3Sol` to `case1Sol` for constant coefficients. -/
theorem case3Sol_const_eq_case1 (a d cBar : ℝ) (s C₁ C₂ : ℂ) (x : ℝ) :
    case3Sol (fun _ ↦ a) (fun _ ↦ d) (fun _ ↦ cBar) s C₁ C₂ x =
      case1Sol a d cBar s C₁ C₂ x := by
  ext i
  fin_cases i
  · change case3Sol (fun _ ↦ a) (fun _ ↦ d) (fun _ ↦ cBar) s C₁ C₂ x 0 =
      case1Sol a d cBar s C₁ C₂ x 0
    simp only [case3Sol_apply_zero, case1Sol_apply_zero, case1Eig1_def, coeffTravelIntegral_const,
      travelTimeIntegral_const]
    congr 2
    push_cast
    ring
  · change case3Sol (fun _ ↦ a) (fun _ ↦ d) (fun _ ↦ cBar) s C₁ C₂ x 1 =
      case1Sol a d cBar s C₁ C₂ x 1
    simp only [case3Sol_apply_one, case1Sol_apply_one, case1Eig2_def, coeffTravelIntegral_const,
      travelTimeIntegral_const]
    congr 2
    push_cast
    ring

end Case3

end Papers.arxiv_2412_05399
