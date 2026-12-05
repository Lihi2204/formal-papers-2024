module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jue Wang, Yujie Wang, Lei Zhang, Enxi
   Zheng, "Near-field reconstruction of periodic structures with superimposed illumination",
   arXiv:2404.07763 (v1), https://arxiv.org/abs/2404.07763. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Near-Field Periodic Grating Reconstruction Algorithm (Section 3.2)

Formalization of the truncated trigonometric Fourier profile parameterization, phase and phaseless
near-field objective functionals and their exact gradients, and the Broyden family quasi-Newton
reconstruction algorithm from Section 3.2 of *Near-field reconstruction of periodic structures
with superimposed illumination*.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_07763

open Matrix
open scoped Real BigOperators

/-! ### 1. Truncated Fourier Grating Profile and Coefficient Recovery -/

section FourierProfile

/-- Truncated trigonometric Fourier grating profile of order `M` parameterized by
`γ : Fin (2 * M + 1) → ℝ`. -/
noncomputable def fourierProfile (M : ℕ) (γ : Fin (2 * M + 1) → ℝ) (x : ℝ) : ℝ :=
  γ 0 + ∑ k : Fin M, (γ ⟨2 * k.1 + 1, by omega⟩ * Real.cos (((k.1 : ℝ) + 1) * x) +
    γ ⟨2 * k.1 + 2, by omega⟩ * Real.sin (((k.1 : ℝ) + 1) * x))

theorem fourierProfile_def (M : ℕ) (γ : Fin (2 * M + 1) → ℝ) :
    fourierProfile M γ = fun x : ℝ ↦ γ 0 + ∑ k : Fin M,
      (γ ⟨2 * k.1 + 1, by omega⟩ * Real.cos (((k.1 : ℝ) + 1) * x) +
        γ ⟨2 * k.1 + 2, by omega⟩ * Real.sin (((k.1 : ℝ) + 1) * x)) := by rfl

@[simp] theorem fourierProfile_apply (M : ℕ) (γ : Fin (2 * M + 1) → ℝ) (x : ℝ) :
    fourierProfile M γ x = γ 0 + ∑ k : Fin M,
      (γ ⟨2 * k.1 + 1, by omega⟩ * Real.cos (((k.1 : ℝ) + 1) * x) +
        γ ⟨2 * k.1 + 2, by omega⟩ * Real.sin (((k.1 : ℝ) + 1) * x)) := by rfl

/-- Representation of `fourierProfile` indexed over `(Finset.range M).attach`. -/
theorem fourierProfile_eq_sum_range (M : ℕ) (γ : Fin (2 * M + 1) → ℝ) (x : ℝ) :
    fourierProfile M γ x = γ 0 + ∑ k ∈ (Finset.range M).attach,
      (γ ⟨2 * k.1 + 1, by have hk := Finset.mem_range.mp k.2; omega⟩ *
          Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) +
        γ ⟨2 * k.1 + 2, by have hk := Finset.mem_range.mp k.2; omega⟩ *
          Real.sin (((k.1 + 1 : ℕ) : ℝ) * x)) := by
  rw [fourierProfile_apply]; congr 1
  refine Finset.sum_bij (fun k _ ↦ ⟨k.1, Finset.mem_range.mpr k.2⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg Subtype.val h))
    (fun k _ ↦ ⟨⟨k.1, Finset.mem_range.mp k.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ by
      push_cast; rfl

/-- The truncated Fourier grating profile `fourierProfile M γ` is `2 * π`-periodic. -/
theorem fourierProfile_periodic (M : ℕ) (γ : Fin (2 * M + 1) → ℝ) :
    Function.Periodic (fourierProfile M γ) (2 * Real.pi) := by
  intro x; simp only [fourierProfile_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : ((k.1 : ℝ) + 1) * (x + 2 * Real.pi) =
      ((k.1 : ℝ) + 1) * x + ((k.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [hmul, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Smoothness of `fourierProfile M γ` of arbitrary order `n`. -/
theorem contDiff_fourierProfile (M : ℕ) (γ : Fin (2 * M + 1) → ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fourierProfile M γ) := by
  rw [fourierProfile_def]; refine contDiff_const.add (ContDiff.sum fun k _ ↦ ?_)
  have hlin : ContDiff ℝ n (fun x : ℝ ↦ ((k.1 : ℝ) + 1) * x) := contDiff_const.mul contDiff_id
  exact (contDiff_const.mul (Real.contDiff_cos.comp hlin)).add
    (contDiff_const.mul (Real.contDiff_sin.comp hlin))

/-- Continuity of `fourierProfile M γ`. -/
theorem continuous_fourierProfile (M : ℕ) (γ : Fin (2 * M + 1) → ℝ) :
    Continuous (fourierProfile M γ) := (contDiff_fourierProfile M γ 0).continuous

/-- Zeroth Fourier cosine average over `[-π, π]`. -/
noncomputable def fourierCoeffZero (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ x in (-Real.pi)..Real.pi, f x

theorem fourierCoeffZero_def :
    fourierCoeffZero = fun f : ℝ → ℝ ↦ (1 / (2 * Real.pi)) * ∫ x in (-Real.pi)..Real.pi, f x :=
  by rfl

@[simp] theorem fourierCoeffZero_apply (f : ℝ → ℝ) :
    fourierCoeffZero f = (1 / (2 * Real.pi)) * ∫ x in (-Real.pi)..Real.pi, f x := by rfl

/-- `k`-th Fourier cosine coefficient over `[-π, π]`. -/
noncomputable def fourierCoeffCos (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.cos ((k : ℝ) * x)

theorem fourierCoeffCos_def (f : ℝ → ℝ) : fourierCoeffCos f = fun k : ℕ ↦
    (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.cos ((k : ℝ) * x) := by rfl

@[simp] theorem fourierCoeffCos_apply (f : ℝ → ℝ) (k : ℕ) : fourierCoeffCos f k =
    (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.cos ((k : ℝ) * x) := by rfl

/-- `k`-th Fourier sine coefficient over `[-π, π]`. -/
noncomputable def fourierCoeffSin (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.sin ((k : ℝ) * x)

theorem fourierCoeffSin_def (f : ℝ → ℝ) : fourierCoeffSin f = fun k : ℕ ↦
    (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.sin ((k : ℝ) * x) := by rfl

@[simp] theorem fourierCoeffSin_apply (f : ℝ → ℝ) (k : ℕ) : fourierCoeffSin f k =
    (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, f x * Real.sin ((k : ℝ) * x) := by rfl

private lemma integral_cos_int_mul_neg_pi_pi (n : ℤ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * x) = if n = 0 then 2 * Real.pi else 0 := by
  by_cases hn : n = 0
  · subst hn; simp; ring
  · have hmul : (n : ℝ) * ∫ x in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * x) =
        ∫ x in ((n : ℝ) * (-Real.pi))..((n : ℝ) * Real.pi), Real.cos x := by simp
    rw [integral_cos] at hmul
    have hsin1 : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi n
    have hsin2 : Real.sin ((n : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, Real.sin_neg, hsin1, neg_zero]
    rw [hsin1, hsin2, sub_zero] at hmul
    simp [hn, (mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr hn)]

private lemma integral_cos_nat_succ_neg_pi_pi (n : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos (((n + 1 : ℕ) : ℝ) * x) = 0 := by
  have hc := integral_cos_int_mul_neg_pi_pi ((n + 1 : ℕ) : ℤ)
  rw [ite_eq_right_iff.mpr (by omega), Int.cast_natCast] at hc; exact hc

private lemma integral_sin_nat_mul_neg_pi_pi (n : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * x) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (fun x ↦ Real.sin ((n : ℝ) * x)) (a := -Real.pi) (b := Real.pi)
  simp only [neg_neg, mul_neg, Real.sin_neg, intervalIntegral.integral_neg] at h; linarith

private lemma integral_half_cos_diff_pm_sum (s : ℝ) (j k : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, (1 / 2 : ℝ) *
      (Real.cos (((j : ℤ) - (k : ℤ) : ℤ) * x) +
        s * Real.cos (((j : ℤ) + (k : ℤ) : ℤ) * x)) =
      if j = k then (if j = 0 then (1 + s) * Real.pi else Real.pi) else 0 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_cos_int_mul_neg_pi_pi,
    integral_cos_int_mul_neg_pi_pi]
  split_ifs <;> first | omega | ring

private lemma integral_cos_mul_cos_neg_pi_pi (j k : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x) =
      if j = k then (if j = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hid : (fun x : ℝ ↦ Real.cos ((j : ℝ) * x) * Real.cos ((k : ℝ) * x)) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.cos (((j : ℤ) - (k : ℤ) : ℤ) * x) +
        1 * Real.cos (((j : ℤ) + (k : ℤ) : ℤ) * x)) := by
    ext x; have h := Real.two_mul_cos_mul_cos ((j : ℝ) * x) ((k : ℝ) * x)
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, sub_mul, add_mul]; linarith
  rw [hid, integral_half_cos_diff_pm_sum]; split_ifs <;> ring

private lemma integral_sin_mul_sin_neg_pi_pi (j k : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, Real.sin ((j : ℝ) * x) * Real.sin ((k : ℝ) * x) =
      if j = k then (if j = 0 then 0 else Real.pi) else 0 := by
  have hid : (fun x : ℝ ↦ Real.sin ((j : ℝ) * x) * Real.sin ((k : ℝ) * x)) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.cos (((j : ℤ) - (k : ℤ) : ℤ) * x) +
        (-1 : ℝ) * Real.cos (((j : ℤ) + (k : ℤ) : ℤ) * x)) := by
    ext x; have h := Real.two_mul_sin_mul_sin ((j : ℝ) * x) ((k : ℝ) * x)
    simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, sub_mul, add_mul]; linarith
  rw [hid, integral_half_cos_diff_pm_sum]; split_ifs <;> ring

private lemma integral_cos_mul_sin_neg_pi_pi (j k : ℕ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((j : ℝ) * x) * Real.sin ((k : ℝ) * x) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (fun x ↦ Real.cos ((j : ℝ) * x) * Real.sin ((k : ℝ) * x)) (a := -Real.pi) (b := Real.pi)
  simp only [neg_neg, mul_neg, Real.cos_neg, Real.sin_neg, mul_neg,
    intervalIntegral.integral_neg] at h; linarith

private lemma integral_fourierProfile_mul (M : ℕ) (γ : Fin (2 * M + 1) → ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in (-Real.pi)..Real.pi, fourierProfile M γ x * g x =
      γ 0 * (∫ x in (-Real.pi)..Real.pi, g x) + ∑ j : Fin M,
        (γ ⟨2 * j.1 + 1, by omega⟩ *
            (∫ x in (-Real.pi)..Real.pi, Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * g x) +
          γ ⟨2 * j.1 + 2, by omega⟩ *
            (∫ x in (-Real.pi)..Real.pi, Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * g x)) := by
  have hfun : (fun x : ℝ ↦ fourierProfile M γ x * g x) =
      fun x : ℝ ↦ γ 0 * g x + ∑ j : Fin M,
        (γ ⟨2 * j.1 + 1, by omega⟩ * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * x) * g x) +
          γ ⟨2 * j.1 + 2, by omega⟩ * (Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * g x)) := by
    ext x; simp only [fourierProfile_apply, add_mul, Finset.sum_mul, Nat.cast_add, Nat.cast_one]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun _ _ ↦
      (by fun_prop : Continuous _).intervalIntegrable _ _)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Recovering the constant Fourier mode `γ 0` from `fourierProfile M γ`. -/
theorem fourierCoeffZero_fourierProfile (M : ℕ) (γ : Fin (2 * M + 1) → ℝ) :
    fourierCoeffZero (fourierProfile M γ) = γ 0 := by
  rw [fourierCoeffZero_apply]
  have hmul := integral_fourierProfile_mul M γ (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add,
    integral_cos_nat_succ_neg_pi_pi, integral_sin_nat_mul_neg_pi_pi, mul_zero, add_zero,
    Finset.sum_const_zero] at hmul
  rw [hmul]; field_simp [Real.pi_ne_zero]; ring

/-- Recovering the `k`-th cosine Fourier coefficient `γ (2 * k + 1)` from `fourierProfile M γ`. -/
theorem fourierCoeffCos_fourierProfile (M : ℕ) (γ : Fin (2 * M + 1) → ℝ) (k : Fin M) :
    fourierCoeffCos (fourierProfile M γ) (k.1 + 1) = γ ⟨2 * k.1 + 1, by omega⟩ := by
  rw [fourierCoeffCos_apply, integral_fourierProfile_mul M γ (by fun_prop),
    integral_cos_nat_succ_neg_pi_pi, mul_zero]
  trans (1 / Real.pi) *
      (0 + ∑ j : Fin M, if j = k then γ ⟨2 * k.1 + 1, by omega⟩ * Real.pi else 0)
  · congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsc : ∫ x in (-Real.pi)..Real.pi,
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
      simpa only [mul_comm] using integral_cos_mul_sin_neg_pi_pi (k.1 + 1) (j.1 + 1)
    rw [integral_cos_mul_cos_neg_pi_pi, hsc, mul_zero, add_zero]
    by_cases h : j = k
    · subst h; simp
    · simp [Fin.val_inj, h]
  · simp only [zero_add, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [Real.pi_ne_zero]

/-- Recovering the `k`-th sine Fourier coefficient `γ (2 * k + 2)` from `fourierProfile M γ`. -/
theorem fourierCoeffSin_fourierProfile (M : ℕ) (γ : Fin (2 * M + 1) → ℝ) (k : Fin M) :
    fourierCoeffSin (fourierProfile M γ) (k.1 + 1) = γ ⟨2 * k.1 + 2, by omega⟩ := by
  rw [fourierCoeffSin_apply, integral_fourierProfile_mul M γ (by fun_prop),
    integral_sin_nat_mul_neg_pi_pi, mul_zero]
  trans (1 / Real.pi) *
      (0 + ∑ j : Fin M, if j = k then γ ⟨2 * k.1 + 2, by omega⟩ * Real.pi else 0)
  · congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_cos_mul_sin_neg_pi_pi, mul_zero, zero_add, integral_sin_mul_sin_neg_pi_pi]
    by_cases h : j = k
    · subst h; simp
    · simp [Fin.val_inj, h]
  · simp only [zero_add, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [Real.pi_ne_zero]

end FourierProfile

/-! ### 2. Phase Continuous and Discrete Objectives and Exact Gradients -/

section PhaseObjective

/-- Continuous `L^2` phase misfit functional `\int_0^{2\pi} |P(\gamma)(x) - u^{mes}(x)|^2 dx`. -/
noncomputable def phaseContinuousObjective {d : ℕ}
    (P : (Fin d → ℝ) → ℝ → ℂ) (umes : ℝ → ℂ) (γ : Fin d → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ‖P γ x - umes x‖ ^ 2
theorem phaseContinuousObjective_def {d : ℕ} (P : (Fin d → ℝ) → ℝ → ℂ) (umes : ℝ → ℂ) :
    phaseContinuousObjective P umes = fun γ : Fin d → ℝ ↦
      ∫ x in (0 : ℝ)..(2 * Real.pi), ‖P γ x - umes x‖ ^ 2 := by rfl
@[simp] theorem phaseContinuousObjective_apply {d : ℕ}
    (P : (Fin d → ℝ) → ℝ → ℂ) (umes : ℝ → ℂ) (γ : Fin d → ℝ) :
    phaseContinuousObjective P umes γ =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ‖P γ x - umes x‖ ^ 2 := by rfl
/-- Nonnegativity of `phaseContinuousObjective`. -/
theorem phaseContinuousObjective_nonneg {d : ℕ}
    (P : (Fin d → ℝ) → ℝ → ℂ) (umes : ℝ → ℂ) (γ : Fin d → ℝ) :
    0 ≤ phaseContinuousObjective P umes γ :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _

/-- Variational minimizer predicate for the continuous phase objective. -/
def IsPhaseContinuousMinimizer {d : ℕ}
    (P : (Fin d → ℝ) → ℝ → ℂ) (umes : ℝ → ℂ) (γStar : Fin d → ℝ) : Prop :=
  ∀ γ : Fin d → ℝ, phaseContinuousObjective P umes γStar ≤ phaseContinuousObjective P umes γ
theorem isPhaseContinuousMinimizer_def {d : ℕ} (P : (Fin d → ℝ) → ℝ → ℂ) (umes : ℝ → ℂ) :
    IsPhaseContinuousMinimizer P umes = fun γStar : Fin d → ℝ ↦
      ∀ γ : Fin d → ℝ,
        phaseContinuousObjective P umes γStar ≤ phaseContinuousObjective P umes γ := by rfl
@[simp] theorem isPhaseContinuousMinimizer_iff {d : ℕ}
    (P : (Fin d → ℝ) → ℝ → ℂ) (umes : ℝ → ℂ) (γStar : Fin d → ℝ) :
    IsPhaseContinuousMinimizer P umes γStar ↔
      ∀ γ : Fin d → ℝ,
        phaseContinuousObjective P umes γStar ≤ phaseContinuousObjective P umes γ := by rfl

/-- Uniform observation grid coordinate `x_m = 2 * π * m / N`. -/
noncomputable def observationPoint (N m : ℕ) : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
theorem observationPoint_def (N : ℕ) :
    observationPoint N = fun m : ℕ ↦ 2 * Real.pi * (m : ℝ) / (N : ℝ) := by rfl
@[simp] theorem observationPoint_apply (N m : ℕ) :
    observationPoint N m = 2 * Real.pi * (m : ℝ) / (N : ℝ) := by rfl

/-- Discrete forward trace operator obtained by sampling `P γ` at `x_m = 2 * π * (m + 1) / N`. -/
noncomputable def discreteForwardOp {d : ℕ} (N : ℕ)
    (P : (Fin d → ℝ) → ℝ → ℂ) (γ : Fin d → ℝ) (m : Fin N) : ℂ :=
  P γ (observationPoint N (m.1 + 1))
theorem discreteForwardOp_def {d : ℕ} (N : ℕ) (P : (Fin d → ℝ) → ℝ → ℂ) (γ : Fin d → ℝ) :
    discreteForwardOp N P γ = fun m : Fin N ↦ P γ (observationPoint N (m.1 + 1)) := by rfl
@[simp] theorem discreteForwardOp_apply {d : ℕ} (N : ℕ)
    (P : (Fin d → ℝ) → ℝ → ℂ) (γ : Fin d → ℝ) (m : Fin N) :
    discreteForwardOp N P γ m = P γ (observationPoint N (m.1 + 1)) := by rfl

section DiscretePhase

variable {d : ℕ} (N : ℕ) (P : (Fin d → ℝ) → Fin N → ℂ) (umes : Fin N → ℂ)

/-- Discrete phase objective function `(1 / N) * ∑ m, ‖P γ m - umes m‖ ^ 2`. -/
noncomputable def phaseDiscreteObjective (γ : Fin d → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ m : Fin N, ‖P γ m - umes m‖ ^ 2
theorem phaseDiscreteObjective_def : phaseDiscreteObjective N P umes = fun γ : Fin d → ℝ ↦
    (1 / (N : ℝ)) * ∑ m : Fin N, ‖P γ m - umes m‖ ^ 2 := by rfl
@[simp] theorem phaseDiscreteObjective_apply (γ : Fin d → ℝ) : phaseDiscreteObjective N P umes γ =
    (1 / (N : ℝ)) * ∑ m : Fin N, ‖P γ m - umes m‖ ^ 2 := by rfl
/-- Nonnegativity of `phaseDiscreteObjective`. -/
theorem phaseDiscreteObjective_nonneg (γ : Fin d → ℝ) : 0 ≤ phaseDiscreteObjective N P umes γ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Partial derivative formula for the discrete phase objective with respect to `γ_j`. -/
noncomputable def partialDeriv_phaseDiscreteObjective (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (j : Fin d) : ℝ :=
  ((2 : ℝ) / (N : ℝ)) * ∑ m : Fin N, (star (P γ m - umes m) * dP m j).re
theorem partialDeriv_phaseDiscreteObjective_def (γ : Fin d → ℝ) (dP : Fin N → Fin d → ℂ) :
    partialDeriv_phaseDiscreteObjective N P umes γ dP = fun j : Fin d ↦
      ((2 : ℝ) / (N : ℝ)) * ∑ m : Fin N, (star (P γ m - umes m) * dP m j).re := by rfl
@[simp] theorem partialDeriv_phaseDiscreteObjective_apply (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (j : Fin d) :
    partialDeriv_phaseDiscreteObjective N P umes γ dP j =
      ((2 : ℝ) / (N : ℝ)) * ∑ m : Fin N, (star (P γ m - umes m) * dP m j).re := by rfl
/-- Equivalence with the real part of the scaled complex sum. -/
theorem partialDeriv_phaseDiscreteObjective_eq_re (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (j : Fin d) :
    partialDeriv_phaseDiscreteObjective N P umes γ dP j =
      ((((2 : ℝ) / (N : ℝ) : ℝ) : ℂ) * ∑ m : Fin N, star (P γ m - umes m) * dP m j).re := by
  rw [partialDeriv_phaseDiscreteObjective_apply, Complex.re_ofReal_mul, Complex.re_sum]

/-- Gradient vector `∇ C(γ)` of the discrete phase objective. -/
noncomputable def grad_phaseDiscreteObjective (γ : Fin d → ℝ) (dP : Fin N → Fin d → ℂ) :
    Fin d → ℝ :=
  fun j ↦ partialDeriv_phaseDiscreteObjective N P umes γ dP j
theorem grad_phaseDiscreteObjective_def (γ : Fin d → ℝ) (dP : Fin N → Fin d → ℂ) :
    grad_phaseDiscreteObjective N P umes γ dP =
      fun j : Fin d ↦ partialDeriv_phaseDiscreteObjective N P umes γ dP j := by rfl
@[simp] theorem grad_phaseDiscreteObjective_apply (γ : Fin d → ℝ) (dP : Fin N → Fin d → ℂ)
    (j : Fin d) :
    grad_phaseDiscreteObjective N P umes γ dP j =
      partialDeriv_phaseDiscreteObjective N P umes γ dP j := by rfl

end DiscretePhase

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (star (f t) * f').re) t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : HasDerivAt (fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im)
      (2 * (f t).re * f'.re + 2 * (f t).im * f'.im) t := by
    convert (hre.mul hre).add (him.mul him) using 1; ring
  have hval : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im := by
    ext s; rw [Complex.sq_norm, Complex.normSq_apply]
  have hder : 2 * (f t).re * f'.re + 2 * (f t).im * f'.im = 2 * (star (f t) * f').re := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hval, ← hder]; exact hsq

private lemma hasFDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {f' : E →L[ℝ] ℂ} {x : E} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ ‖f y‖ ^ 2)
      ((2 * (f x).re) • Complex.reCLM.comp f' + (2 * (f x).im) • Complex.imCLM.comp f') x := by
  have hre : HasFDerivAt (fun y ↦ (f y).re) (Complex.reCLM.comp f') x :=
    Complex.reCLM.hasFDerivAt.comp x hf
  have him : HasFDerivAt (fun y ↦ (f y).im) (Complex.imCLM.comp f') x :=
    Complex.imCLM.hasFDerivAt.comp x hf
  have hsq : HasFDerivAt (fun y ↦ (f y).re * (f y).re + (f y).im * (f y).im)
      ((2 * (f x).re) • Complex.reCLM.comp f' + (2 * (f x).im) • Complex.imCLM.comp f') x := by
    convert (hre.mul hre).add (him.mul him) using 1
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul]; ring
  have hval : (fun y ↦ ‖f y‖ ^ 2) = fun y ↦ (f y).re * (f y).re + (f y).im * (f y).im := by
    ext y; rw [Complex.sq_norm, Complex.normSq_apply]
  rwa [hval]

private lemma fderiv_norm_sq_complex_apply {z w : ℂ} :
    2 * z.re * w.re + 2 * z.im * w.im = 2 * (star z * w).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma clm_eq_sum_proj {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (g : Fin d → ℝ)
    (h : ∀ j : Fin d, L (Pi.single j 1) = g j) :
    L = ∑ j : Fin d, g j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j := by
  ext v; have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, h, mul_comm]

/-- Exact directional derivative of `phaseDiscreteObjective` along coordinate `j`. -/
theorem hasDerivAt_phaseDiscreteObjective_coord {d : ℕ} (N : ℕ)
    (P : (Fin d → ℝ) → Fin N → ℂ) (umes : Fin N → ℂ) (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (j : Fin d)
    (hP : ∀ m : Fin N, HasDerivAt (fun t : ℝ ↦ P (γ + t • Pi.single j 1) m) (dP m j) 0) :
    HasDerivAt (fun t : ℝ ↦ phaseDiscreteObjective N P umes (γ + t • Pi.single j 1))
      (partialDeriv_phaseDiscreteObjective N P umes γ dP j) 0 := by
  have hterm : ∀ m : Fin N, HasDerivAt (fun t : ℝ ↦ ‖P (γ + t • Pi.single j 1) m - umes m‖ ^ 2)
      (2 * (star (P γ m - umes m) * dP m j).re) 0 := fun m ↦ by
    simpa only [zero_smul, add_zero] using hasDerivAt_norm_sq_complex ((hP m).sub_const (umes m))
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hterm m
  have heq : (fun t : ℝ ↦ phaseDiscreteObjective N P umes (γ + t • Pi.single j 1)) =
      fun t : ℝ ↦ (1 / (N : ℝ)) * ∑ m : Fin N, ‖P (γ + t • Pi.single j 1) m - umes m‖ ^ 2 :=
    rfl
  rw [heq]; convert hsum.const_mul (1 / (N : ℝ)) using 1
  rw [partialDeriv_phaseDiscreteObjective_apply, ← Finset.mul_sum]; ring

/-- Exact Fréchet derivative of `phaseDiscreteObjective` on `Fin d → ℝ`, matching
`grad_phaseDiscreteObjective`. -/
theorem hasFDerivAt_phaseDiscreteObjective {d : ℕ} (N : ℕ)
    (P : (Fin d → ℝ) → Fin N → ℂ) (umes : Fin N → ℂ) (γ : Fin d → ℝ)
    (dP : Fin N → (Fin d → ℝ) →L[ℝ] ℂ)
    (hP : ∀ m : Fin N, HasFDerivAt (fun γ' ↦ P γ' m) (dP m) γ) :
    HasFDerivAt (phaseDiscreteObjective N P umes)
      (∑ j : Fin d,
        partialDeriv_phaseDiscreteObjective N P umes γ (fun m k ↦ dP m (Pi.single k 1)) j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) γ := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := (1 / (N : ℝ)) • ∑ m : Fin N,
    ((2 * (P γ m - umes m).re) • Complex.reCLM.comp (dP m) +
      (2 * (P γ m - umes m).im) • Complex.imCLM.comp (dP m))
  have hL : HasFDerivAt (phaseDiscreteObjective N P umes) L γ := by
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
      hasFDerivAt_norm_sq_complex ((hP m).sub_const (umes m))
    convert hsum.const_smul (1 / (N : ℝ)) using 1; ext γ'; simp [phaseDiscreteObjective_apply]
  have hLeq := clm_eq_sum_proj L
    (partialDeriv_phaseDiscreteObjective N P umes γ fun m k ↦ dP m (Pi.single k 1)) fun j ↦ by
      simp only [L, sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
        partialDeriv_phaseDiscreteObjective_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [fderiv_norm_sq_complex_apply (z := P γ m - umes m) (w := dP m (Pi.single j 1))]; ring
  rwa [← hLeq]

end PhaseObjective

/-! ### 3. Phaseless Observable, Objective, and Exact Gradients -/

section PhaselessObjective

section ObsDefs

variable {d : ℕ} (N : ℕ) (P : (Fin d → ℝ) → Fin N → ℂ)

/-- Phaseless intensity observable `Q_m(γ) = ‖P(γ)_m‖^2`. -/
noncomputable def phaselessObservable (γ : Fin d → ℝ) (m : Fin N) : ℝ := ‖P γ m‖ ^ 2
theorem phaselessObservable_def (γ : Fin d → ℝ) :
    phaselessObservable N P γ = fun m : Fin N ↦ ‖P γ m‖ ^ 2 := by rfl
@[simp] theorem phaselessObservable_apply (γ : Fin d → ℝ) (m : Fin N) :
    phaselessObservable N P γ m = ‖P γ m‖ ^ 2 := by rfl
/-- Product-conjugate representation `Q_m(γ) = P_m(γ) * conj(P_m(γ))`. -/
theorem phaselessObservable_eq_mul_conj (γ : Fin d → ℝ) (m : Fin N) :
    (phaselessObservable N P γ m : ℂ) = P γ m * star (P γ m) := by
  rw [phaselessObservable_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

/-- Partial derivative formula `2 * Re(conj(P_m(γ)) * ∂P_m/∂γ_j)` for `phaselessObservable`. -/
noncomputable def partialDeriv_phaselessObservable (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (m : Fin N) (j : Fin d) : ℝ :=
  2 * (star (P γ m) * dP m j).re
theorem partialDeriv_phaselessObservable_def (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (m : Fin N) :
    partialDeriv_phaselessObservable N P γ dP m = fun j : Fin d ↦
      2 * (star (P γ m) * dP m j).re := by rfl
@[simp] theorem partialDeriv_phaselessObservable_apply (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (m : Fin N) (j : Fin d) :
    partialDeriv_phaselessObservable N P γ dP m j = 2 * (star (P γ m) * dP m j).re := by rfl

end ObsDefs

/-- Exact directional derivative of `phaselessObservable` along coordinate `j`. -/
theorem hasDerivAt_phaselessObservable_coord {d : ℕ} (N : ℕ)
    (P : (Fin d → ℝ) → Fin N → ℂ) (γ : Fin d → ℝ) (dP : Fin N → Fin d → ℂ)
    (m : Fin N) (j : Fin d)
    (hP : HasDerivAt (fun t : ℝ ↦ P (γ + t • Pi.single j 1) m) (dP m j) 0) :
    HasDerivAt (fun t : ℝ ↦ phaselessObservable N P (γ + t • Pi.single j 1) m)
      (partialDeriv_phaselessObservable N P γ dP m j) 0 := by
  simpa only [phaselessObservable_apply, partialDeriv_phaselessObservable_apply, zero_smul,
    add_zero] using hasDerivAt_norm_sq_complex hP

/-- Exact Fréchet derivative of `γ ↦ phaselessObservable N P γ m`. -/
theorem hasFDerivAt_phaselessObservable {d : ℕ} (N : ℕ)
    (P : (Fin d → ℝ) → Fin N → ℂ) (γ : Fin d → ℝ)
    (dP : (Fin d → ℝ) →L[ℝ] ℂ) (m : Fin N)
    (hP : HasFDerivAt (fun γ' ↦ P γ' m) dP γ) :
    HasFDerivAt (fun γ' ↦ phaselessObservable N P γ' m)
      (∑ j : Fin d,
        partialDeriv_phaselessObservable N P γ (fun _ k ↦ dP (Pi.single k 1)) m j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) γ := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ :=
    (2 * (P γ m).re) • Complex.reCLM.comp dP + (2 * (P γ m).im) • Complex.imCLM.comp dP
  have hL : HasFDerivAt (fun γ' ↦ phaselessObservable N P γ' m) L γ := by
    simpa only [phaselessObservable_apply] using hasFDerivAt_norm_sq_complex hP
  have hLeq := clm_eq_sum_proj L
    (fun j ↦ partialDeriv_phaselessObservable N P γ (fun _ k ↦ dP (Pi.single k 1)) m j)
    fun j ↦ by
      simp only [L, add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_eq_mul, partialDeriv_phaselessObservable_apply]
      rw [fderiv_norm_sq_complex_apply (z := P γ m) (w := dP (Pi.single j 1))]
  rwa [← hLeq]

section DiscretePhaseless

variable {d : ℕ} (N : ℕ) (P : (Fin d → ℝ) → Fin N → ℂ) (umes : Fin N → ℂ)

/-- Discrete phaseless objective function `(1 / N) * ∑ m, (‖P γ m‖^2 - ‖umes m‖^2)^2`. -/
noncomputable def phaselessDiscreteObjective (γ : Fin d → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ m : Fin N, (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2) ^ 2
theorem phaselessDiscreteObjective_def : phaselessDiscreteObjective N P umes =
    fun γ : Fin d → ℝ ↦ (1 / (N : ℝ)) * ∑ m : Fin N, (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2) ^ 2 := by
  rfl
@[simp] theorem phaselessDiscreteObjective_apply (γ : Fin d → ℝ) :
    phaselessDiscreteObjective N P umes γ =
      (1 / (N : ℝ)) * ∑ m : Fin N, (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2) ^ 2 := by rfl
/-- Observable representation of `phaselessDiscreteObjective`. -/
theorem phaselessDiscreteObjective_eq_sum_observable (γ : Fin d → ℝ) :
    phaselessDiscreteObjective N P umes γ =
      (1 / (N : ℝ)) * ∑ m : Fin N, (phaselessObservable N P γ m - ‖umes m‖ ^ 2) ^ 2 := by rfl
/-- Nonnegativity of `phaselessDiscreteObjective`. -/
theorem phaselessDiscreteObjective_nonneg (γ : Fin d → ℝ) :
    0 ≤ phaselessDiscreteObjective N P umes γ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Partial derivative formula for the discrete phaseless objective with respect to `γ_j`. -/
noncomputable def partialDeriv_phaselessDiscreteObjective (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (j : Fin d) : ℝ :=
  ((2 : ℝ) / (N : ℝ)) * ∑ m : Fin N,
    (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2) * partialDeriv_phaselessObservable N P γ dP m j
theorem partialDeriv_phaselessDiscreteObjective_def (γ : Fin d → ℝ) (dP : Fin N → Fin d → ℂ) :
    partialDeriv_phaselessDiscreteObjective N P umes γ dP = fun j : Fin d ↦
      ((2 : ℝ) / (N : ℝ)) * ∑ m : Fin N,
        (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2) * partialDeriv_phaselessObservable N P γ dP m j := by
  rfl
@[simp] theorem partialDeriv_phaselessDiscreteObjective_apply (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (j : Fin d) :
    partialDeriv_phaselessDiscreteObjective N P umes γ dP j = ((2 : ℝ) / (N : ℝ)) * ∑ m : Fin N,
      (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2) * partialDeriv_phaselessObservable N P γ dP m j := by rfl
/-- Expanded form of `partialDeriv_phaselessDiscreteObjective` in terms of `P` and `dP`. -/
theorem partialDeriv_phaselessDiscreteObjective_eq (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (j : Fin d) :
    partialDeriv_phaselessDiscreteObjective N P umes γ dP j =
      ((4 : ℝ) / (N : ℝ)) * ∑ m : Fin N,
        (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2) * (star (P γ m) * dP m j).re := by
  simp only [partialDeriv_phaselessDiscreteObjective_apply,
    partialDeriv_phaselessObservable_apply]
  rw [Finset.sum_congr rfl fun m _ ↦ show (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2) *
      (2 * (star (P γ m) * dP m j).re) =
      2 * ((‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2) * (star (P γ m) * dP m j).re) from by ring,
    ← Finset.mul_sum]; ring

/-- Gradient vector `∇ C(γ)` of the discrete phaseless objective. -/
noncomputable def grad_phaselessDiscreteObjective (γ : Fin d → ℝ) (dP : Fin N → Fin d → ℂ) :
    Fin d → ℝ :=
  fun j ↦ partialDeriv_phaselessDiscreteObjective N P umes γ dP j
theorem grad_phaselessDiscreteObjective_def (γ : Fin d → ℝ) (dP : Fin N → Fin d → ℂ) :
    grad_phaselessDiscreteObjective N P umes γ dP =
      fun j : Fin d ↦ partialDeriv_phaselessDiscreteObjective N P umes γ dP j := by rfl
@[simp] theorem grad_phaselessDiscreteObjective_apply (γ : Fin d → ℝ) (dP : Fin N → Fin d → ℂ)
    (j : Fin d) :
    grad_phaselessDiscreteObjective N P umes γ dP j =
      partialDeriv_phaselessDiscreteObjective N P umes γ dP j := by rfl

end DiscretePhaseless

/-- Exact directional derivative of `phaselessDiscreteObjective` along coordinate `j`. -/
theorem hasDerivAt_phaselessDiscreteObjective_coord {d : ℕ} (N : ℕ)
    (P : (Fin d → ℝ) → Fin N → ℂ) (umes : Fin N → ℂ) (γ : Fin d → ℝ)
    (dP : Fin N → Fin d → ℂ) (j : Fin d)
    (hP : ∀ m : Fin N, HasDerivAt (fun t : ℝ ↦ P (γ + t • Pi.single j 1) m) (dP m j) 0) :
    HasDerivAt (fun t : ℝ ↦ phaselessDiscreteObjective N P umes (γ + t • Pi.single j 1))
      (partialDeriv_phaselessDiscreteObjective N P umes γ dP j) 0 := by
  have hterm : ∀ m : Fin N,
      HasDerivAt (fun t : ℝ ↦ (‖P (γ + t • Pi.single j 1) m‖ ^ 2 - ‖umes m‖ ^ 2) ^ 2)
        (2 * (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2) *
          partialDeriv_phaselessObservable N P γ dP m j) 0 := fun m ↦ by
    have hp := ((hasDerivAt_phaselessObservable_coord N P γ dP m j (hP m)).sub_const
      (‖umes m‖ ^ 2)).fun_pow 2
    simp only [phaselessObservable_apply, zero_smul, add_zero] at hp
    convert hp using 1; norm_num
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hterm m
  have heq : (fun t : ℝ ↦ phaselessDiscreteObjective N P umes (γ + t • Pi.single j 1)) =
      fun t : ℝ ↦
        (1 / (N : ℝ)) * ∑ m : Fin N, (‖P (γ + t • Pi.single j 1) m‖ ^ 2 - ‖umes m‖ ^ 2) ^ 2 :=
    rfl
  rw [heq]; convert hsum.const_mul (1 / (N : ℝ)) using 1
  rw [partialDeriv_phaselessDiscreteObjective_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Exact Fréchet derivative of `phaselessDiscreteObjective` on `Fin d → ℝ`, matching
`grad_phaselessDiscreteObjective`. -/
theorem hasFDerivAt_phaselessDiscreteObjective {d : ℕ} (N : ℕ)
    (P : (Fin d → ℝ) → Fin N → ℂ) (umes : Fin N → ℂ) (γ : Fin d → ℝ)
    (dP : Fin N → (Fin d → ℝ) →L[ℝ] ℂ)
    (hP : ∀ m : Fin N, HasFDerivAt (fun γ' ↦ P γ' m) (dP m) γ) :
    HasFDerivAt (phaselessDiscreteObjective N P umes)
      (∑ j : Fin d,
        partialDeriv_phaselessDiscreteObjective N P umes γ
          (fun m k ↦ dP m (Pi.single k 1)) j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) γ := by
  let dQ : Fin N → (Fin d → ℝ) →L[ℝ] ℝ := fun m ↦
    (2 * (P γ m).re) • Complex.reCLM.comp (dP m) + (2 * (P γ m).im) • Complex.imCLM.comp (dP m)
  let L : (Fin d → ℝ) →L[ℝ] ℝ := (1 / (N : ℝ)) • ∑ m : Fin N,
    (2 * (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2)) • dQ m
  have hL : HasFDerivAt (phaselessDiscreteObjective N P umes) L γ := by
    have hterm : ∀ m : Fin N,
        HasFDerivAt (fun γ' : Fin d → ℝ ↦ (‖P γ' m‖ ^ 2 - ‖umes m‖ ^ 2) ^ 2)
          ((2 * (‖P γ m‖ ^ 2 - ‖umes m‖ ^ 2)) • dQ m) γ := fun m ↦ by
      have hp := ((hasFDerivAt_norm_sq_complex (hP m)).sub_const (‖umes m‖ ^ 2)).pow 2
      convert hp using 1; ext v; simp [dQ]
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hterm m
    convert hsum.const_smul (1 / (N : ℝ)) using 1; ext γ'; simp [phaselessDiscreteObjective_apply]
  have hLeq := clm_eq_sum_proj L
    (partialDeriv_phaselessDiscreteObjective N P umes γ fun m k ↦ dP m (Pi.single k 1)) fun j ↦ by
      simp only [L, dQ, sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
        partialDeriv_phaselessDiscreteObjective_apply, partialDeriv_phaselessObservable_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [fderiv_norm_sq_complex_apply (z := P γ m) (w := dP m (Pi.single j 1))]; ring
  rwa [← hLeq]

end PhaselessObjective

/-! ### 4. Broyden Family Reconstruction Algorithm (Steps 1–4) -/

section BroydenAlgorithm

section MatrixUpdate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quasi-Newton search direction `p_k = -B_k⁻¹ *ᵥ g_k` (Algorithm Step 2). -/
noncomputable def broydenDirection (B : Matrix ι ι ℝ) (g : ι → ℝ) : ι → ℝ := -(B⁻¹ *ᵥ g)
theorem broydenDirection_def (B : Matrix ι ι ℝ) (g : ι → ℝ) :
    broydenDirection B g = -(B⁻¹ *ᵥ g) := by rfl
@[simp] theorem broydenDirection_apply (B : Matrix ι ι ℝ) (g : ι → ℝ) (i : ι) :
    broydenDirection B g i = -(B⁻¹ *ᵥ g) i := by rfl
/-- Strict descent property of `broydenDirection` for positive definite `B` and nonzero `g`. -/
theorem broydenDirection_descent {B : Matrix ι ι ℝ} {g : ι → ℝ}
    (hB : B.PosDef) (hg : g ≠ 0) : g ⬝ᵥ broydenDirection B g < 0 :=
  Optimization.dotProduct_neg_inv_mulVec_lt_zero hB hg

/-- Broyden family Hessian approximation update `B_{k+1}` interpolating BFGS (`φ = 0`) and
DFP (`φ = 1`) (Algorithm Step 4). -/
noncomputable def broydenMatrixUpdate (φ : ℝ) (B : Matrix ι ι ℝ) (s y : ι → ℝ) :
    Matrix ι ι ℝ :=
  (1 - φ) • (B + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y -
      (1 / (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec (B *ᵥ s) (s ᵥ* B)) +
    φ • ((1 - (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y s) * B *
      (1 - (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec s y) + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y)

theorem broydenMatrixUpdate_def (φ : ℝ) (B : Matrix ι ι ℝ) (s y : ι → ℝ) :
    broydenMatrixUpdate φ B s y =
      (1 - φ) • (B + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y -
          (1 / (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec (B *ᵥ s) (s ᵥ* B)) +
        φ • ((1 - (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y s) * B *
          (1 - (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec s y) +
          (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y) := by rfl

/-- At `φ = 0`, `broydenMatrixUpdate` reduces to the BFGS Hessian update. -/
theorem broydenMatrixUpdate_zero (B : Matrix ι ι ℝ) (s y : ι → ℝ) :
    broydenMatrixUpdate 0 B s y = B + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y -
      (1 / (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec (B *ᵥ s) (s ᵥ* B) := by
  simp [broydenMatrixUpdate_def]

/-- For symmetric `B`, `broydenMatrixUpdate 0 B s y` coincides with `Optimization.bfgsUpdate`. -/
theorem broydenMatrixUpdate_zero_of_isSymm {B : Matrix ι ι ℝ} (hB : B.IsSymm) (s y : ι → ℝ) :
    broydenMatrixUpdate 0 B s y = Optimization.bfgsUpdate B s y := by
  have hsB : s ᵥ* B = B *ᵥ s := by rw [← Matrix.mulVec_transpose, hB.eq]
  rw [broydenMatrixUpdate_zero, Optimization.bfgsUpdate_def, hsB]; abel

/-- At `φ = 1`, `broydenMatrixUpdate` reduces to the DFP Hessian update. -/
theorem broydenMatrixUpdate_one (B : Matrix ι ι ℝ) (s y : ι → ℝ) :
    broydenMatrixUpdate 1 B s y = (1 - (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y s) * B *
      (1 - (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec s y) + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y := by
  simp [broydenMatrixUpdate_def]

/-- `broydenMatrixUpdate 1 B s y` coincides with `Optimization.bfgsInvUpdate B y s`. -/
theorem broydenMatrixUpdate_one_eq_bfgsInvUpdate (B : Matrix ι ι ℝ) (s y : ι → ℝ) :
    broydenMatrixUpdate 1 B s y = Optimization.bfgsInvUpdate B y s := by
  rw [broydenMatrixUpdate_one, Optimization.bfgsInvUpdate_def, dotProduct_comm y s]

/-- Convex-combination identity linking `broydenMatrixUpdate` to `Optimization.bfgsUpdate` and
`Optimization.bfgsInvUpdate` for symmetric `B`. -/
theorem broydenMatrixUpdate_eq_convex_comb_of_isSymm (φ : ℝ) {B : Matrix ι ι ℝ}
    (hB : B.IsSymm) (s y : ι → ℝ) :
    broydenMatrixUpdate φ B s y =
      (1 - φ) • Optimization.bfgsUpdate B s y + φ • Optimization.bfgsInvUpdate B y s := by
  have hsB : s ᵥ* B = B *ᵥ s := by rw [← Matrix.mulVec_transpose, hB.eq]
  rw [broydenMatrixUpdate_def, Optimization.bfgsUpdate_def, Optimization.bfgsInvUpdate_def, hsB,
    dotProduct_comm y s]
  congr 1; congr 1; abel

/-- `broydenMatrixUpdate` preserves matrix symmetry. -/
theorem broydenMatrixUpdate_isSymm (φ : ℝ) {B : Matrix ι ι ℝ} (hB : B.IsSymm) (s y : ι → ℝ) :
    (broydenMatrixUpdate φ B s y).IsSymm := by
  rw [broydenMatrixUpdate_eq_convex_comb_of_isSymm φ hB s y]
  have h1 := Optimization.isSymm_bfgsUpdate hB s y
  have h2 := Optimization.isSymm_bfgsInvUpdate hB y s
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    h1.eq, h2.eq]

/-- Secant equation `(broydenMatrixUpdate φ B s y) *ᵥ s = y` whenever `y ⬝ᵥ s ≠ 0` and
`s ⬝ᵥ (B *ᵥ s) ≠ 0`. -/
theorem broydenMatrixUpdate_mulVec (φ : ℝ) (B : Matrix ι ι ℝ) {s y : ι → ℝ}
    (hys : y ⬝ᵥ s ≠ 0) (hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0) :
    broydenMatrixUpdate φ B s y *ᵥ s = y := by
  have hbfgs : (B + (1 / (y ⬝ᵥ s)) • Matrix.vecMulVec y y -
      (1 / (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec (B *ᵥ s) (s ᵥ* B)) *ᵥ s = y := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul,
      smul_smul, smul_smul, ← Matrix.dotProduct_mulVec]
    simp only [one_div, inv_mul_cancel₀ hys, inv_mul_cancel₀ hsBs, one_smul]; abel
  have hdfp := Optimization.bfgsInvUpdate_mulVec B (dotProduct_comm s y ▸ hys)
  rw [broydenMatrixUpdate_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    hbfgs, ← broydenMatrixUpdate_one, broydenMatrixUpdate_one_eq_bfgsInvUpdate, hdfp, ← add_smul]
  simp

/-- Hereditary positive definiteness of `broydenMatrixUpdate` for `φ ∈ [0, 1]` and
`0 < y ⬝ᵥ s`. -/
theorem broydenMatrixUpdate_posDef {φ : ℝ} {B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hB : B.PosDef) (hys : 0 < y ⬝ᵥ s) (hφ : φ ∈ Set.Icc 0 1) :
    (broydenMatrixUpdate φ B s y).PosDef := by
  have hs_ne : s ≠ 0 := fun hs0 ↦ by simp [hs0] at hys
  have h1 := Optimization.posDef_bfgsUpdate hB hs_ne hys
  have h2 := Optimization.posDef_bfgsInvUpdate hB (dotProduct_comm y s ▸ hys)
  rw [broydenMatrixUpdate_eq_convex_comb_of_isSymm φ hB.isHermitian.isSymm s y]
  rcases eq_or_lt_of_le hφ.1 with rfl | hφ0
  · simpa using h1
  · rcases eq_or_lt_of_le hφ.2 with rfl | hφ1
    · simpa using h2
    · exact (h1.smul (sub_pos.mpr hφ1)).add (h2.smul hφ0)

end MatrixUpdate

section Iteration

variable {d : ℕ}

/-- Exact nonnegative-ray line search optimality condition (Algorithm Step 3). -/
def IsExactLineSearchStep (C : (Fin d → ℝ) → ℝ) (γ p : Fin d → ℝ) (α : ℝ) : Prop :=
  0 ≤ α ∧ ∀ t : ℝ, 0 ≤ t → C (γ + α • p) ≤ C (γ + t • p)
theorem isExactLineSearchStep_def (C : (Fin d → ℝ) → ℝ) (γ p : Fin d → ℝ) :
    IsExactLineSearchStep C γ p = fun α : ℝ ↦
      0 ≤ α ∧ ∀ t : ℝ, 0 ≤ t → C (γ + α • p) ≤ C (γ + t • p) := by rfl
@[simp] theorem isExactLineSearchStep_iff (C : (Fin d → ℝ) → ℝ) (γ p : Fin d → ℝ) (α : ℝ) :
    IsExactLineSearchStep C γ p α ↔
      0 ≤ α ∧ ∀ t : ℝ, 0 ≤ t → C (γ + α • p) ≤ C (γ + t • p) := by rfl

section Sequence

variable (φ : ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ))
  (stepSize : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)

/-- Single Broyden family quasi-Newton step `(γ_k, B_k) ↦ (γ_{k+1}, B_{k+1})`. -/
noncomputable def broydenStep (state : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ :=
  let γ := state.1; let B := state.2; let g := grad γ
  let p := broydenDirection B g; let s := stepSize γ p • p
  (γ + s, broydenMatrixUpdate φ B s (grad (γ + s) - g))
theorem broydenStep_def : broydenStep φ grad stepSize =
    fun state : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
      let γ := state.1; let B := state.2; let g := grad γ
      let p := broydenDirection B g; let s := stepSize γ p • p
      (γ + s, broydenMatrixUpdate φ B s (grad (γ + s) - g)) := by rfl
@[simp] theorem broydenStep_apply (state : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ) :
    broydenStep φ grad stepSize state =
      let γ := state.1; let B := state.2; let g := grad γ
      let p := broydenDirection B g; let s := stepSize γ p • p
      (γ + s, broydenMatrixUpdate φ B s (grad (γ + s) - g)) := by rfl

section Init

variable (γ₀ : Fin d → ℝ) (B₀ : Matrix (Fin d) (Fin d) ℝ)

/-- Recursive state sequence `(γ^(k), B_k)` generated by Steps 1–4 of the Broyden algorithm. -/
noncomputable def broydenState : ℕ → (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (γ₀, B₀)
  | k + 1 => broydenStep φ grad stepSize (broydenState k)
@[simp] theorem broydenState_zero : broydenState φ grad stepSize γ₀ B₀ 0 = (γ₀, B₀) := by rfl
@[simp] theorem broydenState_succ (k : ℕ) : broydenState φ grad stepSize γ₀ B₀ (k + 1) =
    broydenStep φ grad stepSize (broydenState φ grad stepSize γ₀ B₀ k) := by rfl

/-- Sequence of Fourier coefficient iterates `γ^(k)` produced by the Broyden algorithm. -/
noncomputable def broydenIterate (k : ℕ) : Fin d → ℝ :=
  (broydenState φ grad stepSize γ₀ B₀ k).1
/-- Sequence of Hessian approximation matrices `B_k` produced by the Broyden algorithm. -/
noncomputable def broydenHessian (k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (broydenState φ grad stepSize γ₀ B₀ k).2
@[simp] theorem broydenIterate_zero : broydenIterate φ grad stepSize γ₀ B₀ 0 = γ₀ := by rfl
@[simp] theorem broydenHessian_zero : broydenHessian φ grad stepSize γ₀ B₀ 0 = B₀ := by rfl
/-- Update equation for `broydenIterate` at step `k + 1`. -/
theorem broydenIterate_succ (k : ℕ) :
    let γ := broydenIterate φ grad stepSize γ₀ B₀ k
    let p := broydenDirection (broydenHessian φ grad stepSize γ₀ B₀ k) (grad γ)
    broydenIterate φ grad stepSize γ₀ B₀ (k + 1) = γ + stepSize γ p • p := by rfl
/-- Update equation for `broydenHessian` at step `k + 1`. -/
theorem broydenHessian_succ (k : ℕ) :
    let γ := broydenIterate φ grad stepSize γ₀ B₀ k
    let B := broydenHessian φ grad stepSize γ₀ B₀ k
    let s := broydenIterate φ grad stepSize γ₀ B₀ (k + 1) - γ
    let y := grad (broydenIterate φ grad stepSize γ₀ B₀ (k + 1)) - grad γ
    broydenHessian φ grad stepSize γ₀ B₀ (k + 1) = broydenMatrixUpdate φ B s y := by
  dsimp only; simp only [broydenIterate, broydenHessian, broydenState_succ, broydenStep_apply,
    add_sub_cancel_left]

end Init

end Sequence

/-- Euclidean `ℓ^2` step norm `‖γ₁ - γ₀‖_2` used in the stopping test (Step 4). -/
noncomputable def broydenStepNorm (γ₁ γ₀ : Fin d → ℝ) : ℝ := ‖WithLp.toLp 2 (γ₁ - γ₀)‖
theorem broydenStepNorm_def (γ₁ : Fin d → ℝ) :
    broydenStepNorm γ₁ = fun γ₀ : Fin d → ℝ ↦ ‖WithLp.toLp 2 (γ₁ - γ₀)‖ := by rfl
@[simp] theorem broydenStepNorm_apply (γ₁ γ₀ : Fin d → ℝ) :
    broydenStepNorm γ₁ γ₀ = ‖WithLp.toLp 2 (γ₁ - γ₀)‖ := by rfl
/-- Squared Euclidean `ℓ^2` step norm identity. -/
theorem broydenStepNorm_sq_eq (γ₁ γ₀ : Fin d → ℝ) :
    broydenStepNorm γ₁ γ₀ ^ 2 = ∑ i : Fin d, (γ₁ i - γ₀ i) ^ 2 := by
  rw [broydenStepNorm_apply, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
/-- Explicit square-root expression for `broydenStepNorm`. -/
theorem broydenStepNorm_eq_sqrt (γ₁ γ₀ : Fin d → ℝ) :
    broydenStepNorm γ₁ γ₀ = Real.sqrt (∑ i : Fin d, (γ₁ i - γ₀ i) ^ 2) := by
  rw [← broydenStepNorm_sq_eq]; exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- First iteration index `k ≤ itMax` triggering either `‖γ^(k+1) - γ^(k)‖_2 ≤ ε` or
reaching the maximum iteration cap `itMax`. -/
noncomputable def broydenStopStep (ε : ℝ) (itMax : ℕ) (γSeq : ℕ → Fin d → ℝ) : ℕ :=
  Nat.find (⟨itMax, Or.inl rfl⟩ :
    ∃ k : ℕ, k = itMax ∨ broydenStepNorm (γSeq (k + 1)) (γSeq k) ≤ ε)
/-- The stopping step never exceeds `itMax`. -/
theorem broydenStopStep_le (ε : ℝ) (itMax : ℕ) (γSeq : ℕ → Fin d → ℝ) :
    broydenStopStep ε itMax γSeq ≤ itMax := Nat.find_min' _ (Or.inl rfl)
/-- Stopping criterion holds at `broydenStopStep`. -/
theorem broydenStopStep_spec (ε : ℝ) (itMax : ℕ) (γSeq : ℕ → Fin d → ℝ) :
    broydenStopStep ε itMax γSeq = itMax ∨
      broydenStepNorm (γSeq (broydenStopStep ε itMax γSeq + 1))
        (γSeq (broydenStopStep ε itMax γSeq)) ≤ ε :=
  Nat.find_spec (⟨itMax, Or.inl rfl⟩ :
    ∃ k : ℕ, k = itMax ∨ broydenStepNorm (γSeq (k + 1)) (γSeq k) ≤ ε)

section Reconstructed

variable (M : ℕ) (φ : ℝ) (grad : (Fin (2 * M + 1) → ℝ) → (Fin (2 * M + 1) → ℝ))
  (stepSize : (Fin (2 * M + 1) → ℝ) → (Fin (2 * M + 1) → ℝ) → ℝ)
  (γ₀ : Fin (2 * M + 1) → ℝ) (B₀ : Matrix (Fin (2 * M + 1)) (Fin (2 * M + 1)) ℝ) (K : ℕ)

/-- Reconstructed periodic grating surface `f_K(x)` after `K` Broyden iterations. -/
noncomputable def reconstructedProfile (x : ℝ) : ℝ :=
  fourierProfile M (broydenIterate φ grad stepSize γ₀ B₀ K) x
theorem reconstructedProfile_def : reconstructedProfile M φ grad stepSize γ₀ B₀ K =
    fourierProfile M (broydenIterate φ grad stepSize γ₀ B₀ K) := by rfl
@[simp] theorem reconstructedProfile_apply (x : ℝ) :
    reconstructedProfile M φ grad stepSize γ₀ B₀ K x =
      fourierProfile M (broydenIterate φ grad stepSize γ₀ B₀ K) x := by rfl
/-- Periodicity of `reconstructedProfile`. -/
theorem reconstructedProfile_periodic :
    Function.Periodic (reconstructedProfile M φ grad stepSize γ₀ B₀ K) (2 * Real.pi) :=
  fourierProfile_periodic M _
/-- Smoothness of `reconstructedProfile`. -/
theorem contDiff_reconstructedProfile (n : WithTop ℕ∞) :
    ContDiff ℝ n (reconstructedProfile M φ grad stepSize γ₀ B₀ K) :=
  contDiff_fourierProfile M _ n

end Reconstructed

private lemma exactLineSearch_pos_and_curvature
    {C : (Fin d → ℝ) → ℝ} {grad : (Fin d → ℝ) → (Fin d → ℝ)}
    (hC : ∀ γ : Fin d → ℝ, HasFDerivAt C (∑ j : Fin d, grad γ j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) γ)
    {γ p : Fin d → ℝ} (hdesc : grad γ ⬝ᵥ p < 0) {α : ℝ} (hLS : IsExactLineSearchStep C γ p α) :
    0 < α ∧ C (γ + α • p) < C γ ∧ grad (γ + α • p) ⬝ᵥ p = 0 := by
  let h : ℝ → ℝ := fun t ↦ C (γ + t • p)
  have hh : ∀ t : ℝ, HasDerivAt h (grad (γ + t • p) ⬝ᵥ p) t := fun t ↦ by
    have hray : HasDerivAt (fun s : ℝ ↦ γ + s • p) p t := by
      simpa using ((hasDerivAt_id t).smul_const p).const_add γ
    have hdot : (∑ j : Fin d, grad (γ + t • p) j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) p =
        grad (γ + t • p) ⬝ᵥ p := by simp [dotProduct]
    rw [← hdot]; exact (hC (γ + t • p)).comp_hasDerivAt t hray
  have hh0 : HasDerivAt h (grad γ ⬝ᵥ p) 0 := by simpa using hh 0
  have htend : Filter.Tendsto (fun t : ℝ ↦ (h t - h 0) / t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (grad γ ⬝ᵥ p)) := by
    simpa only [zero_add, smul_eq_mul, inv_mul_eq_div] using hh0.tendsto_slope_zero_right
  obtain ⟨t₀, ht₀_lt, ht₀_pos⟩ := ((htend.eventually (Iio_mem_nhds hdesc)).and
    self_mem_nhdsWithin).exists
  have hdec : h α < h 0 := (hLS.2 t₀ (ht₀_pos : 0 < t₀).le).trans_lt <| sub_neg.mp <| by
    simpa [div_mul_cancel₀ _ (ht₀_pos : 0 < t₀).ne'] using mul_neg_of_neg_of_pos ht₀_lt ht₀_pos
  have hα_pos : 0 < α := lt_of_le_of_ne hLS.1 (fun h0 ↦ by simp [h, ← h0] at hdec)
  have hloc : IsLocalMin h α := Filter.mem_of_superset (Ici_mem_nhds hα_pos) fun t ht ↦ hLS.2 t ht
  exact ⟨hα_pos, by simpa [h] using hdec, hloc.hasDerivAt_eq_zero (hh α)⟩

/-- Hereditary positive definiteness, strict objective decrease, positive curvature, and secant
consistency across Steps 1–4 of the Broyden family reconstruction algorithm under exact line
search. -/
theorem broydenHessian_posDef_of_exactLineSearch {φ : ℝ}
    {C : (Fin d → ℝ) → ℝ} {grad : (Fin d → ℝ) → (Fin d → ℝ)}
    {stepSize : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {γ₀ : Fin d → ℝ} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    (hB₀ : B₀.PosDef) (hφ : φ ∈ Set.Icc 0 1)
    (hC : ∀ γ : Fin d → ℝ, HasFDerivAt C (∑ j : Fin d, grad γ j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) γ)
    (hLS : ∀ γ p : Fin d → ℝ, grad γ ≠ 0 → IsExactLineSearchStep C γ p (stepSize γ p))
    (k : ℕ) (hgrad : ∀ j : ℕ, j < k → grad (broydenIterate φ grad stepSize γ₀ B₀ j) ≠ 0) :
    (broydenHessian φ grad stepSize γ₀ B₀ k).PosDef ∧
      (∀ j : ℕ, j < k → C (broydenIterate φ grad stepSize γ₀ B₀ (j + 1)) <
        C (broydenIterate φ grad stepSize γ₀ B₀ j)) ∧
      (∀ j : ℕ, j < k → 0 < (grad (broydenIterate φ grad stepSize γ₀ B₀ (j + 1)) -
        grad (broydenIterate φ grad stepSize γ₀ B₀ j)) ⬝ᵥ
        (broydenIterate φ grad stepSize γ₀ B₀ (j + 1) -
          broydenIterate φ grad stepSize γ₀ B₀ j)) ∧
      (∀ j : ℕ, j < k → broydenHessian φ grad stepSize γ₀ B₀ (j + 1) *ᵥ
        (broydenIterate φ grad stepSize γ₀ B₀ (j + 1) -
          broydenIterate φ grad stepSize γ₀ B₀ j) =
        grad (broydenIterate φ grad stepSize γ₀ B₀ (j + 1)) -
          grad (broydenIterate φ grad stepSize γ₀ B₀ j)) := by
  induction k with
  | zero =>
    refine ⟨hB₀, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨hBk, hdec_prev, hcurv_prev, hsec_prev⟩ :=
      ih fun j hj ↦ hgrad j (Nat.lt_succ_of_lt hj)
    set γk := broydenIterate φ grad stepSize γ₀ B₀ k
    set Bk := broydenHessian φ grad stepSize γ₀ B₀ k
    set gk := grad γk; set pk := broydenDirection Bk gk; set αk := stepSize γk pk
    set γk1 := broydenIterate φ grad stepSize γ₀ B₀ (k + 1)
    set sk := γk1 - γk; set yk := grad γk1 - gk
    have hgk_ne : gk ≠ 0 := hgrad k (Nat.lt_succ_self k)
    have hdesc : gk ⬝ᵥ pk < 0 := broydenDirection_descent hBk hgk_ne
    obtain ⟨hα_pos, hdec_k, horth_k⟩ :=
      exactLineSearch_pos_and_curvature hC hdesc (hLS γk pk hgk_ne)
    have hγk1_eq : γk1 = γk + αk • pk := broydenIterate_succ φ grad stepSize γ₀ B₀ k
    have hsk_eq : sk = αk • pk := by
      rw [show sk = γk1 - γk from rfl, hγk1_eq, add_sub_cancel_left]
    have hyk_curv : 0 < yk ⬝ᵥ sk := by
      rw [show yk = grad γk1 - gk from rfl, hsk_eq, hγk1_eq, dotProduct_smul, sub_dotProduct,
        smul_eq_mul, horth_k, zero_sub]
      exact mul_pos hα_pos (neg_pos.mpr hdesc)
    have hsBs : sk ⬝ᵥ (Bk *ᵥ sk) ≠ 0 :=
      (by simpa only [star_trivial] using
        hBk.dotProduct_mulVec_pos (fun hs0 ↦ by simp [hs0] at hyk_curv) :
        0 < sk ⬝ᵥ (Bk *ᵥ sk)).ne'
    have hBk1_eq := broydenHessian_succ φ grad stepSize γ₀ B₀ k
    refine ⟨hBk1_eq ▸ broydenMatrixUpdate_posDef hBk hyk_curv hφ, ?_, ?_, ?_⟩
    · intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hdec_prev j hlt
      · simpa [γk1, γk, hγk1_eq] using hdec_k
    · intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hcurv_prev j hlt
      · exact hyk_curv
    · intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hsec_prev j hlt
      · exact hBk1_eq ▸ broydenMatrixUpdate_mulVec φ Bk hyk_curv.ne' hsBs

/-- Specialization of `broydenHessian_posDef_of_exactLineSearch` to `B₀ = 1` (Algorithm Step 4).
-/
theorem broydenHessian_posDef_of_exactLineSearch_one {φ : ℝ}
    {C : (Fin d → ℝ) → ℝ} {grad : (Fin d → ℝ) → (Fin d → ℝ)}
    {stepSize : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {γ₀ : Fin d → ℝ}
    (hφ : φ ∈ Set.Icc 0 1)
    (hC : ∀ γ : Fin d → ℝ, HasFDerivAt C (∑ j : Fin d, grad γ j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) γ)
    (hLS : ∀ γ p : Fin d → ℝ, grad γ ≠ 0 → IsExactLineSearchStep C γ p (stepSize γ p))
    (k : ℕ) (hgrad : ∀ j : ℕ, j < k → grad (broydenIterate φ grad stepSize γ₀ 1 j) ≠ 0) :
    (broydenHessian φ grad stepSize γ₀ 1 k).PosDef :=
  (broydenHessian_posDef_of_exactLineSearch (Matrix.PosDef.one (n := Fin d) (R := ℝ))
    hφ hC hLS k hgrad).1

end Iteration

end BroydenAlgorithm

end Papers.arxiv_2404_07763
