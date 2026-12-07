module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Nikolay A. Kudryashov,
   "Exact solutions and reductions of nonlinear Schr\"odinger equations with delay",
   arXiv:2411.19349 (v2), https://arxiv.org/abs/2411.19349v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19349.Defs
public import Papers.arxiv_2411_19349.Transformations
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Separable Solutions for Cubic Delay NLS Equations

This module formalizes generalized separable solutions with linear spatial amplitude and quadratic
spatial phase for the one-dimensional nonlinear Schrödinger equation with constant or variable delay
and cubic nonlinearities.

## Main declarations

- `Papers.arxiv_2411_19349.cubicSeparableAmplitude`, `cubicSeparablePhase`,
  `cubicSeparableField`: generalized separable amplitude `r(x, t) = a(t) x + c(t)`, quadratic
  phase `φ(x, t) = α(t) x² + β(t) x + γ(t)`, and complex field `u = r exp(i φ)`.
- `Papers.arxiv_2411_19349.IsCubicSepVarSys1`, `IsCubicSepSys1`, `IsCubicSepVarSys2`,
  `IsCubicSepSys2`, `IsCubicSepVarSys3`, `IsCubicSepSys3`: mixed ODE/DDE systems for the three
  cubic delay potentials `b |ū|²`, `b |u| |ū|`, and `b₁ |u|² + b₂ |ū|²` under variable delay
  `τ₀(t)` and constant delay `τ`.
- `Papers.arxiv_2411_19349.polarRealSystemRes2_cubicSeparable`,
  `polarRealVarSystemRes1_cubicSeparable1`, `polarRealVarSystemRes1_cubicSeparable2`,
  `polarRealVarSystemRes1_cubicSeparable3`: exact polynomial-in-`x` decompositions of the polar
  PDE residuals.
- `Papers.arxiv_2411_19349.isPolarVarSystemSolOn_cubicSeparable1_iff`,
  `isPolarVarSystemSolOn_cubicSeparable2_iff`, `isPolarVarSystemSolOn_cubicSeparable3_iff`:
  equivalence between the polar PDE system on a spatial interval and the 5-equation ODE/DDE
  systems.
- `Papers.arxiv_2411_19349.isDelayNlsVarSolOn_cubicSeparable1`,
  `isDelayNlsVarSolOn_cubicSeparable2`, `isDelayNlsVarSolOn_cubicSeparable3`, and constant-delay
  corollaries: exact solutions of the complex delay nonlinear Schrödinger equation.
- `Papers.arxiv_2411_19349.IsCubicSepZeroASys`, `isCubicSepVarSys1_zero_iff`,
  `isCubicSepVarSys2_zero_iff`, `isCubicSepVarSys3_zero_iff`, `cubicSepQuadAmp`,
  `cubicSepQuadAlpha`, `cubicSepQuadBeta`, `cubicSepQuadGamma`,
  `isCubicSepZeroASys_quadrature`: reduction of the `a = 0` case to the four-equation system and
  its explicit quadrature integration.

## Source correspondence

- `main.tex` (`arXiv:2411.19349v2`), Section 4 (`4.1` and `4.2`,
  items `1°`, `2°`, `3°`, Eqs. `\label{equ01}`–`\label{equ05}`, lines 571–639), and the `a = 0`
  quadrature reduction to Section 3.3 (`\label{eq10}`–`\label{eq12}`).

## Formalization Notes

- In `main.tex` line 608 (Section 4.2, item `2°`), the inline
  potential is printed as `F(|u|, |\bar u|) = b u |\bar u|` (missing absolute-value bars around
  `u` compared to `b |u| |\bar u|` in `\label{eq01aa}` on line 318); the corresponding reduced
  system `\label{equ04}` uses the real-valued potential `F(r, \bar r) = b r \bar r`.
-/

open scoped Interval

@[expose] public section

namespace Papers.arxiv_2411_19349

/-! ### Section 4.1: Generalized separable ansatz (`\label{equ01}`–`\label{equ02}`) -/

/-- Linear-in-space amplitude `r(x, t) = a(t) x + c(t)`. -/
def cubicSeparableAmplitude (a c : ℝ → ℝ) (x t : ℝ) : ℝ := a t * x + c t
@[simp, grind =] theorem cubicSeparableAmplitude_apply (a c : ℝ → ℝ) (x t : ℝ) :
    cubicSeparableAmplitude a c x t = a t * x + c t := rfl

/-- Quadratic-in-space phase `φ(x, t) = α(t) x² + β(t) x + γ(t)`. -/
def cubicSeparablePhase (α β γ : ℝ → ℝ) (x t : ℝ) : ℝ := α t * x ^ 2 + β t * x + γ t
@[simp, grind =] theorem cubicSeparablePhase_apply (α β γ : ℝ → ℝ) (x t : ℝ) :
    cubicSeparablePhase α β γ x t = α t * x ^ 2 + β t * x + γ t := rfl

/-- Generalized separable field `u(x, t) = (a(t) x + c(t)) exp(i (α(t) x² + β(t) x + γ(t)))`. -/
noncomputable def cubicSeparableField (a c α β γ : ℝ → ℝ) : ℝ → ℝ → ℂ :=
  polarAnsatz (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ)
@[simp, grind =] theorem cubicSeparableField_apply (a c α β γ : ℝ → ℝ) (x t : ℝ) :
    cubicSeparableField a c α β γ x t =
      polarAnsatz (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t := rfl

/-! ### Section 4.2: Mixed ODE/DDE systems (`\label{equ03}`–`\label{equ05}`) -/

/-- Mixed ODE/DDE system for `F(|u|, |ū|) = b |ū|²` with variable delay `τ₀(t)`.
-/
def IsCubicSepVarSys1 (k b : ℝ) (τ₀ : ℝ → ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ α t ∧
    DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧ deriv a t = -6 * k * a t * α t ∧
    deriv c t = -2 * k * a t * β t - 2 * k * c t * α t ∧
    deriv α t = -4 * k * α t ^ 2 + b * a (t - τ₀ t) ^ 2 ∧
    deriv β t = -4 * k * α t * β t + 2 * b * a (t - τ₀ t) * c (t - τ₀ t) ∧
    deriv γ t = -k * β t ^ 2 + b * c (t - τ₀ t) ^ 2

theorem isCubicSepVarSys1_def (k b : ℝ) (τ₀ : ℝ → ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) :
    IsCubicSepVarSys1 k b τ₀ a c α β γ T = ∀ t ∈ T,
      DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ α t ∧
      DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧ deriv a t = -6 * k * a t * α t ∧
      deriv c t = -2 * k * a t * β t - 2 * k * c t * α t ∧
      deriv α t = -4 * k * α t ^ 2 + b * a (t - τ₀ t) ^ 2 ∧
      deriv β t = -4 * k * α t * β t + 2 * b * a (t - τ₀ t) * c (t - τ₀ t) ∧
      deriv γ t = -k * β t ^ 2 + b * c (t - τ₀ t) ^ 2 := rfl

/-- Constant-delay mixed ODE/DDE system for `F(|u|, |ū|) = b |ū|²`. -/
def IsCubicSepSys1 (k b τ : ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) : Prop :=
  IsCubicSepVarSys1 k b (fun _ ↦ τ) a c α β γ T
theorem isCubicSepSys1_def (k b τ : ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) :
    IsCubicSepSys1 k b τ a c α β γ T = IsCubicSepVarSys1 k b (fun _ ↦ τ) a c α β γ T := rfl

/-- Mixed ODE/DDE system for `F(r, r̄) = b r r̄` with variable delay `τ₀(t)`. -/
def IsCubicSepVarSys2 (k b : ℝ) (τ₀ : ℝ → ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ α t ∧
    DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧ deriv a t = -6 * k * a t * α t ∧
    deriv c t = -2 * k * a t * β t - 2 * k * c t * α t ∧
    deriv α t = -4 * k * α t ^ 2 + b * a t * a (t - τ₀ t) ∧
    deriv β t = -4 * k * α t * β t + b * (a t * c (t - τ₀ t) + a (t - τ₀ t) * c t) ∧
    deriv γ t = -k * β t ^ 2 + b * c t * c (t - τ₀ t)

theorem isCubicSepVarSys2_def (k b : ℝ) (τ₀ : ℝ → ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) :
    IsCubicSepVarSys2 k b τ₀ a c α β γ T = ∀ t ∈ T,
      DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ α t ∧
      DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧ deriv a t = -6 * k * a t * α t ∧
      deriv c t = -2 * k * a t * β t - 2 * k * c t * α t ∧
      deriv α t = -4 * k * α t ^ 2 + b * a t * a (t - τ₀ t) ∧
      deriv β t = -4 * k * α t * β t + b * (a t * c (t - τ₀ t) + a (t - τ₀ t) * c t) ∧
      deriv γ t = -k * β t ^ 2 + b * c t * c (t - τ₀ t) := rfl

/-- Constant-delay mixed ODE/DDE system for `F(r, r̄) = b r r̄`. -/
def IsCubicSepSys2 (k b τ : ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) : Prop :=
  IsCubicSepVarSys2 k b (fun _ ↦ τ) a c α β γ T
theorem isCubicSepSys2_def (k b τ : ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) :
    IsCubicSepSys2 k b τ a c α β γ T = IsCubicSepVarSys2 k b (fun _ ↦ τ) a c α β γ T := rfl

/-- Mixed ODE/DDE system for `F(|u|, |ū|) = b₁ |u|² + b₂ |ū|²` with variable delay
`τ₀(t)`. -/
def IsCubicSepVarSys3 (k b₁ b₂ : ℝ) (τ₀ : ℝ → ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ α t ∧
    DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧ deriv a t = -6 * k * a t * α t ∧
    deriv c t = -2 * k * a t * β t - 2 * k * c t * α t ∧
    deriv α t = -4 * k * α t ^ 2 + b₁ * a t ^ 2 + b₂ * a (t - τ₀ t) ^ 2 ∧
    deriv β t = -4 * k * α t * β t + 2 * b₁ * a t * c t + 2 * b₂ * a (t - τ₀ t) * c (t - τ₀ t) ∧
    deriv γ t = -k * β t ^ 2 + b₁ * c t ^ 2 + b₂ * c (t - τ₀ t) ^ 2

theorem isCubicSepVarSys3_def (k b₁ b₂ : ℝ) (τ₀ : ℝ → ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) :
    IsCubicSepVarSys3 k b₁ b₂ τ₀ a c α β γ T = ∀ t ∈ T,
      DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ α t ∧
      DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧ deriv a t = -6 * k * a t * α t ∧
      deriv c t = -2 * k * a t * β t - 2 * k * c t * α t ∧
      deriv α t = -4 * k * α t ^ 2 + b₁ * a t ^ 2 + b₂ * a (t - τ₀ t) ^ 2 ∧
      deriv β t = -4 * k * α t * β t + 2 * b₁ * a t * c t + 2 * b₂ * a (t - τ₀ t) * c (t - τ₀ t) ∧
      deriv γ t = -k * β t ^ 2 + b₁ * c t ^ 2 + b₂ * c (t - τ₀ t) ^ 2 := rfl

/-- Constant-delay mixed ODE/DDE system for `F(|u|, |ū|) = b₁ |u|² + b₂ |ū|²`. -/
def IsCubicSepSys3 (k b₁ b₂ τ : ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) : Prop :=
  IsCubicSepVarSys3 k b₁ b₂ (fun _ ↦ τ) a c α β γ T
theorem isCubicSepSys3_def (k b₁ b₂ τ : ℝ) (a c α β γ : ℝ → ℝ) (T : Set ℝ) :
    IsCubicSepSys3 k b₁ b₂ τ a c α β γ T =
      IsCubicSepVarSys3 k b₁ b₂ (fun _ ↦ τ) a c α β γ T := rfl

/-! ### Private calculus and polynomial-separation helpers -/

private lemma hasDerivAt_amp_time {a c : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hc : DifferentiableAt ℝ c t) (x : ℝ) :
    HasDerivAt (fun s ↦ cubicSeparableAmplitude a c x s) (deriv a t * x + deriv c t) t := by
  convert (ha.hasDerivAt.mul_const x).add hc.hasDerivAt using 1; ext s; simp

private lemma hasDerivAt_phase_time {α β γ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t)
    (x : ℝ) : HasDerivAt (fun s ↦ cubicSeparablePhase α β γ x s)
      (deriv α t * x ^ 2 + deriv β t * x + deriv γ t) t := by
  convert ((hα.hasDerivAt.mul_const (x ^ 2)).add (hβ.hasDerivAt.mul_const x)).add
    hγ.hasDerivAt using 1
  ext s; simp [add_assoc]

private lemma hasDerivAt_amp_space (a c : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ cubicSeparableAmplitude a c y t) (a t) x := by
  simpa using ((hasDerivAt_id x).const_mul (a t)).add_const (c t)

private lemma hasDerivAt_phase_space (α β γ : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ cubicSeparablePhase α β γ y t) (2 * α t * x + β t) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  convert ((hsq.const_mul (α t)).add ((hasDerivAt_id x).const_mul (β t))).add_const (γ t) using 1
  · rfl
  · ring

private lemma rdx_amp_eq (a c : ℝ → ℝ) (x t : ℝ) : rdx (cubicSeparableAmplitude a c) x t = a t := by
  rw [rdx_apply]; exact (hasDerivAt_amp_space a c x t).deriv

private lemma rdxx_amp_eq (a c : ℝ → ℝ) (x t : ℝ) : rdxx (cubicSeparableAmplitude a c) x t = 0 := by
  have heq : (fun y ↦ rdx (cubicSeparableAmplitude a c) y t) = fun _ ↦ a t := by
    ext y; exact rdx_amp_eq a c y t
  rw [rdxx_apply, heq, deriv_const]

private lemma rdx_phase_eq (α β γ : ℝ → ℝ) (x t : ℝ) :
    rdx (cubicSeparablePhase α β γ) x t = 2 * α t * x + β t := by
  rw [rdx_apply]; exact (hasDerivAt_phase_space α β γ x t).deriv

private lemma hasDerivAt_rdx_phase (α β γ : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ rdx (cubicSeparablePhase α β γ) y t) (2 * α t) x := by
  have heq : (fun y ↦ rdx (cubicSeparablePhase α β γ) y t) = fun y ↦ 2 * α t * y + β t := by
    ext y; exact rdx_phase_eq α β γ y t
  rw [heq]; simpa using ((hasDerivAt_id x).const_mul (2 * α t)).add_const (β t)

private lemma rdxx_phase_eq (α β γ : ℝ → ℝ) (x t : ℝ) :
    rdxx (cubicSeparablePhase α β γ) x t = 2 * α t := by
  rw [rdxx_apply]; exact (hasDerivAt_rdx_phase α β γ x t).deriv

private lemma cubicSep_smooth (a c α β γ : ℝ → ℝ) {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hc : DifferentiableAt ℝ c t)
    (hα : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t)
    (x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ cubicSeparableAmplitude a c x s) t ∧
    DifferentiableAt ℝ (fun s ↦ cubicSeparablePhase α β γ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ cubicSeparableAmplitude a c y t) x ∧
    DifferentiableAt ℝ (fun y ↦ rdx (cubicSeparableAmplitude a c) y t) x ∧
    DifferentiableAt ℝ (fun y ↦ cubicSeparablePhase α β γ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ rdx (cubicSeparablePhase α β γ) y t) x := by
  have heq : (fun y ↦ rdx (cubicSeparableAmplitude a c) y t) = fun _ ↦ a t := by
    ext y; exact rdx_amp_eq a c y t
  exact ⟨(hasDerivAt_amp_time ha hc x).differentiableAt,
    (hasDerivAt_phase_time hα hβ hγ x).differentiableAt,
    (hasDerivAt_amp_space a c x t).differentiableAt, by rw [heq]; exact differentiableAt_const _,
    (hasDerivAt_phase_space α β γ x t).differentiableAt,
    (hasDerivAt_rdx_phase α β γ x t).differentiableAt⟩

private lemma linear_eq_zero_of_two_pts {P₁ P₀ x₁ x₂ : ℝ} (hne : x₁ ≠ x₂)
    (h₁ : P₁ * x₁ + P₀ = 0) (h₂ : P₁ * x₂ + P₀ = 0) : P₁ = 0 ∧ P₀ = 0 := by
  have hP₁ : P₁ = 0 := (mul_eq_zero.mp (by linear_combination h₁ - h₂ :
    P₁ * (x₁ - x₂) = 0)).resolve_right (sub_ne_zero.mpr hne)
  exact ⟨hP₁, by rw [hP₁, zero_mul, zero_add] at h₁; exact h₁⟩

private lemma quadratic_eq_zero_of_three_pts {Q₂ Q₁ Q₀ x₁ x₂ x₃ : ℝ}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (h₁ : Q₂ * x₁ ^ 2 + Q₁ * x₁ + Q₀ = 0) (h₂ : Q₂ * x₂ ^ 2 + Q₁ * x₂ + Q₀ = 0)
    (h₃ : Q₂ * x₃ ^ 2 + Q₁ * x₃ + Q₀ = 0) : Q₂ = 0 ∧ Q₁ = 0 ∧ Q₀ = 0 := by
  have hd12 : Q₂ * (x₁ + x₂) + Q₁ = 0 := (mul_eq_zero.mp (by linear_combination h₁ - h₂ :
    (x₁ - x₂) * (Q₂ * (x₁ + x₂) + Q₁) = 0)).resolve_left (sub_ne_zero.mpr h₁₂)
  have hd13 : Q₂ * (x₁ + x₃) + Q₁ = 0 := (mul_eq_zero.mp (by linear_combination h₁ - h₃ :
    (x₁ - x₃) * (Q₂ * (x₁ + x₃) + Q₁) = 0)).resolve_left (sub_ne_zero.mpr h₁₃)
  have hQ₂ : Q₂ = 0 := (mul_eq_zero.mp (by linear_combination hd12 - hd13 :
    Q₂ * (x₂ - x₃) = 0)).resolve_right (sub_ne_zero.mpr h₂₃)
  have hQ₁ : Q₁ = 0 := by rw [hQ₂, zero_mul, zero_add] at hd12; exact hd12
  exact ⟨hQ₂, hQ₁, by rw [hQ₂, hQ₁] at h₁; linarith⟩

private lemma quadratic_eq_zero_of_affine_mul_four_pts {a c Q₂ Q₁ Q₀ x₁ x₂ x₃ x₄ : ℝ}
    (hac : a ≠ 0 ∨ c ≠ 0) (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₁₄ : x₁ ≠ x₄)
    (h₂₃ : x₂ ≠ x₃) (h₂₄ : x₂ ≠ x₄) (h₃₄ : x₃ ≠ x₄)
    (h₁ : (a * x₁ + c) * (Q₂ * x₁ ^ 2 + Q₁ * x₁ + Q₀) = 0)
    (h₂ : (a * x₂ + c) * (Q₂ * x₂ ^ 2 + Q₁ * x₂ + Q₀) = 0)
    (h₃ : (a * x₃ + c) * (Q₂ * x₃ ^ 2 + Q₁ * x₃ + Q₀) = 0)
    (h₄ : (a * x₄ + c) * (Q₂ * x₄ ^ 2 + Q₁ * x₄ + Q₀) = 0) : Q₂ = 0 ∧ Q₁ = 0 ∧ Q₀ = 0 := by
  have hroot : ∀ x y : ℝ, x ≠ y → a * x + c = 0 → a * y + c ≠ 0 := fun x y hxy hx hy ↦ by
    have ha : a = 0 := (mul_eq_zero.mp (by linear_combination hx - hy :
      a * (x - y) = 0)).resolve_right (sub_ne_zero.mpr hxy)
    exact hac.elim (fun h ↦ h ha) (fun h ↦ h (by rw [ha, zero_mul, zero_add] at hx; exact hx))
  by_cases hz₁ : a * x₁ + c = 0
  · exact quadratic_eq_zero_of_three_pts h₂₃ h₂₄ h₃₄
      ((mul_eq_zero.mp h₂).resolve_left (hroot x₁ x₂ h₁₂ hz₁))
      ((mul_eq_zero.mp h₃).resolve_left (hroot x₁ x₃ h₁₃ hz₁))
      ((mul_eq_zero.mp h₄).resolve_left (hroot x₁ x₄ h₁₄ hz₁))
  · by_cases hz₂ : a * x₂ + c = 0
    · exact quadratic_eq_zero_of_three_pts h₁₃ h₁₄ h₃₄ ((mul_eq_zero.mp h₁).resolve_left hz₁)
        ((mul_eq_zero.mp h₃).resolve_left (hroot x₂ x₃ h₂₃ hz₂))
        ((mul_eq_zero.mp h₄).resolve_left (hroot x₂ x₄ h₂₄ hz₂))
    · by_cases hz₃ : a * x₃ + c = 0
      · exact quadratic_eq_zero_of_three_pts h₁₂ h₁₄ h₂₄ ((mul_eq_zero.mp h₁).resolve_left hz₁)
          ((mul_eq_zero.mp h₂).resolve_left hz₂)
          ((mul_eq_zero.mp h₄).resolve_left (hroot x₃ x₄ h₃₄ hz₃))
      · exact quadratic_eq_zero_of_three_pts h₁₂ h₁₃ h₂₃ ((mul_eq_zero.mp h₁).resolve_left hz₁)
          ((mul_eq_zero.mp h₂).resolve_left hz₂) ((mul_eq_zero.mp h₃).resolve_left hz₃)

private lemma polarRealVarSystemRes1_cubicSep_core (k : ℝ) (τ₀ : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    {a c α β γ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t)
    (x : ℝ) :
    polarRealVarSystemRes1 k (fun _ s ↦ τ₀ s) F
        (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t =
      (a t * x + c t) * ((-deriv α t - 4 * k * α t ^ 2) * x ^ 2 +
        (-deriv β t - 4 * k * α t * β t) * x + (-deriv γ t - k * β t ^ 2) +
        F (a t * x + c t) (a (t - τ₀ t) * x + c (t - τ₀ t))) := by
  rw [polarRealVarSystemRes1_apply, rdt_apply, (hasDerivAt_phase_time hα hβ hγ x).deriv,
    rdxx_amp_eq, rdx_phase_eq, cubicSeparableAmplitude_apply, cubicSeparableAmplitude_apply]
  ring

/-! ### Polynomial residual factorization and polar PDE equivalence -/

/-- Exact linear-in-`x` expansion of the second polar PDE residual for `(r, φ)` in `\label{equ02}`.
-/
theorem polarRealSystemRes2_cubicSeparable (k : ℝ) {a c α β γ : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hc : DifferentiableAt ℝ c t) (x : ℝ) :
    polarRealSystemRes2 k (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t =
      (deriv a t + 6 * k * a t * α t) * x +
        (deriv c t + 2 * k * a t * β t + 2 * k * c t * α t) := by
  rw [polarRealSystemRes2_apply, rdt_apply, (hasDerivAt_amp_time ha hc x).deriv,
    rdx_amp_eq, rdx_phase_eq, rdxx_phase_eq, cubicSeparableAmplitude_apply]; ring

/-- Factored polynomial-in-`x` expansion of the first polar PDE residual for `F(r, r̄) = b r̄²`. -/
theorem polarRealVarSystemRes1_cubicSeparable1 (k b : ℝ) (τ₀ : ℝ → ℝ)
    {a c α β γ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t)
    (x : ℝ) :
    polarRealVarSystemRes1 k (fun _ s ↦ τ₀ s) (cubicDelayPot1 b)
        (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t =
      (a t * x + c t) * ((-deriv α t - 4 * k * α t ^ 2 + b * a (t - τ₀ t) ^ 2) * x ^ 2 +
        (-deriv β t - 4 * k * α t * β t + 2 * b * a (t - τ₀ t) * c (t - τ₀ t)) * x +
        (-deriv γ t - k * β t ^ 2 + b * c (t - τ₀ t) ^ 2)) := by
  rw [polarRealVarSystemRes1_cubicSep_core k τ₀ _ hα hβ hγ x, cubicDelayPot1_apply]; ring

/-- Factored polynomial-in-`x` expansion of the first polar PDE residual for `F(r, r̄) = b r r̄`. -/
theorem polarRealVarSystemRes1_cubicSeparable2 (k b : ℝ) (τ₀ : ℝ → ℝ)
    {a c α β γ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t)
    (x : ℝ) :
    polarRealVarSystemRes1 k (fun _ s ↦ τ₀ s) (cubicDelayPot2 b)
        (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t =
      (a t * x + c t) * ((-deriv α t - 4 * k * α t ^ 2 + b * a t * a (t - τ₀ t)) * x ^ 2 +
        (-deriv β t - 4 * k * α t * β t + b * (a t * c (t - τ₀ t) + a (t - τ₀ t) * c t)) * x +
        (-deriv γ t - k * β t ^ 2 + b * c t * c (t - τ₀ t))) := by
  rw [polarRealVarSystemRes1_cubicSep_core k τ₀ _ hα hβ hγ x, cubicDelayPot2_apply]; ring

/-- Factored polynomial-in-`x` expansion of the first polar PDE residual for
`F(r, r̄) = b₁ r² + b₂ r̄²`. -/
theorem polarRealVarSystemRes1_cubicSeparable3 (k b₁ b₂ : ℝ) (τ₀ : ℝ → ℝ)
    {a c α β γ : ℝ → ℝ} {t : ℝ}
    (hα : DifferentiableAt ℝ α t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t)
    (x : ℝ) :
    polarRealVarSystemRes1 k (fun _ s ↦ τ₀ s) (cubicDelayPot3 b₁ b₂)
        (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t =
      (a t * x + c t) *
        ((-deriv α t - 4 * k * α t ^ 2 + b₁ * a t ^ 2 + b₂ * a (t - τ₀ t) ^ 2) * x ^ 2 +
         (-deriv β t - 4 * k * α t * β t +
           2 * b₁ * a t * c t + 2 * b₂ * a (t - τ₀ t) * c (t - τ₀ t)) * x +
         (-deriv γ t - k * β t ^ 2 + b₁ * c t ^ 2 + b₂ * c (t - τ₀ t) ^ 2)) := by
  rw [polarRealVarSystemRes1_cubicSep_core k τ₀ _ hα hβ hγ x, cubicDelayPot3_apply]; ring

private lemma polarVarSystemSolOn_cubicSep_forward {k : ℝ} {τ₀ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {a c α β γ : ℝ → ℝ} {T : Set ℝ} {R₂ R₁ R₀ : ℝ → ℝ}
    (hfac : ∀ t, DifferentiableAt ℝ α t → DifferentiableAt ℝ β t → DifferentiableAt ℝ γ t →
      ∀ x, polarRealVarSystemRes1 k (fun _ s ↦ τ₀ s) F
        (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t =
      (a t * x + c t) *
        ((-deriv α t + R₂ t) * x ^ 2 + (-deriv β t + R₁ t) * x + (-deriv γ t + R₀ t)))
    (hsys : ∀ t ∈ T, DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ α t ∧
      DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧
      deriv a t = -6 * k * a t * α t ∧ deriv c t = -2 * k * a t * β t - 2 * k * c t * α t ∧
      deriv α t = R₂ t ∧ deriv β t = R₁ t ∧ deriv γ t = R₀ t) :
    IsPolarVarSystemSolOn k (fun _ s ↦ τ₀ s) F (Set.univ ×ˢ T)
      (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) := by
  rw [isPolarVarSystemSolOn_def]; intro x t hxt
  obtain ⟨ha, hc, hα, hβ, hγ, hda, hdc, hdα, hdβ, hdγ⟩ := hsys t hxt.2
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := cubicSep_smooth a c α β γ ha hc hα hβ hγ x
  exact ⟨d1, d2, d3, d4, d5, d6,
    by rw [hfac t hα hβ hγ x, hdα, hdβ, hdγ]; ring,
    by rw [polarRealSystemRes2_cubicSeparable k ha hc x, hda, hdc]; ring⟩

private lemma polarVarSystemSolOn_cubicSep_converse {k l r : ℝ} (hlr : l < r)
    {τ₀ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {a c α β γ : ℝ → ℝ} {T : Set ℝ} {R₂ R₁ R₀ : ℝ → ℝ}
    (hfac : ∀ t, DifferentiableAt ℝ α t → DifferentiableAt ℝ β t → DifferentiableAt ℝ γ t →
      ∀ x, polarRealVarSystemRes1 k (fun _ s ↦ τ₀ s) F
        (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t =
      (a t * x + c t) *
        ((-deriv α t + R₂ t) * x ^ 2 + (-deriv β t + R₁ t) * x + (-deriv γ t + R₀ t)))
    (hdiff : ∀ t ∈ T, DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧
      DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t)
    (hnontriv : ∀ t ∈ T, a t ≠ 0 ∨ c t ≠ 0)
    (hpol : IsPolarVarSystemSolOn k (fun _ s ↦ τ₀ s) F (Set.Ioo l r ×ˢ T)
      (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ)) :
    ∀ t ∈ T, DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ α t ∧
      DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧
      deriv a t = -6 * k * a t * α t ∧ deriv c t = -2 * k * a t * β t - 2 * k * c t * α t ∧
      deriv α t = R₂ t ∧ deriv β t = R₁ t ∧ deriv γ t = R₀ t := by
  intro t ht; obtain ⟨ha, hc, hα, hβ, hγ⟩ := hdiff t ht
  let x₁ := l + (r - l) / 5; let x₂ := l + 2 * (r - l) / 5
  let x₃ := l + 3 * (r - l) / 5; let x₄ := l + 4 * (r - l) / 5
  rw [isPolarVarSystemSolOn_def] at hpol
  have r1 := fun x (hx : x ∈ Set.Ioo l r) ↦ (hpol x t ⟨hx, ht⟩).2.2.2.2.2.2.1
  have r2 := fun x (hx : x ∈ Set.Ioo l r) ↦ (hpol x t ⟨hx, ht⟩).2.2.2.2.2.2.2
  simp only [polarRealSystemRes2_cubicSeparable k ha hc] at r2
  obtain ⟨e1, e2⟩ := linear_eq_zero_of_two_pts (by dsimp [x₁, x₂]; linarith)
    (r2 x₁ ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩)
    (r2 x₂ ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩)
  simp only [hfac t hα hβ hγ] at r1
  obtain ⟨e3, e4, e5⟩ := quadratic_eq_zero_of_affine_mul_four_pts (hnontriv t ht)
    (by dsimp [x₁, x₂]; linarith) (by dsimp [x₁, x₃]; linarith) (by dsimp [x₁, x₄]; linarith)
    (by dsimp [x₂, x₃]; linarith) (by dsimp [x₂, x₄]; linarith) (by dsimp [x₃, x₄]; linarith)
    (r1 x₁ ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩)
    (r1 x₂ ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩)
    (r1 x₃ ⟨by dsimp [x₃]; linarith, by dsimp [x₃]; linarith⟩)
    (r1 x₄ ⟨by dsimp [x₄]; linarith, by dsimp [x₄]; linarith⟩)
  exact ⟨ha, hc, hα, hβ, hγ, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Forward polar system satisfaction for `\label{equ03}` (`b |ū|²`) with variable delay `τ₀(t)`.
-/
theorem isPolarVarSystemSolOn_cubicSeparable1 {k b : ℝ} {τ₀ : ℝ → ℝ}
    {a c α β γ : ℝ → ℝ} {T : Set ℝ} (hsys : IsCubicSepVarSys1 k b τ₀ a c α β γ T) :
    IsPolarVarSystemSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot1 b) (Set.univ ×ˢ T)
      (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) :=
  polarVarSystemSolOn_cubicSep_forward
    (fun t hα hβ hγ x ↦ by rw [polarRealVarSystemRes1_cubicSeparable1 k b τ₀ hα hβ hγ x]; ring)
    hsys

/-- Spatial-interval equivalence between the variable-delay polar system (`b |ū|²`) and
`\label{equ03}` when `(a(t), c(t)) ≠ (0, 0)`. -/
theorem isPolarVarSystemSolOn_cubicSeparable1_iff {k b l r : ℝ} (hlr : l < r)
    {τ₀ : ℝ → ℝ} {a c α β γ : ℝ → ℝ} {T : Set ℝ}
    (hdiff : ∀ t ∈ T, DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧
      DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t)
    (hnontriv : ∀ t ∈ T, a t ≠ 0 ∨ c t ≠ 0) :
    IsPolarVarSystemSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot1 b) (Set.Ioo l r ×ˢ T)
      (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) ↔
      IsCubicSepVarSys1 k b τ₀ a c α β γ T := by
  refine ⟨polarVarSystemSolOn_cubicSep_converse hlr
      (fun t hα hβ hγ x ↦ by rw [polarRealVarSystemRes1_cubicSeparable1 k b τ₀ hα hβ hγ x]; ring)
      hdiff hnontriv, fun hsys ↦ ?_⟩
  rw [isPolarVarSystemSolOn_def]; intro x t hxt
  have h := isPolarVarSystemSolOn_cubicSeparable1 hsys; rw [isPolarVarSystemSolOn_def] at h
  exact h x t ⟨trivial, hxt.2⟩

/-- Forward polar system satisfaction for `\label{equ04}` (`b r r̄`) with variable delay `τ₀(t)`. -/
theorem isPolarVarSystemSolOn_cubicSeparable2 {k b : ℝ} {τ₀ : ℝ → ℝ}
    {a c α β γ : ℝ → ℝ} {T : Set ℝ} (hsys : IsCubicSepVarSys2 k b τ₀ a c α β γ T) :
    IsPolarVarSystemSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot2 b) (Set.univ ×ˢ T)
      (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) :=
  polarVarSystemSolOn_cubicSep_forward
    (fun t hα hβ hγ x ↦ by rw [polarRealVarSystemRes1_cubicSeparable2 k b τ₀ hα hβ hγ x]; ring)
    hsys

/-- Spatial-interval equivalence between the variable-delay polar system (`b r r̄`) and
`\label{equ04}` when `(a(t), c(t)) ≠ (0, 0)`. -/
theorem isPolarVarSystemSolOn_cubicSeparable2_iff {k b l r : ℝ} (hlr : l < r)
    {τ₀ : ℝ → ℝ} {a c α β γ : ℝ → ℝ} {T : Set ℝ}
    (hdiff : ∀ t ∈ T, DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧
      DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t)
    (hnontriv : ∀ t ∈ T, a t ≠ 0 ∨ c t ≠ 0) :
    IsPolarVarSystemSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot2 b) (Set.Ioo l r ×ˢ T)
      (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) ↔
      IsCubicSepVarSys2 k b τ₀ a c α β γ T := by
  refine ⟨polarVarSystemSolOn_cubicSep_converse hlr
      (fun t hα hβ hγ x ↦ by rw [polarRealVarSystemRes1_cubicSeparable2 k b τ₀ hα hβ hγ x]; ring)
      hdiff hnontriv, fun hsys ↦ ?_⟩
  rw [isPolarVarSystemSolOn_def]; intro x t hxt
  have h := isPolarVarSystemSolOn_cubicSeparable2 hsys; rw [isPolarVarSystemSolOn_def] at h
  exact h x t ⟨trivial, hxt.2⟩

/-- Forward polar system satisfaction for `\label{equ05}` (`b₁ |u|² + b₂ |ū|²`) with variable
delay `τ₀(t)`. -/
theorem isPolarVarSystemSolOn_cubicSeparable3 {k b₁ b₂ : ℝ} {τ₀ : ℝ → ℝ}
    {a c α β γ : ℝ → ℝ} {T : Set ℝ} (hsys : IsCubicSepVarSys3 k b₁ b₂ τ₀ a c α β γ T) :
    IsPolarVarSystemSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot3 b₁ b₂) (Set.univ ×ˢ T)
      (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) :=
  polarVarSystemSolOn_cubicSep_forward
    (fun t hα hβ hγ x ↦ by
      rw [polarRealVarSystemRes1_cubicSeparable3 k b₁ b₂ τ₀ hα hβ hγ x]; ring)
    hsys

/-- Spatial-interval equivalence between the variable-delay polar system (`b₁ |u|² + b₂ |ū|²`)
and `\label{equ05}` when `(a(t), c(t)) ≠ (0, 0)`. -/
theorem isPolarVarSystemSolOn_cubicSeparable3_iff {k b₁ b₂ l r : ℝ} (hlr : l < r)
    {τ₀ : ℝ → ℝ} {a c α β γ : ℝ → ℝ} {T : Set ℝ}
    (hdiff : ∀ t ∈ T, DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧
      DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t)
    (hnontriv : ∀ t ∈ T, a t ≠ 0 ∨ c t ≠ 0) :
    IsPolarVarSystemSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot3 b₁ b₂) (Set.Ioo l r ×ˢ T)
      (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) ↔
      IsCubicSepVarSys3 k b₁ b₂ τ₀ a c α β γ T := by
  refine ⟨polarVarSystemSolOn_cubicSep_converse hlr
      (fun t hα hβ hγ x ↦ by
        rw [polarRealVarSystemRes1_cubicSeparable3 k b₁ b₂ τ₀ hα hβ hγ x]; ring)
      hdiff hnontriv, fun hsys ↦ ?_⟩
  rw [isPolarVarSystemSolOn_def]; intro x t hxt
  have h := isPolarVarSystemSolOn_cubicSeparable3 hsys; rw [isPolarVarSystemSolOn_def] at h
  exact h x t ⟨trivial, hxt.2⟩

/-! ### Complex delay NLS solutions (`\label{equ01}`, constant and variable delay) -/

private lemma delayNlsVarSolOn_of_polar_all_x {k : ℝ} {τ₀ : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {a c α β γ : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hpol : ∀ x t : ℝ, (x, t) ∈ D →
      DifferentiableAt ℝ a t ∧ DifferentiableAt ℝ c t ∧
      DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧
      polarRealVarSystemRes1 k (fun _ s ↦ τ₀ s) F
        (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t = 0 ∧
      polarRealSystemRes2 k (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t = 0)
    (hpot : ∀ x t : ℝ, (x, t) ∈ D →
      F ‖polarAnsatz (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x t‖
        ‖polarAnsatz (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) x (t - τ₀ t)‖ =
      F (cubicSeparableAmplitude a c x t) (cubicSeparableAmplitude a c x (t - τ₀ t))) :
    IsDelayNlsVarSolOn k (fun _ s ↦ τ₀ s) F D (cubicSeparableField a c α β γ) := by
  rw [isDelayNlsVarSolOn_def]; intro x t hxt
  obtain ⟨ha, hc, hα, hβ, hγ, hres1, hres2⟩ := hpol x t hxt
  obtain ⟨hrt, hφt, hrx0, hrxx, hφx0, hφxx⟩ := cubicSep_smooth a c α β γ ha hc hα hβ hγ x
  have hrx : ∀ᶠ y in nhds x,
      DifferentiableAt ℝ (fun z ↦ cubicSeparableAmplitude a c z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hasDerivAt_amp_space a c y t).differentiableAt
  have hφx : ∀ᶠ y in nhds x,
      DifferentiableAt ℝ (fun z ↦ cubicSeparablePhase α β γ z t) y :=
    Filter.Eventually.of_forall fun y ↦ (hasDerivAt_phase_space α β γ y t).differentiableAt
  have hfield : cubicSeparableField a c α β γ =
      polarAnsatz (cubicSeparableAmplitude a c) (cubicSeparablePhase α β γ) := rfl
  refine ⟨differentiableAt_polarAnsatz_time hrt hφt,
    differentiableAt_polarAnsatz_space hrx0 hφx0,
    differentiableAt_dx_polarAnsatz_space hrx hφx hrxx hφxx, ?_⟩
  rw [delayNlsVarResidual_apply, hfield, hpot x t hxt,
    polar_var_lhs_identity k (fun _ s ↦ τ₀ s) F hrt hφt hrx hφx hrxx hφxx, hres1, hres2]; simp

/-- Variable-delay complex NLS solution on `Set.univ ×ˢ T` from `\label{equ03}` (`b |ū|²`),
without sign restriction on `a(t) x + c(t)`. -/
theorem isDelayNlsVarSolOn_cubicSeparable1 {k b : ℝ} {τ₀ : ℝ → ℝ}
    {a c α β γ : ℝ → ℝ} {T : Set ℝ} (hsys : IsCubicSepVarSys1 k b τ₀ a c α β γ T) :
    IsDelayNlsVarSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot1 b) (Set.univ ×ˢ T)
      (cubicSeparableField a c α β γ) := by
  refine delayNlsVarSolOn_of_polar_all_x (fun x t hxt ↦ ?_) (fun _ _ _ ↦ ?_)
  · have hpol := isPolarVarSystemSolOn_cubicSeparable1 hsys; rw [isPolarVarSystemSolOn_def] at hpol
    obtain ⟨_, _, _, _, _, _, r1, r2⟩ := hpol x t hxt
    obtain ⟨ha, hc, hα, hβ, hγ, _⟩ := hsys t hxt.2; exact ⟨ha, hc, hα, hβ, hγ, r1, r2⟩
  · rw [cubicDelayPot1_apply, cubicDelayPot1_apply, norm_sq_polarAnsatz]

/-- Global constant-delay complex NLS solution on `ℝ × ℝ` from `\label{equ03}` (`b |ū|²`),
without sign restriction on `a(t) x + c(t)`. -/
theorem isDelayNlsSol_cubicSeparable1 {k b τ : ℝ} {a c α β γ : ℝ → ℝ}
    (hsys : IsCubicSepSys1 k b τ a c α β γ Set.univ) :
    IsDelayNlsSol k τ (cubicDelayPot1 b) (cubicSeparableField a c α β γ) := by
  rw [← isDelayNlsVarSol_const_iff, isDelayNlsVarSol_def]
  have h := isDelayNlsVarSolOn_cubicSeparable1 hsys; rwa [Set.univ_prod_univ] at h

/-- Variable-delay complex NLS solution from `\label{equ04}` (`b |u| |ū|`) on the non-negative
amplitude locus `0 ≤ a(t) x + c(t)` and `0 ≤ a(t - τ₀(t)) x + c(t - τ₀(t))`. -/
theorem isDelayNlsVarSolOn_cubicSeparable2 {k b : ℝ} {τ₀ : ℝ → ℝ}
    {a c α β γ : ℝ → ℝ} {T : Set ℝ} (hsys : IsCubicSepVarSys2 k b τ₀ a c α β γ T) :
    IsDelayNlsVarSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot2 b)
      { p : ℝ × ℝ | p.2 ∈ T ∧
        0 ≤ a p.2 * p.1 + c p.2 ∧ 0 ≤ a (p.2 - τ₀ p.2) * p.1 + c (p.2 - τ₀ p.2) }
      (cubicSeparableField a c α β γ) := by
  refine delayNlsVarSolOn_of_polar_all_x (fun x t hxt ↦ ?_) (fun _ _ hxt ↦ ?_)
  · have hpol := isPolarVarSystemSolOn_cubicSeparable2 hsys; rw [isPolarVarSystemSolOn_def] at hpol
    obtain ⟨_, _, _, _, _, _, r1, r2⟩ := hpol x t ⟨trivial, hxt.1⟩
    obtain ⟨ha, hc, hα, hβ, hγ, _⟩ := hsys t hxt.1; exact ⟨ha, hc, hα, hβ, hγ, r1, r2⟩
  · rw [cubicDelayPot2_apply, cubicDelayPot2_apply,
      norm_polarAnsatz_of_nonneg (r := cubicSeparableAmplitude a c) hxt.2.1,
      norm_polarAnsatz_of_nonneg (r := cubicSeparableAmplitude a c) hxt.2.2]

/-- Constant-delay complex NLS solution from `\label{equ04}` (`b |u| |ū|`) on the non-negative
amplitude locus `0 ≤ a(t) x + c(t)` and `0 ≤ a(t - τ) x + c(t - τ)`. -/
theorem isDelayNlsSolOn_cubicSeparable2 {k b τ : ℝ} {a c α β γ : ℝ → ℝ} {T : Set ℝ}
    (hsys : IsCubicSepSys2 k b τ a c α β γ T) :
    IsDelayNlsSolOn k τ (cubicDelayPot2 b)
      { p : ℝ × ℝ | p.2 ∈ T ∧
        0 ≤ a p.2 * p.1 + c p.2 ∧ 0 ≤ a (p.2 - τ) * p.1 + c (p.2 - τ) }
      (cubicSeparableField a c α β γ) := by
  rw [← isDelayNlsVarSolOn_const_iff]; exact isDelayNlsVarSolOn_cubicSeparable2 hsys

/-- Variable-delay complex NLS solution on `Set.univ ×ˢ T` from `\label{equ05}`
(`b₁ |u|² + b₂ |ū|²`), without sign restriction on `a(t) x + c(t)`. -/
theorem isDelayNlsVarSolOn_cubicSeparable3 {k b₁ b₂ : ℝ} {τ₀ : ℝ → ℝ}
    {a c α β γ : ℝ → ℝ} {T : Set ℝ} (hsys : IsCubicSepVarSys3 k b₁ b₂ τ₀ a c α β γ T) :
    IsDelayNlsVarSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot3 b₁ b₂) (Set.univ ×ˢ T)
      (cubicSeparableField a c α β γ) := by
  refine delayNlsVarSolOn_of_polar_all_x (fun x t hxt ↦ ?_) (fun _ _ _ ↦ ?_)
  · have hpol := isPolarVarSystemSolOn_cubicSeparable3 hsys; rw [isPolarVarSystemSolOn_def] at hpol
    obtain ⟨_, _, _, _, _, _, r1, r2⟩ := hpol x t hxt
    obtain ⟨ha, hc, hα, hβ, hγ, _⟩ := hsys t hxt.2; exact ⟨ha, hc, hα, hβ, hγ, r1, r2⟩
  · rw [cubicDelayPot3_apply, cubicDelayPot3_apply, norm_sq_polarAnsatz, norm_sq_polarAnsatz]

/-- Global constant-delay complex NLS solution on `ℝ × ℝ` from `\label{equ05}`
(`b₁ |u|² + b₂ |ū|²`), without sign restriction on `a(t) x + c(t)`. -/
theorem isDelayNlsSol_cubicSeparable3 {k b₁ b₂ τ : ℝ} {a c α β γ : ℝ → ℝ}
    (hsys : IsCubicSepSys3 k b₁ b₂ τ a c α β γ Set.univ) :
    IsDelayNlsSol k τ (cubicDelayPot3 b₁ b₂) (cubicSeparableField a c α β γ) := by
  rw [← isDelayNlsVarSol_const_iff, isDelayNlsVarSol_def]
  have h := isDelayNlsVarSolOn_cubicSeparable3 hsys; rwa [Set.univ_prod_univ] at h

/-! ### Special case `a = 0`: reduction to `\label{eq10}` and quadrature integration -/

/-- Four-equation ODE/DDE system governing time-dependent amplitude
`r(x, t) = c(t)` and quadratic phase `φ(x, t) = α(t) x² + β(t) x + γ(t)`. -/
def IsCubicSepZeroASys (k : ℝ) (F : ℝ → ℝ → ℝ) (τ₀ : ℝ → ℝ)
    (c α β γ : ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ α t ∧
    DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧
    deriv α t = -4 * k * α t ^ 2 ∧ deriv β t = -4 * k * α t * β t ∧
    deriv γ t = -k * β t ^ 2 + F (c t) (c (t - τ₀ t)) ∧ deriv c t = -2 * k * α t * c t

theorem isCubicSepZeroASys_def (k : ℝ) (F : ℝ → ℝ → ℝ) (τ₀ : ℝ → ℝ)
    (c α β γ : ℝ → ℝ) (T : Set ℝ) :
    IsCubicSepZeroASys k F τ₀ c α β γ T = ∀ t ∈ T,
      DifferentiableAt ℝ c t ∧ DifferentiableAt ℝ α t ∧
      DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧
      deriv α t = -4 * k * α t ^ 2 ∧ deriv β t = -4 * k * α t * β t ∧
      deriv γ t = -k * β t ^ 2 + F (c t) (c (t - τ₀ t)) ∧ deriv c t = -2 * k * α t * c t := rfl

private lemma isCubicSepVarSys_zero_iff_core (k : ℝ) (F : ℝ → ℝ → ℝ) (τ₀ : ℝ → ℝ)
    (c α β γ : ℝ → ℝ) (T : Set ℝ) :
    (∀ t ∈ T, DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) t ∧ DifferentiableAt ℝ c t ∧
      DifferentiableAt ℝ α t ∧ DifferentiableAt ℝ β t ∧ DifferentiableAt ℝ γ t ∧
      deriv (fun _ : ℝ ↦ (0 : ℝ)) t = -6 * k * 0 * α t ∧
      deriv c t = -2 * k * 0 * β t - 2 * k * c t * α t ∧
      deriv α t = -4 * k * α t ^ 2 ∧ deriv β t = -4 * k * α t * β t ∧
      deriv γ t = -k * β t ^ 2 + F (c t) (c (t - τ₀ t))) ↔
      IsCubicSepZeroASys k F τ₀ c α β γ T := by
  rw [isCubicSepZeroASys_def]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨_, hc, hα, hβ, hγ, _, hdc, hdα, hdβ, hdγ⟩ := h t ht
    exact ⟨hc, hα, hβ, hγ, hdα, hdβ, hdγ, by linarith⟩
  · obtain ⟨hc, hα, hβ, hγ, hdα, hdβ, hdγ, hdc⟩ := h t ht
    exact ⟨differentiableAt_const _, hc, hα, hβ, hγ, by simp, by linarith, hdα, hdβ, hdγ⟩

/-- When `a = 0`, system `\label{equ03}` (`b |ū|²`) reduces identically to `\label{eq10}`. -/
theorem isCubicSepVarSys1_zero_iff (k b : ℝ) (τ₀ : ℝ → ℝ) (c α β γ : ℝ → ℝ) (T : Set ℝ) :
    IsCubicSepVarSys1 k b τ₀ (fun _ ↦ 0) c α β γ T ↔
      IsCubicSepZeroASys k (cubicDelayPot1 b) τ₀ c α β γ T := by
  rw [← isCubicSepVarSys_zero_iff_core, isCubicSepVarSys1_def]
  refine forall₂_congr fun t _ ↦ ?_
  simp only [cubicDelayPot1_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_mul]

/-- When `a = 0`, system `\label{equ04}` (`b r r̄`) reduces identically to `\label{eq10}`. -/
theorem isCubicSepVarSys2_zero_iff (k b : ℝ) (τ₀ : ℝ → ℝ) (c α β γ : ℝ → ℝ) (T : Set ℝ) :
    IsCubicSepVarSys2 k b τ₀ (fun _ ↦ 0) c α β γ T ↔
      IsCubicSepZeroASys k (cubicDelayPot2 b) τ₀ c α β γ T := by
  rw [← isCubicSepVarSys_zero_iff_core, isCubicSepVarSys2_def]
  refine forall₂_congr fun t _ ↦ ?_
  simp only [cubicDelayPot2_apply, zero_mul, add_zero, mul_zero]

/-- When `a = 0`, system `\label{equ05}` (`b₁ |u|² + b₂ |ū|²`) reduces identically to
`\label{eq10}`. -/
theorem isCubicSepVarSys3_zero_iff (k b₁ b₂ : ℝ) (τ₀ : ℝ → ℝ) (c α β γ : ℝ → ℝ) (T : Set ℝ) :
    IsCubicSepVarSys3 k b₁ b₂ τ₀ (fun _ ↦ 0) c α β γ T ↔
      IsCubicSepZeroASys k (cubicDelayPot3 b₁ b₂) τ₀ c α β γ T := by
  rw [← isCubicSepVarSys_zero_iff_core, isCubicSepVarSys3_def]
  refine forall₂_congr fun t _ ↦ ?_
  simp only [cubicDelayPot3_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_mul, add_assoc]

/-- Quadrature amplitude `c(t) = C₃ / √(t + C₁)` in `\label{eq11}`. -/
noncomputable def cubicSepQuadAmp (C₁ C₃ t : ℝ) : ℝ := C₃ / Real.sqrt (t + C₁)
@[simp, grind =] theorem cubicSepQuadAmp_apply (C₁ C₃ t : ℝ) :
    cubicSepQuadAmp C₁ C₃ t = C₃ / Real.sqrt (t + C₁) := rfl

/-- Quadrature coefficient `α(t) = 1 / (4 k (t + C₁))` in `\label{eq11}`. -/
noncomputable def cubicSepQuadAlpha (k C₁ t : ℝ) : ℝ := 1 / (4 * k * (t + C₁))
@[simp, grind =] theorem cubicSepQuadAlpha_apply (k C₁ t : ℝ) :
    cubicSepQuadAlpha k C₁ t = 1 / (4 * k * (t + C₁)) := rfl

/-- Quadrature coefficient `β(t) = C₂ / (2 k (t + C₁))` in `\label{eq11}`. -/
noncomputable def cubicSepQuadBeta (k C₁ C₂ t : ℝ) : ℝ := C₂ / (2 * k * (t + C₁))
@[simp, grind =] theorem cubicSepQuadBeta_apply (k C₁ C₂ t : ℝ) :
    cubicSepQuadBeta k C₁ C₂ t = C₂ / (2 * k * (t + C₁)) := rfl

/-- Quadrature coefficient `γ(t)` in `\label{eq11}` with base point `t₀`. -/
noncomputable def cubicSepQuadGamma (k C₁ C₂ C₃ C₄ t₀ : ℝ)
    (F : ℝ → ℝ → ℝ) (τ₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  C₂ ^ 2 / (4 * k * (t + C₁)) +
    (∫ s in t₀..t, F (cubicSepQuadAmp C₁ C₃ s) (cubicSepQuadAmp C₁ C₃ (s - τ₀ s))) + C₄
@[simp, grind =] theorem cubicSepQuadGamma_apply (k C₁ C₂ C₃ C₄ t₀ : ℝ)
    (F : ℝ → ℝ → ℝ) (τ₀ : ℝ → ℝ) (t : ℝ) :
    cubicSepQuadGamma k C₁ C₂ C₃ C₄ t₀ F τ₀ t =
      C₂ ^ 2 / (4 * k * (t + C₁)) +
        (∫ s in t₀..t, F (cubicSepQuadAmp C₁ C₃ s) (cubicSepQuadAmp C₁ C₃ (s - τ₀ s))) + C₄ := rfl

/-- Completed square phase formula `\label{eq12}` for the quadrature solution when `a = 0`. -/
theorem cubicSeparablePhase_quadrature (k C₁ C₂ C₃ C₄ t₀ : ℝ)
    (F : ℝ → ℝ → ℝ) (τ₀ : ℝ → ℝ) (x t : ℝ) :
    cubicSeparablePhase (cubicSepQuadAlpha k C₁) (cubicSepQuadBeta k C₁ C₂)
        (cubicSepQuadGamma k C₁ C₂ C₃ C₄ t₀ F τ₀) x t =
      (x + C₂) ^ 2 / (4 * k * (t + C₁)) +
        (∫ s in t₀..t, F (cubicSepQuadAmp C₁ C₃ s) (cubicSepQuadAmp C₁ C₃ (s - τ₀ s))) + C₄ := by
  rw [cubicSeparablePhase_apply, cubicSepQuadAlpha_apply, cubicSepQuadBeta_apply,
    cubicSepQuadGamma_apply]
  have hmid : C₂ / (2 * k * (t + C₁)) * x = 2 * C₂ * x / (4 * k * (t + C₁)) := by
    calc C₂ / (2 * k * (t + C₁)) * x
        = (2 * C₂) / (2 * (2 * k * (t + C₁))) * x := by
          rw [mul_div_mul_left C₂ (2 * k * (t + C₁)) two_ne_zero]
      _ = 2 * C₂ * x / (4 * k * (t + C₁)) := by ring
  rw [hmid]; ring

private lemma hasDerivAt_const_div_linear {A B C₁ t : ℝ} (hB : B ≠ 0) (ht : t + C₁ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ A / (B * (s + C₁))) (-A / (B * (t + C₁) ^ 2)) t := by
  have hden : HasDerivAt (fun s : ℝ ↦ B * (s + C₁)) B t := by
    simpa using ((hasDerivAt_id t).add_const C₁).const_mul B
  convert (hasDerivAt_const t A).div hden (mul_ne_zero hB ht) using 1
  field_simp [hB, ht]; ring

private lemma hasDerivAt_quadAmp {C₁ C₃ t : ℝ} (ht : 0 < t + C₁) :
    HasDerivAt (cubicSepQuadAmp C₁ C₃) (-C₃ / (2 * (t + C₁) * Real.sqrt (t + C₁))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s + C₁) 1 t := by
    simpa using (hasDerivAt_id t).add_const C₁
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s + C₁)) (1 / (2 * Real.sqrt (t + C₁))) t := by
    convert (Real.hasDerivAt_sqrt (ne_of_gt ht)).comp t hlin using 1
    · ext s; simp
    · ring
  have hsq_ne : Real.sqrt (t + C₁) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have heq : cubicSepQuadAmp C₁ C₃ = fun s ↦ C₃ / Real.sqrt (s + C₁) := rfl
  rw [heq]; convert (hasDerivAt_const t C₃).div hsq hsq_ne using 1
  have hsq2 : Real.sqrt (t + C₁) ^ 2 = t + C₁ := Real.sq_sqrt (le_of_lt ht)
  field_simp [hsq_ne]; rw [hsq2]; ring

/-- Explicit quadrature integration (`\label{eq11}`–`\label{eq12}`) of the four-equation system
`\label{eq10}` for continuous `F` and continuous variable delay `τ₀(t)`. -/
theorem isCubicSepZeroASys_quadrature {k C₁ C₂ C₃ C₄ t₀ : ℝ} (hk : k ≠ 0)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {τ₀ : ℝ → ℝ} (hτ : Continuous τ₀) {T : Set ℝ}
    (hdom : ∀ t ∈ T, ∀ s ∈ Set.uIcc t₀ t, 0 < s + C₁ ∧ 0 < s - τ₀ s + C₁) :
    IsCubicSepZeroASys k F τ₀ (cubicSepQuadAmp C₁ C₃) (cubicSepQuadAlpha k C₁)
      (cubicSepQuadBeta k C₁ C₂) (cubicSepQuadGamma k C₁ C₂ C₃ C₄ t₀ F τ₀) T := by
  rw [isCubicSepZeroASys_def]; intro t ht
  have ht_pos : 0 < t + C₁ := (hdom t ht t Set.right_mem_uIcc).1
  have ht_ne : t + C₁ ≠ 0 := ne_of_gt ht_pos
  have hc_hd := hasDerivAt_quadAmp (C₃ := C₃) ht_pos
  have hα_hd : HasDerivAt (cubicSepQuadAlpha k C₁) (-1 / (4 * k * (t + C₁) ^ 2)) t :=
    hasDerivAt_const_div_linear (mul_ne_zero four_ne_zero hk) ht_ne
  have hβ_hd : HasDerivAt (cubicSepQuadBeta k C₁ C₂) (-C₂ / (2 * k * (t + C₁) ^ 2)) t :=
    hasDerivAt_const_div_linear (mul_ne_zero two_ne_zero hk) ht_ne
  let g : ℝ → ℝ := fun s ↦ F (cubicSepQuadAmp C₁ C₃ s) (cubicSepQuadAmp C₁ C₃ (s - τ₀ s))
  let U : Set ℝ := { s | 0 < s + C₁ ∧ 0 < s - τ₀ s + C₁ }
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_id.add continuous_const)).inter
      (isOpen_lt continuous_const ((continuous_id.sub hτ).add continuous_const))
  have hU_cont : ContinuousOn g U := fun s hs ↦ by
    have h1 : ContinuousAt (cubicSepQuadAmp C₁ C₃) s := (hasDerivAt_quadAmp hs.1).continuousAt
    have h2 : ContinuousAt (fun u ↦ cubicSepQuadAmp C₁ C₃ (u - τ₀ u)) s :=
      ContinuousAt.comp (g := cubicSepQuadAmp C₁ C₃) (f := fun u ↦ u - τ₀ u)
        (hasDerivAt_quadAmp hs.2).continuousAt (continuousAt_id.sub hτ.continuousAt)
    exact ((hF.continuousAt).comp (h1.prodMk h2)).continuousWithinAt
  have hint_hd : HasDerivAt (fun u ↦ ∫ s in t₀..u, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hU_cont.mono (hdom t ht)).intervalIntegrable)
      (hU_cont.stronglyMeasurableAtFilter hU_open t (hdom t ht t Set.right_mem_uIcc))
      (hU_cont.continuousAt (hU_open.mem_nhds (hdom t ht t Set.right_mem_uIcc)))
  have hγ_hd : HasDerivAt (cubicSepQuadGamma k C₁ C₂ C₃ C₄ t₀ F τ₀)
      (-C₂ ^ 2 / (4 * k * (t + C₁) ^ 2) + g t) t := by
    convert ((hasDerivAt_const_div_linear (A := C₂ ^ 2) (mul_ne_zero four_ne_zero hk) ht_ne).add
      hint_hd).add_const C₄ using 1
    ext s; rfl
  refine ⟨hc_hd.differentiableAt, hα_hd.differentiableAt, hβ_hd.differentiableAt,
    hγ_hd.differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [hα_hd.deriv, cubicSepQuadAlpha_apply]; field_simp [hk, ht_ne]
  · rw [hβ_hd.deriv, cubicSepQuadAlpha_apply, cubicSepQuadBeta_apply]; field_simp [hk, ht_ne]
  · rw [hγ_hd.deriv, cubicSepQuadBeta_apply]; dsimp [g]; field_simp [hk, ht_ne]; ring
  · rw [hc_hd.deriv, cubicSepQuadAlpha_apply, cubicSepQuadAmp_apply]
    have hsq_ne : Real.sqrt (t + C₁) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
    field_simp [hk, ht_ne, hsq_ne]; ring

/-- Explicit `a = 0` quadrature solution of the complex variable-delay NLS equation for
`F(|u|, |ū|) = b |ū|²`. -/
theorem isDelayNlsVarSolOn_zero_quadrature1 {k b C₁ C₂ C₃ C₄ t₀ : ℝ} (hk : k ≠ 0)
    {τ₀ : ℝ → ℝ} (hτ : Continuous τ₀) {T : Set ℝ}
    (hdom : ∀ t ∈ T, ∀ s ∈ Set.uIcc t₀ t, 0 < s + C₁ ∧ 0 < s - τ₀ s + C₁) :
    IsDelayNlsVarSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot1 b) (Set.univ ×ˢ T)
      (cubicSeparableField (fun _ ↦ 0) (cubicSepQuadAmp C₁ C₃) (cubicSepQuadAlpha k C₁)
        (cubicSepQuadBeta k C₁ C₂)
        (cubicSepQuadGamma k C₁ C₂ C₃ C₄ t₀ (cubicDelayPot1 b) τ₀)) := by
  have hF : Continuous (Function.uncurry (cubicDelayPot1 b)) := by
    change Continuous (fun p : ℝ × ℝ ↦ b * p.2 ^ 2); fun_prop
  exact isDelayNlsVarSolOn_cubicSeparable1
    ((isCubicSepVarSys1_zero_iff k b τ₀ (cubicSepQuadAmp C₁ C₃) (cubicSepQuadAlpha k C₁)
      (cubicSepQuadBeta k C₁ C₂)
      (cubicSepQuadGamma k C₁ C₂ C₃ C₄ t₀ (cubicDelayPot1 b) τ₀) T).mpr
      (isCubicSepZeroASys_quadrature hk hF hτ hdom))

/-- Explicit `a = 0` quadrature solution of the complex variable-delay NLS equation for
`F(|u|, |ū|) = b |u| |ū|` when `0 ≤ C₃`. -/
theorem isDelayNlsVarSolOn_zero_quadrature2 {k b C₁ C₂ C₃ C₄ t₀ : ℝ} (hk : k ≠ 0)
    (hC₃ : 0 ≤ C₃) {τ₀ : ℝ → ℝ} (hτ : Continuous τ₀) {T : Set ℝ}
    (hdom : ∀ t ∈ T, ∀ s ∈ Set.uIcc t₀ t, 0 < s + C₁ ∧ 0 < s - τ₀ s + C₁) :
    IsDelayNlsVarSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot2 b) (Set.univ ×ˢ T)
      (cubicSeparableField (fun _ ↦ 0) (cubicSepQuadAmp C₁ C₃) (cubicSepQuadAlpha k C₁)
        (cubicSepQuadBeta k C₁ C₂)
        (cubicSepQuadGamma k C₁ C₂ C₃ C₄ t₀ (cubicDelayPot2 b) τ₀)) := by
  have hF : Continuous (Function.uncurry (cubicDelayPot2 b)) := by
    change Continuous (fun p : ℝ × ℝ ↦ b * p.1 * p.2); fun_prop
  have hsol := isDelayNlsVarSolOn_cubicSeparable2
    ((isCubicSepVarSys2_zero_iff k b τ₀ (cubicSepQuadAmp C₁ C₃) (cubicSepQuadAlpha k C₁)
      (cubicSepQuadBeta k C₁ C₂)
      (cubicSepQuadGamma k C₁ C₂ C₃ C₄ t₀ (cubicDelayPot2 b) τ₀) T).mpr
      (isCubicSepZeroASys_quadrature hk hF hτ hdom))
  rw [isDelayNlsVarSolOn_def] at hsol ⊢; intro x t hxt
  refine hsol x t ⟨hxt.2, ?_, ?_⟩
  · simp only [zero_mul, zero_add, cubicSepQuadAmp_apply]; exact div_nonneg hC₃ (Real.sqrt_nonneg _)
  · simp only [zero_mul, zero_add, cubicSepQuadAmp_apply]; exact div_nonneg hC₃ (Real.sqrt_nonneg _)

/-- Explicit `a = 0` quadrature solution of the complex variable-delay NLS equation for
`F(|u|, |ū|) = b₁ |u|² + b₂ |ū|²`. -/
theorem isDelayNlsVarSolOn_zero_quadrature3 {k b₁ b₂ C₁ C₂ C₃ C₄ t₀ : ℝ} (hk : k ≠ 0)
    {τ₀ : ℝ → ℝ} (hτ : Continuous τ₀) {T : Set ℝ}
    (hdom : ∀ t ∈ T, ∀ s ∈ Set.uIcc t₀ t, 0 < s + C₁ ∧ 0 < s - τ₀ s + C₁) :
    IsDelayNlsVarSolOn k (fun _ s ↦ τ₀ s) (cubicDelayPot3 b₁ b₂) (Set.univ ×ˢ T)
      (cubicSeparableField (fun _ ↦ 0) (cubicSepQuadAmp C₁ C₃) (cubicSepQuadAlpha k C₁)
        (cubicSepQuadBeta k C₁ C₂)
        (cubicSepQuadGamma k C₁ C₂ C₃ C₄ t₀ (cubicDelayPot3 b₁ b₂) τ₀)) := by
  have hF : Continuous (Function.uncurry (cubicDelayPot3 b₁ b₂)) := by
    change Continuous (fun p : ℝ × ℝ ↦ b₁ * p.1 ^ 2 + b₂ * p.2 ^ 2); fun_prop
  exact isDelayNlsVarSolOn_cubicSeparable3
    ((isCubicSepVarSys3_zero_iff k b₁ b₂ τ₀ (cubicSepQuadAmp C₁ C₃) (cubicSepQuadAlpha k C₁)
      (cubicSepQuadBeta k C₁ C₂)
      (cubicSepQuadGamma k C₁ C₂ C₃ C₄ t₀ (cubicDelayPot3 b₁ b₂) τ₀) T).mpr
      (isCubicSepZeroASys_quadrature hk hF hτ hdom))

end Papers.arxiv_2411_19349
