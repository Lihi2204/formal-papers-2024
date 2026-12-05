module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aymard, "Oscillating Turing
   patterns, chaos and strange attractors in a reaction-diffusion system augmented with self-
   and cross-diffusion terms", arXiv:2412.17076, https://arxiv.org/abs/2412.17076. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17076.Model
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Fourth-Order Runge-Kutta Temporal Integration

This module formalizes the classical fourth-order Runge-Kutta (RK4) temporal discretization
scheme used to integrate the semi-discrete Fourier-space reaction-diffusion ODE system, together
with its equilibrium-preservation property, its explicit two-species Fourier-mode expansion, its
exact fourth-order Taylor consistency on autonomous linear systems, and its reduction to
Simpson's quadrature rule with exact integration of cubic polynomials.

## Main declarations

- `rk4Stage1`, `rk4Stage2`, `rk4Stage3`, `rk4Stage4`, `rk4Step`, `rk4Iter`, `rk4Time`:
  the four RK4 stages, single-step update, $n$-step iteration, and discrete time grid
  $t^n = n\Delta t$.
- `rk4Step_of_eq_zero`, `rk4Iter_of_eq_zero`: preservation of stationary points $F(U) = 0$.
- `fourierOdeRhs`, `fourierOdeRhsInt`, `rk4Step_fourierOdeRhs`: right-hand side of the
  Fourier-space ODE system $\partial_t \hat{u}_i = -k^2 \hat{\mu}_i + \hat{R}_i$ and its
  explicit two-species RK4 update.
- `rk4Step_linear`, `rk4Step_scalar_linear`: exact fourth-order Taylor expansion of RK4 on
  autonomous linear operators $A : V \to_{\mathbb{R}} V$.
- `rk4Step_autonomousAug`, `simpson_exact_cubic`, `rk4Step_exact_cubic`, `rk4Iter_exact_cubic`:
  autonomous augmentation of $y'(t) = f(t)$ yielding Simpson's rule and exact integration of
  cubic polynomials.

## Source correspondence

- `spectral.tex` (`arXiv:2412.17076`, Section 2.2.1, equation
  `\label{FT_EDP}`; Section 2.2.2, equation `\label{RK4}`).
-/

public section

namespace Papers.arxiv_2412_17076

section GeneralRK4

/-- First stage $U_1 = U$ of the classical fourth-order Runge-Kutta scheme (`\label{RK4}`). -/
def rk4Stage1 {V : Type*} (_F : V → V) (U : V) : V :=
  U

@[simp]
lemma rk4Stage1_apply {V : Type*} (F : V → V) (U : V) : rk4Stage1 F U = U := by
  unfold rk4Stage1; rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Second stage $U_2 = U_1 + \frac{\Delta t}{2} F(U_1)$ of the classical fourth-order
Runge-Kutta scheme (`\label{RK4}`). -/
noncomputable def rk4Stage2 (F : V → V) (dt : ℝ) (U : V) : V :=
  U + (dt / 2) • F (rk4Stage1 F U)

/-- Third stage $U_3 = U_1 + \frac{\Delta t}{2} F(U_2)$ of the classical fourth-order
Runge-Kutta scheme (`\label{RK4}`). -/
noncomputable def rk4Stage3 (F : V → V) (dt : ℝ) (U : V) : V :=
  U + (dt / 2) • F (rk4Stage2 F dt U)

/-- Fourth stage $U_4 = U_1 + \Delta t\, F(U_3)$ of the classical fourth-order Runge-Kutta
scheme (`\label{RK4}`). -/
noncomputable def rk4Stage4 (F : V → V) (dt : ℝ) (U : V) : V :=
  U + dt • F (rk4Stage3 F dt U)

/-- Single time step of the classical fourth-order Runge-Kutta (RK4) method (`\label{RK4}`):
$U^{n+1} = U^n + \frac{\Delta t}{6}\bigl(F(U_1) + 2 F(U_2) + 2 F(U_3) + F(U_4)\bigr)$. -/
noncomputable def rk4Step (F : V → V) (dt : ℝ) (U : V) : V :=
  U + (dt / 6) •
    (F (rk4Stage1 F U) + (2 : ℝ) • F (rk4Stage2 F dt U) +
      (2 : ℝ) • F (rk4Stage3 F dt U) + F (rk4Stage4 F dt U))

/-- Discrete time grid $t^n = n \Delta t$ associated with time step $\Delta t$. -/
def rk4Time (dt : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * dt

/-- Multi-step iteration of the classical fourth-order Runge-Kutta scheme starting from initial
state $U_0$ and advancing $n$ steps of size $\Delta t$. -/
noncomputable def rk4Iter (F : V → V) (dt : ℝ) : ℕ → V → V
  | 0, U₀ => U₀
  | n + 1, U₀ => rk4Step F dt (rk4Iter F dt n U₀)

lemma rk4Stage2_def (F : V → V) (dt : ℝ) (U : V) :
    rk4Stage2 F dt U = U + (dt / 2) • F U := by
  unfold rk4Stage2 rk4Stage1; rfl

lemma rk4Stage3_def (F : V → V) (dt : ℝ) (U : V) :
    rk4Stage3 F dt U = U + (dt / 2) • F (rk4Stage2 F dt U) := by
  unfold rk4Stage3; rfl

lemma rk4Stage4_def (F : V → V) (dt : ℝ) (U : V) :
    rk4Stage4 F dt U = U + dt • F (rk4Stage3 F dt U) := by
  unfold rk4Stage4; rfl

lemma rk4Step_def (F : V → V) (dt : ℝ) (U : V) :
    rk4Step F dt U =
      U + (dt / 6) •
        (F U + (2 : ℝ) • F (rk4Stage2 F dt U) +
          (2 : ℝ) • F (rk4Stage3 F dt U) + F (rk4Stage4 F dt U)) := by
  unfold rk4Step rk4Stage1; rfl

@[simp]
lemma rk4Time_zero (dt : ℝ) : rk4Time dt 0 = 0 := by
  simp [rk4Time]

@[simp]
lemma rk4Time_succ (dt : ℝ) (n : ℕ) : rk4Time dt (n + 1) = rk4Time dt n + dt := by
  simp [rk4Time, add_mul]

lemma rk4Time_add (dt : ℝ) (m n : ℕ) :
    rk4Time dt (m + n) = rk4Time dt m + rk4Time dt n := by
  simp [rk4Time, add_mul]

@[simp]
lemma rk4Iter_zero (F : V → V) (dt : ℝ) (U₀ : V) : rk4Iter F dt 0 U₀ = U₀ := by
  simp [rk4Iter]

@[simp]
lemma rk4Iter_succ (F : V → V) (dt : ℝ) (n : ℕ) (U₀ : V) :
    rk4Iter F dt (n + 1) U₀ = rk4Step F dt (rk4Iter F dt n U₀) := by
  simp [rk4Iter]

lemma rk4Iter_one (F : V → V) (dt : ℝ) (U₀ : V) :
    rk4Iter F dt 1 U₀ = rk4Step F dt U₀ := by
  simp

lemma rk4Iter_add (F : V → V) (dt : ℝ) (m n : ℕ) (U₀ : V) :
    rk4Iter F dt (m + n) U₀ = rk4Iter F dt m (rk4Iter F dt n U₀) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih]

lemma rk4Iter_iterate (F : V → V) (dt : ℝ) (n : ℕ) (U₀ : V) :
    rk4Iter F dt n U₀ = (rk4Step F dt)^[n] U₀ := by
  induction n with
  | zero => simp
  | succ n ih => rw [rk4Iter_succ, ih, Function.iterate_succ_apply']

/-- Taking a zero time step $\Delta t = 0$ leaves any state invariant. -/
theorem rk4Step_zero_dt (F : V → V) (U : V) : rk4Step F 0 U = U := by
  simp [rk4Step_def]

end GeneralRK4

section EquilibriumPreservation

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma rk4Stage2_of_eq_zero {F : V → V} {U : V} (hU : F U = 0) (dt : ℝ) :
    rk4Stage2 F dt U = U := by
  simp [rk4Stage2_def, hU]

private lemma rk4Stage3_of_eq_zero {F : V → V} {U : V} (hU : F U = 0) (dt : ℝ) :
    rk4Stage3 F dt U = U := by
  simp [rk4Stage3_def, rk4Stage2_of_eq_zero hU dt, hU]

private lemma rk4Stage4_of_eq_zero {F : V → V} {U : V} (hU : F U = 0) (dt : ℝ) :
    rk4Stage4 F dt U = U := by
  simp [rk4Stage4_def, rk4Stage3_of_eq_zero hU dt, hU]

/-- Equilibrium preservation for a single RK4 step: any stationary point $F(U) = 0$ is a fixed
point of `rk4Step F dt` for every time step $\Delta t$. -/
theorem rk4Step_of_eq_zero {F : V → V} {U : V} (hU : F U = 0) (dt : ℝ) :
    rk4Step F dt U = U := by
  rw [rk4Step_def, rk4Stage2_of_eq_zero hU dt, rk4Stage3_of_eq_zero hU dt,
    rk4Stage4_of_eq_zero hU dt, hU]
  simp

/-- Equilibrium preservation for multi-step RK4 iteration: if $F(U) = 0$, then
`rk4Iter F dt n U = U` for all step counts $n$ and step sizes $\Delta t$. -/
theorem rk4Iter_of_eq_zero {F : V → V} {U : V} (hU : F U = 0) (dt : ℝ) (n : ℕ) :
    rk4Iter F dt n U = U := by
  induction n with
  | zero => simp
  | succ n ih => rw [rk4Iter_succ, ih, rk4Step_of_eq_zero hU dt]

end EquilibriumPreservation

section FourierCoupling

/-- First-species right-hand side $\hat{F}_1(U)_k = -w_k^2 (\hat{\mu}_1(U))_k + (\hat{R}_1(U))_k$
of the Fourier-space ODE system (`\label{FT_EDP}`). -/
def fourierOdeRhs1 {ι : Type*} (wsq : ι → ℝ)
    (muHat rHat : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ))
    (U : (ι → ℂ) × (ι → ℂ)) (k : ι) : ℂ :=
  -(wsq k : ℂ) * (muHat U).1 k + (rHat U).1 k

/-- Second-species right-hand side $\hat{F}_2(U)_k = -w_k^2 (\hat{\mu}_2(U))_k + (\hat{R}_2(U))_k$
of the Fourier-space ODE system (`\label{FT_EDP}`). -/
def fourierOdeRhs2 {ι : Type*} (wsq : ι → ℝ)
    (muHat rHat : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ))
    (U : (ι → ℂ) × (ι → ℂ)) (k : ι) : ℂ :=
  -(wsq k : ℂ) * (muHat U).2 k + (rHat U).2 k

/-- Coupled two-species Fourier-space ODE right-hand side (`\label{FT_EDP}`), sending
$(\hat{u}_1, \hat{u}_2)$ to
$\bigl(k \mapsto -w_k^2 (\hat{\mu}_1)_k + (\hat{R}_1)_k,\;
k \mapsto -w_k^2 (\hat{\mu}_2)_k + (\hat{R}_2)_k\bigr)$. -/
def fourierOdeRhs {ι : Type*} (wsq : ι → ℝ)
    (muHat rHat : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ))
    (U : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  (fun k ↦ -(wsq k : ℂ) * (muHat U).1 k + (rHat U).1 k,
   fun k ↦ -(wsq k : ℂ) * (muHat U).2 k + (rHat U).2 k)

/-- Integer-indexed Fourier-space ODE right-hand side $\partial_t \hat{u}_i = -k^2 \hat{\mu}_i +
\hat{R}_i$ (`\label{FT_EDP}`) with squared wave number $w_k^2 = k^2$ for $k \in \mathbb{Z}$. -/
def fourierOdeRhsInt (muHat rHat : (ℤ → ℂ) × (ℤ → ℂ) → (ℤ → ℂ) × (ℤ → ℂ))
    (U : (ℤ → ℂ) × (ℤ → ℂ)) : (ℤ → ℂ) × (ℤ → ℂ) :=
  fourierOdeRhs (fun k : ℤ ↦ (k : ℝ) ^ 2) muHat rHat U

@[simp]
lemma fourierOdeRhs_fst {ι : Type*} (wsq : ι → ℝ)
    (muHat rHat : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ))
    (U : (ι → ℂ) × (ι → ℂ)) :
    (fourierOdeRhs wsq muHat rHat U).1 = fourierOdeRhs1 wsq muHat rHat U := by
  unfold fourierOdeRhs fourierOdeRhs1; rfl

@[simp]
lemma fourierOdeRhs_snd {ι : Type*} (wsq : ι → ℝ)
    (muHat rHat : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ))
    (U : (ι → ℂ) × (ι → ℂ)) :
    (fourierOdeRhs wsq muHat rHat U).2 = fourierOdeRhs2 wsq muHat rHat U := by
  unfold fourierOdeRhs fourierOdeRhs2; rfl

@[simp]
lemma fourierOdeRhs1_apply {ι : Type*} (wsq : ι → ℝ)
    (muHat rHat : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ))
    (U : (ι → ℂ) × (ι → ℂ)) (k : ι) :
    fourierOdeRhs1 wsq muHat rHat U k = -(wsq k : ℂ) * (muHat U).1 k + (rHat U).1 k := by
  unfold fourierOdeRhs1; rfl

@[simp]
lemma fourierOdeRhs2_apply {ι : Type*} (wsq : ι → ℝ)
    (muHat rHat : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ))
    (U : (ι → ℂ) × (ι → ℂ)) (k : ι) :
    fourierOdeRhs2 wsq muHat rHat U k = -(wsq k : ℂ) * (muHat U).2 k + (rHat U).2 k := by
  unfold fourierOdeRhs2; rfl

/-- Explicit two-species mode-by-mode expansion of the RK4 update (`\label{RK4}`) applied to the
coupled Fourier-space ODE system (`\label{FT_EDP}`). -/
theorem rk4Step_fourierOdeRhs {ι : Type*} (wsq : ι → ℝ)
    (muHat rHat : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ))
    (dt : ℝ) (u1Hat u2Hat : ι → ℂ) :
    let F := fourierOdeRhs wsq muHat rHat
    let U₁ := (u1Hat, u2Hat)
    let U₂ := rk4Stage2 F dt U₁
    let U₃ := rk4Stage3 F dt U₁
    let U₄ := rk4Stage4 F dt U₁
    rk4Step F dt U₁ =
      (fun k ↦ u1Hat k + ((dt / 6 : ℝ) : ℂ) *
        ((-(wsq k : ℂ) * (muHat U₁).1 k + (rHat U₁).1 k) +
         2 * (-(wsq k : ℂ) * (muHat U₂).1 k + (rHat U₂).1 k) +
         2 * (-(wsq k : ℂ) * (muHat U₃).1 k + (rHat U₃).1 k) +
         (-(wsq k : ℂ) * (muHat U₄).1 k + (rHat U₄).1 k)),
       fun k ↦ u2Hat k + ((dt / 6 : ℝ) : ℂ) *
        ((-(wsq k : ℂ) * (muHat U₁).2 k + (rHat U₁).2 k) +
         2 * (-(wsq k : ℂ) * (muHat U₂).2 k + (rHat U₂).2 k) +
         2 * (-(wsq k : ℂ) * (muHat U₃).2 k + (rHat U₃).2 k) +
         (-(wsq k : ℂ) * (muHat U₄).2 k + (rHat U₄).2 k))) := by
  dsimp only
  ext k <;>
    simp only [rk4Step_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, Complex.real_smul, fourierOdeRhs_fst, fourierOdeRhs_snd,
      fourierOdeRhs1_apply, fourierOdeRhs2_apply] <;>
    push_cast <;>
    ring

/-- Any Fourier-space steady state satisfying $-w_k^2 (\hat{\mu}_i(U))_k + (\hat{R}_i(U))_k = 0$
for all modes $k$ and species $i \in \{1, 2\}$ is preserved by multi-step RK4 integration. -/
theorem rk4Iter_fourierOdeRhs_of_eq_zero {ι : Type*} (wsq : ι → ℝ)
    (muHat rHat : (ι → ℂ) × (ι → ℂ) → (ι → ℂ) × (ι → ℂ))
    {u1Hat u2Hat : ι → ℂ}
    (h1 : ∀ k, -(wsq k : ℂ) * (muHat (u1Hat, u2Hat)).1 k + (rHat (u1Hat, u2Hat)).1 k = 0)
    (h2 : ∀ k, -(wsq k : ℂ) * (muHat (u1Hat, u2Hat)).2 k + (rHat (u1Hat, u2Hat)).2 k = 0)
    (dt : ℝ) (n : ℕ) :
    rk4Iter (fourierOdeRhs wsq muHat rHat) dt n (u1Hat, u2Hat) = (u1Hat, u2Hat) := by
  refine rk4Iter_of_eq_zero ?_ dt n
  ext k
  · exact h1 k
  · exact h2 k

end FourierCoupling

section LinearConsistency

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma rk4Stage2_linear (A : V →ₗ[ℝ] V) (dt : ℝ) (U : V) :
    rk4Stage2 A dt U = U + (dt / 2) • A U :=
  rk4Stage2_def A dt U

private lemma rk4Stage3_linear (A : V →ₗ[ℝ] V) (dt : ℝ) (U : V) :
    rk4Stage3 A dt U =
      U + (dt / 2) • A U + (dt ^ 2 / 4) • A (A U) := by
  rw [rk4Stage3_def, rk4Stage2_linear, map_add, map_smul]; module

private lemma rk4Stage4_linear (A : V →ₗ[ℝ] V) (dt : ℝ) (U : V) :
    rk4Stage4 A dt U =
      U + dt • A U + (dt ^ 2 / 2) • A (A U) + (dt ^ 3 / 4) • A (A (A U)) := by
  rw [rk4Stage4_def, rk4Stage3_linear, map_add, map_add, map_smul, map_smul]; module

/-- Exact fourth-order Taylor consistency of RK4 on any autonomous linear ODE $U' = A U$
($A : V \to_{\mathbb{R}} V$): one RK4 step reproduces the truncated matrix-exponential Taylor
series through order $\Delta t^4 / 24$. -/
theorem rk4Step_linear (A : V →ₗ[ℝ] V) (dt : ℝ) (U : V) :
    rk4Step A dt U =
      U + dt • A U + (dt ^ 2 / 2) • A (A U) +
        (dt ^ 3 / 6) • A (A (A U)) + (dt ^ 4 / 24) • A (A (A (A U))) := by
  rw [rk4Step_def, rk4Stage2_linear, rk4Stage3_linear, rk4Stage4_linear]
  simp only [map_add, map_smul]; module

/-- Specialization of fourth-order linear consistency to the scalar autonomous linear ODE
$u' = \lambda u$: one RK4 step multiplies $u$ by the fourth-order Taylor polynomial of
$e^{\lambda \Delta t}$. -/
theorem rk4Step_scalar_linear (lam dt u : ℝ) :
    rk4Step (fun x : ℝ ↦ lam * x) dt u =
      (1 + dt * lam + (dt * lam) ^ 2 / 2 + (dt * lam) ^ 3 / 6 + (dt * lam) ^ 4 / 24) * u := by
  let A : ℝ →ₗ[ℝ] ℝ := LinearMap.mulLeft ℝ lam
  have h := rk4Step_linear A dt u
  change rk4Step A dt u = _
  rw [h]
  simp only [A, LinearMap.mulLeft_apply, smul_eq_mul]; ring

end LinearConsistency

section QuadratureExactness

/-- First component of RK4 applied to the autonomous augmentation $(t, y) \mapsto (1, f(t))$ of
the non-autonomous scalar ODE $y'(t) = f(t)$ advances the time variable exactly by $\Delta t$. -/
theorem rk4Step_autonomousAug_fst (f : ℝ → ℝ) (dt t₀ y₀ : ℝ) :
    (rk4Step (fun q : ℝ × ℝ ↦ (1, f q.1)) dt (t₀, y₀)).1 = t₀ + dt := by
  simp only [rk4Step_def, rk4Stage2_def, rk4Stage3_def, rk4Stage4_def,
    Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

/-- Second component of RK4 applied to the autonomous augmentation $(t, y) \mapsto (1, f(t))$ of
$y'(t) = f(t)$ reduces to Simpson's rule
$y_0 + \frac{\Delta t}{6}\bigl(f(t_0) + 4 f(t_0 + \Delta t / 2) + f(t_0 + \Delta t)\bigr)$. -/
theorem rk4Step_autonomousAug_snd (f : ℝ → ℝ) (dt t₀ y₀ : ℝ) :
    (rk4Step (fun q : ℝ × ℝ ↦ (1, f q.1)) dt (t₀, y₀)).2 =
      y₀ + (dt / 6) * (f t₀ + 4 * f (t₀ + dt / 2) + f (t₀ + dt)) := by
  simp only [rk4Step_def, rk4Stage2_def, rk4Stage3_def, rk4Stage4_def,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hmid : t₀ + dt / 2 * (1 : ℝ) = t₀ + dt / 2 := by ring
  have hend : t₀ + dt * (1 : ℝ) = t₀ + dt := by ring
  rw [hmid, hend]; ring

/-- Combined state update of RK4 on the autonomous augmentation $(t, y) \mapsto (1, f(t))$ of
$y'(t) = f(t)$. -/
theorem rk4Step_autonomousAug (f : ℝ → ℝ) (dt t₀ y₀ : ℝ) :
    rk4Step (fun q : ℝ × ℝ ↦ (1, f q.1)) dt (t₀, y₀) =
      (t₀ + dt, y₀ + (dt / 6) * (f t₀ + 4 * f (t₀ + dt / 2) + f (t₀ + dt))) :=
  Prod.ext (rk4Step_autonomousAug_fst f dt t₀ y₀) (rk4Step_autonomousAug_snd f dt t₀ y₀)

/-- Over $n$ steps of size $\Delta t$, the time component of `rk4Iter` on the autonomous
augmentation $(t, y) \mapsto (1, f(t))$ equals $t_0 + n \Delta t$. -/
theorem rk4Iter_autonomousAug_fst (f : ℝ → ℝ) (dt : ℝ) (n : ℕ) (t₀ y₀ : ℝ) :
    (rk4Iter (fun q : ℝ × ℝ ↦ (1, f q.1)) dt n (t₀, y₀)).1 = t₀ + rk4Time dt n := by
  induction n with
  | zero => simp
  | succ n ih => rw [rk4Iter_succ, rk4Step_autonomousAug_fst, ih, rk4Time_succ]; ring

/-- Simpson's rule integrates every cubic polynomial
$f(t) = c_0 + c_1 t + c_2 t^2 + c_3 t^3$ exactly on $[t_0, t_0 + \Delta t]$. -/
theorem simpson_exact_cubic (c₀ c₁ c₂ c₃ t₀ dt : ℝ) :
    let f : ℝ → ℝ := fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3
    ∫ t in t₀..(t₀ + dt), f t =
      (dt / 6) * (f t₀ + 4 * f (t₀ + dt / 2) + f (t₀ + dt)) := by
  intro f
  let G : ℝ → ℝ := fun t ↦ c₀ * t + c₁ * (t ^ 2 / 2) + c₂ * (t ^ 3 / 3) + c₃ * (t ^ 4 / 4)
  have hderiv : ∀ t ∈ Set.uIcc t₀ (t₀ + dt), HasDerivAt G (f t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by simpa using (hasDerivAt_pow 3 t)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * t ^ 3) t := by simpa using (hasDerivAt_pow 4 t)
    have hcomb : HasDerivAt G
        (c₀ * 1 + c₁ * (2 * t / 2) + c₂ * (3 * t ^ 2 / 3) + c₃ * (4 * t ^ 3 / 4)) t :=
      ((((hasDerivAt_id t).const_mul c₀).add ((h1.div_const 2).const_mul c₁)).add
        ((h2.div_const 3).const_mul c₂)).add ((h3.div_const 4).const_mul c₃)
    convert hcomb using 1
    dsimp only [f]; ring
  have hint : IntervalIntegrable f MeasureTheory.volume t₀ (t₀ + dt) :=
    (by dsimp only [f]; fun_prop : Continuous f).intervalIntegrable t₀ (t₀ + dt)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G, f]; ring

/-- Single-step exactness of RK4 on cubic scalar ODEs
$y'(t) = c_0 + c_1 t + c_2 t^2 + c_3 t^3$. -/
theorem rk4Step_exact_cubic (c₀ c₁ c₂ c₃ dt t₀ y₀ : ℝ) :
    let f : ℝ → ℝ := fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3
    (rk4Step (fun q : ℝ × ℝ ↦ (1, f q.1)) dt (t₀, y₀)).2 =
      y₀ + ∫ t in t₀..(t₀ + dt), f t := by
  intro f
  rw [rk4Step_autonomousAug_snd, simpson_exact_cubic]

/-- Multi-step exactness of RK4 on cubic scalar ODEs
$y'(t) = c_0 + c_1 t + c_2 t^2 + c_3 t^3$ over $n$ steps of size $\Delta t$. -/
theorem rk4Iter_exact_cubic (c₀ c₁ c₂ c₃ dt : ℝ) (n : ℕ) (t₀ y₀ : ℝ) :
    let f : ℝ → ℝ := fun t ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3
    (rk4Iter (fun q : ℝ × ℝ ↦ (1, f q.1)) dt n (t₀, y₀)).2 =
      y₀ + ∫ t in t₀..(t₀ + rk4Time dt n), f t := by
  intro f
  have hcont : Continuous f := by dsimp only [f]; fun_prop
  induction n with
  | zero => simp
  | succ n ih =>
    have ht_fst :
        (rk4Iter (fun q : ℝ × ℝ ↦ (1, f q.1)) dt n (t₀, y₀)).1 = t₀ + rk4Time dt n :=
      rk4Iter_autonomousAug_fst f dt n t₀ y₀
    rw [rk4Iter_succ, rk4Step_autonomousAug_snd, ht_fst, ← simpson_exact_cubic, ih]
    have hadj :
        (∫ t in t₀..(t₀ + rk4Time dt n), f t) +
          (∫ t in (t₀ + rk4Time dt n)..(t₀ + rk4Time dt n + dt), f t) =
        ∫ t in t₀..(t₀ + rk4Time dt n + dt), f t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable t₀ (t₀ + rk4Time dt n))
        (hcont.intervalIntegrable (t₀ + rk4Time dt n) (t₀ + rk4Time dt n + dt))
    rw [add_assoc, hadj, rk4Time_succ, ← add_assoc]

end QuadratureExactness

end Papers.arxiv_2412_17076
