module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Jaulin, "Modeling and control of the
   rodwheel", arXiv:2401.08666 (v1), https://arxiv.org/abs/2401.08666. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08666.StateEquations
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Numerical Simulation, Upright Straight-Ahead Invariance, and Control of the Rodwheel

Under standard Lean axioms, this module formalizes the numerical time-integration scheme,
simulation benchmark initial conditions, upright straight-ahead invariant manifold,
uncontrollability of the transverse variables on that manifold, and feedback controllers of
Sections 3 and 4 of `arXiv:2401.08666v1`:

1. **Ralston 2-stage Runge–Kutta simulator**: `ralstonRK2Step`, `rodwheelRK2Step`,
   `rodwheelRK2Iter`, second-order Taylor consistency `ralstonRK2Step_second_order_consistency`
   at $\Delta t = 0$, and linear-subspace invariance `ralstonRK2Step_preserves_subspace`.
2. **Benchmark initial condition**: `simInitialState`
   $(4, 0, 0, 0.3, 0, -0.5, 6, -3, 0, 0)$ (noting the 8-variable LHS display typo in
   `rodwheel.tex`) and verification that it avoids Euler gimbal lock
   (`simInitialState_no_gimbalLock`).
3. **Upright straight-ahead manifold and non-controllability**: `IsUprightStraight`
   ($\theta = 0, \dot{\theta} = 0, \dot{\psi} = 0$), `IsUprightHeading`, exact closed-form
   reduction `rodwheelStateRHS_uprightStraight` of $\mathbf{f}(\mathbf{x}, u)$ on the upright
   manifold for arbitrary motor torque $u \in \mathbb{R}$, discrete-time invariance
   `rodwheelRK2Iter_preserves_uprightHeading`, and continuous-time invariance
   `uprightHeading_invariant_of_ode` via Gronwall's inequality.
4. **Feedback controllers and steady-state equilibrium analysis**: Case 1 PD speed-tracking
   controller (`case1BetaRef`, `case1Controller`, `case1InitialState`, `perturbedInitialState`,
   `case1Controller_upright_equilibrium_iff`) and the precession-damping controller
   (`stabBetaRef`, `stabilizingController`, `stabilizingController_upright_equilibrium_iff`).

## Main declarations

- **Ralston RK2 integrator**: `Papers.arxiv_2401_08666.ralstonRK2Step`,
  `Papers.arxiv_2401_08666.rodwheelRK2Step`, `Papers.arxiv_2401_08666.rodwheelRK2Iter`,
  `Papers.arxiv_2401_08666.ralstonRK2Step_second_order_consistency`,
  `Papers.arxiv_2401_08666.ralstonRK2Step_preserves_subspace`.
- **Simulation benchmark**: `Papers.arxiv_2401_08666.simInitialState`,
  `Papers.arxiv_2401_08666.simInitialState_no_gimbalLock`.
- **Upright straight-ahead invariance**: `Papers.arxiv_2401_08666.IsUprightStraight`,
  `Papers.arxiv_2401_08666.IsUprightHeading`, `Papers.arxiv_2401_08666.uprightSpinAccel`,
  `Papers.arxiv_2401_08666.uprightRodAccel`,
  `Papers.arxiv_2401_08666.rodwheelStateRHS_uprightStraight`,
  `Papers.arxiv_2401_08666.rodwheelRK2Iter_preserves_uprightHeading`,
  `Papers.arxiv_2401_08666.uprightHeading_invariant_of_ode`.
- **Controllers and equilibria**: `Papers.arxiv_2401_08666.case1BetaRef`,
  `Papers.arxiv_2401_08666.case1Controller`, `Papers.arxiv_2401_08666.case1InitialState`,
  `Papers.arxiv_2401_08666.perturbedInitialState`,
  `Papers.arxiv_2401_08666.case1Controller_upright_equilibrium_iff`,
  `Papers.arxiv_2401_08666.stabBetaRef`, `Papers.arxiv_2401_08666.stabilizingController`,
  `Papers.arxiv_2401_08666.stabilizingController_upright_equilibrium_iff`.

## Source correspondence

From `rodwheel.tex` (`arXiv:2401.08666v1`):
- Section 3.1: Ralston RK2 integrator
  `x = x + dt * (0.25 * f(x,u) + 0.75 * f(x + (2/3)*dt*f(x,u), u))` (`ralstonRK2Step`,
  `rodwheelRK2Step`, `rodwheelRK2Iter`) and initial state `(4, 0, 0, 0.3, 0, -0.5, 6, -3, 0, 0)`
  (`simInitialState`).
- Section 3.2 & Section 4: symmetry invariance and non-controllability on the upright
  straight-ahead manifold $\theta = 0, \dot{\theta} = 0, \dot{\psi} = 0$ (`IsUprightStraight`,
  `IsUprightHeading`, `rodwheelStateRHS_uprightStraight`, `uprightHeading_invariant_of_ode`),
  Case 1 controller $u = 20(\beta - \beta_0) + 20\dot{\beta}$, $\beta_0 = \tanh(2 - \dot{\varphi})$
  with initial states $(4,0,0,0,0,\pi,0,0,0,0)$ and $\theta(0) = 2\cdot 10^{-12}$
  (`case1Controller`, `case1InitialState`, `perturbedInitialState`,
  `case1Controller_upright_equilibrium_iff`), and precession-damping controller
  $u = 5(\beta - \beta_0) + 5\dot{\beta} + 20|\theta|$,
  $\beta_0 = 0.2\tanh(10 - \dot{\varphi})$ (`stabilizingController`,
  `stabilizingController_upright_equilibrium_iff`).

## Formalization Notes

In `rodwheel.tex` (`arXiv:2401.08666v1`), Equations in Section 3.1
and Section 3.2 print eight variable names on the left-hand side of the ten-component initial
state vector `(c_1, c_2, \varphi, \theta, \psi, \dot{\varphi}, \dot{\theta}, \dot{\psi}) =
(4, 0, 0, 0.3, 0, -0.5, 6, -3, 0, 0)`, omitting `\beta` and `\dot{\beta}` on the left while
supplying the full 10-tuple `(c_1, c_2, \varphi, \theta, \psi, \beta, \dot{\varphi}, \dot{\theta},
\dot{\psi}, \dot{\beta})` defined in Section 2.1; `simInitialState` uses the full 10-tuple.
-/

@[expose] public section

namespace Papers.arxiv_2401_08666

open Asymptotics Filter Matrix
open scoped Matrix Topology

/-! ### 1. Ralston two-stage Runge–Kutta time integrator -/

section RungeKutta

/-- One step of Ralston's second-order Runge–Kutta method
$\mathbf{x}_{k+1} = \mathbf{x}_k + \Delta t\bigl(\tfrac{1}{4}\mathbf{k}_1 +
\tfrac{3}{4}\mathbf{k}_2\bigr)$, $\mathbf{k}_1 = \mathbf{f}(\mathbf{x}_k)$,
$\mathbf{k}_2 = \mathbf{f}(\mathbf{x}_k + \tfrac{2}{3}\Delta t\,\mathbf{k}_1)$. -/
noncomputable def ralstonRK2Step {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (dt : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  let k₁ := f x
  let k₂ := f (x + ((2 / 3 : ℝ) * dt) • k₁)
  x + dt • ((1 / 4 : ℝ) • k₁ + (3 / 4 : ℝ) • k₂)

/-- Definitional expansion of `ralstonRK2Step`. -/
theorem ralstonRK2Step_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (dt : ℝ)
    (x : Fin n → ℝ) :
    ralstonRK2Step f dt x =
      let k₁ := f x
      let k₂ := f (x + ((2 / 3 : ℝ) * dt) • k₁)
      x + dt • ((1 / 4 : ℝ) • k₁ + (3 / 4 : ℝ) • k₂) := rfl

@[simp, grind =]
theorem ralstonRK2Step_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (dt : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    ralstonRK2Step f dt x i =
      x i + dt * ((1 / 4 : ℝ) * f x i +
        (3 / 4 : ℝ) * f (x + ((2 / 3 : ℝ) * dt) • f x) i) := rfl

/-- Zero-step identity `ralstonRK2Step f 0 x = x`. -/
@[simp]
theorem ralstonRK2Step_zero {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    ralstonRK2Step f 0 x = x := by
  ext i
  simp

/-- Second-order local consistency of Ralston's RK2 scheme: for any vector field $\mathbf{f}$
Fréchet differentiable at $\mathbf{x}_0$ with derivative $D\mathbf{f}(\mathbf{x}_0)$, the
truncation residual against the second-order Taylor expansion
$\mathbf{x}_0 + h\,\mathbf{f}(\mathbf{x}_0) + \tfrac{1}{2}h^2\,D\mathbf{f}(\mathbf{x}_0)
[\mathbf{f}(\mathbf{x}_0)]$ is $o(h^2)$ as $h \to 0$. -/
theorem ralstonRK2Step_second_order_consistency {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {Df : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} (hf : HasFDerivAt f Df x₀) :
    (fun h : ℝ ↦ ralstonRK2Step f h x₀ -
      (x₀ + h • f x₀ + ((1 / 2 : ℝ) * h ^ 2) • Df (f x₀))) =o[𝓝 0]
      fun h : ℝ ↦ h ^ 2 := by
  have hres : ∀ h : ℝ,
      ralstonRK2Step f h x₀ - (x₀ + h • f x₀ + ((1 / 2 : ℝ) * h ^ 2) • Df (f x₀)) =
        ((3 / 4 : ℝ) * h) •
          (f (x₀ + ((2 / 3 : ℝ) * h) • f x₀) - f x₀ - Df (((2 / 3 : ℝ) * h) • f x₀)) := by
    intro h
    ext i
    simp only [ralstonRK2Step_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_smul]
    ring
  have h_eq : (fun h : ℝ ↦ ralstonRK2Step f h x₀ -
      (x₀ + h • f x₀ + ((1 / 2 : ℝ) * h ^ 2) • Df (f x₀))) =
      fun h : ℝ ↦ ((3 / 4 : ℝ) * h) •
        (f (x₀ + ((2 / 3 : ℝ) * h) • f x₀) - f x₀ - Df (((2 / 3 : ℝ) * h) • f x₀)) :=
    funext hres
  rw [h_eq]
  have hstep : (fun h : ℝ ↦ ((2 / 3 : ℝ) * h) • f x₀) =O[𝓝 0] fun h : ℝ ↦ h := by
    refine IsBigO.of_bound ((2 / 3 : ℝ) * ‖f x₀‖) (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)]
    exact le_of_eq (mul_right_comm _ _ _)
  have htend : Tendsto (fun h : ℝ ↦ x₀ + ((2 / 3 : ℝ) * h) • f x₀) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
    have h0 : Tendsto (fun h : ℝ ↦ (2 / 3 : ℝ) * h) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul (2 / 3 : ℝ)
    simpa using (tendsto_const_nhds (x := x₀)).add (h0.smul_const (f x₀))
  have hcomp := hf.isLittleO.comp_tendsto htend
  simp only [Function.comp_def, add_sub_cancel_left] at hcomp
  have hrem : (fun h : ℝ ↦
      f (x₀ + ((2 / 3 : ℝ) * h) • f x₀) - f x₀ - Df (((2 / 3 : ℝ) * h) • f x₀)) =o[𝓝 0]
      fun h : ℝ ↦ h :=
    hcomp.trans_isBigO hstep
  rw [Asymptotics.isLittleO_iff] at hrem ⊢
  intro c hc
  filter_upwards [hrem (show 0 < c * (4 / 3 : ℝ) by positivity)] with h hh
  calc
    ‖((3 / 4 : ℝ) * h) •
        (f (x₀ + ((2 / 3 : ℝ) * h) • f x₀) - f x₀ - Df (((2 / 3 : ℝ) * h) • f x₀))‖
      = ((3 / 4 : ℝ) * ‖h‖) *
          ‖f (x₀ + ((2 / 3 : ℝ) * h) • f x₀) - f x₀ - Df (((2 / 3 : ℝ) * h) • f x₀)‖ := by
          rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ((3 / 4 : ℝ) * ‖h‖) * ((c * (4 / 3 : ℝ)) * ‖h‖) := by
          gcongr
    _ = c * ‖h ^ 2‖ := by
          rw [norm_pow]
          ring

/-- Any linear subspace invariant under $\mathbf{f}$ is invariant under `ralstonRK2Step f dt`. -/
theorem ralstonRK2Step_preserves_subspace {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (S : Submodule ℝ (Fin n → ℝ)) (hS : ∀ x ∈ S, f x ∈ S) (dt : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ S) :
    ralstonRK2Step f dt x ∈ S := by
  rw [ralstonRK2Step_def]
  dsimp only
  have hk₁ : f x ∈ S := hS x hx
  have hk₂ : f (x + ((2 / 3 : ℝ) * dt) • f x) ∈ S :=
    hS _ (S.add_mem hx (S.smul_mem _ hk₁))
  exact S.add_mem hx (S.smul_mem dt (S.add_mem (S.smul_mem _ hk₁) (S.smul_mem _ hk₂)))

/-- One Ralston RK2 time step of the closed-loop rodwheel state-space model
$\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}, u(t, \mathbf{x}))$. -/
noncomputable def rodwheelRK2Step (p : RodwheelParams)
    (ctrl : ℝ → (Fin 10 → ℝ) → ℝ) (t dt : ℝ) (x : Fin 10 → ℝ) : Fin 10 → ℝ :=
  ralstonRK2Step (fun y ↦ rodwheelStateRHS p y (ctrl t y)) dt x

/-- Definitional expansion of `rodwheelRK2Step`. -/
theorem rodwheelRK2Step_def (p : RodwheelParams) (ctrl : ℝ → (Fin 10 → ℝ) → ℝ)
    (t dt : ℝ) (x : Fin 10 → ℝ) :
    rodwheelRK2Step p ctrl t dt x =
      ralstonRK2Step (fun y ↦ rodwheelStateRHS p y (ctrl t y)) dt x := rfl

/-- $N$-step Ralston RK2 trajectory iterator starting from `(t₀, x₀)` with step size `dt`. -/
noncomputable def rodwheelRK2Iter (p : RodwheelParams)
    (ctrl : ℝ → (Fin 10 → ℝ) → ℝ) (t₀ dt : ℝ) :
    ℕ → (Fin 10 → ℝ) → Fin 10 → ℝ
  | 0, x => x
  | n + 1, x =>
      rodwheelRK2Step p ctrl (t₀ + n * dt) dt (rodwheelRK2Iter p ctrl t₀ dt n x)

@[simp]
theorem rodwheelRK2Iter_zero (p : RodwheelParams) (ctrl : ℝ → (Fin 10 → ℝ) → ℝ)
    (t₀ dt : ℝ) (x : Fin 10 → ℝ) :
    rodwheelRK2Iter p ctrl t₀ dt 0 x = x := rfl

@[simp]
theorem rodwheelRK2Iter_succ (p : RodwheelParams) (ctrl : ℝ → (Fin 10 → ℝ) → ℝ)
    (t₀ dt : ℝ) (n : ℕ) (x : Fin 10 → ℝ) :
    rodwheelRK2Iter p ctrl t₀ dt (n + 1) x =
      rodwheelRK2Step p ctrl (t₀ + n * dt) dt (rodwheelRK2Iter p ctrl t₀ dt n x) := rfl

end RungeKutta

/-! ### 2. Benchmark initial state for uncontrolled simulation -/

section BenchmarkInitialState

/-- Benchmark initial state vector
$\mathbf{x}(0) = (4, 0, 0, 0.3, 0, -0.5, 6, -3, 0, 0) \in \mathbb{R}^{10}$ used in Section 3.1
(`u = 0`) and Section 3.2 (stabilizing controller). -/
noncomputable def simInitialState : Fin 10 → ℝ :=
  ![4, 0, 0, 3 / 10, 0, -1 / 2, 6, -3, 0, 0]

/-- Definitional expansion of `simInitialState`. -/
theorem simInitialState_def :
    simInitialState = ![4, 0, 0, 3 / 10, 0, -1 / 2, 6, -3, 0, 0] := rfl

/-- The benchmark initial state `simInitialState` has stand angle $\theta(0) = 0.3 \in (0, \pi/2)$
and therefore avoids the Euler gimbal-lock singularity $\cos\theta = 0$. -/
theorem simInitialState_no_gimbalLock : Real.cos (simInitialState 3) ≠ 0 := by
  have hval : simInitialState 3 = 3 / 10 := rfl
  rw [hval]
  have hmem : (3 / 10 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hpi := Real.pi_gt_three
    constructor <;> linarith
  exact (Real.cos_pos_of_mem_Ioo hmem).ne'

end BenchmarkInitialState

/-! ### 3. Upright straight-ahead manifold, reduced dynamics, and non-controllability -/

section UprightInvariance

/-- Upright straight-ahead configuration predicate $\theta = 0 \wedge \dot{\theta} = 0 \wedge
\dot{\psi} = 0$ on the 10-dimensional state space. -/
def IsUprightStraight (x : Fin 10 → ℝ) : Prop :=
  x 3 = 0 ∧ x 7 = 0 ∧ x 8 = 0

/-- Definitional expansion of `IsUprightStraight`. -/
theorem isUprightStraight_def (x : Fin 10 → ℝ) :
    IsUprightStraight x = (x 3 = 0 ∧ x 7 = 0 ∧ x 8 = 0) := rfl

@[simp, grind =]
theorem isUprightStraight_iff (x : Fin 10 → ℝ) :
    IsUprightStraight x ↔ x 3 = 0 ∧ x 7 = 0 ∧ x 8 = 0 := Iff.rfl

/-- Upright straight-ahead predicate with fixed heading angle $\psi = \psi_0$:
$\theta = 0 \wedge \psi = \psi_0 \wedge \dot{\theta} = 0 \wedge \dot{\psi} = 0$. -/
def IsUprightHeading (ψ₀ : ℝ) (x : Fin 10 → ℝ) : Prop :=
  x 3 = 0 ∧ x 4 = ψ₀ ∧ x 7 = 0 ∧ x 8 = 0

/-- Definitional expansion of `IsUprightHeading`. -/
theorem isUprightHeading_def (ψ₀ : ℝ) (x : Fin 10 → ℝ) :
    IsUprightHeading ψ₀ x = (x 3 = 0 ∧ x 4 = ψ₀ ∧ x 7 = 0 ∧ x 8 = 0) := rfl

@[simp, grind =]
theorem isUprightHeading_iff (ψ₀ : ℝ) (x : Fin 10 → ℝ) :
    IsUprightHeading ψ₀ x ↔ x 3 = 0 ∧ x 4 = ψ₀ ∧ x 7 = 0 ∧ x 8 = 0 := Iff.rfl

theorem IsUprightHeading.toUprightStraight {ψ₀ : ℝ} {x : Fin 10 → ℝ}
    (h : IsUprightHeading ψ₀ x) : IsUprightStraight x :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Exact closed-form wheel spin acceleration $\ddot{\varphi}$ on the upright straight-ahead
manifold ($\theta = 0, \dot{\theta} = 0, \dot{\psi} = 0$). -/
noncomputable def uprightSpinAccel (p : RodwheelParams) (β dβ u : ℝ) : ℝ :=
  (p.rodLength * (u + p.rodMass * p.radius * p.rodLength * Real.sin β * dβ ^ 2) -
    p.radius * Real.cos β * (p.rodMass * p.rodLength * Real.sin β - u)) /
    (p.radius ^ 2 * p.rodLength *
      ((3 / 2 : ℝ) * p.mass + p.rodMass * Real.sin β ^ 2))

/-- Definitional expansion of `uprightSpinAccel`. -/
theorem uprightSpinAccel_def (p : RodwheelParams) (β dβ u : ℝ) :
    uprightSpinAccel p β dβ u =
      (p.rodLength * (u + p.rodMass * p.radius * p.rodLength * Real.sin β * dβ ^ 2) -
        p.radius * Real.cos β * (p.rodMass * p.rodLength * Real.sin β - u)) /
        (p.radius ^ 2 * p.rodLength *
          ((3 / 2 : ℝ) * p.mass + p.rodMass * Real.sin β ^ 2)) := rfl

/-- Exact closed-form rod angular acceleration $\ddot{\beta}$ on the upright straight-ahead
manifold ($\theta = 0, \dot{\theta} = 0, \dot{\psi} = 0$). -/
noncomputable def uprightRodAccel (p : RodwheelParams) (β dβ u : ℝ) : ℝ :=
  (((3 / 2 : ℝ) * p.mass + p.rodMass) * p.radius *
      (p.rodMass * p.rodLength * Real.sin β - u) -
    p.rodMass * p.rodLength * Real.cos β *
      (u + p.rodMass * p.radius * p.rodLength * Real.sin β * dβ ^ 2)) /
    (p.rodMass * p.radius * p.rodLength ^ 2 *
      ((3 / 2 : ℝ) * p.mass + p.rodMass * Real.sin β ^ 2))

/-- Definitional expansion of `uprightRodAccel`. -/
theorem uprightRodAccel_def (p : RodwheelParams) (β dβ u : ℝ) :
    uprightRodAccel p β dβ u =
      (((3 / 2 : ℝ) * p.mass + p.rodMass) * p.radius *
          (p.rodMass * p.rodLength * Real.sin β - u) -
        p.rodMass * p.rodLength * Real.cos β *
          (u + p.rodMass * p.radius * p.rodLength * Real.sin β * dβ ^ 2)) /
        (p.rodMass * p.radius * p.rodLength ^ 2 *
          ((3 / 2 : ℝ) * p.mass + p.rodMass * Real.sin β ^ 2)) := rfl

private lemma upright_denom_pos {p : RodwheelParams} (hp : p.IsPhysical) (β : ℝ) :
    0 < (3 / 2 : ℝ) * p.mass + p.rodMass * Real.sin β ^ 2 := by
  rcases hp with ⟨hm, _, _, hμ, _⟩
  have hsq : 0 ≤ p.rodMass * Real.sin β ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
  linarith

private lemma upright_coupling_eqs {p : RodwheelParams} (hp : p.IsPhysical) (β dβ u : ℝ) :
    (((3 / 2 : ℝ) * p.mass + p.rodMass) * p.radius ^ 2 * uprightSpinAccel p β dβ u +
        p.rodMass * p.radius * p.rodLength * Real.cos β * uprightRodAccel p β dβ u =
      u + p.rodMass * p.radius * p.rodLength * Real.sin β * dβ ^ 2) ∧
    (p.rodMass * p.radius * p.rodLength * Real.cos β * uprightSpinAccel p β dβ u +
        p.rodMass * p.rodLength ^ 2 * uprightRodAccel p β dβ u =
      p.rodMass * p.rodLength * Real.sin β - u) := by
  have hd : (3 / 2 : ℝ) * p.mass + p.rodMass * Real.sin β ^ 2 ≠ 0 :=
    (upright_denom_pos hp β).ne'
  rcases hp with ⟨_, _, hr, hμ, hl⟩
  have hr0 : p.radius ≠ 0 := hr.ne'
  have hμ0 : p.rodMass ≠ 0 := hμ.ne'
  have hl0 : p.rodLength ≠ 0 := hl.ne'
  have hpyth := Real.cos_sq_add_sin_sq β
  constructor
  · rw [uprightSpinAccel_def, uprightRodAccel_def]
    field_simp [hd, hr0, hμ0, hl0]
    linear_combination
      -(2 * p.rodMass * p.rodLength * u +
          2 * p.rodMass ^ 2 * p.rodLength ^ 2 * p.radius * Real.sin β * dβ ^ 2) * hpyth
  · rw [uprightSpinAccel_def, uprightRodAccel_def]
    field_simp [hd, hr0, hμ0, hl0]
    linear_combination
      (2 * p.rodMass * u * p.radius -
          2 * p.rodMass ^ 2 * p.rodLength * p.radius * Real.sin β) * hpyth

private lemma combinedSystemOp_uprightStraight {p : RodwheelParams} (hp : p.IsPhysical)
    {x : Fin 10 → ℝ} (hx : IsUprightStraight x) (u : ℝ) :
    let ddφ := uprightSpinAccel p (x 5) (x 9) u
    let ddβ := uprightRodAccel p (x 5) (x 9) u
    let lamMag :=
      (p.mass + p.rodMass) * p.radius * ddφ +
        p.rodMass * p.rodLength * (Real.cos (x 5) * ddβ - Real.sin (x 5) * x 9 ^ 2)
    combinedSystemOp p (coordOfState x) (fullVelOfState p x)
      ![p.radius * Real.sin (x 4) * ddφ, -p.radius * Real.cos (x 4) * ddφ, ddφ, 0, 0, ddβ]
      ![lamMag * Real.sin (x 4), -lamMag * Real.cos (x 4)] =
      u • motorInputVec8 := by
  rcases hx with ⟨hθ, hdθ, hdψ⟩
  let ddφ := uprightSpinAccel p (x 5) (x 9) u
  let ddβ := uprightRodAccel p (x 5) (x 9) u
  let lamMag :=
    (p.mass + p.rodMass) * p.radius * ddφ +
      p.rodMass * p.rodLength * (Real.cos (x 5) * ddβ - Real.sin (x 5) * x 9 ^ 2)
  let lam₀ : Fin 2 → ℝ := ![lamMag * Real.sin (x 4), -lamMag * Real.cos (x 4)]
  let ddq₀ : Fin 6 → ℝ :=
    ![p.radius * Real.sin (x 4) * ddφ, -p.radius * Real.cos (x 4) * ddφ, ddφ, 0, 0, ddβ]
  change combinedSystemOp p (coordOfState x) (fullVelOfState p x) ddq₀ lam₀ =
    u • motorInputVec8
  have ⟨hc1, hc2⟩ := upright_coupling_eqs hp (x 5) (x 9) u
  have hpyth := Real.cos_sq_add_sin_sq (x 4)
  have hdq0 : fullVelOfState p x 0 = p.radius * Real.sin (x 4) * x 6 := by
    simp [fullVelOfState_def, rollingCenterVel_zero, hθ, hdθ]
  have hdq1 : fullVelOfState p x 1 = -p.radius * Real.cos (x 4) * x 6 := by
    simp [fullVelOfState_def, rollingCenterVel_one, hθ, hdθ]
  have hdq2 : fullVelOfState p x 2 = x 6 := rfl
  have hdq3 : fullVelOfState p x 3 = 0 := hdθ
  have hdq4 : fullVelOfState p x 4 = 0 := hdψ
  have hdq5 : fullVelOfState p x 5 = x 9 := rfl
  have hddq0 : ddq₀ 0 = p.radius * Real.sin (x 4) * ddφ := rfl
  have hddq1 : ddq₀ 1 = -p.radius * Real.cos (x 4) * ddφ := rfl
  have hddq2 : ddq₀ 2 = ddφ := rfl
  have hddq3 : ddq₀ 3 = 0 := rfl
  have hddq4 : ddq₀ 4 = 0 := rfl
  have hddq5 : ddq₀ 5 = ddβ := rfl
  have hlam0 : lam₀ 0 = lamMag * Real.sin (x 4) := rfl
  have hlam1 : lam₀ 1 = -lamMag * Real.cos (x 4) := rfl
  have hrow0 : combinedSystemOp p (coordOfState x) (fullVelOfState p x) ddq₀ lam₀ 0 =
      (u • motorInputVec8) 0 := by
    rw [combinedSystemOp_def, motorInputVec8_def]
    change constraintAccel p (coordOfState x) (fullVelOfState p x) ddq₀ 0 = u * 0
    simp only [constraintAccel_apply, constraintVelPosDrift_zero, constraintMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      hdq2, hdq3, hdq4, hddq0, hddq1, hddq2, hddq3, hddq4, hddq5,
      coordOfState_three, coordOfState_four, hθ, Real.sin_zero, Real.cos_zero]
    ring
  have hrow1 : combinedSystemOp p (coordOfState x) (fullVelOfState p x) ddq₀ lam₀ 1 =
      (u • motorInputVec8) 1 := by
    rw [combinedSystemOp_def, motorInputVec8_def]
    change constraintAccel p (coordOfState x) (fullVelOfState p x) ddq₀ 1 = u * 0
    simp only [constraintAccel_apply, constraintVelPosDrift_one, constraintMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      hdq2, hdq3, hdq4, hddq0, hddq1, hddq2, hddq3, hddq4, hddq5,
      coordOfState_three, coordOfState_four, hθ, Real.sin_zero, Real.cos_zero]
    ring
  have hrow2 : combinedSystemOp p (coordOfState x) (fullVelOfState p x) ddq₀ lam₀ 2 =
      (u • motorInputVec8) 2 := by
    rw [combinedSystemOp_def, motorInputVec8_def]
    change eulerLagrangeOp p (coordOfState x) (fullVelOfState p x) ddq₀ 0 -
      constraintForceOfMultipliers p (coordOfState x) lam₀ 0 = u * 0
    rw [eulerLagrangeOp_def]
    simp only [lamMag, partialPosLagrangian_eq, constraintForceOfMultipliers_apply,
      hdq0, hdq1, hdq2, hdq3, hdq4, hdq5, hddq0, hddq1, hddq2, hddq3, hddq4, hddq5,
      hlam0, coordOfState_three, coordOfState_four, coordOfState_five,
      hθ, Real.sin_zero, Real.cos_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, configMassMatrix_apply]
    simp only [configMassMatrixDeriv_def, potentialEnergyDeriv_def, Fin.isValue]
    simp only [Matrix.zero_apply, Matrix.of_apply, coordOfState_three, coordOfState_four,
      coordOfState_five, hθ, Real.sin_zero, Real.cos_zero]
    ring
  have hrow3 : combinedSystemOp p (coordOfState x) (fullVelOfState p x) ddq₀ lam₀ 3 =
      (u • motorInputVec8) 3 := by
    rw [combinedSystemOp_def, motorInputVec8_def]
    change eulerLagrangeOp p (coordOfState x) (fullVelOfState p x) ddq₀ 1 -
      constraintForceOfMultipliers p (coordOfState x) lam₀ 1 = u * 0
    rw [eulerLagrangeOp_def]
    simp only [lamMag, partialPosLagrangian_eq, constraintForceOfMultipliers_apply,
      hdq0, hdq1, hdq2, hdq3, hdq4, hdq5, hddq0, hddq1, hddq2, hddq3, hddq4, hddq5,
      hlam1, coordOfState_three, coordOfState_four, coordOfState_five,
      hθ, Real.sin_zero, Real.cos_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, configMassMatrix_apply]
    simp only [configMassMatrixDeriv_def, potentialEnergyDeriv_def, Fin.isValue]
    simp only [Matrix.zero_apply, Matrix.of_apply, coordOfState_three, coordOfState_four,
      coordOfState_five, hθ, Real.sin_zero, Real.cos_zero]
    ring
  have hrow4 : combinedSystemOp p (coordOfState x) (fullVelOfState p x) ddq₀ lam₀ 4 =
      (u • motorInputVec8) 4 := by
    rw [combinedSystemOp_def, motorInputVec8_def]
    change eulerLagrangeOp p (coordOfState x) (fullVelOfState p x) ddq₀ 2 -
      constraintForceOfMultipliers p (coordOfState x) lam₀ 2 = u * 1
    rw [eulerLagrangeOp_def]
    simp only [lamMag, partialPosLagrangian_eq, constraintForceOfMultipliers_apply,
      hdq0, hdq1, hdq2, hdq3, hdq4, hdq5, hddq0, hddq1, hddq2, hddq3, hddq4, hddq5,
      hlam0, hlam1, coordOfState_three, coordOfState_four, coordOfState_five,
      hθ, Real.sin_zero, Real.cos_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, configMassMatrix_apply]
    simp only [configMassMatrixDeriv_def, potentialEnergyDeriv_def, Fin.isValue]
    simp only [Matrix.zero_apply, Matrix.of_apply, coordOfState_three, coordOfState_four,
      coordOfState_five, hθ, Real.sin_zero, Real.cos_zero]
    linear_combination hc1 + p.radius *
      ((p.mass + p.rodMass) * p.radius * uprightSpinAccel p (x 5) (x 9) u +
        p.rodMass * p.rodLength *
          (Real.cos (x 5) * uprightRodAccel p (x 5) (x 9) u -
            Real.sin (x 5) * x 9 ^ 2)) * hpyth
  have hrow5 : combinedSystemOp p (coordOfState x) (fullVelOfState p x) ddq₀ lam₀ 5 =
      (u • motorInputVec8) 5 := by
    rw [combinedSystemOp_def, motorInputVec8_def]
    change eulerLagrangeOp p (coordOfState x) (fullVelOfState p x) ddq₀ 3 -
      constraintForceOfMultipliers p (coordOfState x) lam₀ 3 = u * 0
    rw [eulerLagrangeOp_def]
    simp only [partialPosLagrangian_eq, constraintForceOfMultipliers_apply,
      hdq0, hdq1, hdq2, hdq3, hdq4, hdq5, hddq0, hddq1, hddq2, hddq3, hddq4, hddq5,
      hlam0, hlam1, coordOfState_three, coordOfState_four, coordOfState_five,
      hθ, Real.sin_zero, Real.cos_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, configMassMatrix_apply]
    simp only [configMassMatrixDeriv_def, potentialEnergyDeriv_def, Fin.isValue]
    simp only [Matrix.zero_apply, Matrix.of_apply, coordOfState_three, coordOfState_four,
      coordOfState_five, hθ, Real.sin_zero, Real.cos_zero]
    ring
  have hrow6 : combinedSystemOp p (coordOfState x) (fullVelOfState p x) ddq₀ lam₀ 6 =
      (u • motorInputVec8) 6 := by
    rw [combinedSystemOp_def, motorInputVec8_def]
    change eulerLagrangeOp p (coordOfState x) (fullVelOfState p x) ddq₀ 4 -
      constraintForceOfMultipliers p (coordOfState x) lam₀ 4 = u * 0
    rw [eulerLagrangeOp_def]
    simp only [partialPosLagrangian_eq, constraintForceOfMultipliers_apply,
      hdq0, hdq1, hdq2, hdq3, hdq4, hdq5, hddq0, hddq1, hddq2, hddq3, hddq4, hddq5,
      hlam0, hlam1, coordOfState_three, coordOfState_four, coordOfState_five,
      hθ, Real.sin_zero, Real.cos_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, configMassMatrix_apply]
    simp only [configMassMatrixDeriv_def, potentialEnergyDeriv_def, Fin.isValue]
    simp only [Matrix.zero_apply, Matrix.of_apply, coordOfState_three, coordOfState_four,
      coordOfState_five, hθ, Real.sin_zero, Real.cos_zero]
    ring
  have hrow7 : combinedSystemOp p (coordOfState x) (fullVelOfState p x) ddq₀ lam₀ 7 =
      (u • motorInputVec8) 7 := by
    rw [combinedSystemOp_def, motorInputVec8_def]
    change eulerLagrangeOp p (coordOfState x) (fullVelOfState p x) ddq₀ 5 -
      constraintForceOfMultipliers p (coordOfState x) lam₀ 5 = u * (-1)
    rw [eulerLagrangeOp_def]
    simp only [partialPosLagrangian_eq, constraintForceOfMultipliers_apply,
      hdq0, hdq1, hdq2, hdq3, hdq4, hdq5, hddq0, hddq1, hddq2, hddq3, hddq4, hddq5,
      coordOfState_three, coordOfState_four, coordOfState_five,
      hθ, Real.sin_zero, Real.cos_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, configMassMatrix_apply]
    simp only [configMassMatrixDeriv_def, potentialEnergyDeriv_def, Fin.isValue]
    simp only [Matrix.zero_apply, Matrix.of_apply, coordOfState_three, coordOfState_four,
      coordOfState_five, hθ, Real.sin_zero, Real.cos_zero]
    linear_combination hc2 +
      p.rodMass * p.radius * p.rodLength * uprightSpinAccel p (x 5) (x 9) u *
        Real.cos (x 5) * hpyth
  ext i
  fin_cases i
  · exact hrow0
  · exact hrow1
  · exact hrow2
  · exact hrow3
  · exact hrow4
  · exact hrow5
  · exact hrow6
  · exact hrow7

/-- **Exact upright straight-ahead dynamics**: on the manifold $\theta = 0, \dot{\theta} = 0,
\dot{\psi} = 0$, the vector field $\mathbf{f}(\mathbf{x}, u)$ evaluates in closed form for any
torque $u \in \mathbb{R}$ with zero transverse derivatives
$(\dot{\theta}, \dot{\psi}, \ddot{\theta}, \ddot{\psi}) = (0, 0, 0, 0)$ and decoupled
$(\ddot{\varphi}, \ddot{\beta})$ given by `uprightSpinAccel` and `uprightRodAccel`. -/
theorem rodwheelStateRHS_uprightStraight {p : RodwheelParams} (hp : p.IsPhysical)
    {x : Fin 10 → ℝ} (hx : IsUprightStraight x) (u : ℝ) :
    rodwheelStateRHS p x u =
      ![p.radius * Real.sin (x 4) * x 6,
        -p.radius * Real.cos (x 4) * x 6,
        x 6,
        0,
        0,
        x 9,
        uprightSpinAccel p (x 5) (x 9) u,
        0,
        0,
        uprightRodAccel p (x 5) (x 9) u] := by
  have hS := combinedSystemOp_uprightStraight hp hx u
  dsimp only at hS
  rcases hx with ⟨hθ, hdθ, hdψ⟩
  have hcos : Real.cos (coordOfState x 3) ≠ 0 := by
    simp [coordOfState_three, hθ]
  have hdet : IsUnit (massMatrix p (coordOfState x)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_massMatrix hp hcos)
  let ddφ := uprightSpinAccel p (x 5) (x 9) u
  let ddβ := uprightRodAccel p (x 5) (x 9) u
  let lamMag :=
    (p.mass + p.rodMass) * p.radius * ddφ +
      p.rodMass * p.rodLength * (Real.cos (x 5) * ddβ - Real.sin (x 5) * x 9 ^ 2)
  let lam₀ : Fin 2 → ℝ := ![lamMag * Real.sin (x 4), -lamMag * Real.cos (x 4)]
  let ddq₀ : Fin 6 → ℝ :=
    ![p.radius * Real.sin (x 4) * ddφ, -p.radius * Real.cos (x 4) * ddφ, ddφ, 0, 0, ddβ]
  let v₀ : Fin 8 → ℝ := packUnknowns lam₀ ddq₀
  have hMv : massMatrix p (coordOfState x) *ᵥ v₀ =
      coriolisGravityVec p (coordOfState x) (fullVelOfState p x) + u • motorInputVec8 := by
    have hcomb := combinedSystemOp_eq_massMatrix_mulVec_sub p (coordOfState x)
      (fullVelOfState p x) ddq₀ lam₀
    rw [hS] at hcomb
    rw [add_comm]
    exact eq_add_of_sub_eq hcomb.symm
  have hv_eq :
      (massMatrix p (coordOfState x))⁻¹ *ᵥ
        (coriolisGravityVec p (coordOfState x) (fullVelOfState p x) + u • motorInputVec8) = v₀ := by
    rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  ext i
  rw [rodwheelStateRHS_def]
  dsimp only
  rw [accelProjMatrix_mulVec, hv_eq]
  fin_cases i <;>
    simp [v₀, packUnknowns_def, ddq₀, ddφ, ddβ, fullVelOfState_def, rollingCenterVel_zero,
      rollingCenterVel_one, hθ, hdθ, hdψ]

/-- Discrete-time invariance of the upright straight-ahead manifold (`IsUprightHeading ψ₀`)
under Ralston's RK2 integrator for any feedback or time-varying control law `ctrl`. -/
theorem rodwheelRK2Iter_preserves_uprightHeading {p : RodwheelParams} (hp : p.IsPhysical)
    (ctrl : ℝ → (Fin 10 → ℝ) → ℝ) (t₀ dt ψ₀ : ℝ) (N : ℕ) {x₀ : Fin 10 → ℝ}
    (hx₀ : IsUprightHeading ψ₀ x₀) :
    IsUprightHeading ψ₀ (rodwheelRK2Iter p ctrl t₀ dt N x₀) := by
  have hstep : ∀ (t : ℝ) (x : Fin 10 → ℝ),
      IsUprightHeading ψ₀ x → IsUprightHeading ψ₀ (rodwheelRK2Step p ctrl t dt x) := by
    intro t x hx
    have hf₁ := rodwheelStateRHS_uprightStraight hp hx.toUprightStraight (ctrl t x)
    have hmid : IsUprightHeading ψ₀
        (x + ((2 / 3 : ℝ) * dt) • rodwheelStateRHS p x (ctrl t x)) := by
      rcases hx with ⟨h3, h4, h7, h8⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [hf₁, h3, h4, h7, h8]
    have hf₂ := rodwheelStateRHS_uprightStraight hp hmid.toUprightStraight
      (ctrl t (x + ((2 / 3 : ℝ) * dt) • rodwheelStateRHS p x (ctrl t x)))
    rcases hx with ⟨h3, h4, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rodwheelRK2Step_def, ralstonRK2Step_apply, hf₂, hf₁]
      simp [h3]
    · rw [rodwheelRK2Step_def, ralstonRK2Step_apply, hf₂, hf₁]
      simp [h4]
    · rw [rodwheelRK2Step_def, ralstonRK2Step_apply, hf₂, hf₁]
      simp [h7]
    · rw [rodwheelRK2Step_def, ralstonRK2Step_apply, hf₂, hf₁]
      simp [h8]
  induction N with
  | zero => exact hx₀
  | succ n ih => exact hstep (t₀ + n * dt) _ ih

/-- Orthogonal projection of a 10-dimensional state onto the upright straight-ahead manifold
with fixed heading $\psi_0$. -/
def uprightProj (ψ₀ : ℝ) (x : Fin 10 → ℝ) : Fin 10 → ℝ :=
  ![x 0, x 1, x 2, 0, ψ₀, x 5, x 6, 0, 0, x 9]

/-- Transverse deviation vector $(\theta, \psi - \psi_0, \dot{\theta}, \dot{\psi}) \in \mathbb{R}^4$
measuring departure from the upright straight-ahead heading manifold. -/
def transverseDeviation (ψ₀ : ℝ) (x : Fin 10 → ℝ) : Fin 4 → ℝ :=
  ![x 3, x 4 - ψ₀, x 7, x 8]

theorem isUprightHeading_uprightProj (ψ₀ : ℝ) (x : Fin 10 → ℝ) :
    IsUprightHeading ψ₀ (uprightProj ψ₀ x) := by
  simp [isUprightHeading_iff, uprightProj]

theorem norm_sub_uprightProj_eq (ψ₀ : ℝ) (x : Fin 10 → ℝ) :
    ‖x - uprightProj ψ₀ x‖ = ‖transverseDeviation ψ₀ x‖ := by
  have hdiff : x - uprightProj ψ₀ x = ![0, 0, 0, x 3, x 4 - ψ₀, 0, 0, x 7, x 8, 0] := by
    ext i
    fin_cases i <;> simp [uprightProj]
  rw [hdiff]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    fin_cases i
    · simp
    · simp
    · simp
    · exact norm_le_pi_norm (transverseDeviation ψ₀ x) 0
    · exact norm_le_pi_norm (transverseDeviation ψ₀ x) 1
    · simp
    · simp
    · exact norm_le_pi_norm (transverseDeviation ψ₀ x) 2
    · exact norm_le_pi_norm (transverseDeviation ψ₀ x) 3
    · simp
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    fin_cases i
    · exact norm_le_pi_norm (![0, 0, 0, x 3, x 4 - ψ₀, 0, 0, x 7, x 8, 0] : Fin 10 → ℝ) 3
    · exact norm_le_pi_norm (![0, 0, 0, x 3, x 4 - ψ₀, 0, 0, x 7, x 8, 0] : Fin 10 → ℝ) 4
    · exact norm_le_pi_norm (![0, 0, 0, x 3, x 4 - ψ₀, 0, 0, x 7, x 8, 0] : Fin 10 → ℝ) 7
    · exact norm_le_pi_norm (![0, 0, 0, x 3, x 4 - ψ₀, 0, 0, x 7, x 8, 0] : Fin 10 → ℝ) 8

private lemma hasDerivAt_pi_fin4 {f df : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hf : ∀ j, HasDerivAt (fun s ↦ f s j) (df t j) t) :
    HasDerivAt f (df t) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin 4, f s j • (Pi.single j 1 : Fin 4 → ℝ))
      (∑ j : Fin 4, df t j • (Pi.single j 1 : Fin 4 → ℝ)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hf j).smul_const (Pi.single j 1 : Fin 4 → ℝ)
  have h1 : (fun s ↦ ∑ j : Fin 4, f s j • (Pi.single j 1 : Fin 4 → ℝ)) = f := by
    ext s j; simp [Pi.single_apply]
  have h2 : (∑ j : Fin 4, df t j • (Pi.single j 1 : Fin 4 → ℝ)) = df t := by
    ext j; simp [Pi.single_apply]
  rwa [h1, h2] at hsum

/-- **Continuous-time invariance and non-controllability on the upright straight-ahead manifold**:
along any differentiable trajectory $t \mapsto \mathbf{x}(t)$ solving $\dot{\mathbf{x}}(t) =
\mathbf{f}(\mathbf{x}(t), u(t))$ on $[0, T]$ with initial upright heading
`IsUprightHeading ψ₀ (x 0)` and local Lipschitz transverse response near the upright manifold,
the trajectory remains trapped in `IsUprightHeading ψ₀ (x t)` for all $t \in [0, T]$ regardless
of the control signal $u(t)$. -/
theorem uprightHeading_invariant_of_ode {p : RodwheelParams} (hp : p.IsPhysical)
    {x : ℝ → Fin 10 → ℝ} {u : ℝ → ℝ} {T ψ₀ K : ℝ}
    (hinit : IsUprightHeading ψ₀ (x 0))
    (hode : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i : Fin 10,
      HasDerivAt (fun s ↦ x s i) (rodwheelStateRHS p (x t) (u t) i) t)
    (hlip : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖transverseDeviation 0 (rodwheelStateRHS p (x t) (u t)) -
        transverseDeviation 0 (rodwheelStateRHS p (uprightProj ψ₀ (x t)) (u t))‖ ≤
        K * ‖x t - uprightProj ψ₀ (x t)‖) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, IsUprightHeading ψ₀ (x t) := by
  let w : ℝ → Fin 4 → ℝ := fun t ↦ transverseDeviation ψ₀ (x t)
  let dw : ℝ → Fin 4 → ℝ := fun t ↦ transverseDeviation 0 (rodwheelStateRHS p (x t) (u t))
  have hw_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt w (dw t) t := by
    intro t ht
    refine hasDerivAt_pi_fin4 fun j ↦ ?_
    fin_cases j
    · simpa [w, dw, transverseDeviation] using hode t ht 3
    · simpa [w, dw, transverseDeviation] using (hode t ht 4).sub_const ψ₀
    · simpa [w, dw, transverseDeviation] using hode t ht 7
    · simpa [w, dw, transverseDeviation] using hode t ht 8
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt
  have hw0 : ‖w 0‖ ≤ 0 := by
    rcases hinit with ⟨h3, h4, h7, h8⟩
    have hzero : w 0 = 0 := by
      ext j
      fin_cases j <;> simp [w, transverseDeviation, h3, h4, h7, h8]
    simp [hzero]
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) T, ‖dw t‖ ≤ K * ‖w t‖ := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    have hproj :
        transverseDeviation 0 (rodwheelStateRHS p (uprightProj ψ₀ (x t)) (u t)) = 0 := by
      have hrhs := rodwheelStateRHS_uprightStraight hp
        (isUprightHeading_uprightProj ψ₀ (x t)).toUprightStraight (u t)
      ext j
      fin_cases j <;> simp [transverseDeviation, hrhs]
    have h1 := hlip t ht'
    rw [hproj, sub_zero, norm_sub_uprightProj_eq] at h1
    exact h1
  have hgron : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖w t‖ ≤ gronwallBound 0 K 0 t := by
    intro t ht
    simpa using norm_le_gronwallBound_of_norm_deriv_right_le hw_cont
      (fun s hs ↦ (hw_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) hw0
      (fun s hs ↦ by simpa using hbound s hs) t ht
  intro t ht
  have hle := hgron t ht
  rw [gronwallBound_ε0_δ0] at hle
  have hw_zero : w t = 0 := norm_le_zero_iff.mp hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [w, transverseDeviation] using congrFun hw_zero 0
  · have h4 : x t 4 - ψ₀ = 0 := by
      simpa [w, transverseDeviation] using congrFun hw_zero 1
    linarith
  · simpa [w, transverseDeviation] using congrFun hw_zero 2
  · simpa [w, transverseDeviation] using congrFun hw_zero 3

end UprightInvariance

/-! ### 4. Feedback controllers and upright steady-state equilibrium analysis -/

section Controllers

/-- Case 1 reference rod angle $\beta_0(\dot{\varphi}) = \tanh(2 - \dot{\varphi})$ tracking
target wheel spin speed $\dot{\varphi} = 2$. -/
noncomputable def case1BetaRef (dφ : ℝ) : ℝ :=
  Real.tanh (2 - dφ)

/-- Definitional expansion of `case1BetaRef`. -/
theorem case1BetaRef_def (dφ : ℝ) :
    case1BetaRef dφ = Real.tanh (2 - dφ) := rfl

/-- Case 1 proportional-derivative motor torque controller
$u(\mathbf{x}) = 20(\beta - \beta_0(\dot{\varphi})) + 20\dot{\beta}$. -/
noncomputable def case1Controller (x : Fin 10 → ℝ) : ℝ :=
  20 * (x 5 - case1BetaRef (x 6)) + 20 * x 9

/-- Definitional expansion of `case1Controller`. -/
theorem case1Controller_def (x : Fin 10 → ℝ) :
    case1Controller x = 20 * (x 5 - case1BetaRef (x 6)) + 20 * x 9 := rfl

/-- Initial state $\mathbf{x}(0) = (4, 0, 0, 0, 0, \pi, 0, 0, 0, 0)$ for Case 1 (rod initially
pointing straight downward, wheel upright and going straight). -/
noncomputable def case1InitialState : Fin 10 → ℝ :=
  ![4, 0, 0, 0, 0, Real.pi, 0, 0, 0, 0]

/-- Perturbed initial state with $\theta(0) = 2 \cdot 10^{-12}$ demonstrating roll instability
under the Case 1 controller. -/
noncomputable def perturbedInitialState : Fin 10 → ℝ :=
  ![4, 0, 0, 2 * (10 : ℝ) ^ (-12 : ℤ), 0, Real.pi, 0, 0, 0, 0]

theorem case1InitialState_isUprightHeading : IsUprightHeading 0 case1InitialState := by
  simp [isUprightHeading_iff, case1InitialState]

theorem perturbedInitialState_not_upright : ¬ IsUprightStraight perturbedInitialState := by
  simp only [isUprightStraight_iff, perturbedInitialState, Matrix.cons_val, Fin.isValue,
    not_and]
  intro h
  norm_num at h

/-- Precession-stabilizing reference rod angle
$\beta_0(\dot{\varphi}) = 0.2\,\tanh(10 - \dot{\varphi})$ tracking target speed
$\dot{\varphi} = 10$. -/
noncomputable def stabBetaRef (dφ : ℝ) : ℝ :=
  (1 / 5 : ℝ) * Real.tanh (10 - dφ)

/-- Definitional expansion of `stabBetaRef`. -/
theorem stabBetaRef_def (dφ : ℝ) :
    stabBetaRef dφ = (1 / 5 : ℝ) * Real.tanh (10 - dφ) := rfl

/-- Precession-damping and speed-tracking controller
$u(\mathbf{x}) = 5(\beta - \beta_0(\dot{\varphi})) + 5\dot{\beta} + 20|\theta|$. -/
noncomputable def stabilizingController (x : Fin 10 → ℝ) : ℝ :=
  5 * (x 5 - stabBetaRef (x 6)) + 5 * x 9 + 20 * |x 3|

/-- Definitional expansion of `stabilizingController`. -/
theorem stabilizingController_def (x : Fin 10 → ℝ) :
    stabilizingController x = 5 * (x 5 - stabBetaRef (x 6)) + 5 * x 9 + 20 * |x 3| := rfl

/-- When the wheel roll angle $\theta$ deviates from zero, `stabilizingController` injects a
strictly positive forward torque boost $20|\theta| > 0$ relative to its upright PD law. -/
theorem stabilizingController_precession_boost {x : Fin 10 → ℝ} (hθ : x 3 ≠ 0) :
    5 * (x 5 - stabBetaRef (x 6)) + 5 * x 9 < stabilizingController x := by
  rw [stabilizingController_def]
  have habs : 0 < |x 3| := abs_pos.mpr hθ
  linarith

private lemma tanh_eq_zero_iff (z : ℝ) : Real.tanh z = 0 ↔ z = 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff]
  simp only [(Real.cosh_pos z).ne', or_false, Real.sinh_eq]
  constructor
  · intro h
    have hexp : Real.exp z = Real.exp (-z) := by linarith
    have hz : z = -z := Real.exp_injective hexp
    linarith
  · rintro rfl
    simp

private lemma upright_accel_zero_iff {p : RodwheelParams} (hp : p.IsPhysical)
    {β dβ u : ℝ} (hβ : |β| < Real.pi / 2) :
    (dβ = 0 ∧ uprightSpinAccel p β dβ u = 0 ∧ uprightRodAccel p β dβ u = 0) ↔
      (β = 0 ∧ dβ = 0 ∧ u = 0) := by
  have hd : (3 / 2 : ℝ) * p.mass + p.rodMass * Real.sin β ^ 2 ≠ 0 :=
    (upright_denom_pos hp β).ne'
  rcases hp with ⟨_, _, hr, hμ, hl⟩
  have hr0 : p.radius ≠ 0 := hr.ne'
  have hμ0 : p.rodMass ≠ 0 := hμ.ne'
  have hl0 : p.rodLength ≠ 0 := hl.ne'
  constructor
  · rintro ⟨hdβ, hddφ, hddβ⟩
    subst hdβ
    have heq1 :
        p.rodLength * u - p.radius * Real.cos β * (p.rodMass * p.rodLength * Real.sin β - u) =
          0 := by
      rw [uprightSpinAccel_def] at hddφ
      have hmul := (div_eq_zero_iff.mp hddφ).resolve_right (by positivity)
      simpa using hmul
    have heq2 :
        ((3 / 2 : ℝ) * p.mass + p.rodMass) * p.radius *
            (p.rodMass * p.rodLength * Real.sin β - u) -
          p.rodMass * p.rodLength * Real.cos β * u = 0 := by
      rw [uprightRodAccel_def] at hddβ
      have hmul := (div_eq_zero_iff.mp hddβ).resolve_right (by positivity)
      simpa using hmul
    have hu_sin : u = p.rodMass * p.rodLength * Real.sin β := by
      have hcomb :
          p.radius * (((3 / 2 : ℝ) * p.mass + p.rodMass * Real.sin β ^ 2) *
            (p.rodMass * p.rodLength * Real.sin β - u)) = 0 := by
        linear_combination p.rodMass * Real.cos β * heq1 + heq2 +
          p.rodMass * p.radius * (p.rodMass * p.rodLength * Real.sin β - u) *
            (Real.cos_sq_add_sin_sq β)
      have hfac := (mul_eq_zero.mp hcomb).resolve_left hr0
      have hfac2 := (mul_eq_zero.mp hfac).resolve_left hd
      linarith
    have hsin0 : Real.sin β = 0 := by
      rw [hu_sin] at heq1
      have h1 : p.rodMass * p.rodLength ^ 2 * Real.sin β = 0 := by linear_combination heq1
      exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    have hβ0 : β = 0 := by
      have hmem := abs_lt.mp hβ
      by_contra hne
      rcases lt_trichotomy β 0 with hlt | rfl | hgt
      · have hneg : Real.sin β < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith)
        linarith
      · exact hne rfl
      · have hpos : 0 < Real.sin β :=
          Real.sin_pos_of_pos_of_lt_pi hgt (by linarith)
        linarith
    refine ⟨hβ0, rfl, ?_⟩
    simp [hu_sin, hβ0]
  · rintro ⟨rfl, rfl, rfl⟩
    simp [uprightSpinAccel_def, uprightRodAccel_def]

/-- **Steady-state upright equilibrium characterization for the Case 1 controller**:
under physical parameters `hp`, on the upright straight-ahead manifold (`IsUprightStraight x`)
with rod angle away from horizontal ($|\beta| < \pi/2$), the reduced $(\beta, \dot{\varphi},
\dot{\beta})$ dynamics under `case1Controller` is at equilibrium
($\dot{\beta} = 0, \ddot{\varphi} = 0, \ddot{\beta} = 0$) if and only if the rod stands
vertically upward ($\beta = 0$) and the wheel rolls at the target spin speed $\dot{\varphi} = 2$
with $\dot{\beta} = 0$. -/
theorem case1Controller_upright_equilibrium_iff {p : RodwheelParams} (hp : p.IsPhysical)
    {x : Fin 10 → ℝ} (hx : IsUprightStraight x) (hβ : |x 5| < Real.pi / 2) :
    (rodwheelStateRHS p x (case1Controller x) 5 = 0 ∧
      rodwheelStateRHS p x (case1Controller x) 6 = 0 ∧
      rodwheelStateRHS p x (case1Controller x) 9 = 0) ↔
      (x 5 = 0 ∧ x 6 = 2 ∧ x 9 = 0) := by
  have hrhs := rodwheelStateRHS_uprightStraight hp hx (case1Controller x)
  rw [hrhs]
  simp only [Matrix.cons_val, Fin.isValue]
  rw [upright_accel_zero_iff hp hβ]
  constructor
  · rintro ⟨hβ0, hdβ0, hu0⟩
    rw [case1Controller_def, case1BetaRef_def, hβ0, hdβ0] at hu0
    have htanh : Real.tanh (2 - x 6) = 0 := by linarith
    have hdφ : x 6 = 2 := by linarith [(tanh_eq_zero_iff (2 - x 6)).mp htanh]
    exact ⟨hβ0, hdφ, hdβ0⟩
  · rintro ⟨hβ0, hdφ, hdβ0⟩
    refine ⟨hβ0, hdβ0, ?_⟩
    simp [case1Controller_def, case1BetaRef_def, hβ0, hdφ, hdβ0]

/-- **Steady-state upright equilibrium characterization for the stabilizing controller**:
under physical parameters `hp`, on the upright straight-ahead manifold (`IsUprightStraight x`, so
$\theta = 0$) with $|\beta| < \pi/2$, the reduced $(\beta, \dot{\varphi}, \dot{\beta})$ dynamics
under `stabilizingController` is at equilibrium ($\dot{\beta} = 0, \ddot{\varphi} = 0,
\ddot{\beta} = 0$) if and only if the rod stands vertically upward ($\beta = 0$) and the wheel
rolls at the target spin speed $\dot{\varphi} = 10$ with $\dot{\beta} = 0$. -/
theorem stabilizingController_upright_equilibrium_iff {p : RodwheelParams} (hp : p.IsPhysical)
    {x : Fin 10 → ℝ} (hx : IsUprightStraight x) (hβ : |x 5| < Real.pi / 2) :
    (rodwheelStateRHS p x (stabilizingController x) 5 = 0 ∧
      rodwheelStateRHS p x (stabilizingController x) 6 = 0 ∧
      rodwheelStateRHS p x (stabilizingController x) 9 = 0) ↔
      (x 5 = 0 ∧ x 6 = 10 ∧ x 9 = 0) := by
  have hrhs := rodwheelStateRHS_uprightStraight hp hx (stabilizingController x)
  rw [hrhs]
  simp only [Matrix.cons_val, Fin.isValue]
  rw [upright_accel_zero_iff hp hβ]
  have hθ : x 3 = 0 := hx.1
  constructor
  · rintro ⟨hβ0, hdβ0, hu0⟩
    rw [stabilizingController_def, stabBetaRef_def, hβ0, hdβ0, hθ] at hu0
    simp only [abs_zero, mul_zero, add_zero, zero_sub] at hu0
    have htanh : Real.tanh (10 - x 6) = 0 := by linarith
    have hdφ : x 6 = 10 := by linarith [(tanh_eq_zero_iff (10 - x 6)).mp htanh]
    exact ⟨hβ0, hdφ, hdβ0⟩
  · rintro ⟨hβ0, hdφ, hdβ0⟩
    refine ⟨hβ0, hdβ0, ?_⟩
    simp [stabilizingController_def, stabBetaRef_def, hβ0, hdφ, hdβ0, hθ]

end Controllers

/-! ### 5. Counterexamples for compiled source display discrepancies
(`README.md#formalization-notes`) -/

section SourceErrataCounterexamples

/-- Counterexample to omitting the body-frame rod offset $(0, 0, \ell)^\top$ in the Section 2.3
display $\mathbf{s} = \mathbf{c} + \mathbf{R}_{\mathrm{euler}}(\beta,\theta,\psi)$
(`rodwheel.tex`, lines 228–230): for `benchmarkParams` ($\ell = 2$) and any configuration `q`, the
repaired `rodEndpoint` has Euclidean distance $2$ from `wheelCenter`, whereas using the unit
third column $(0, 0, 1)^\top$ gives distance $1 \ne 2$. -/
theorem erratum_rodEndpoint_unit_offset_counterexample (q : Fin 6 → ℝ) :
    ‖rodEndpoint benchmarkParams q - wheelCenter benchmarkParams q‖ = 2 ∧
      ‖(wheelCenter benchmarkParams q +
        WithLp.toLp 2 (eulerZYX (q 5) (q 3) (q 4) *ᵥ ![0, 0, (1 : ℝ)])) -
        wheelCenter benchmarkParams q‖ = 1 := by
  refine ⟨?_, ?_⟩
  · simpa [benchmarkParams_def] using
      norm_rodEndpoint_sub_wheelCenter_of_isPhysical benchmarkParams_isPhysical q
  · let p1 : RodwheelParams := { benchmarkParams with rodLength := 1 }
    have hp1 : p1.IsPhysical := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [p1, benchmarkParams_def]
    simpa [p1, rodEndpoint_def, wheelCenter_def] using
      norm_rodEndpoint_sub_wheelCenter_of_isPhysical hp1 q

/-- Counterexample to the 8-component LHS tuple
$(c_1, c_2, \varphi, \theta, \psi, \dot{\varphi}, \dot{\theta}, \dot{\psi})$ printed in
Section 3.1 Eq. (16) and Section 3.2 Eq. (21) (`rodwheel.tex`, lines 705 and 811): the
10-component initial state `simInitialState` has nonzero rod angle $\beta(0) = -0.5 \ne 0$, which
would be omitted by an 8-component projection. -/
theorem erratum_initialState_lhs_tuple_counterexample :
    simInitialState 5 = -(1 / 2 : ℝ) ∧ simInitialState 5 ≠ 0 := by
  have hval : simInitialState 5 = -(1 / 2 : ℝ) := by
    simp [simInitialState_def]
    norm_num
  exact ⟨hval, by norm_num [hval]⟩

end SourceErrataCounterexamples

end Papers.arxiv_2401_08666
