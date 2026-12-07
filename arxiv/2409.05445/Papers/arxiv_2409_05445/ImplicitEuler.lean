module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe Naumann, "Differential Inversion of the
   Implicit Euler Method: Symbolic Analysis", arXiv:2409.05445,
   https://arxiv.org/abs/2409.05445v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05445.CompositeProgram
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Implicit Euler Time Integration, Nonlinear Residual Jacobians, and Local Inverse Realization

Formalizes the implicit (backward) Euler time-stepping scheme, inner Newton root-finding iteration,
nonlinear step residual partial Jacobians, compiled-source discrepancy counterexample, and
Inverse-Function-Theorem construction and local germ uniqueness of the implicit Euler map under
standard Lean axioms:

1. **Uniform time discretization and backward finite-difference Taylor truncation**:
   `uniformStepSize`, `stepTime`, `stepTime_uniform_last`, and componentwise Banach-norm truncation
   bounds `norm_backwardDiffQuot_sub_deriv_le` and `norm_sub_smul_deriv_backwardEuler_le` bounding
   $\|\Delta t^{-1}(x(t) - x(t - \Delta t)) - x'(t)\| \le \frac{M}{2}\Delta t$ and
   $\|x(t) - x(t - \Delta t) - \Delta t\, x'(t)\| \le \frac{M}{2}\Delta t^2$ on $\mathbb{R}^n$.
2. **Discrete implicit Euler equations, nonlinear residual, and partial Jacobians**:
   `IsDiscreteEulerStep`, `eulerForwardMap`, `eulerResidual`, `IsImplicitEulerTrajectory`,
   `stateJacobian`, `eulerResidualJacobian`, and exact partial Jacobian identities
   `jacobianMatrix_eulerForwardMap`, `jacobianMatrix_eulerResidual_fst`,
   `jacobianMatrix_eulerResidual_snd`, and `neg_inv_mul_jacobianMatrix_eulerResidual_snd`.
3. **Residual-Jacobian discrepancy counterexamples**:
   `eulerResidualJacobian_ne_zero` and `exists_smooth_ode_residual_jacobian_discrepancy` exhibiting
   a smooth right-hand side $G : \mathbb{R} \times \mathbb{R}^1 \to \mathbb{R}^1$ with $t > 0$,
   $m > 0$, nonzero $x_0$, and exact step root $x_1$ where $\frac{\partial F}{\partial x_1}$ is
   invertible (hence nonzero) and differs from $I_1 - x_0 - \Delta t\, G'(t_1, x_1)$.
4. **Inner Newton solver and unparameterized `implicitEuler` map**:
   `innerNewtonDirection`, `innerNewtonStep`, `innerNewtonIter`, `implicitEulerStep` via
   `limUnder Filter.atTop`, and `implicitEuler` as a `compositeProgram` over `m` steps.
5. **Inverse-Function-Theorem local implicit Euler step, composite map, and germ uniqueness**:
   `continuousLinearEquivOfIsUnitMatrix`, `eq_continuousLinearEquivOfIsUnitMatrix_fderiv`,
   `hasStrictFDerivAt_state_of_contDiff`, `hasStrictFDerivAt_eulerForwardMap`,
   `implicitEulerLocalStep`, `implicitEulerLocalMap`, `jacobianMatrix_implicitEulerLocalStep`,
   `IsLocalImplicitEulerRealization`, `isLocalImplicitEulerRealization_implicitEulerLocalMap`,
   `isLocalImplicitEulerRealization_implicitEuler`, and
   `eventuallyEq_of_isLocalImplicitEulerRealization`.

## Main declarations
- Discretization & truncation: `uniformStepSize`, `natCast_mul_uniformStepSize`, `stepTime`,
  `stepTime_uniform_last`, `norm_backwardDiffQuot_sub_deriv_le`,
  `norm_backwardDiffQuot_sub_fderiv_le`, `norm_sub_smul_deriv_backwardEuler_le`.
- Residual & Jacobians: `IsDiscreteEulerStep`, `eulerForwardMap`, `eulerResidual`,
  `isDiscreteEulerStep_iff_eulerResidual_eq_zero`, `IsImplicitEulerTrajectory`,
  `isImplicitEulerTrajectory_iff_discrete`, `stateJacobian`, `eulerResidualJacobian`,
  `jacobianMatrix_eulerForwardMap`, `jacobianMatrix_eulerResidual_fst`,
  `jacobianMatrix_eulerResidual_snd`, `neg_inv_mul_jacobianMatrix_eulerResidual_snd`.
- Discrepancy counterexamples: `eulerResidualJacobian_ne_zero`,
  `exists_smooth_ode_residual_jacobian_discrepancy`.
- Inner Newton & global scheme: `innerNewtonDirection`, `innerNewtonStep`,
  `innerNewtonStep_eq_newtonUpdate`, `innerNewtonStep_eq_self_iff`, `innerNewtonIter`,
  `implicitEulerStep`, `implicitEulerStep_eq_of_tendsto`, `implicitEuler`.
- Local IFT step, composite map & germ uniqueness: `continuousLinearEquivOfIsUnitMatrix`,
  `eq_continuousLinearEquivOfIsUnitMatrix_fderiv`, `hasStrictFDerivAt_state_of_contDiff`,
  `hasStrictFDerivAt_eulerForwardMap`, `implicitEulerLocalStep`, `implicitEulerLocalStep_apply`,
  `compositeState_implicitEulerLocalStep`, `implicitEulerLocalMap`, `implicitEulerLocalMap_apply`,
  `eventually_eulerResidual_implicitEulerLocalStep`, `hasStrictFDerivAt_implicitEulerLocalStep`,
  `differentiableAt_implicitEulerLocalStep`, `continuousAt_implicitEulerLocalStep`,
  `jacobianMatrix_implicitEulerLocalStep`, `hasStrictFDerivAt_implicitEulerLocalMap`,
  `differentiableAt_implicitEulerLocalMap`, `IsLocalImplicitEulerRealization`,
  `isLocalImplicitEulerRealization_implicitEulerLocalMap`,
  `eventuallyEq_implicitEuler_of_step`, `isLocalImplicitEulerRealization_implicitEuler`,
  `isLocalImplicitEulerRealization_implicitEuler_of_step`,
  `eventuallyEq_of_isLocalImplicitEulerRealization`,
  `hasStrictFDerivAt_of_isLocalImplicitEulerRealization`,
  `differentiableAt_of_isLocalImplicitEulerRealization`,
  `jacobianMatrix_of_isLocalImplicitEulerRealization`.

## Source correspondence
Anchored to `paper.tex` (`arXiv:2409.05445v2`):
- `\label{sec:1}`, `\label{ode}` (lines 206–256):
  `uniformStepSize`, `natCast_mul_uniformStepSize`, `stepTime`, `stepTime_uniform_last`,
  `norm_backwardDiffQuot_sub_deriv_le`, `norm_backwardDiffQuot_sub_fderiv_le`,
  `norm_sub_smul_deriv_backwardEuler_le`.
- `\label{dode}`, `\label{res}` (lines 249–290, 514–530):
  `IsDiscreteEulerStep`, `eulerForwardMap`, `eulerResidual`,
  `isDiscreteEulerStep_iff_eulerResidual_eq_zero`, `IsImplicitEulerTrajectory`,
  `isImplicitEulerTrajectory_iff_discrete`, `stateJacobian`, `eulerResidualJacobian`,
  `jacobianMatrix_eulerForwardMap`, `jacobianMatrix_eulerResidual_fst`,
  `jacobianMatrix_eulerResidual_snd`, `neg_inv_mul_jacobianMatrix_eulerResidual_snd`.
- Section 2.2 (lines 288–290): `eulerResidualJacobian_ne_zero`,
  `exists_smooth_ode_residual_jacobian_discrepancy`.
- Section 2.2 & `\label{implicit_euler_scheme}` (lines 206–208, 274–295, 315):
  `innerNewtonDirection`, `innerNewtonStep`, `innerNewtonStep_eq_newtonUpdate`,
  `innerNewtonStep_eq_self_iff`, `innerNewtonIter`, `implicitEulerStep`,
  `implicitEulerStep_eq_of_tendsto`, `implicitEuler`.
- `\label{lem:2}` proof (lines 358–386):
  `continuousLinearEquivOfIsUnitMatrix`, `eq_continuousLinearEquivOfIsUnitMatrix_fderiv`,
  `hasStrictFDerivAt_state_of_contDiff`, `hasStrictFDerivAt_eulerForwardMap`,
  `implicitEulerLocalStep`, `implicitEulerLocalMap`, `jacobianMatrix_implicitEulerLocalStep`,
  `IsLocalImplicitEulerRealization`, `isLocalImplicitEulerRealization_implicitEulerLocalMap`,
  `isLocalImplicitEulerRealization_implicitEuler`,
  `eventuallyEq_of_isLocalImplicitEulerRealization`.

## Formalization Notes
- `paper.tex` (`arXiv:2409.05445v2`), Section 2.2, lines 288–290:
  differentiating $F(x_i, x_{i-1}, \Delta t) = x_i - x_{i-1} - \Delta t \cdot G(i \Delta t, x_i)$
  with respect to $x_i$ is displayed as
  $F'(x_{j,i}, x_{i-1}, \Delta t) = I_n - x_{i-1} - \Delta t \cdot G'(i \Delta t, x_{j,i}) = 0$,
  which retains the vector $-x_{i-1}$ inside an $n \times n$ matrix expression and appends $= 0$
  to a matrix required to be invertible in Newton's linear system. Differentiating with respect to
  $x_i$ yields $I_n - \Delta t \cdot G'(i \Delta t, x_{j,i})$ (`jacobianMatrix_eulerResidual_fst`,
  matching `dFdx` on line 528); see `eulerResidualJacobian_ne_zero`,
  `exists_smooth_ode_residual_jacobian_discrepancy`, and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2409_05445

/-! ### 1. Uniform Time Discretization and Backward Finite-Difference Taylor Truncation -/

section DiscretizationAndTruncation

/-- Uniform time-step size $\Delta t = t / m$ for integrating over $[0, t]$ in $m$ steps. -/
noncomputable def uniformStepSize (t : ℝ) (m : ℕ) : ℝ := t / (m : ℝ)

theorem uniformStepSize_def (t : ℝ) (m : ℕ) : uniformStepSize t m = t / (m : ℝ) := rfl

@[simp, grind =] theorem uniformStepSize_zero_left (m : ℕ) : uniformStepSize 0 m = 0 := by
  simp [uniformStepSize_def]

@[simp, grind =] theorem uniformStepSize_zero_right (t : ℝ) : uniformStepSize t 0 = 0 := by
  simp [uniformStepSize_def]

@[simp, grind =] theorem uniformStepSize_one (t : ℝ) : uniformStepSize t 1 = t := by
  simp [uniformStepSize_def]

/-- Positivity of `uniformStepSize t m` for positive target time `0 < t` and step count `0 < m`. -/
theorem uniformStepSize_pos {t : ℝ} {m : ℕ} (ht : 0 < t) (hm : 0 < m) :
    0 < uniformStepSize t m :=
  div_pos ht (Nat.cast_pos.mpr hm)

/-- Nonvanishing of `uniformStepSize t m` whenever `t ≠ 0` and `0 < m`. -/
theorem uniformStepSize_ne_zero {t : ℝ} {m : ℕ} (ht : t ≠ 0) (hm : 0 < m) :
    uniformStepSize t m ≠ 0 :=
  div_ne_zero ht (Nat.cast_ne_zero.mpr hm.ne')

/-- Upper bound `uniformStepSize t m ≤ t` for `0 ≤ t` and `0 < m`. -/
theorem uniformStepSize_le_self {t : ℝ} {m : ℕ} (ht : 0 ≤ t) (hm : 0 < m) :
    uniformStepSize t m ≤ t :=
  div_le_self ht (by exact_mod_cast hm)

/-- Exact identity `m * uniformStepSize t m = t` for `0 < m`. -/
theorem natCast_mul_uniformStepSize (t : ℝ) {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * uniformStepSize t m = t :=
  mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hm.ne')

/-- Grid time node $t_{i+1} = (i + 1)\Delta t$ for 0-based step index `i : Fin m` (representing
the 1-based node $i \cdot \Delta t$, $i = 1, \ldots, m$). -/
noncomputable def stepTime {m : ℕ} (Δt : ℝ) (i : Fin m) : ℝ := ((i.val + 1 : ℕ) : ℝ) * Δt

theorem stepTime_def {m : ℕ} (Δt : ℝ) (i : Fin m) :
    stepTime Δt i = ((i.val + 1 : ℕ) : ℝ) * Δt := rfl

theorem stepTime_apply {m : ℕ} (Δt : ℝ) (i : Fin m) :
    stepTime Δt i = ((i.val + 1 : ℕ) : ℝ) * Δt := rfl

@[simp, grind =] theorem stepTime_zero_step {m : ℕ} (i : Fin m) : stepTime 0 i = 0 := by
  simp [stepTime_def]

/-- Positivity of `stepTime Δt i` whenever `0 < Δt`. -/
theorem stepTime_pos {m : ℕ} {Δt : ℝ} (hΔt : 0 < Δt) (i : Fin m) : 0 < stepTime Δt i :=
  mul_pos (Nat.cast_pos.mpr (Nat.succ_pos i.val)) hΔt

/-- Under uniform step size $\Delta t = t / m$ (`0 < m`), the final step node evaluates to $t$. -/
theorem stepTime_uniform_last (t : ℝ) {m : ℕ} (hm : 0 < m) :
    stepTime (uniformStepSize t m) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = t := by
  rw [stepTime_def, Nat.sub_add_cancel hm]
  exact natCast_mul_uniformStepSize t hm

/-- First-order Taylor truncation bound in the supremum norm on `Fin n → ℝ` for the backward
finite-difference quotient $\Delta t^{-1}(x(t) - x(t - \Delta t))$ against `deriv x t`. -/
theorem norm_backwardDiffQuot_sub_deriv_le {n : ℕ} {x : ℝ → (Fin n → ℝ)} {t Δt M : ℝ}
    (hΔt : 0 < Δt) (hM : 0 ≤ M) (hx : ∀ k : Fin n, ContDiff ℝ 2 (fun s ↦ x s k))
    (hBound : ∀ s ∈ Set.Icc (t - Δt) t, ∀ k : Fin n, |iteratedDeriv 2 (fun τ ↦ x τ k) s| ≤ M) :
    ‖Δt⁻¹ • (x t - x (t - Δt)) - deriv x t‖ ≤ (M / 2) * Δt := by
  have hDiff : ∀ k : Fin n, DifferentiableAt ℝ (fun s ↦ x s k) t :=
    fun k ↦ (hx k).contDiffAt.differentiableAt (by norm_num)
  have hDerivPi : deriv x t = fun k ↦ deriv (fun s ↦ x s k) t := deriv_pi hDiff
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  have hEnd : t - Δt + Δt = t := sub_add_cancel t Δt
  have hcdOn : ContDiffOn ℝ 2 (fun s ↦ x s k) (Set.Icc (t - Δt) (t - Δt + Δt)) :=
    (hx k).contDiffOn
  have hScalar := NumericalAnalysis.abs_diffQuot_sub_deriv_backwardEuler_le (t := t - Δt)
    (dt := Δt) (M₂ := M) hΔt hcdOn (by rw [hEnd]; exact hDiff k)
    (fun s hs ↦ hBound s (by rwa [hEnd] at hs) k)
  rw [hEnd] at hScalar
  have hCoord : (Δt⁻¹ • (x t - x (t - Δt)) - deriv x t) k =
      (x t k - x (t - Δt) k) / Δt - deriv (fun s ↦ x s k) t := by
    rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, hDerivPi, smul_eq_mul, div_eq_inv_mul]
  rw [Real.norm_eq_abs, hCoord]
  linarith

/-- Fréchet-derivative form of `norm_backwardDiffQuot_sub_deriv_le` comparing the backward
finite-difference quotient against `fderiv ℝ x t 1`. -/
theorem norm_backwardDiffQuot_sub_fderiv_le {n : ℕ} {x : ℝ → (Fin n → ℝ)} {t Δt M : ℝ}
    (hΔt : 0 < Δt) (hM : 0 ≤ M) (hx : ∀ k : Fin n, ContDiff ℝ 2 (fun s ↦ x s k))
    (hBound : ∀ s ∈ Set.Icc (t - Δt) t, ∀ k : Fin n, |iteratedDeriv 2 (fun τ ↦ x τ k) s| ≤ M) :
    ‖Δt⁻¹ • (x t - x (t - Δt)) - fderiv ℝ x t 1‖ ≤ (M / 2) * Δt := by
  rw [← deriv]
  exact norm_backwardDiffQuot_sub_deriv_le hΔt hM hx hBound

/-- Second-order local Taylor truncation bound $\|x(t) - x(t - \Delta t) - \Delta t\, x'(t)\| \le
\frac{M}{2}\Delta t^2$ in the supremum norm on `Fin n → ℝ`. -/
theorem norm_sub_smul_deriv_backwardEuler_le {n : ℕ} {x : ℝ → (Fin n → ℝ)} {t Δt M : ℝ}
    (hΔt : 0 < Δt) (hM : 0 ≤ M) (hx : ∀ k : Fin n, ContDiff ℝ 2 (fun s ↦ x s k))
    (hBound : ∀ s ∈ Set.Icc (t - Δt) t, ∀ k : Fin n, |iteratedDeriv 2 (fun τ ↦ x τ k) s| ≤ M) :
    ‖(x t - x (t - Δt)) - Δt • deriv x t‖ ≤ (M / 2) * Δt ^ 2 := by
  have hScale : (x t - x (t - Δt)) - Δt • deriv x t =
      Δt • (Δt⁻¹ • (x t - x (t - Δt)) - deriv x t) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hΔt.ne', one_smul]
  rw [hScale, norm_smul, Real.norm_of_nonneg hΔt.le]
  have hQuot := norm_backwardDiffQuot_sub_deriv_le hΔt hM hx hBound
  calc Δt * ‖Δt⁻¹ • (x t - x (t - Δt)) - deriv x t‖
      ≤ Δt * ((M / 2) * Δt) := mul_le_mul_of_nonneg_left hQuot hΔt.le
    _ = (M / 2) * Δt ^ 2 := by ring

end DiscretizationAndTruncation

/-! ### 2. Discrete Implicit Euler Equation, Nonlinear Step Residual, and Partial Jacobians -/

section ResidualAndJacobians

variable {m n : ℕ}

/-- Discrete implicit Euler finite-difference equation
$\Delta t^{-1}(x_{\mathrm{curr}} - x_{\mathrm{prev}}) = G(t_{i+1}, x_{\mathrm{curr}})$ at step `i`.
-/
def IsDiscreteEulerStep (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (xPrev xCurr : Fin n → ℝ) : Prop :=
  Δt⁻¹ • (xCurr - xPrev) = G (stepTime Δt i, xCurr)

theorem isDiscreteEulerStep_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (xPrev xCurr : Fin n → ℝ) :
    IsDiscreteEulerStep G Δt i xPrev xCurr =
      (Δt⁻¹ • (xCurr - xPrev) = G (stepTime Δt i, xCurr)) := rfl

@[simp, grind =] theorem isDiscreteEulerStep_iff {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {Δt : ℝ}
    {i : Fin m} {xPrev xCurr : Fin n → ℝ} :
    IsDiscreteEulerStep G Δt i xPrev xCurr ↔
      Δt⁻¹ • (xCurr - xPrev) = G (stepTime Δt i, xCurr) := Iff.rfl

/-- Forward operator $y \mapsto y - \Delta t \cdot G(t_{i+1}, y)$ whose local inverse maps
$x_{i-1}$ to $x_i$ at step `i`. -/
noncomputable def eulerForwardMap (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  y - Δt • G (stepTime Δt i, y)

theorem eulerForwardMap_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (y : Fin n → ℝ) : eulerForwardMap G Δt i y = y - Δt • G (stepTime Δt i, y) := rfl

@[simp, grind =] theorem eulerForwardMap_apply (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ)
    (i : Fin m) (y : Fin n → ℝ) (k : Fin n) :
    eulerForwardMap G Δt i y k = y k - Δt * G (stepTime Δt i, y) k := rfl

/-- Nonlinear implicit Euler step residual
$F(y, z, \Delta t) = y - z - \Delta t \cdot G(t_{i+1}, y)$ at step `i` for current iterate `y`
($x_i$) and previous state `z` ($x_{i-1}$). -/
noncomputable def eulerResidual (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (y z : Fin n → ℝ) : Fin n → ℝ :=
  y - z - Δt • G (stepTime Δt i, y)

theorem eulerResidual_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (y z : Fin n → ℝ) : eulerResidual G Δt i y z = y - z - Δt • G (stepTime Δt i, y) := rfl

@[simp, grind =] theorem eulerResidual_apply (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ)
    (i : Fin m) (y z : Fin n → ℝ) (k : Fin n) :
    eulerResidual G Δt i y z k = y k - z k - Δt * G (stepTime Δt i, y) k := rfl

/-- Decomposition `eulerResidual G Δt i y z = eulerForwardMap G Δt i y - z`. -/
theorem eulerResidual_eq_eulerForwardMap_sub (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ)
    (i : Fin m) (y z : Fin n → ℝ) :
    eulerResidual G Δt i y z = eulerForwardMap G Δt i y - z := by
  rw [eulerResidual_def, eulerForwardMap_def, sub_right_comm]

/-- Zero-residual characterization `eulerResidual G Δt i y z = 0 ↔ eulerForwardMap G Δt i y = z`. -/
theorem eulerResidual_eq_zero_iff_eulerForwardMap_eq {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {Δt : ℝ}
    {i : Fin m} {y z : Fin n → ℝ} :
    eulerResidual G Δt i y z = 0 ↔ eulerForwardMap G Δt i y = z := by
  rw [eulerResidual_eq_eulerForwardMap_sub, sub_eq_zero]

/-- For nonzero step size $\Delta t \ne 0$, the divided-difference Euler equation is equivalent to
vanishing of `eulerResidual`. -/
theorem isDiscreteEulerStep_iff_eulerResidual_eq_zero {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {Δt : ℝ} (hΔt : Δt ≠ 0) (i : Fin m) (xPrev xCurr : Fin n → ℝ) :
    IsDiscreteEulerStep G Δt i xPrev xCurr ↔ eulerResidual G Δt i xCurr xPrev = 0 := by
  rw [isDiscreteEulerStep_iff, eulerResidual_def, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, smul_smul, mul_inv_cancel₀ hΔt, one_smul]
  · rw [h, smul_smul, inv_mul_cancel₀ hΔt, one_smul]

/-- An $(m + 1)$-point state sequence $x_0, \ldots, x_m \in \mathbb{R}^n$ is an exact implicit Euler
trajectory on $[0, t]$ if `eulerResidual` vanishes at every step $i \in \{0, \ldots, m - 1\}$ with
uniform step size $\Delta t = t / m$. -/
def IsImplicitEulerTrajectory (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) : Prop :=
  ∀ i : Fin m, eulerResidual G (uniformStepSize t m) i (x i.succ) (x i.castSucc) = 0

theorem isImplicitEulerTrajectory_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) :
    IsImplicitEulerTrajectory G t x =
      ∀ i : Fin m, eulerResidual G (uniformStepSize t m) i (x i.succ) (x i.castSucc) = 0 := rfl

@[simp, grind =] theorem isImplicitEulerTrajectory_iff {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ}
    {x : Fin (m + 1) → (Fin n → ℝ)} :
    IsImplicitEulerTrajectory G t x ↔
      ∀ i : Fin m, eulerResidual G (uniformStepSize t m) i (x i.succ) (x i.castSucc) = 0 := Iff.rfl

/-- Equivalence between `IsImplicitEulerTrajectory` and step-by-step `IsDiscreteEulerStep` whenever
`t ≠ 0` and `0 < m`. -/
theorem isImplicitEulerTrajectory_iff_discrete {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ}
    (ht : t ≠ 0) (hm : 0 < m) (x : Fin (m + 1) → (Fin n → ℝ)) :
    IsImplicitEulerTrajectory G t x ↔
      ∀ i : Fin m, IsDiscreteEulerStep G (uniformStepSize t m) i (x i.castSucc) (x i.succ) := by
  rw [isImplicitEulerTrajectory_iff]
  exact forall_congr' fun i ↦
    (isDiscreteEulerStep_iff_eulerResidual_eq_zero (uniformStepSize_ne_zero ht hm) i _ _).symm

/-- Spatial Jacobian matrix $G'(\tau, y) = \frac{\partial G}{\partial y}(\tau, y) \in
\mathbb{R}^{n \times n}$ of the ODE right-hand side at frozen time $\tau$. -/
noncomputable def stateJacobian (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NumericalAnalysis.jacobianMatrix (fun w ↦ G (τ, w)) y

theorem stateJacobian_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (τ : ℝ) (y : Fin n → ℝ) :
    stateJacobian G τ y = NumericalAnalysis.jacobianMatrix (fun w ↦ G (τ, w)) y := rfl

/-- Implicit Euler residual Jacobian matrix
$F'_y(y, z, \Delta t) = I_n - \Delta t \cdot G'(t_{i+1}, y) \in \mathbb{R}^{n \times n}$. -/
noncomputable def eulerResidualJacobian (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) - Δt • stateJacobian G (stepTime Δt i) y

theorem eulerResidualJacobian_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (y : Fin n → ℝ) :
    eulerResidualJacobian G Δt i y =
      (1 : Matrix (Fin n) (Fin n) ℝ) - Δt • stateJacobian G (stepTime Δt i) y := rfl

@[simp, grind =] theorem eulerResidualJacobian_zero_step (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (i : Fin m) (y : Fin n → ℝ) : eulerResidualJacobian G 0 i y = 1 := by
  simp [eulerResidualJacobian_def]

/-- Differentiability of `eulerForwardMap G Δt i` at `y` from spatial differentiability of `G`. -/
theorem differentiableAt_eulerForwardMap {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {Δt : ℝ} {i : Fin m}
    {y : Fin n → ℝ} (hG : DifferentiableAt ℝ (fun w ↦ G (stepTime Δt i, w)) y) :
    DifferentiableAt ℝ (eulerForwardMap G Δt i) y := by
  change DifferentiableAt ℝ (fun w ↦ w - Δt • G (stepTime Δt i, w)) y
  exact differentiableAt_id.sub (hG.const_smul Δt)

/-- Coordinate Jacobian of `eulerForwardMap G Δt i` at `y` equals `eulerResidualJacobian G Δt i y`.
-/
theorem jacobianMatrix_eulerForwardMap {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {Δt : ℝ} {i : Fin m}
    {y : Fin n → ℝ} (hG : DifferentiableAt ℝ (fun w ↦ G (stepTime Δt i, w)) y) :
    NumericalAnalysis.jacobianMatrix (eulerForwardMap G Δt i) y =
      eulerResidualJacobian G Δt i y := by
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ Δt • G (stepTime Δt i, z)
  have hg : DifferentiableAt ℝ g y := hG.const_smul Δt
  have hEq : eulerForwardMap G Δt i = fun w ↦ id w - g w := rfl
  rw [hEq, NumericalAnalysis.jacobianMatrix_sub differentiableAt_id hg,
    NumericalAnalysis.jacobianMatrix_id,
    NumericalAnalysis.jacobianMatrix_smul (f := fun z ↦ G (stepTime Δt i, z)) Δt hG,
    ← stateJacobian_def, ← eulerResidualJacobian_def]

/-- Differentiability of `w ↦ eulerResidual G Δt i w z` with respect to the current state `w`. -/
theorem differentiableAt_eulerResidual_fst {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {Δt : ℝ} {i : Fin m}
    {y : Fin n → ℝ} (z : Fin n → ℝ) (hG : DifferentiableAt ℝ (fun w ↦ G (stepTime Δt i, w)) y) :
    DifferentiableAt ℝ (fun w ↦ eulerResidual G Δt i w z) y := by
  have hEq : (fun w ↦ eulerResidual G Δt i w z) = fun w ↦ eulerForwardMap G Δt i w - z :=
    funext fun w ↦ eulerResidual_eq_eulerForwardMap_sub G Δt i w z
  rw [hEq]
  exact (differentiableAt_eulerForwardMap hG).sub (differentiableAt_const z)

/-- Partial Jacobian of `eulerResidual` with respect to the current state $x_i$:
$\frac{\partial F}{\partial x_i}(y, z, \Delta t) = I_n - \Delta t \cdot G'(t_{i+1}, y)$. -/
theorem jacobianMatrix_eulerResidual_fst {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {Δt : ℝ} {i : Fin m}
    {y : Fin n → ℝ} (z : Fin n → ℝ) (hG : DifferentiableAt ℝ (fun w ↦ G (stepTime Δt i, w)) y) :
    NumericalAnalysis.jacobianMatrix (fun w ↦ eulerResidual G Δt i w z) y =
      eulerResidualJacobian G Δt i y := by
  have hEq : (fun w ↦ eulerResidual G Δt i w z) = fun w ↦ eulerForwardMap G Δt i w - z :=
    funext fun w ↦ eulerResidual_eq_eulerForwardMap_sub G Δt i w z
  rw [hEq, NumericalAnalysis.jacobianMatrix_sub (differentiableAt_eulerForwardMap hG)
    (differentiableAt_const z), NumericalAnalysis.jacobianMatrix_const, sub_zero,
    jacobianMatrix_eulerForwardMap hG]

/-- Partial Jacobian of `eulerResidual` with respect to the previous state $x_{i-1}$:
$\frac{\partial F}{\partial x_{i-1}}(y, z, \Delta t) = -I_n$. -/
@[simp, grind =] theorem jacobianMatrix_eulerResidual_snd (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Δt : ℝ) (i : Fin m) (y z : Fin n → ℝ) :
    NumericalAnalysis.jacobianMatrix (fun w ↦ eulerResidual G Δt i y w) z = -1 := by
  have hEq : (fun w ↦ eulerResidual G Δt i y w) = fun w ↦ eulerForwardMap G Δt i y - id w :=
    funext fun w ↦ eulerResidual_eq_eulerForwardMap_sub G Δt i y w
  rw [hEq, NumericalAnalysis.jacobianMatrix_sub (differentiableAt_const _) differentiableAt_id,
    NumericalAnalysis.jacobianMatrix_const, NumericalAnalysis.jacobianMatrix_id, zero_sub]

/-- Algebraic implicit-differentiation cancellation
$-\left(\frac{\partial F}{\partial x_i}\right)^{-1} \frac{\partial F}{\partial x_{i-1}} =
\left(\frac{\partial F}{\partial x_i}\right)^{-1}$. -/
theorem neg_inv_mul_jacobianMatrix_eulerResidual_snd (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ))
    (Δt : ℝ) (i : Fin m) (y z : Fin n → ℝ) :
    -(eulerResidualJacobian G Δt i y)⁻¹ *
      NumericalAnalysis.jacobianMatrix (fun w ↦ eulerResidual G Δt i y w) z =
        (eulerResidualJacobian G Δt i y)⁻¹ := by
  rw [jacobianMatrix_eulerResidual_snd, Matrix.mul_neg, Matrix.mul_one, neg_neg]

end ResidualAndJacobians

/-! ### 3. Residual-Jacobian Discrepancy Counterexamples -/

section DiscrepancyCounterexamples

/-- On any nontrivial state space (`0 < n`), an invertible `eulerResidualJacobian` cannot equal the
zero matrix. -/
theorem eulerResidualJacobian_ne_zero {m n : ℕ} {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {Δt : ℝ}
    {i : Fin m} {y : Fin n → ℝ} (hn : 0 < n) (hUnit : IsUnit (eulerResidualJacobian G Δt i y)) :
    eulerResidualJacobian G Δt i y ≠ 0 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro hZero
  have hDet : IsUnit (0 : Matrix (Fin n) (Fin n) ℝ).det := by
    rw [← hZero]; exact (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  rw [Matrix.det_zero] at hDet
  exact not_isUnit_zero hDet

/-- Concrete smooth ODE right-hand side $G : \mathbb{R} \times \mathbb{R}^1 \to \mathbb{R}^1$ with
$t > 0$, $m > 0$, nonzero initial state $x_0$, and exact implicit Euler step root $x_1$ at which
$w \mapsto F(w, x_0, \Delta t)$ is differentially invertible, its Jacobian is nonzero, and its
$(0, 0)$ entry differs from $1 - x_{0,0} - \Delta t \cdot G'(t_1, x_1)_{0,0}$. -/
theorem exists_smooth_ode_residual_jacobian_discrepancy :
    ∃ (G : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ)) (t : ℝ) (m : ℕ) (hm : 0 < m) (x₀ x₁ : Fin 1 → ℝ),
      ContDiff ℝ ⊤ G ∧ 0 < t ∧ x₀ ≠ 0 ∧
      eulerResidual G (uniformStepSize t m) ⟨0, hm⟩ x₁ x₀ = 0 ∧
      IsDifferentiallyInvertibleAt (fun w ↦ eulerResidual G (uniformStepSize t m) ⟨0, hm⟩ w x₀) x₁ ∧
      NumericalAnalysis.jacobianMatrix
        (fun w ↦ eulerResidual G (uniformStepSize t m) ⟨0, hm⟩ w x₀) x₁ ≠ 0 ∧
      NumericalAnalysis.jacobianMatrix
        (fun w ↦ eulerResidual G (uniformStepSize t m) ⟨0, hm⟩ w x₀) x₁ 0 0 ≠
        1 - x₀ 0 - uniformStepSize t m *
          stateJacobian G (stepTime (uniformStepSize t m) ⟨0, hm⟩) x₁ 0 0 := by
  let G : ℝ × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  let x₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hm : 0 < 1 := Nat.one_pos
  have hGdiff : DifferentiableAt ℝ (fun w ↦ G (stepTime (uniformStepSize 1 1) ⟨0, hm⟩, w)) x₀ :=
    differentiableAt_const 0
  have hStateJac : stateJacobian G (stepTime (uniformStepSize 1 1) ⟨0, hm⟩) x₀ = 0 := by
    rw [stateJacobian_def]
    exact NumericalAnalysis.jacobianMatrix_const 0 x₀
  have hResJac : eulerResidualJacobian G (uniformStepSize 1 1) ⟨0, hm⟩ x₀ = 1 := by
    rw [eulerResidualJacobian_def, hStateJac, smul_zero, sub_zero]
  have hJacF : NumericalAnalysis.jacobianMatrix
      (fun w ↦ eulerResidual G (uniformStepSize 1 1) ⟨0, hm⟩ w x₀) x₀ = 1 := by
    rw [jacobianMatrix_eulerResidual_fst x₀ hGdiff, hResJac]
  refine ⟨G, 1, 1, hm, x₀, x₀, contDiff_const, zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro hZero
    have h10 : (1 : ℝ) = 0 := congr_fun hZero 0
    norm_num at h10
  · ext k; simp [G, x₀]
  · refine ⟨differentiableAt_eulerResidual_fst x₀ hGdiff, ?_⟩
    rw [hJacF]; exact isUnit_one
  · rw [jacobianMatrix_eulerResidual_fst x₀ hGdiff]
    exact eulerResidualJacobian_ne_zero Nat.one_pos (by rw [hResJac]; exact isUnit_one)
  · rw [hJacF, hStateJac]
    simp [x₀]

end DiscrepancyCounterexamples

/-! ### 4. Inner Newton Solver and Unparameterized Implicit Euler Map -/

section InnerNewtonAndGlobalEuler

variable {m n : ℕ}

/-- Inner Newton step direction
$\Delta x_{j,i} = -(F'(y, x_{\mathrm{prev}}, \Delta t))^{-1} F(y, x_{\mathrm{prev}}, \Delta t)$
for solving `eulerResidual G Δt i y xPrev = 0`. -/
noncomputable def innerNewtonDirection (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (xPrev y : Fin n → ℝ) : Fin n → ℝ :=
  -((eulerResidualJacobian G Δt i y)⁻¹ *ᵥ eulerResidual G Δt i y xPrev)

theorem innerNewtonDirection_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (xPrev y : Fin n → ℝ) :
    innerNewtonDirection G Δt i xPrev y =
      -((eulerResidualJacobian G Δt i y)⁻¹ *ᵥ eulerResidual G Δt i y xPrev) := rfl

/-- Single inner Newton update $y \mapsto y + \Delta x_{j,i}$ at step `i` with previous state
`xPrev`. -/
noncomputable def innerNewtonStep (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (xPrev y : Fin n → ℝ) : Fin n → ℝ :=
  y + innerNewtonDirection G Δt i xPrev y

theorem innerNewtonStep_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (xPrev y : Fin n → ℝ) :
    innerNewtonStep G Δt i xPrev y = y + innerNewtonDirection G Δt i xPrev y := rfl

/-- Subtraction formula for `innerNewtonStep`. -/
theorem innerNewtonStep_eq_sub (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (xPrev y : Fin n → ℝ) :
    innerNewtonStep G Δt i xPrev y =
      y - (eulerResidualJacobian G Δt i y)⁻¹ *ᵥ eulerResidual G Δt i y xPrev := by
  rw [innerNewtonStep_def, innerNewtonDirection_def, sub_eq_add_neg]

/-- When $G(t_{i+1}, \cdot)$ is differentiable at `y`, `innerNewtonStep` coincides with the general
`newtonUpdate` applied to `w ↦ eulerResidual G Δt i w xPrev`. -/
theorem innerNewtonStep_eq_newtonUpdate {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {Δt : ℝ} {i : Fin m}
    (xPrev : Fin n → ℝ) {y : Fin n → ℝ}
    (hG : DifferentiableAt ℝ (fun w ↦ G (stepTime Δt i, w)) y) :
    innerNewtonStep G Δt i xPrev y = newtonUpdate (fun w ↦ eulerResidual G Δt i w xPrev) y := by
  rw [innerNewtonStep_eq_sub, newtonUpdate_eq_sub, jacobianMatrix_eulerResidual_fst xPrev hG]

/-- Fixed-point root characterization for `innerNewtonStep`: when `eulerResidualJacobian G Δt i y`
is invertible, `innerNewtonStep` fixes `y` iff `eulerResidual G Δt i y xPrev = 0`. -/
theorem innerNewtonStep_eq_self_iff {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {Δt : ℝ} {i : Fin m}
    {xPrev y : Fin n → ℝ} (hUnit : IsUnit (eulerResidualJacobian G Δt i y)) :
    innerNewtonStep G Δt i xPrev y = y ↔ eulerResidual G Δt i y xPrev = 0 := by
  have hDet : IsUnit (eulerResidualJacobian G Δt i y).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  rw [innerNewtonStep_def, innerNewtonDirection_def, add_eq_left, neg_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
  have hMul := congr_arg (eulerResidualJacobian G Δt i y *ᵥ ·) h
  simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet] using hMul

/-- Inner Newton iterate sequence $x_{p,i}$ initialized at $x_{0,i} = x_{\mathrm{prev}}$. -/
noncomputable def innerNewtonIter (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (xPrev : Fin n → ℝ) (p : ℕ) : Fin n → ℝ :=
  (innerNewtonStep G Δt i xPrev)^[p] xPrev

theorem innerNewtonIter_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ) (i : Fin m)
    (xPrev : Fin n → ℝ) (p : ℕ) :
    innerNewtonIter G Δt i xPrev p = (innerNewtonStep G Δt i xPrev)^[p] xPrev := rfl

@[simp, grind =] theorem innerNewtonIter_zero (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ)
    (i : Fin m) (xPrev : Fin n → ℝ) : innerNewtonIter G Δt i xPrev 0 = xPrev := rfl

@[simp, grind =] theorem innerNewtonIter_succ (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (Δt : ℝ)
    (i : Fin m) (xPrev : Fin n → ℝ) (p : ℕ) :
    innerNewtonIter G Δt i xPrev (p + 1) =
      innerNewtonStep G Δt i xPrev (innerNewtonIter G Δt i xPrev p) :=
  Function.iterate_succ_apply' (innerNewtonStep G Δt i xPrev) p xPrev

/-- Single implicit Euler step map
$x_{\mathrm{prev}} \mapsto N(x_{\mathrm{prev}}, x_{\mathrm{prev}}, \Delta t)$ defined as the limit
of the inner Newton iterates `innerNewtonIter` under `Filter.atTop` with uniform step size
$\Delta t = t / m$. -/
noncomputable def implicitEulerStep (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (i : Fin m)
    (xPrev : Fin n → ℝ) : Fin n → ℝ :=
  limUnder Filter.atTop (innerNewtonIter G (uniformStepSize t m) i xPrev)

theorem implicitEulerStep_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (i : Fin m)
    (xPrev : Fin n → ℝ) :
    implicitEulerStep G t i xPrev =
      limUnder Filter.atTop (innerNewtonIter G (uniformStepSize t m) i xPrev) := rfl

/-- Whenever the inner Newton iterates converge to `y`, `implicitEulerStep G t i xPrev = y`. -/
theorem implicitEulerStep_eq_of_tendsto {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {i : Fin m}
    {xPrev y : Fin n → ℝ}
    (hConv : Tendsto (innerNewtonIter G (uniformStepSize t m) i xPrev) atTop (𝓝 y)) :
    implicitEulerStep G t i xPrev = y :=
  hConv.limUnder_eq

/-- Unparameterized implicit Euler integration map $E(t, m, x_0) \in \mathbb{R}^n$ obtained by
composing `m` steps of `implicitEulerStep G t`. -/
noncomputable def implicitEuler (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (m : ℕ)
    (x₀ : Fin n → ℝ) : Fin n → ℝ :=
  compositeProgram (implicitEulerStep G t (m := m)) x₀

theorem implicitEuler_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (m : ℕ) (x₀ : Fin n → ℝ) :
    implicitEuler G t m x₀ = compositeProgram (implicitEulerStep G t (m := m)) x₀ := rfl

@[simp, grind =] theorem implicitEuler_zero (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x₀ : Fin n → ℝ) : implicitEuler G t 0 x₀ = x₀ := rfl

end InnerNewtonAndGlobalEuler

/-! ### 5. Inverse-Function-Theorem Local Implicit Euler Step, Map, and Germ Uniqueness -/

section LocalImplicitEulerIFT

/-- Continuous linear equivalence `(Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)` induced by an invertible matrix
`A : Matrix (Fin n) (Fin n) ℝ`, with forward action `A *ᵥ ·` and inverse action `A⁻¹ *ᵥ ·`. -/
noncomputable def continuousLinearEquivOfIsUnitMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  have hDet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.toContinuousLinearMap (Matrix.toLin' A))
    (LinearMap.toContinuousLinearMap (Matrix.toLin' A⁻¹))
    (fun v ↦ by simp [Matrix.nonsing_inv_mul A hDet])
    (fun v ↦ by simp [Matrix.mul_nonsing_inv A hDet])

@[simp, grind =] theorem continuousLinearEquivOfIsUnitMatrix_apply {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (v : Fin n → ℝ) :
    continuousLinearEquivOfIsUnitMatrix hA v = A *ᵥ v := rfl

@[simp, grind =] theorem continuousLinearEquivOfIsUnitMatrix_symm_apply {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (v : Fin n → ℝ) :
    (continuousLinearEquivOfIsUnitMatrix hA).symm v = A⁻¹ *ᵥ v := rfl

/-- Identification of `(continuousLinearEquivOfIsUnitMatrix hU : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))`
with `fderiv ℝ f y` whenever `f` is differentiable at `y`. -/
theorem eq_continuousLinearEquivOfIsUnitMatrix_fderiv {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {y : Fin n → ℝ} (hf : DifferentiableAt ℝ f y)
    (hU : IsUnit (NumericalAnalysis.jacobianMatrix f y)) :
    (continuousLinearEquivOfIsUnitMatrix hU : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ f y := by
  ext v k
  rw [ContinuousLinearEquiv.coe_coe, continuousLinearEquivOfIsUnitMatrix_apply,
    NumericalAnalysis.jacobianMatrix_of_hasFDerivAt hf.hasFDerivAt, LinearMap.toMatrix'_mulVec,
    hf.hasFDerivAt.fderiv]
  rfl

/-- Any $C^1$ ODE right-hand side $G : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ has a
strict spatial Fréchet derivative at every frozen time $\tau$ and state $y$. -/
theorem hasStrictFDerivAt_state_of_contDiff {n : ℕ} {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    (hG : ContDiff ℝ 1 G) (τ : ℝ) (y : Fin n → ℝ) :
    HasStrictFDerivAt (fun w ↦ G (τ, w)) (fderiv ℝ (fun w ↦ G (τ, w)) y) y := by
  have hSlice : ContDiff ℝ 1 (fun w : Fin n → ℝ ↦ G (τ, w)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  exact hSlice.hasStrictFDerivAt one_ne_zero

/-- Strict Fréchet derivative of `eulerForwardMap G Δt i` at `y` represented as
`continuousLinearEquivOfIsUnitMatrix hU` when `eulerResidualJacobian G Δt i y` is invertible. -/
theorem hasStrictFDerivAt_eulerForwardMap {m n : ℕ} {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {Δt : ℝ}
    {i : Fin m} {y : Fin n → ℝ}
    (hStrictG : HasStrictFDerivAt (fun w ↦ G (stepTime Δt i, w))
      (fderiv ℝ (fun w ↦ G (stepTime Δt i, w)) y) y)
    (hU : IsUnit (eulerResidualJacobian G Δt i y)) :
    HasStrictFDerivAt (eulerForwardMap G Δt i)
      (continuousLinearEquivOfIsUnitMatrix hU : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y := by
  have hDiffG : DifferentiableAt ℝ (fun w ↦ G (stepTime Δt i, w)) y :=
    hStrictG.differentiableAt
  have hDiffFwd : DifferentiableAt ℝ (eulerForwardMap G Δt i) y :=
    differentiableAt_eulerForwardMap hDiffG
  have hStrictFwd : HasStrictFDerivAt (eulerForwardMap G Δt i)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ) - Δt • fderiv ℝ (fun w ↦ G (stepTime Δt i, w)) y) y :=
    (hasStrictFDerivAt_id y).sub (hStrictG.const_smul Δt)
  have hU' : IsUnit (NumericalAnalysis.jacobianMatrix (eulerForwardMap G Δt i) y) := by
    rwa [jacobianMatrix_eulerForwardMap hDiffG]
  have hEquivEq : (continuousLinearEquivOfIsUnitMatrix hU : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) =
      fderiv ℝ (eulerForwardMap G Δt i) y := by
    rw [← eq_continuousLinearEquivOfIsUnitMatrix_fderiv hDiffFwd hU']
    ext v k
    simp [jacobianMatrix_eulerForwardMap hDiffG]
  rwa [hEquivEq, hStrictFwd.hasFDerivAt.fderiv]

section TrajectoryLocalMap

variable {m n : ℕ} {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}

/-- Exact local implicit Euler step map $z \mapsto x_i(z)$ around $x_{i-1}$ obtained by applying
the Inverse Function Theorem (`HasStrictFDerivAt.localInverse`) to `eulerForwardMap` at $x_i$. -/
noncomputable def implicitEulerLocalStep
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (i : Fin m) : (Fin n → ℝ) → (Fin n → ℝ) :=
  (hasStrictFDerivAt_eulerForwardMap (hStrict i) (hUnit i)).localInverse
    (eulerForwardMap G (uniformStepSize t m) i)
    (continuousLinearEquivOfIsUnitMatrix (hUnit i)) (x i.succ)

theorem implicitEulerLocalStep_def
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (i : Fin m) :
    implicitEulerLocalStep hStrict hUnit i =
      (hasStrictFDerivAt_eulerForwardMap (hStrict i) (hUnit i)).localInverse
        (eulerForwardMap G (uniformStepSize t m) i)
        (continuousLinearEquivOfIsUnitMatrix (hUnit i)) (x i.succ) := rfl

private theorem eulerForwardMap_traj_eq (hTraj : IsImplicitEulerTrajectory G t x) (i : Fin m) :
    eulerForwardMap G (uniformStepSize t m) i (x i.succ) = x i.castSucc :=
  eulerResidual_eq_zero_iff_eulerForwardMap_eq.mp (hTraj i)

/-- Along an exact trajectory `x`, `implicitEulerLocalStep` maps `x i.castSucc` to `x i.succ`. -/
theorem implicitEulerLocalStep_apply (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (i : Fin m) :
    implicitEulerLocalStep hStrict hUnit i (x i.castSucc) = x i.succ := by
  rw [implicitEulerLocalStep_def, ← eulerForwardMap_traj_eq hTraj i]
  exact (hasStrictFDerivAt_eulerForwardMap (hStrict i) (hUnit i)).localInverse_apply_image

/-- Sequential composition state `compositeState` of `implicitEulerLocalStep` starting at `x 0`
recovers the exact trajectory `x`. -/
theorem compositeState_implicitEulerLocalStep (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    compositeState (implicitEulerLocalStep hStrict hUnit) (x 0) = x := by
  ext j k
  revert k
  induction j using Fin.induction with
  | zero => intro k; rfl
  | succ i ih =>
    intro k
    have hPrev : compositeState (implicitEulerLocalStep hStrict hUnit) (x 0) i.castSucc =
        x i.castSucc := funext ih
    rw [compositeState_succ, hPrev, implicitEulerLocalStep_apply hTraj]

/-- Exact local implicit Euler composite map $E_{\mathrm{loc}} : \mathbb{R}^n \to \mathbb{R}^n$
defined around $x_0$ by composing the $m$ Inverse-Function-Theorem step maps. -/
noncomputable def implicitEulerLocalMap
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    (Fin n → ℝ) → (Fin n → ℝ) :=
  compositeProgram (implicitEulerLocalStep hStrict hUnit)

theorem implicitEulerLocalMap_def
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    implicitEulerLocalMap hStrict hUnit =
      compositeProgram (implicitEulerLocalStep hStrict hUnit) := rfl

/-- Evaluating `implicitEulerLocalMap` at `x 0` produces the final state `x (Fin.last m)`. -/
theorem implicitEulerLocalMap_apply (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    implicitEulerLocalMap hStrict hUnit (x 0) = x (Fin.last m) := by
  rw [implicitEulerLocalMap_def, compositeProgram_def, compositeState_implicitEulerLocalStep hTraj]

/-- On a neighborhood of `x i.castSucc`, `implicitEulerLocalStep` satisfies the exact nonlinear
implicit Euler residual equation `eulerResidual ... (s i z) z = 0`. -/
theorem eventually_eulerResidual_implicitEulerLocalStep (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (i : Fin m) :
    ∀ᶠ z in 𝓝 (x i.castSucc),
      eulerResidual G (uniformStepSize t m) i
        (implicitEulerLocalStep hStrict hUnit i z) z = 0 := by
  have hRight := (hasStrictFDerivAt_eulerForwardMap (hStrict i) (hUnit i)).eventually_right_inverse
  rw [eulerForwardMap_traj_eq hTraj i] at hRight
  filter_upwards [hRight] with z hz
  exact eulerResidual_eq_zero_iff_eulerForwardMap_eq.mpr hz

/-- Strict Fréchet derivative of `implicitEulerLocalStep` at `x i.castSucc` via the Inverse Function
Theorem. -/
theorem hasStrictFDerivAt_implicitEulerLocalStep (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (i : Fin m) :
    HasStrictFDerivAt (implicitEulerLocalStep hStrict hUnit i)
      ((continuousLinearEquivOfIsUnitMatrix (hUnit i)).symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
      (x i.castSucc) := by
  have hIFT := (hasStrictFDerivAt_eulerForwardMap (hStrict i) (hUnit i)).to_localInverse
  rwa [eulerForwardMap_traj_eq hTraj i] at hIFT

/-- Fréchet differentiability of `implicitEulerLocalStep` at `x i.castSucc`. -/
theorem differentiableAt_implicitEulerLocalStep (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (i : Fin m) :
    DifferentiableAt ℝ (implicitEulerLocalStep hStrict hUnit i) (x i.castSucc) :=
  (hasStrictFDerivAt_implicitEulerLocalStep hTraj hStrict hUnit i).differentiableAt

/-- Continuity of `implicitEulerLocalStep` at `x i.castSucc`. -/
theorem continuousAt_implicitEulerLocalStep (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (i : Fin m) :
    ContinuousAt (implicitEulerLocalStep hStrict hUnit i) (x i.castSucc) :=
  (differentiableAt_implicitEulerLocalStep hTraj hStrict hUnit i).continuousAt

/-- Implicit differentiation step identity $\frac{d x_i}{d x_{i-1}} =
\left(\frac{\partial F}{\partial x_i}(x_i, x_{i-1}, \Delta t)\right)^{-1}$ for
`implicitEulerLocalStep`. -/
theorem jacobianMatrix_implicitEulerLocalStep (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (i : Fin m) :
    NumericalAnalysis.jacobianMatrix (implicitEulerLocalStep hStrict hUnit i) (x i.castSucc) =
      (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))⁻¹ := by
  have hFDeriv :=
    (hasStrictFDerivAt_implicitEulerLocalStep hTraj hStrict hUnit i).hasFDerivAt
  rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt hFDeriv]
  ext r c
  rw [LinearMap.toMatrix'_apply]
  change ((continuousLinearEquivOfIsUnitMatrix (hUnit i)).symm (Pi.single c 1)) r = _
  rw [continuousLinearEquivOfIsUnitMatrix_symm_apply, Matrix.mulVec_single_one]
  rfl

/-- Strict Fréchet differentiability of `implicitEulerLocalMap` at `x 0`. -/
theorem hasStrictFDerivAt_implicitEulerLocalMap (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    HasStrictFDerivAt (implicitEulerLocalMap hStrict hUnit)
      (fderiv ℝ (implicitEulerLocalMap hStrict hUnit) (x 0)) (x 0) := by
  rw [implicitEulerLocalMap_def]
  refine hasStrictFDerivAt_compositeProgram
    (L := fun i ↦
      ((continuousLinearEquivOfIsUnitMatrix (hUnit i)).symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))
    fun i ↦ ?_
  rw [compositeState_implicitEulerLocalStep hTraj]
  exact hasStrictFDerivAt_implicitEulerLocalStep hTraj hStrict hUnit i

/-- Fréchet differentiability of `implicitEulerLocalMap` at `x 0`. -/
theorem differentiableAt_implicitEulerLocalMap (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    DifferentiableAt ℝ (implicitEulerLocalMap hStrict hUnit) (x 0) :=
  (hasStrictFDerivAt_implicitEulerLocalMap hTraj hStrict hUnit).differentiableAt

/-! ### 6. Local Germ Realization and Uniqueness -/

/-- A map $E : \mathbb{R}^n \to \mathbb{R}^n$ is a local realization of the implicit Euler scheme
around an $(m + 1)$-point trajectory `x` on $[0, t]$ if near `x 0` it agrees with
`compositeProgram s` for step maps `s i` that send `x i.castSucc` to `x i.succ`, are continuous at
`x i.castSucc`, and solve `eulerResidual G (uniformStepSize t m) i (s i z) z = 0` on a neighborhood
of `x i.castSucc`. -/
def IsLocalImplicitEulerRealization (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) (E : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ s : Fin m → (Fin n → ℝ) → (Fin n → ℝ),
    E =ᶠ[𝓝 (x 0)] compositeProgram s ∧
    ∀ i : Fin m,
      s i (x i.castSucc) = x i.succ ∧
      ContinuousAt (s i) (x i.castSucc) ∧
      ∀ᶠ z in 𝓝 (x i.castSucc), eulerResidual G (uniformStepSize t m) i (s i z) z = 0

theorem isLocalImplicitEulerRealization_def (G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ)
    (x : Fin (m + 1) → (Fin n → ℝ)) (E : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsLocalImplicitEulerRealization G t x E =
      (∃ s : Fin m → (Fin n → ℝ) → (Fin n → ℝ),
        E =ᶠ[𝓝 (x 0)] compositeProgram s ∧
        ∀ i : Fin m,
          s i (x i.castSucc) = x i.succ ∧
          ContinuousAt (s i) (x i.castSucc) ∧
          ∀ᶠ z in 𝓝 (x i.castSucc), eulerResidual G (uniformStepSize t m) i (s i z) z = 0) := rfl

@[simp, grind =] theorem isLocalImplicitEulerRealization_iff
    {G : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {t : ℝ} {x : Fin (m + 1) → (Fin n → ℝ)}
    {E : (Fin n → ℝ) → (Fin n → ℝ)} :
    IsLocalImplicitEulerRealization G t x E ↔
      ∃ s : Fin m → (Fin n → ℝ) → (Fin n → ℝ),
        E =ᶠ[𝓝 (x 0)] compositeProgram s ∧
        ∀ i : Fin m,
          s i (x i.castSucc) = x i.succ ∧
          ContinuousAt (s i) (x i.castSucc) ∧
          ∀ᶠ z in 𝓝 (x i.castSucc), eulerResidual G (uniformStepSize t m) i (s i z) z = 0 :=
  Iff.rfl

/-- The Inverse-Function-Theorem composite map `implicitEulerLocalMap` is a local implicit Euler
realization around `x`. -/
theorem isLocalImplicitEulerRealization_implicitEulerLocalMap
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ))) :
    IsLocalImplicitEulerRealization G t x (implicitEulerLocalMap hStrict hUnit) :=
  ⟨implicitEulerLocalStep hStrict hUnit, EventuallyEq.rfl, fun i ↦
    ⟨implicitEulerLocalStep_apply hTraj hStrict hUnit i,
      continuousAt_implicitEulerLocalStep hTraj hStrict hUnit i,
      eventually_eulerResidual_implicitEulerLocalStep hTraj hStrict hUnit i⟩⟩

/-- When each Newton-limit step `implicitEulerStep G t i` sends `x i.castSucc` to `x i.succ`, is
continuous at `x i.castSucc`, and locally solves `eulerResidual ... = 0`, the global unparameterized
map `implicitEuler G t m` satisfies `IsLocalImplicitEulerRealization G t x`. -/
theorem isLocalImplicitEulerRealization_implicitEuler
    (hStep : ∀ i : Fin m,
      implicitEulerStep G t i (x i.castSucc) = x i.succ ∧
      ContinuousAt (implicitEulerStep G t i) (x i.castSucc) ∧
      ∀ᶠ z in 𝓝 (x i.castSucc),
        eulerResidual G (uniformStepSize t m) i (implicitEulerStep G t i z) z = 0) :
    IsLocalImplicitEulerRealization G t x (implicitEuler G t m) :=
  ⟨implicitEulerStep G t (m := m), EventuallyEq.rfl, hStep⟩

/-- If each step `implicitEulerStep G t i` agrees locally near `x i.castSucc` with
`implicitEulerLocalStep`, then `implicitEuler G t m` agrees locally near `x 0` with
`implicitEulerLocalMap`. -/
theorem eventuallyEq_implicitEuler_of_step (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (hStepEq : ∀ i : Fin m,
      implicitEulerStep G t i =ᶠ[𝓝 (x i.castSucc)] implicitEulerLocalStep hStrict hUnit i) :
    implicitEuler G t m =ᶠ[𝓝 (x 0)] implicitEulerLocalMap hStrict hUnit := by
  change compositeProgram (implicitEulerStep G t (m := m)) =ᶠ[𝓝 (x 0)]
    compositeProgram (implicitEulerLocalStep hStrict hUnit)
  refine eventuallyEq_compositeProgram (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [compositeState_implicitEulerLocalStep hTraj]
    exact continuousAt_implicitEulerLocalStep hTraj hStrict hUnit i
  · rw [compositeState_implicitEulerLocalStep hTraj]
    exact hStepEq i

/-- Convenience bridge: if each step `implicitEulerStep G t i` agrees locally with
`implicitEulerLocalStep`, then `implicitEuler G t m` is a local implicit Euler realization. -/
theorem isLocalImplicitEulerRealization_implicitEuler_of_step
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    (hStepEq : ∀ i : Fin m,
      implicitEulerStep G t i =ᶠ[𝓝 (x i.castSucc)] implicitEulerLocalStep hStrict hUnit i) :
    IsLocalImplicitEulerRealization G t x (implicitEuler G t m) :=
  ⟨implicitEulerLocalStep hStrict hUnit,
    eventuallyEq_implicitEuler_of_step hTraj hStrict hUnit hStepEq,
    fun i ↦ ⟨implicitEulerLocalStep_apply hTraj hStrict hUnit i,
      continuousAt_implicitEulerLocalStep hTraj hStrict hUnit i,
      eventually_eulerResidual_implicitEulerLocalStep hTraj hStrict hUnit i⟩⟩

private theorem step_eventuallyEq_implicitEulerLocalStep
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {s : (Fin n → ℝ) → (Fin n → ℝ)} {i : Fin m}
    (hsVal : s (x i.castSucc) = x i.succ) (hsCont : ContinuousAt s (x i.castSucc))
    (hsRes : ∀ᶠ z in 𝓝 (x i.castSucc), eulerResidual G (uniformStepSize t m) i (s z) z = 0) :
    s =ᶠ[𝓝 (x i.castSucc)] implicitEulerLocalStep hStrict hUnit i := by
  have hIFT := hasStrictFDerivAt_eulerForwardMap (hStrict i) (hUnit i)
  have hTendsto : Tendsto s (𝓝 (x i.castSucc)) (𝓝 (x i.succ)) := by
    rw [← hsVal]; exact hsCont.tendsto
  have hLeftInv : ∀ᶠ z in 𝓝 (x i.castSucc),
      implicitEulerLocalStep hStrict hUnit i
        (eulerForwardMap G (uniformStepSize t m) i (s z)) = s z :=
    hTendsto.eventually hIFT.eventually_left_inverse
  filter_upwards [hLeftInv, hsRes] with z hLeft hRes
  have hFwd : eulerForwardMap G (uniformStepSize t m) i (s z) = z :=
    eulerResidual_eq_zero_iff_eulerForwardMap_eq.mp hRes
  rw [← hLeft, hFwd]

/-- Local germ uniqueness: every local realization `E` of the implicit Euler method around `x`
coincides on a neighborhood of `x 0` with `implicitEulerLocalMap`. -/
theorem eventuallyEq_of_isLocalImplicitEulerRealization (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E) :
    E =ᶠ[𝓝 (x 0)] implicitEulerLocalMap hStrict hUnit := by
  rcases hReal with ⟨s, hEs, hs⟩
  refine hEs.trans ?_
  rw [implicitEulerLocalMap_def]
  refine eventuallyEq_compositeProgram (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [compositeState_implicitEulerLocalStep hTraj]
    exact continuousAt_implicitEulerLocalStep hTraj hStrict hUnit i
  · rw [compositeState_implicitEulerLocalStep hTraj]
    exact step_eventuallyEq_implicitEulerLocalStep hStrict hUnit
      (hs i).1 (hs i).2.1 (hs i).2.2

/-- Strict Fréchet derivative of any local implicit Euler realization `E` at `x 0`. -/
theorem hasStrictFDerivAt_of_isLocalImplicitEulerRealization
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E) :
    HasStrictFDerivAt E (fderiv ℝ (implicitEulerLocalMap hStrict hUnit) (x 0)) (x 0) :=
  (hasStrictFDerivAt_implicitEulerLocalMap hTraj hStrict hUnit).congr_of_eventuallyEq
    (eventuallyEq_of_isLocalImplicitEulerRealization hTraj hStrict hUnit hReal).symm

/-- Fréchet differentiability of any local implicit Euler realization `E` at `x 0`. -/
theorem differentiableAt_of_isLocalImplicitEulerRealization
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E) :
    DifferentiableAt ℝ E (x 0) :=
  (hasStrictFDerivAt_of_isLocalImplicitEulerRealization hTraj hStrict hUnit hReal).differentiableAt

/-- Coordinate Jacobian matrix agreement at `x 0` between any local implicit Euler realization `E`
and `implicitEulerLocalMap`. -/
theorem jacobianMatrix_of_isLocalImplicitEulerRealization
    (hTraj : IsImplicitEulerTrajectory G t x)
    (hStrict : ∀ i : Fin m, HasStrictFDerivAt (fun w ↦ G (stepTime (uniformStepSize t m) i, w))
      (fderiv ℝ (fun w ↦ G (stepTime (uniformStepSize t m) i, w)) (x i.succ)) (x i.succ))
    (hUnit : ∀ i : Fin m, IsUnit (eulerResidualJacobian G (uniformStepSize t m) i (x i.succ)))
    {E : (Fin n → ℝ) → (Fin n → ℝ)} (hReal : IsLocalImplicitEulerRealization G t x E) :
    NumericalAnalysis.jacobianMatrix E (x 0) =
      NumericalAnalysis.jacobianMatrix (implicitEulerLocalMap hStrict hUnit) (x 0) := by
  have hE := (hasStrictFDerivAt_of_isLocalImplicitEulerRealization hTraj hStrict hUnit
    hReal).hasFDerivAt
  have hLoc := (hasStrictFDerivAt_implicitEulerLocalMap hTraj hStrict hUnit).hasFDerivAt
  rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt hE,
    NumericalAnalysis.jacobianMatrix_of_hasFDerivAt hLoc]

end TrajectoryLocalMap

end LocalImplicitEulerIFT

end Papers.arxiv_2409_05445
