module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shahriar Akbar Sakib, Shaowu Pan,
"Learning Noise-Robust Stable Koopman Operator for Control with Hankel DMD",
arXiv:2408.06607v2, https://arxiv.org/abs/2408.06607v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Papers.arxiv_2408_06607.Framework

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Benchmark Dynamical Systems and Normalized Trajectory Error Metric

Formalization of the concrete continuous-time benchmark ODEs, their RK4 discretizations, and the
normalized Frobenius trajectory prediction error from Section III of Sakib and Pan,
*Learning Noise-Robust Stable Koopman Operator for Control with Hankel DMD* (`arXiv:2408.06607`):

1. **Autonomous Van der Pol oscillator** (Section III.A, lines 443–453):
   `vanDerPolField` ($\dot{x}_1 = -x_2$, $\dot{x}_2 = \mu(-1 + x_1^2)x_2 + x_1$), its RK4
   discretization `vanDerPolRK4Step` via `rk4Step`
   (`PaperLib.Analysis.Numerical.RungeKuttaFour`),
   exact equilibrium at `0` for both the continuous ODE and the RK4 discretization, odd symmetry
   `vanDerPolField μ (-x) = -vanDerPolField μ x`, and exact Polyflow lift invariance at `0`.
2. **Controlled CartPole system** (Section III.B, lines 563–574):
   `cartPoleField` with physical parameters `m_c, m_p, l, g` (and paper defaults `m_c = 4`,
   `m_p = 1`, `l = 1`, `g = 9.81`), denominator strict positivity `0 < m_c + m_p * sin²(x₂)` for
   `0 < m_c`, `0 ≤ m_p`, exact upright (`x₂ = 0`) and hanging-down (`x₂ = π`) zero-velocity
   equilibria under zero control, RK4 discretization `cartPoleRK4Step`, and Polyflow lift at
   equilibria.
3. **Normalized Frobenius prediction error** (Section III.A, lines 482–498):
   `normalizedFrobeniusError` $= \|\hat{X} - X\|_F / \|X\|_F$, reusing Mathlib's canonical
   `Matrix.Norms.Frobenius` norm, with nonnegativity, exact zero characterization for nonzero
   ground-truth matrix `X`, positive scale invariance `normalizedFrobeniusError (c • X) (c • Xhat)
   = normalizedFrobeniusError X Xhat` for `c ≠ 0`, and triangle inequality.

## Main declarations

- `Papers.arxiv_2408_06607.vanDerPolField`, `Papers.arxiv_2408_06607.vanDerPolField_zero`,
  `Papers.arxiv_2408_06607.vanDerPolField_neg`, `Papers.arxiv_2408_06607.vanDerPolRK4Step`,
  `vanDerPolRK4Step_zero`, `polyflowLift_vanDerPol_zero`.
- `Papers.arxiv_2408_06607.cartPoleDenom`, `Papers.arxiv_2408_06607.cartPoleDenom_pos`,
  `Papers.arxiv_2408_06607.cartPoleField`, `Papers.arxiv_2408_06607.cartPoleField_upright_eq_zero`,
  `cartPoleField_downward_eq_zero`, `cartPoleRK4Step`,
  `Papers.arxiv_2408_06607.cartPoleRK4Step_upright`.
- `normalizedFrobeniusError`, `normalizedFrobeniusError_nonneg`,
  `Papers.arxiv_2408_06607.normalizedFrobeniusError_self`,
  `Papers.arxiv_2408_06607.normalizedFrobeniusError_eq_zero_iff`,
  `Papers.arxiv_2408_06607.normalizedFrobeniusError_smul`,
  `Papers.arxiv_2408_06607.normalizedFrobeniusError_triangle`.

## Source correspondence

Formalizes `root.tex`:
- Section III.A (lines 443–453): `vanDerPolField`, `vanDerPolField_zero`, `vanDerPolField_neg`,
  `vanDerPolRK4Step`, `vanDerPolRK4Step_zero`, `polyflowLift_vanDerPol_zero`.
- Section III.A (lines 482–498): `normalizedFrobeniusError`,
  `normalizedFrobeniusError_nonneg`, `normalizedFrobeniusError_self`,
  `normalizedFrobeniusError_eq_zero_iff`, `normalizedFrobeniusError_smul`,
  `normalizedFrobeniusError_triangle`.
- Section III.B (lines 563–574): `cartPoleDenom`, `cartPoleDenom_pos`, `cartPoleField`,
  `cartPoleField_upright_eq_zero`, `cartPoleField_downward_eq_zero`, `cartPoleRK4Step`,
  `cartPoleRK4Step_upright`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2408_06607

/-! ### 1. Autonomous Van der Pol Oscillator -/

section VanDerPol

/-- Continuous-time autonomous Van der Pol vector field from Section III.A:
$\dot{x}_1 = -x_2$, $\dot{x}_2 = \mu(-1 + x_1^2) x_2 + x_1$. -/
def vanDerPolField (μ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => -x 1
  | ⟨1, _⟩ => μ * (-1 + (x 0) ^ 2) * x 1 + x 0

/-- Definitional evaluation of `vanDerPolField` at coordinate `0`. -/
@[simp, grind =]
lemma vanDerPolField_zero_coord (μ : ℝ) (x : Fin 2 → ℝ) :
    vanDerPolField μ x 0 = -x 1 := rfl

/-- Definitional evaluation of `vanDerPolField` at coordinate `1`. -/
@[simp, grind =]
lemma vanDerPolField_one_coord (μ : ℝ) (x : Fin 2 → ℝ) :
    vanDerPolField μ x 1 = μ * (-1 + (x 0) ^ 2) * x 1 + x 0 := rfl

/-- The origin `0 : Fin 2 → ℝ` is an equilibrium of the Van der Pol vector field for every `μ`. -/
@[simp]
theorem vanDerPolField_zero (μ : ℝ) : vanDerPolField μ 0 = 0 := by
  ext i
  fin_cases i <;> simp [vanDerPolField]

/-- Odd symmetry of the Van der Pol vector field: `vanDerPolField μ (-x) = -vanDerPolField μ x`.
-/
theorem vanDerPolField_neg (μ : ℝ) (x : Fin 2 → ℝ) :
    vanDerPolField μ (-x) = -vanDerPolField μ x := by
  ext i
  fin_cases i
  · simp [vanDerPolField]
  · simp [vanDerPolField]; ring

/-- Explicit fourth-order Runge–Kutta (RK4) one-step discretization of the autonomous Van der Pol
oscillator with step size `Δt` (Section III.A uses `μ = 1.0`, `Δt = 0.1`). -/
noncomputable def vanDerPolRK4Step (μ Δt : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  rk4Step (fun _ ↦ vanDerPolField μ) Δt 0 x

/-- Definitional unfolding of `Papers.arxiv_2408_06607.vanDerPolRK4Step`. -/
lemma vanDerPolRK4Step_def (μ Δt : ℝ) :
    vanDerPolRK4Step μ Δt = fun x ↦ rk4Step (fun _ ↦ vanDerPolField μ) Δt 0 x := rfl

/-- The origin `0` is a fixed point of the RK4-discretized Van der Pol map for all `μ` and `Δt`. -/
theorem vanDerPolRK4Step_zero (μ Δt : ℝ) : vanDerPolRK4Step μ Δt 0 = 0 :=
  rk4Step_eq_self_of_equilibrium (fun _ ↦ vanDerPolField_zero μ) Δt 0

/-- At `Δt = 0`, `vanDerPolRK4Step μ 0` is the identity map. -/
theorem vanDerPolRK4Step_step_zero (μ : ℝ) (x : Fin 2 → ℝ) : vanDerPolRK4Step μ 0 x = x :=
  rk4Step_zero (fun _ ↦ vanDerPolField μ) 0 x

/-- Polyflow lift of order `N` for the RK4-discretized Van der Pol system vanishes at the origin. -/
theorem polyflowLift_vanDerPol_zero (μ Δt : ℝ) (N : ℕ) :
    recursivePolyflowLift (vanDerPolRK4Step μ Δt) N 0 = 0 := by
  ext ⟨i, j⟩
  have hfix : (vanDerPolRK4Step μ Δt)^[i.1] 0 = 0 :=
    Function.iterate_fixed (vanDerPolRK4Step_zero μ Δt) i.1
  simp [recursivePolyflowLift_apply, hfix]

end VanDerPol

/-! ### 2. Controlled CartPole System -/

section CartPole

/-- Inertial denominator $m_c + m_p \sin^2(x_2)$ of the CartPole equations (Section III.B). -/
noncomputable def cartPoleDenom (mc mp θ : ℝ) : ℝ :=
  mc + mp * (Real.sin θ) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2408_06607.cartPoleDenom`. -/
lemma cartPoleDenom_def (mc mp θ : ℝ) :
    cartPoleDenom mc mp θ = mc + mp * (Real.sin θ) ^ 2 := rfl

/-- For positive cart mass `0 < mc` and nonnegative pole mass `0 ≤ mp`, the CartPole denominator
is strictly positive for every pole angle `θ`. -/
theorem cartPoleDenom_pos {mc mp : ℝ} (hmc : 0 < mc) (hmp : 0 ≤ mp) (θ : ℝ) :
    0 < cartPoleDenom mc mp θ := by
  unfold cartPoleDenom
  have hsq : 0 ≤ mp * (Real.sin θ) ^ 2 := mul_nonneg hmp (sq_nonneg _)
  linarith

/-- Continuous-time controlled CartPole vector field from Section III.B with cart mass `mc`,
pole mass `mp`, pole length `l`, gravity `g`, state `(x₁, x₂, x₃, x₄)`, and scalar horizontal
force input `u` (`Fin 1 → ℝ`). -/
noncomputable def cartPoleField (mc mp l g : ℝ) (x : Fin 4 → ℝ) (u : Fin 1 → ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => x 2
  | ⟨1, _⟩ => x 3
  | ⟨2, _⟩ =>
      (u 0 + mp * Real.sin (x 1) * (l * (x 3) ^ 2 - g * Real.cos (x 1))) /
        cartPoleDenom mc mp (x 1)
  | ⟨3, _⟩ =>
      (u 0 * Real.cos (x 1) + mp * l * (x 3) ^ 2 * Real.cos (x 1) * Real.sin (x 1) -
          (mc + mp) * g * Real.sin (x 1)) /
        (l * cartPoleDenom mc mp (x 1))

/-- Every upright stationary configuration `(x₁, 0, 0, 0)` is an equilibrium of `cartPoleField`
under zero control input `u = 0`. -/
theorem cartPoleField_upright_eq_zero (mc mp l g x₁ : ℝ) :
    cartPoleField mc mp l g ![x₁, 0, 0, 0] 0 = 0 := by
  ext i
  fin_cases i <;> simp [cartPoleField, Real.sin_zero]

/-- Every hanging-down stationary configuration `(x₁, π, 0, 0)` is an equilibrium of
`cartPoleField` under zero control input `u = 0`. -/
theorem cartPoleField_downward_eq_zero (mc mp l g x₁ : ℝ) :
    cartPoleField mc mp l g ![x₁, Real.pi, 0, 0] 0 = 0 := by
  ext i
  fin_cases i <;> simp [cartPoleField, Real.sin_pi]

/-- Explicit fourth-order Runge–Kutta (RK4) one-step discretization of the controlled CartPole
system with zero-order-hold control `u` over timestep `Δt` (Section III.B uses `mc = 4`, `mp = 1`,
`l = 1`, `g = 9.81`, `Δt = 0.05`). -/
noncomputable def cartPoleRK4Step (mc mp l g Δt : ℝ) (x : Fin 4 → ℝ) (u : Fin 1 → ℝ) :
    Fin 4 → ℝ :=
  rk4Step (fun _ y ↦ cartPoleField mc mp l g y u) Δt 0 x

/-- Definitional unfolding of `Papers.arxiv_2408_06607.cartPoleRK4Step`. -/
lemma cartPoleRK4Step_def (mc mp l g Δt : ℝ) :
    cartPoleRK4Step mc mp l g Δt =
      fun x u ↦ rk4Step (fun _ y ↦ cartPoleField mc mp l g y u) Δt 0 x := rfl

/-- Upright stationary configurations `(x₁, 0, 0, 0)` are fixed points of the RK4-discretized
CartPole system under zero control input. -/
theorem cartPoleRK4Step_upright (mc mp l g Δt x₁ : ℝ) :
    cartPoleRK4Step mc mp l g Δt ![x₁, 0, 0, 0] 0 = ![x₁, 0, 0, 0] :=
  rk4Step_eq_self_of_equilibrium (fun _ ↦ cartPoleField_upright_eq_zero mc mp l g x₁) Δt 0

/-- For any positive Polyflow order `N`, evaluating `polyflowReadout 4 N` on the known-dynamics
CartPole Polyflow lift recovers the CartPole state `x`. -/
theorem polyflowReadout_cartPole_polyflowLift {N : ℕ} (hN : 0 < N)
    (mc mp l g Δt : ℝ) (x : Fin 4 → ℝ) :
    polyflowReadout 4 N *ᵥ polyflowLift (cartPoleRK4Step mc mp l g Δt) N x = x :=
  polyflowReadout_mulVec_polyflowLift hN (cartPoleRK4Step mc mp l g Δt) x

end CartPole

/-! ### 3. Normalized Frobenius Prediction Error Metric -/

section NormalizedFrobeniusError

open scoped Matrix.Norms.Frobenius

variable {T n : Type*} [Fintype T] [Fintype n]

/-- Normalized trajectory prediction error from Section III.A:
$\mathrm{Error} = \|\hat{X} - X\|_F / \|X\|_F$, using Mathlib's canonical Frobenius norm
`Matrix.Norms.Frobenius`. -/
noncomputable def normalizedFrobeniusError (X Xhat : Matrix T n ℝ) : ℝ :=
  ‖Xhat - X‖ / ‖X‖

/-- Definitional unfolding of `Papers.arxiv_2408_06607.normalizedFrobeniusError`. -/
lemma normalizedFrobeniusError_def (X Xhat : Matrix T n ℝ) :
    normalizedFrobeniusError X Xhat = ‖Xhat - X‖ / ‖X‖ := rfl

/-- Nonnegativity of `Papers.arxiv_2408_06607.normalizedFrobeniusError`. -/
theorem normalizedFrobeniusError_nonneg (X Xhat : Matrix T n ℝ) :
    0 ≤ normalizedFrobeniusError X Xhat :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact prediction (`Xhat = X`) incurs zero normalized Frobenius error. -/
@[simp, grind =]
theorem normalizedFrobeniusError_self (X : Matrix T n ℝ) :
    normalizedFrobeniusError X X = 0 := by
  simp [normalizedFrobeniusError]

/-- For a nonzero ground-truth trajectory matrix `X ≠ 0`, `normalizedFrobeniusError X Xhat = 0`
if and only if `Xhat = X`. -/
theorem normalizedFrobeniusError_eq_zero_iff {X Xhat : Matrix T n ℝ} (hX : X ≠ 0) :
    normalizedFrobeniusError X Xhat = 0 ↔ Xhat = X := by
  have hnorm : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hX
  rw [normalizedFrobeniusError, div_eq_zero_iff]
  simp [hnorm, sub_eq_zero]

/-- Scale invariance of the normalized Frobenius prediction error under nonzero scalar rescaling
`c ≠ 0` of both ground truth and prediction. -/
theorem normalizedFrobeniusError_smul (X Xhat : Matrix T n ℝ) {c : ℝ} (hc : c ≠ 0) :
    normalizedFrobeniusError (c • X) (c • Xhat) = normalizedFrobeniusError X Xhat := by
  rw [normalizedFrobeniusError, normalizedFrobeniusError, ← smul_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

/-- Triangle inequality for the normalized Frobenius prediction error relative to a fixed
ground-truth trajectory matrix `X`. -/
theorem normalizedFrobeniusError_triangle (X Xmid Xhat : Matrix T n ℝ) :
    normalizedFrobeniusError X Xhat ≤
      ‖Xhat - Xmid‖ / ‖X‖ + normalizedFrobeniusError X Xmid := by
  rw [normalizedFrobeniusError, normalizedFrobeniusError, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg X)
  calc
    ‖Xhat - X‖ = ‖(Xhat - Xmid) + (Xmid - X)‖ := by congr 1; abel
    _ ≤ ‖Xhat - Xmid‖ + ‖Xmid - X‖ := norm_add_le _ _

end NormalizedFrobeniusError

end Papers.arxiv_2408_06607
