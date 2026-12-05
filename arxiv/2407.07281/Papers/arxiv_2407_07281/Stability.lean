module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayobami Olajube, Koto Omiloli, Satish
   Vedula, Olugbenga Anubi, "Decentralized Droop-based Finite-Control-Set Model Predictive
   Control of Inverter-based Resources in Islanded AC Microgrid", arXiv:2407.07281,
   https://arxiv.org/abs/2407.07281. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.StateRollout
public import Papers.arxiv_2407_07281.Prelims

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Decentralized Droop-based FCS-MPC: Bounded Stability Analysis

This module formalizes the finite-control-set model predictive control (FCS-MPC) Lyapunov
bounded-stability analysis from Section 2.1 of `arXiv:2407.07281`, including the maximum state-norm
radius `zBar`, the discrete-time FCS-MPC Lyapunov structure `IsFCSLyapunov`, nominal geometric
convergence, the quantized feedback trajectory `fcsTrajectory`, the repaired one-step, finite-step,
and asymptotic ultimate-boundedness estimates, the equal-weight and Cesàro convergent-limit
special cases recovering the source formula, a sufficient sublevel positive-invariance criterion
under quantization error, and a non-degenerate two-dimensional linear-quadratic witness.

## Main declarations

* `zBar`, `zBar_def`, `zBar_nonneg`, `norm_le_zBar`:
  supremum of state norms on a state constraint set `X` and upper bound on compact sets.
* `IsFCSLyapunov`: discrete-time Lyapunov stability, Lipschitz-Lyapunov, and
  control-Lipschitz hypotheses on compact state and input sets `X`, `U`.
* `IsFCSLyapunov.alpha1_le_alpha2`, `IsFCSLyapunov.alpha3_le_alpha2`,
  `IsFCSLyapunov.abs_sub_le_two_mul`,
  `IsFCSLyapunov.nominal_geometric_decay`,
  `IsFCSLyapunov.nominal_tendsto_zero`: structural bounds and nominal geometric
  convergence to `0` under nominal positive invariance.
* `fcsControlLaw`, `fcsControlLaw_def`, `fcsControlLaw_apply`,
  `fcsControlLaw_mem`, `fcsControlLaw_mem_set`,
  `norm_fcsControlLaw_sub_le`: nearest-neighbor quantized control law and error bound.
* `fcsTrajectory`, `fcsTrajectory_def`, `fcsTrajectory_zero`,
  `fcsTrajectory_succ`, `fcsTrajectory_mem`: closed-loop quantized trajectory
  built via `Dynamics.stateRollout`.
* `bddAbove_norm_fcsTrajectory`, `isBoundedUnder_norm_fcsTrajectory`,
  `isCoboundedUnder_norm_fcsTrajectory`: boundedness guards for `Filter.limsup`.
* `fcs_mpc_one_step_lyap_bound`, `fcs_mpc_finite_step_bound`,
  `fcs_mpc_ultimate_boundedness`: repaired one-step, finite-step, and `limsup`
  ultimate-boundedness theorems covering both `X ⊆ {0}` and non-degenerate `X`.
* `fcs_mpc_limsup_of_alpha_eq`, `fcs_mpc_limit_bound_of_tendsto`: sharp
  recoveries of the source asymptotic bound under `α₁ = α₂` or existence of `lim ‖x(k)‖` via
  Cesàro telescoping.
* `isPositiveInvariantSet_sublevel_of_quantized`: sufficient sublevel condition for
  `Dynamics.IsPositiveInvariantSet` of `X = {x | V x ≤ R}` under quantization error `ε`.
* `exists_linear_quadratic_fcs_witness`: concrete `2`-dimensional linear-quadratic
  witness satisfying all stability, quantization, invariance, and ultimate-boundedness results.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.07281`), Section 2.1
(`Stability Analysis of Finite-Set Predictive Control System`, lines 85–157):
* Radius `\bar{z}` and Lyapunov inequalities `(2)`: `zBar`, `IsFCSLyapunov`,
  `IsFCSLyapunov.abs_sub_le_two_mul`.
* Nominal asymptotic stability (`main.tex:104`): `IsFCSLyapunov.nominal_geometric_decay`,
  `IsFCSLyapunov.nominal_tendsto_zero`.
* Finite-set control law `(4)`: `fcsControlLaw`, `fcsTrajectory`.
* Repaired stability theorem and proof (`main.tex:115–156`):
  `fcs_mpc_one_step_lyap_bound`, `fcs_mpc_finite_step_bound`,
  `fcs_mpc_ultimate_boundedness`, `fcs_mpc_limsup_of_alpha_eq`,
  `fcs_mpc_limit_bound_of_tendsto`.

## Formalization Notes

In `main.tex` (`arXiv:2407.07281`, lines 85–157), the stability
analysis contains the following statement and proof discrepancies repaired here:
1. **Domain and index typos (`main.tex:103, 108`)**: line 103 writes `\bar{u} : ℝ → U` instead of
   `\bar{u} : ℝ^n → U`, and line 108 writes `1 ≪ i ≤ M` instead of `1 ≤ i ≤ M`.
2. **Swapped bound constant `α₁` vs `α₂` (`main.tex:118, 139–150`)**: converting `-α₃ ‖x_k‖²` into
   a Lyapunov-function bound uses `V(x_k) ≤ α₂ ‖x_k‖²`, yielding `-α₃ ‖x_k‖² ≤ -(α₃/α₂) V(x_k)`
   rather than `-(α₃/α₁) V(x_k)` (which reverses the inequality whenever `α₁ < α₂`). With `α₂` in
   place of `α₁`, the hypothesis `α₃/α₁ < 2` (`main.tex:118`) is unnecessary because nominal
   invariance and `V ≥ 0` on a nonzero state automatically yield `α₃ ≤ α₂` (`0 ≤ 1 - α₃/α₂ < 1`),
   while the general `limsup` bound picks up the condition-number factor `√(α₂ / α₁)` in
   `fcs_mpc_ultimate_boundedness`. The paper's exact formula
   `√(2 L_v α₄ \bar{z} ε / α₃)` is recovered either when `α₁ = α₂`
   (`fcs_mpc_limsup_of_alpha_eq`) or whenever `‖x(k)‖` converges (`Tendsto`) via Cesàro
   telescoping without assuming `α₁ = α₂` (`fcs_mpc_limit_bound_of_tendsto`).
3. **`limsup` vs `lim` and practical boundedness (`main.tex:120, 122, 154`)**: a quantized
   trajectory need not converge to a single limit `lim_{k → ∞} ‖x(k)‖`, and for `ε > 0` the
   origin is ultimately bounded rather than Lyapunov stable.
4. **Lipschitz domain and forward invariance (`main.tex:124, 129–134`)**: `L_v` is the control
   Lipschitz constant of `f(x, ·)` on `U` uniformly over `x ∈ X` rather than a state Lipschitz
   constant; lines 129–133 contain algebraic/norm typos in the triangle-inequality expansion; and
   evaluating the Lyapunov inequalities on `X` at one-step iterates requires positive invariance of
   `X` under both nominal and quantized control (made explicit via
   `isPositiveInvariantSet_sublevel_of_quantized`).
-/

@[expose] public section

namespace Papers.arxiv_2407_07281

open Filter PaperLib
open scoped Topology

/-! ### 1. State-norm bound `zBar` -/

section ZBar

/-- Supremum of Euclidean norms `‖x‖` over a state constraint set `X`, denoted `\bar{z}`. -/
noncomputable def zBar {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup (norm '' X)

/-- Definitional expansion of `zBar`. -/
theorem zBar_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    zBar X = sSup (norm '' X) :=
  rfl

/-- `zBar X` is always nonnegative. -/
theorem zBar_nonneg {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ zBar X := by
  rw [zBar_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x)

/-- On a compact state set `X`, every `x ∈ X` satisfies `‖x‖ ≤ Microgrid.zBar X`. -/
theorem norm_le_zBar {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsCompact X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) : ‖x‖ ≤ zBar X := by
  rw [zBar_def]
  exact le_csSup (hXc.image continuous_norm).bddAbove ⟨x, hx, rfl⟩

end ZBar

/-! ### 2. FCS-MPC Lyapunov structure and nominal convergence -/

section Lyapunov

/-- Discrete-time FCS-MPC Lyapunov assumptions on state constraint set `X`, input constraint set
`U`, nominal feedback policy `uBar`, and positive constants `α₁, α₂, α₃, α₄, Lv`. -/
structure IsFCSLyapunov {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (α₁ α₂ α₃ α₄ Lv : ℝ) : Prop where
  /-- Positivity of the quadratic lower-bound constant `α₁`. -/
  alpha1_pos : 0 < α₁
  /-- Positivity of the quadratic upper-bound constant `α₂`. -/
  alpha2_pos : 0 < α₂
  /-- Positivity of the nominal one-step decay constant `α₃`. -/
  alpha3_pos : 0 < α₃
  /-- Positivity of the Lyapunov quadratic-Lipschitz constant `α₄`. -/
  alpha4_pos : 0 < α₄
  /-- Nonnegativity of the input Lipschitz constant `Lv` of `f`. -/
  Lv_nonneg : 0 ≤ Lv
  /-- Nonemptiness of the state constraint set `X`. -/
  X_nonempty : X.Nonempty
  /-- Compactness of the state constraint set `X`. -/
  X_compact : IsCompact X
  /-- Nonemptiness of the input constraint set `U`. -/
  U_nonempty : U.Nonempty
  /-- Compactness of the input constraint set `U`. -/
  U_compact : IsCompact U
  /-- Origin equilibrium condition `f 0 0 = 0`. -/
  f_zero : f 0 0 = 0
  /-- Admissibility of the nominal feedback control `uBar` on `X`. -/
  uBar_mem : ∀ x ∈ X, uBar x ∈ U
  /-- Quadratic lower bound `α₁ * ‖x‖ ^ 2 ≤ V x` on `X`. -/
  lyap_lower : ∀ x ∈ X, α₁ * ‖x‖ ^ 2 ≤ V x
  /-- Quadratic upper bound `V x ≤ α₂ * ‖x‖ ^ 2` on `X`. -/
  lyap_upper : ∀ x ∈ X, V x ≤ α₂ * ‖x‖ ^ 2
  /-- Nominal one-step Lyapunov decrease `V (f x (uBar x)) - V x ≤ -α₃ * ‖x‖ ^ 2` on `X`. -/
  lyap_decay : ∀ x ∈ X, V (f x (uBar x)) - V x ≤ -α₃ * ‖x‖ ^ 2
  /-- Quadratic-Lipschitz continuity of `V` on `X`. -/
  lyap_lip : ∀ x ∈ X, ∀ y ∈ X, |V x - V y| ≤ α₄ * (‖x‖ + ‖y‖) * ‖x - y‖
  /-- Uniform Lipschitz continuity of `f x ·` on `U` for all `x ∈ X`. -/
  f_lip : ∀ x ∈ X, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖f x u₁ - f x u₂‖ ≤ Lv * ‖u₁ - u₂‖

/-- Whenever `X` contains a nonzero state, the lower quadratic constant does not exceed the upper
quadratic constant: `α₁ ≤ α₂`. -/
theorem IsFCSLyapunov.alpha1_le_alpha2 {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv : ℝ}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    (hne : ∃ x ∈ X, x ≠ 0) : α₁ ≤ α₂ := by
  obtain ⟨x, hx, hx0⟩ := hne
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hle : α₁ * ‖x‖ ^ 2 ≤ α₂ * ‖x‖ ^ 2 := (h.lyap_lower x hx).trans (h.lyap_upper x hx)
  exact le_of_mul_le_mul_right hle hx_pos

/-- Whenever `X` contains a nonzero state and is positively invariant under nominal feedback `uBar`,
the nominal decay constant satisfies `α₃ ≤ α₂`. -/
theorem IsFCSLyapunov.alpha3_le_alpha2 {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv : ℝ}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    (hne : ∃ x ∈ X, x ≠ 0) (hinv : ∀ x ∈ X, f x (uBar x) ∈ X) : α₃ ≤ α₂ := by
  obtain ⟨x, hx, hx0⟩ := hne
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hnext_nonneg : 0 ≤ V (f x (uBar x)) :=
    (mul_nonneg h.alpha1_pos.le (sq_nonneg _)).trans (h.lyap_lower _ (hinv x hx))
  have hdec := h.lyap_decay x hx
  have hup := h.lyap_upper x hx
  have hmul : α₃ * ‖x‖ ^ 2 ≤ α₂ * ‖x‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_right hmul hx_pos

/-- Global Lipschitz bound `|V x - V y| ≤ 2 * α₄ * zBar X * ‖x - y‖` on `X`. -/
theorem IsFCSLyapunov.abs_sub_le_two_mul {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv : ℝ}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hy : y ∈ X) :
    |V x - V y| ≤ 2 * α₄ * zBar X * ‖x - y‖ := by
  have hxz : ‖x‖ ≤ zBar X := norm_le_zBar h.X_compact hx
  have hyz : ‖y‖ ≤ zBar X := norm_le_zBar h.X_compact hy
  have hsum : α₄ * (‖x‖ + ‖y‖) * ‖x - y‖ ≤ 2 * α₄ * zBar X * ‖x - y‖ := by
    have hmul : α₄ * (‖x‖ + ‖y‖) ≤ 2 * α₄ * zBar X := by
      have hle : ‖x‖ + ‖y‖ ≤ 2 * zBar X := by linarith
      calc
        α₄ * (‖x‖ + ‖y‖) ≤ α₄ * (2 * zBar X) := mul_le_mul_of_nonneg_left hle h.alpha4_pos.le
        _ = 2 * α₄ * zBar X := by ring
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  exact (h.lyap_lip x hx y hy).trans hsum

private lemma nominal_rollout_mem {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hinv : ∀ x ∈ X, f x (uBar x) ∈ X)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) (k : ℕ) :
    Dynamics.stateRollout (fun _ x _ ↦ f x (uBar x)) x₀ (fun _ ↦ ()) k ∈ X := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih => simpa [Dynamics.stateRollout_succ] using hinv _ ih

private lemma one_step_nominal_lyap_mul {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv : ℝ}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    V (f x (uBar x)) ≤ (1 - α₃ / α₂) * V x := by
  have hup : V x ≤ α₂ * ‖x‖ ^ 2 := h.lyap_upper x hx
  have hdiv : (α₃ / α₂) * V x ≤ α₃ * ‖x‖ ^ 2 := by
    have h1 : V x / α₂ ≤ ‖x‖ ^ 2 := (div_le_iff₀ h.alpha2_pos).2 (by simpa [mul_comm] using hup)
    calc
      (α₃ / α₂) * V x = α₃ * (V x / α₂) := by ring
      _ ≤ α₃ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h1 h.alpha3_pos.le
  have hdec := h.lyap_decay x hx
  linarith

/-- Geometric Lyapunov decay along nominal closed-loop trajectories under nominal positive
invariance of `X`. -/
theorem IsFCSLyapunov.nominal_geometric_decay {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv : ℝ}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    (hinv : ∀ x ∈ X, f x (uBar x) ∈ X)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) (k : ℕ) :
    V (Dynamics.stateRollout (fun _ x _ ↦ f x (uBar x)) x₀ (fun _ ↦ ()) k) ≤
      (1 - α₃ / α₂) ^ k * V x₀ := by
  by_cases hzero : ∀ x ∈ X, x = 0
  · have hxk0 : Dynamics.stateRollout (fun _ x _ ↦ f x (uBar x)) x₀ (fun _ ↦ ()) k = 0 :=
      hzero _ (nominal_rollout_mem hinv hx₀ k)
    have hx₀0 : x₀ = 0 := hzero x₀ hx₀
    have hV0_le : V 0 ≤ 0 := by simpa using h.lyap_upper 0 (hx₀0 ▸ hx₀)
    have hV0_ge : 0 ≤ V 0 := by simpa using h.lyap_lower 0 (hx₀0 ▸ hx₀)
    have hV0 : V 0 = 0 := le_antisymm hV0_le hV0_ge
    rw [hxk0, hx₀0, hV0, mul_zero]
  · push Not at hzero
    have hle : α₃ ≤ α₂ := h.alpha3_le_alpha2 hzero hinv
    have hr_nonneg : 0 ≤ 1 - α₃ / α₂ := sub_nonneg.mpr ((div_le_one h.alpha2_pos).mpr hle)
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Dynamics.stateRollout_succ]
      have hstep := one_step_nominal_lyap_mul h (nominal_rollout_mem hinv hx₀ k)
      calc
        V (f (Dynamics.stateRollout (fun _ x _ ↦ f x (uBar x)) x₀ (fun _ ↦ ()) k)
            (uBar (Dynamics.stateRollout (fun _ x _ ↦ f x (uBar x)) x₀ (fun _ ↦ ()) k)))
          ≤ (1 - α₃ / α₂) *
              V (Dynamics.stateRollout (fun _ x _ ↦ f x (uBar x)) x₀ (fun _ ↦ ()) k) := hstep
        _ ≤ (1 - α₃ / α₂) * ((1 - α₃ / α₂) ^ k * V x₀) :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
        _ = (1 - α₃ / α₂) ^ (k + 1) * V x₀ := by rw [pow_succ']; ring

/-- Under nominal positive invariance of `X`, every nominal closed-loop trajectory starting in
`X` converges to `0`. -/
theorem IsFCSLyapunov.nominal_tendsto_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv : ℝ}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    (hinv : ∀ x ∈ X, f x (uBar x) ∈ X)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    Tendsto (fun k ↦ Dynamics.stateRollout (fun _ x _ ↦ f x (uBar x)) x₀ (fun _ ↦ ()) k)
      atTop (𝓝 0) := by
  let x : ℕ → EuclideanSpace ℝ (Fin n) :=
    Dynamics.stateRollout (fun _ x _ ↦ f x (uBar x)) x₀ (fun _ ↦ ())
  rw [tendsto_zero_iff_norm_tendsto_zero]
  by_cases hzero : ∀ y ∈ X, y = 0
  · change Tendsto (fun k ↦ ‖x k‖) atTop (𝓝 0)
    have hxnorm : ∀ k, ‖x k‖ = 0 := fun k ↦ by
      rw [hzero (x k) (nominal_rollout_mem hinv hx₀ k), norm_zero]
    simp_rw [hxnorm]
    exact tendsto_const_nhds
  · push Not at hzero
    have hle : α₃ ≤ α₂ := h.alpha3_le_alpha2 hzero hinv
    have hr_nonneg : 0 ≤ 1 - α₃ / α₂ := sub_nonneg.mpr ((div_le_one h.alpha2_pos).mpr hle)
    have hr_lt_one : 1 - α₃ / α₂ < 1 := sub_lt_self 1 (div_pos h.alpha3_pos h.alpha2_pos)
    have hpow : Tendsto (fun k : ℕ ↦ (1 - α₃ / α₂) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
    have hupper_tendsto : Tendsto (fun k : ℕ ↦ Real.sqrt ((1 - α₃ / α₂) ^ k * (V x₀ / α₁)))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ ↦ (1 - α₃ / α₂) ^ k * (V x₀ / α₁)) atTop (𝓝 0) := by
        simpa using hpow.mul_const (V x₀ / α₁)
      simpa using hmul.sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
      (fun k ↦ norm_nonneg (x k)) fun k ↦ ?_
    have hdecay := h.nominal_geometric_decay hinv hx₀ k
    have hlow := h.lyap_lower (x k) (nominal_rollout_mem hinv hx₀ k)
    have hsq : ‖x k‖ ^ 2 ≤ (1 - α₃ / α₂) ^ k * (V x₀ / α₁) := by
      have h1 : α₁ * ‖x k‖ ^ 2 ≤ (1 - α₃ / α₂) ^ k * V x₀ := hlow.trans hdecay
      have h2 : ‖x k‖ ^ 2 ≤ ((1 - α₃ / α₂) ^ k * V x₀) / α₁ := (le_div_iff₀' h.alpha1_pos).2 h1
      simpa [mul_div_assoc] using h2
    calc
      ‖x k‖ = Real.sqrt (‖x k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (x k))).symm
      _ ≤ Real.sqrt ((1 - α₃ / α₂) ^ k * (V x₀ / α₁)) := Real.sqrt_le_sqrt hsq

end Lyapunov

/-! ### 3. Quantized FCS-MPC control law and closed-loop trajectory -/

section Trajectory

/-- Nearest-neighbor finite-control-set feedback law `x ↦ nearestQuantizer Us hUs (uBar x)`. -/
noncomputable def fcsControlLaw {n m : ℕ}
    (Us : Finset (EuclideanSpace ℝ (Fin m))) (hUs : Us.Nonempty)
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
  fun x ↦ nearestQuantizer Us hUs (uBar x)

/-- Definitional expansion of `fcsControlLaw`. -/
theorem fcsControlLaw_def {n m : ℕ}
    (Us : Finset (EuclideanSpace ℝ (Fin m))) (hUs : Us.Nonempty)
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    fcsControlLaw Us hUs uBar = fun x ↦ nearestQuantizer Us hUs (uBar x) :=
  rfl

/-- Pointwise evaluation of `fcsControlLaw`. -/
theorem fcsControlLaw_apply {n m : ℕ}
    (Us : Finset (EuclideanSpace ℝ (Fin m))) (hUs : Us.Nonempty)
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    fcsControlLaw Us hUs uBar x = nearestQuantizer Us hUs (uBar x) :=
  rfl

/-- The quantized control `fcsControlLaw Us hUs uBar x` always belongs to `Us`. -/
theorem fcsControlLaw_mem {n m : ℕ}
    (Us : Finset (EuclideanSpace ℝ (Fin m))) (hUs : Us.Nonempty)
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    fcsControlLaw Us hUs uBar x ∈ Us :=
  nearestQuantizer_mem Us hUs (uBar x)

/-- Under `HasQuantizationError U Us ε`, the quantized control belongs to `U`. -/
theorem fcsControlLaw_mem_set {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Us : Finset (EuclideanSpace ℝ (Fin m))} {ε : ℝ}
    (hUs : Us.Nonempty) (hq : HasQuantizationError U Us ε)
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    fcsControlLaw Us hUs uBar x ∈ U :=
  nearestQuantizer_mem_set hUs hq (uBar x)

/-- Projection error bound `‖fcsControlLaw Us hUs uBar x - uBar x‖ ≤ ε` whenever
`HasQuantizationError U Us ε` and `uBar x ∈ U`. -/
theorem norm_fcsControlLaw_sub_le {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Us : Finset (EuclideanSpace ℝ (Fin m))} {ε : ℝ}
    (hUs : Us.Nonempty) (hq : HasQuantizationError U Us ε)
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : uBar x ∈ U) :
    ‖fcsControlLaw Us hUs uBar x - uBar x‖ ≤ ε :=
  norm_nearestQuantizer_sub_le hUs hq hu

/-- Closed-loop discrete-time trajectory under the quantized FCS-MPC feedback law
`fcsControlLaw`, defined via `Dynamics.stateRollout`. -/
noncomputable def fcsTrajectory {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Us : Finset (EuclideanSpace ℝ (Fin m))) (hUs : Us.Nonempty)
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun _ x _ ↦ f x (fcsControlLaw Us hUs uBar x)) x₀ (fun _ ↦ ())

/-- Definitional characterization of `fcsTrajectory` in terms of
`Dynamics.stateRollout`. -/
theorem fcsTrajectory_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Us : Finset (EuclideanSpace ℝ (Fin m))) (hUs : Us.Nonempty)
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    fcsTrajectory f Us hUs uBar x₀ =
      Dynamics.stateRollout (fun _ x _ ↦ f x (fcsControlLaw Us hUs uBar x)) x₀ (fun _ ↦ ()) :=
  rfl

/-- Initial state of `fcsTrajectory`. -/
@[simp, grind =]
theorem fcsTrajectory_zero {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Us : Finset (EuclideanSpace ℝ (Fin m))) (hUs : Us.Nonempty)
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    fcsTrajectory f Us hUs uBar x₀ 0 = x₀ :=
  rfl

/-- One-step recurrence for `fcsTrajectory`. -/
@[simp, grind =]
theorem fcsTrajectory_succ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Us : Finset (EuclideanSpace ℝ (Fin m))) (hUs : Us.Nonempty)
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fcsTrajectory f Us hUs uBar x₀ (k + 1) =
      f (fcsTrajectory f Us hUs uBar x₀ k)
        (fcsControlLaw Us hUs uBar (fcsTrajectory f Us hUs uBar x₀ k)) :=
  rfl

/-- Positive invariance of `Ω` keeps every state along `fcsTrajectory` inside `Ω`. -/
theorem fcsTrajectory_mem {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Us : Finset (EuclideanSpace ℝ (Fin m))} {hUs : Us.Nonempty}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hinv : Dynamics.IsPositiveInvariantSet (fun x ↦ f x (fcsControlLaw Us hUs uBar x)) X Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (k : ℕ) :
    fcsTrajectory f Us hUs uBar x₀ k ∈ Ω := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih => exact hinv.mapsTo ih

end Trajectory

/-! ### 4. Repaired stability bounds and special cases -/

section StabilityTheorems

/-- Bounded-above guard for the norm sequence of `fcsTrajectory` inside a compact
positively invariant set `X`. -/
theorem bddAbove_norm_fcsTrajectory {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Us : Finset (EuclideanSpace ℝ (Fin m))} {hUs : Us.Nonempty}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X Ω : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsCompact X)
    (hinv : Dynamics.IsPositiveInvariantSet (fun x ↦ f x (fcsControlLaw Us hUs uBar x)) X Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    BddAbove (Set.range fun k ↦ ‖fcsTrajectory f Us hUs uBar x₀ k‖) := by
  refine ⟨zBar X, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact norm_le_zBar hXc (hinv.subset (fcsTrajectory_mem hinv hx₀ k))

/-- `Filter.IsBoundedUnder` guard for `‖fcsTrajectory f Us hUs uBar x₀ ·‖` along `Filter.atTop`. -/
theorem isBoundedUnder_norm_fcsTrajectory {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Us : Finset (EuclideanSpace ℝ (Fin m))} {hUs : Us.Nonempty}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X Ω : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsCompact X)
    (hinv : Dynamics.IsPositiveInvariantSet (fun x ↦ f x (fcsControlLaw Us hUs uBar x)) X Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ‖fcsTrajectory f Us hUs uBar x₀ k‖) :=
  ⟨zBar X, eventually_map.2 (Eventually.of_forall fun k ↦
    norm_le_zBar hXc (hinv.subset (fcsTrajectory_mem hinv hx₀ k)))⟩

/-- `Filter.IsCoboundedUnder` guard for `‖fcsTrajectory f Us hUs uBar x₀ ·‖` along
`Filter.atTop`. -/
theorem isCoboundedUnder_norm_fcsTrajectory {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Us : Finset (EuclideanSpace ℝ (Fin m))) (hUs : Us.Nonempty)
    (uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ ‖fcsTrajectory f Us hUs uBar x₀ k‖) :=
  isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _

/-- One-step quantized Lyapunov difference and affine contraction inequalities. -/
theorem fcs_mpc_one_step_lyap_bound {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv ε : ℝ} {Us : Finset (EuclideanSpace ℝ (Fin m))}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    (hUs : Us.Nonempty) (hq : HasQuantizationError U Us ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    (hxq : f x (fcsControlLaw Us hUs uBar x) ∈ X)
    (hxnom : f x (uBar x) ∈ X) :
    V (f x (fcsControlLaw Us hUs uBar x)) - V x ≤ 2 * ε * Lv * α₄ * zBar X - α₃ * ‖x‖ ^ 2 ∧
      V (f x (fcsControlLaw Us hUs uBar x)) ≤
        (1 - α₃ / α₂) * V x + 2 * ε * Lv * α₄ * zBar X := by
  have hu_q : fcsControlLaw Us hUs uBar x ∈ U := fcsControlLaw_mem_set hUs hq uBar x
  have hu_nom : uBar x ∈ U := h.uBar_mem x hx
  have hlipV : |V (f x (fcsControlLaw Us hUs uBar x)) - V (f x (uBar x))| ≤
      2 * α₄ * zBar X * ‖f x (fcsControlLaw Us hUs uBar x) - f x (uBar x)‖ :=
    h.abs_sub_le_two_mul hxq hxnom
  have hlipf : ‖f x (fcsControlLaw Us hUs uBar x) - f x (uBar x)‖ ≤
      Lv * ‖fcsControlLaw Us hUs uBar x - uBar x‖ :=
    h.f_lip x hx _ hu_q _ hu_nom
  have herr : ‖fcsControlLaw Us hUs uBar x - uBar x‖ ≤ ε :=
    norm_fcsControlLaw_sub_le hUs hq hu_nom
  have h2αz_nonneg : 0 ≤ 2 * α₄ * zBar X := by
    exact mul_nonneg (mul_nonneg (by norm_num) h.alpha4_pos.le) (zBar_nonneg X)
  have hpert : V (f x (fcsControlLaw Us hUs uBar x)) - V (f x (uBar x)) ≤
      2 * ε * Lv * α₄ * zBar X := by
    calc
      V (f x (fcsControlLaw Us hUs uBar x)) - V (f x (uBar x))
        ≤ |V (f x (fcsControlLaw Us hUs uBar x)) - V (f x (uBar x))| := le_abs_self _
      _ ≤ 2 * α₄ * zBar X * ‖f x (fcsControlLaw Us hUs uBar x) - f x (uBar x)‖ := hlipV
      _ ≤ 2 * α₄ * zBar X * (Lv * ‖fcsControlLaw Us hUs uBar x - uBar x‖) :=
          mul_le_mul_of_nonneg_left hlipf h2αz_nonneg
      _ ≤ 2 * α₄ * zBar X * (Lv * ε) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left herr h.Lv_nonneg) h2αz_nonneg
      _ = 2 * ε * Lv * α₄ * zBar X := by ring
  have hdec := h.lyap_decay x hx
  have hone : V (f x (fcsControlLaw Us hUs uBar x)) - V x ≤
      2 * ε * Lv * α₄ * zBar X - α₃ * ‖x‖ ^ 2 := by linarith
  have hup : V x ≤ α₂ * ‖x‖ ^ 2 := h.lyap_upper x hx
  have hdiv : (α₃ / α₂) * V x ≤ α₃ * ‖x‖ ^ 2 := by
    have h1 : V x / α₂ ≤ ‖x‖ ^ 2 := (div_le_iff₀ h.alpha2_pos).2 (by simpa [mul_comm] using hup)
    calc
      (α₃ / α₂) * V x = α₃ * (V x / α₂) := by ring
      _ ≤ α₃ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h1 h.alpha3_pos.le
  have htwo : V (f x (fcsControlLaw Us hUs uBar x)) ≤
      (1 - α₃ / α₂) * V x + 2 * ε * Lv * α₄ * zBar X := by linarith
  exact ⟨hone, htwo⟩

/-- Finite-step Lyapunov bound along `fcsTrajectory` with decay rate `1 - α₃ / α₂` on
a non-degenerate positively invariant set `X`. -/
theorem fcs_mpc_finite_step_bound {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv ε : ℝ} {Us : Finset (EuclideanSpace ℝ (Fin m))}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    (hUs : Us.Nonempty) (hq : HasQuantizationError U Us ε)
    (hinv_q : Dynamics.IsPositiveInvariantSet (fun x ↦ f x (fcsControlLaw Us hUs uBar x)) X X)
    (hinv_nom : ∀ x ∈ X, f x (uBar x) ∈ X)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X)
    (hne : ∃ x ∈ X, x ≠ 0) (k : ℕ) :
    V (fcsTrajectory f Us hUs uBar x₀ k) ≤
      (1 - α₃ / α₂) ^ k * V x₀ +
        (2 * Lv * α₂ * α₄ * zBar X * ε / α₃) * (1 - (1 - α₃ / α₂) ^ k) := by
  have hle : α₃ ≤ α₂ := h.alpha3_le_alpha2 hne hinv_nom
  have hr_nonneg : 0 ≤ 1 - α₃ / α₂ := sub_nonneg.mpr ((div_le_one h.alpha2_pos).mpr hle)
  have hα₂_ne : α₂ ≠ 0 := h.alpha2_pos.ne'
  have hα₃_ne : α₃ ≠ 0 := h.alpha3_pos.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : fcsTrajectory f Us hUs uBar x₀ k ∈ X := fcsTrajectory_mem hinv_q hx₀ k
    have hstep := (fcs_mpc_one_step_lyap_bound h hUs hq hxk (hinv_q.mapsTo hxk)
      (hinv_nom _ hxk)).2
    rw [fcsTrajectory_succ]
    have h1 : V (f (fcsTrajectory f Us hUs uBar x₀ k)
        (fcsControlLaw Us hUs uBar (fcsTrajectory f Us hUs uBar x₀ k))) ≤
        (1 - α₃ / α₂) * ((1 - α₃ / α₂) ^ k * V x₀ +
          (2 * Lv * α₂ * α₄ * zBar X * ε / α₃) * (1 - (1 - α₃ / α₂) ^ k)) +
          2 * ε * Lv * α₄ * zBar X := by
      calc
        V (f (fcsTrajectory f Us hUs uBar x₀ k)
            (fcsControlLaw Us hUs uBar (fcsTrajectory f Us hUs uBar x₀ k)))
          ≤ (1 - α₃ / α₂) * V (fcsTrajectory f Us hUs uBar x₀ k) +
              2 * ε * Lv * α₄ * zBar X := hstep
        _ ≤ (1 - α₃ / α₂) * ((1 - α₃ / α₂) ^ k * V x₀ +
              (2 * Lv * α₂ * α₄ * zBar X * ε / α₃) * (1 - (1 - α₃ / α₂) ^ k)) +
              2 * ε * Lv * α₄ * zBar X :=
            add_le_add (mul_le_mul_of_nonneg_left ih hr_nonneg) le_rfl
    refine h1.trans_eq ?_
    rw [pow_succ']
    field_simp [hα₂_ne, hα₃_ne]
    ring

/-- Repaired asymptotic ultimate-boundedness theorem for quantized FCS-MPC, valid uniformly over
both `X ⊆ {0}` and non-degenerate `X` with condition-number factor `√(α₂ / α₁)`. -/
theorem fcs_mpc_ultimate_boundedness {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv ε : ℝ} {Us : Finset (EuclideanSpace ℝ (Fin m))}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    (hUs : Us.Nonempty) (hq : HasQuantizationError U Us ε)
    (hinv_q : Dynamics.IsPositiveInvariantSet (fun x ↦ f x (fcsControlLaw Us hUs uBar x)) X X)
    (hinv_nom : ∀ x ∈ X, f x (uBar x) ∈ X)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    limsup (fun k ↦ ‖fcsTrajectory f Us hUs uBar x₀ k‖) atTop ≤
      Real.sqrt (2 * Lv * α₂ * α₄ * zBar X * ε / (α₁ * α₃)) := by
  by_cases hzero : ∀ x ∈ X, x = 0
  · have hnorm : ∀ k, ‖fcsTrajectory f Us hUs uBar x₀ k‖ = 0 := fun k ↦ by
      rw [hzero _ (fcsTrajectory_mem hinv_q hx₀ k), norm_zero]
    simp_rw [hnorm, limsup_const]
    exact Real.sqrt_nonneg _
  · push Not at hzero
    have hle : α₃ ≤ α₂ := h.alpha3_le_alpha2 hzero hinv_nom
    have hr_nonneg : 0 ≤ 1 - α₃ / α₂ := sub_nonneg.mpr ((div_le_one h.alpha2_pos).mpr hle)
    have hr_lt_one : 1 - α₃ / α₂ < 1 := sub_lt_self 1 (div_pos h.alpha3_pos h.alpha2_pos)
    let C : ℝ := 2 * Lv * α₂ * α₄ * zBar X * ε / α₃
    let u : ℕ → ℝ := fun k ↦ (1 - α₃ / α₂) ^ k * V x₀ + C * (1 - (1 - α₃ / α₂) ^ k)
    let v : ℕ → ℝ := fun k ↦ Real.sqrt (u k / α₁)
    have hpow : Tendsto (fun k : ℕ ↦ (1 - α₃ / α₂) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
    have hu_lim : Tendsto u atTop (𝓝 C) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 - α₃ / α₂) ^ k * V x₀) atTop (𝓝 0) := by
        simpa using hpow.mul_const (V x₀)
      have h2 : Tendsto (fun k : ℕ ↦ C * (1 - (1 - α₃ / α₂) ^ k)) atTop (𝓝 C) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hpow).const_mul C
      simpa [u] using h1.add h2
    have hv_lim : Tendsto v atTop (𝓝 (Real.sqrt (C / α₁))) := (hu_lim.div_const α₁).sqrt
    have hnorm_le : ∀ k, ‖fcsTrajectory f Us hUs uBar x₀ k‖ ≤ v k := fun k ↦ by
      have hxk : fcsTrajectory f Us hUs uBar x₀ k ∈ X := fcsTrajectory_mem hinv_q hx₀ k
      have hlow : α₁ * ‖fcsTrajectory f Us hUs uBar x₀ k‖ ^ 2 ≤
          V (fcsTrajectory f Us hUs uBar x₀ k) := h.lyap_lower _ hxk
      have hfin := fcs_mpc_finite_step_bound h hUs hq hinv_q hinv_nom hx₀ hzero k
      have hsq : ‖fcsTrajectory f Us hUs uBar x₀ k‖ ^ 2 ≤ u k / α₁ :=
        (le_div_iff₀' h.alpha1_pos).2 (hlow.trans hfin)
      calc
        ‖fcsTrajectory f Us hUs uBar x₀ k‖
          = Real.sqrt (‖fcsTrajectory f Us hUs uBar x₀ k‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ v k := Real.sqrt_le_sqrt hsq
    have hsup_le : limsup (fun k ↦ ‖fcsTrajectory f Us hUs uBar x₀ k‖) atTop ≤ limsup v atTop :=
      limsup_le_limsup (Eventually.of_forall hnorm_le)
        (isCoboundedUnder_norm_fcsTrajectory f Us hUs uBar x₀) hv_lim.isBoundedUnder_le
    rw [hv_lim.limsup_eq] at hsup_le
    refine hsup_le.trans_eq ?_
    congr 1
    dsimp only [C]
    rw [div_div, mul_comm α₃ α₁]

/-- When `α₁ = α₂`, `fcs_mpc_ultimate_boundedness` recovers the exact asymptotic radius
`√(2 * Lv * α₄ * zBar X * ε / α₃)`. -/
theorem fcs_mpc_limsup_of_alpha_eq {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv ε : ℝ} {Us : Finset (EuclideanSpace ℝ (Fin m))}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    (hα : α₁ = α₂)
    (hUs : Us.Nonempty) (hq : HasQuantizationError U Us ε)
    (hinv_q : Dynamics.IsPositiveInvariantSet (fun x ↦ f x (fcsControlLaw Us hUs uBar x)) X X)
    (hinv_nom : ∀ x ∈ X, f x (uBar x) ∈ X)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X) :
    limsup (fun k ↦ ‖fcsTrajectory f Us hUs uBar x₀ k‖) atTop ≤
      Real.sqrt (2 * Lv * α₄ * zBar X * ε / α₃) := by
  have hbound := fcs_mpc_ultimate_boundedness h hUs hq hinv_q hinv_nom hx₀
  have heq : 2 * Lv * α₂ * α₄ * zBar X * ε / (α₁ * α₃) =
      2 * Lv * α₄ * zBar X * ε / α₃ := by
    rw [hα]
    have hα₂_ne : α₂ ≠ 0 := h.alpha2_pos.ne'
    have hα₃_ne : α₃ ≠ 0 := h.alpha3_pos.ne'
    field_simp [hα₂_ne, hα₃_ne]
  simpa [heq] using hbound

/-- Whenever the state norm sequence converges to `L`, Cesàro telescoping of the one-step
Lyapunov inequality yields `L ≤ √(2 * Lv * α₄ * zBar X * ε / α₃)` without assuming `α₁ = α₂`. -/
theorem fcs_mpc_limit_bound_of_tendsto {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv ε : ℝ} {Us : Finset (EuclideanSpace ℝ (Fin m))}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    (hUs : Us.Nonempty) (hq : HasQuantizationError U Us ε)
    (hinv_q : Dynamics.IsPositiveInvariantSet (fun x ↦ f x (fcsControlLaw Us hUs uBar x)) X X)
    (hinv_nom : ∀ x ∈ X, f x (uBar x) ∈ X)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ X)
    {L : ℝ} (hL : Tendsto (fun k ↦ ‖fcsTrajectory f Us hUs uBar x₀ k‖) atTop (𝓝 L)) :
    L ≤ Real.sqrt (2 * Lv * α₄ * zBar X * ε / α₃) := by
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fcsTrajectory f Us hUs uBar x₀
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto hL (Eventually.of_forall fun k ↦ norm_nonneg (x k))
  have hstep : ∀ k, α₃ * ‖x k‖ ^ 2 ≤ V (x k) - V (x (k + 1)) + 2 * ε * Lv * α₄ * zBar X := by
    intro k
    have hxk : x k ∈ X := fcsTrajectory_mem hinv_q hx₀ k
    have hone := (fcs_mpc_one_step_lyap_bound h hUs hq hxk (hinv_q.mapsTo hxk)
      (hinv_nom _ hxk)).1
    change V (x (k + 1)) - V (x k) ≤ 2 * ε * Lv * α₄ * zBar X - α₃ * ‖x k‖ ^ 2 at hone
    linarith
  have hsum_bound : ∀ N : ℕ, 1 ≤ N →
      α₃ * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖x k‖ ^ 2) ≤
        (N : ℝ)⁻¹ * V x₀ + 2 * ε * Lv * α₄ * zBar X := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsum_le : ∑ k ∈ Finset.range N, (α₃ * ‖x k‖ ^ 2) ≤
        ∑ k ∈ Finset.range N, (V (x k) - V (x (k + 1)) + 2 * ε * Lv * α₄ * zBar X) :=
      Finset.sum_le_sum fun k _ ↦ hstep k
    have htele : ∑ k ∈ Finset.range N, (V (x k) - V (x (k + 1))) = V (x 0) - V (x N) :=
      Finset.sum_range_sub' (fun k ↦ V (x k)) N
    have hVN_nonneg : 0 ≤ V (x N) :=
      (mul_nonneg h.alpha1_pos.le (sq_nonneg _)).trans
        (h.lyap_lower _ (fcsTrajectory_mem hinv_q hx₀ N))
    have hsum_rew : α₃ * ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 ≤
        V x₀ + (N : ℝ) * (2 * ε * Lv * α₄ * zBar X) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, htele, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hsum_le
      have hsum_le' : α₃ * ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 ≤
          V (x 0) - V (x N) + (N : ℝ) * (2 * ε * Lv * α₄ * zBar X) := hsum_le
      have hx0_eq : x 0 = x₀ := rfl
      rw [hx0_eq] at hsum_le'
      linarith
    have hinv_nonneg : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
    calc
      α₃ * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖x k‖ ^ 2)
        = (N : ℝ)⁻¹ * (α₃ * ∑ k ∈ Finset.range N, ‖x k‖ ^ 2) := by ring
      _ ≤ (N : ℝ)⁻¹ * (V x₀ + (N : ℝ) * (2 * ε * Lv * α₄ * zBar X)) :=
          mul_le_mul_of_nonneg_left hsum_rew hinv_nonneg
      _ = (N : ℝ)⁻¹ * V x₀ + 2 * ε * Lv * α₄ * zBar X := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hces : Tendsto (fun N : ℕ ↦ α₃ * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖x k‖ ^ 2))
      atTop (𝓝 (α₃ * L ^ 2)) :=
    (hL.pow 2).cesaro.const_mul α₃
  have hrhs : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * V x₀ + 2 * ε * Lv * α₄ * zBar X)
      atTop (𝓝 (2 * ε * Lv * α₄ * zBar X)) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * V x₀) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (V x₀)
    simpa using h0.add tendsto_const_nhds
  have hlim_le : α₃ * L ^ 2 ≤ 2 * ε * Lv * α₄ * zBar X :=
    le_of_tendsto_of_tendsto hces hrhs (eventually_atTop.2 ⟨1, hsum_bound⟩)
  have hsq_le : L ^ 2 ≤ 2 * Lv * α₄ * zBar X * ε / α₃ := by
    have hdiv : L ^ 2 ≤ (2 * ε * Lv * α₄ * zBar X) / α₃ :=
      (le_div_iff₀' h.alpha3_pos).2 hlim_le
    refine hdiv.trans_eq ?_
    ring
  calc
    L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL_nonneg).symm
    _ ≤ Real.sqrt (2 * Lv * α₄ * zBar X * ε / α₃) := Real.sqrt_le_sqrt hsq_le

/-- Sufficient sublevel condition for positive invariance of `X = {x | V x ≤ R}` under the
quantized FCS-MPC feedback law `fcsControlLaw` with quantization error `ε`. -/
theorem isPositiveInvariantSet_sublevel_of_quantized {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {uBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α₁ α₂ α₃ α₄ Lv ε R : ℝ} {Us : Finset (EuclideanSpace ℝ (Fin m))}
    (h : IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv)
    (hX : X = {x | V x ≤ R})
    (hUs : Us.Nonempty) (hq : HasQuantizationError U Us ε)
    (hne : ∃ x ∈ X, x ≠ 0)
    (hV_lip : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (zBar X + Lv * ε),
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (zBar X + Lv * ε),
      |V y - V z| ≤ α₄ * (‖y‖ + ‖z‖) * ‖y - z‖)
    (hsub : α₄ * (2 * zBar X + Lv * ε) * (Lv * ε) ≤ (α₃ / α₂) * R) :
    Dynamics.IsPositiveInvariantSet (fun x ↦ f x (fcsControlLaw Us hUs uBar x)) X X := by
  have hinv_nom : ∀ x ∈ X, f x (uBar x) ∈ X := by
    intro x hx
    have hxR : V x ≤ R := by simpa [hX] using hx
    have hdec := h.lyap_decay x hx
    have hneg : -α₃ * ‖x‖ ^ 2 ≤ 0 := by nlinarith [h.alpha3_pos, sq_nonneg ‖x‖]
    have hVR : V (f x (uBar x)) ≤ R := by linarith
    simpa [hX] using hVR
  have hle : α₃ ≤ α₂ := h.alpha3_le_alpha2 hne hinv_nom
  have hr_nonneg : 0 ≤ 1 - α₃ / α₂ := sub_nonneg.mpr ((div_le_one h.alpha2_pos).mpr hle)
  refine Dynamics.isPositiveInvariantSet_iff.mpr ⟨Set.Subset.rfl, fun x hx ↦ ?_⟩
  have hxR : V x ≤ R := by simpa [hX] using hx
  let y₁ := f x (fcsControlLaw Us hUs uBar x)
  let y₂ := f x (uBar x)
  have hy₂_mem : y₂ ∈ X := hinv_nom x hx
  have hy₂_norm : ‖y₂‖ ≤ zBar X := norm_le_zBar h.X_compact hy₂_mem
  have hLvε_nonneg : 0 ≤ Lv * ε := mul_nonneg h.Lv_nonneg hq.nonneg
  have hy₂_ball : y₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (zBar X + Lv * ε) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hdiff : ‖y₁ - y₂‖ ≤ Lv * ε := by
    have h1 := h.f_lip x hx _ (fcsControlLaw_mem_set hUs hq uBar x) _ (h.uBar_mem x hx)
    have h2 := norm_fcsControlLaw_sub_le hUs hq (h.uBar_mem x hx)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 h.Lv_nonneg)
  have hy₁_norm : ‖y₁‖ ≤ zBar X + Lv * ε := by
    have htri : ‖y₁‖ ≤ ‖y₁ - y₂‖ + ‖y₂‖ := by
      simpa [sub_add_cancel] using norm_add_le (y₁ - y₂) y₂
    linarith
  have hy₁_ball : y₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (zBar X + Lv * ε) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hy₁_norm
  have hlipV := hV_lip y₁ hy₁_ball y₂ hy₂_ball
  have hpert : V y₁ - V y₂ ≤ α₄ * (2 * zBar X + Lv * ε) * (Lv * ε) := by
    have h1 : α₄ * (‖y₁‖ + ‖y₂‖) * ‖y₁ - y₂‖ ≤ α₄ * (2 * zBar X + Lv * ε) * (Lv * ε) := by
      have ha : α₄ * (‖y₁‖ + ‖y₂‖) ≤ α₄ * (2 * zBar X + Lv * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) h.alpha4_pos.le
      exact mul_le_mul ha hdiff (norm_nonneg _)
        (mul_nonneg h.alpha4_pos.le (by linarith [zBar_nonneg X]))
    exact (le_abs_self _).trans (hlipV.trans h1)
  have hnom : V y₂ ≤ (1 - α₃ / α₂) * V x := one_step_nominal_lyap_mul h hx
  have hnomR : V y₂ ≤ (1 - α₃ / α₂) * R := hnom.trans (mul_le_mul_of_nonneg_left hxR hr_nonneg)
  have hVR : V y₁ ≤ R := by linarith
  have hy₁_mem : y₁ ∈ {y | V y ≤ R} := hVR
  rwa [← hX] at hy₁_mem

private lemma sq_norm_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma exists_grid_dist_le_half {t : ℝ} (ht : |t| ≤ 1) :
    ∃ c ∈ ({(-1 / 2 : ℝ), 0, 1 / 2} : Finset ℝ), |t - c| ≤ 1 / 2 := by
  rw [abs_le] at ht
  by_cases h1 : t < -1 / 2
  · refine ⟨-1 / 2, by simp, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  · by_cases h2 : 1 / 2 < t
    · refine ⟨1 / 2, by simp, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    · refine ⟨0, by simp, ?_⟩
      rw [abs_le]
      constructor <;> linarith

/-- Concrete non-degenerate `2`-dimensional linear-quadratic witness (`f(x, u) = (1/2) • x + u`,
`V(x) = ‖x‖ ^ 2`, `uBar(x) = -(1/4) • x`) jointly satisfying `IsFCSLyapunov`,
`HasQuantizationError`, `Dynamics.IsPositiveInvariantSet`, and
`fcs_mpc_ultimate_boundedness` with a strictly smaller asymptotic radius than `zBar X`. -/
theorem exists_linear_quadratic_fcs_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ (1 / 2 : ℝ) • x + u
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let uBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -(1 / 4 : ℝ) • x
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2)))
      (U : Set (EuclideanSpace ℝ (Fin 2)))
      (Us : Finset (EuclideanSpace ℝ (Fin 2)))
      (hUs : Us.Nonempty)
      (α₁ α₂ α₃ α₄ Lv ε : ℝ),
      0 < ε ∧
      (∃ x ∈ X, x ≠ 0) ∧
      2 ≤ Us.card ∧
      IsFCSLyapunov f V X U uBar α₁ α₂ α₃ α₄ Lv ∧
      HasQuantizationError U Us ε ∧
      Dynamics.IsPositiveInvariantSet (fun x ↦ f x (fcsControlLaw Us hUs uBar x)) X X ∧
      (∀ x ∈ X, f x (uBar x) ∈ X) ∧
      (∀ x₀ ∈ X,
        limsup (fun k ↦ ‖fcsTrajectory f Us hUs uBar x₀ k‖) atTop ≤
          Real.sqrt (2 * Lv * α₂ * α₄ * zBar X * ε / (α₁ * α₃))) ∧
      Real.sqrt (2 * Lv * α₂ * α₄ * zBar X * ε / (α₁ * α₃)) < zBar X := by
  classical
  intro f V uBar
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let grid : Finset ℝ := {-1 / 2, 0, 1 / 2}
  let Us : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (grid ×ˢ grid).image fun p : ℝ × ℝ ↦ !₂[p.1, p.2]
  have h00_mem : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ Us :=
    Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨by simp [grid], by simp [grid]⟩, rfl⟩
  have hUs : Us.Nonempty := ⟨!₂[(0 : ℝ), 0], h00_mem⟩
  have h10_mem : (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ Us :=
    Finset.mem_image.mpr
      ⟨(1 / 2, 0), Finset.mem_product.mpr ⟨by simp [grid], by simp [grid]⟩, rfl⟩
  have hcard : 2 ≤ Us.card := by
    have hne_vec : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[(1 / 2 : ℝ), 0] := by
      intro heq
      have h0 := congr_fun (congrArg WithLp.ofLp heq) 0
      norm_num at h0
    have hsub :
        ({!₂[(0 : ℝ), 0], !₂[(1 / 2 : ℝ), 0]} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ Us := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h00_mem
      · rw [Finset.mem_singleton.mp hy]
        exact h10_mem
    have h2 : ({!₂[(0 : ℝ), 0], !₂[(1 / 2 : ℝ), 0]} : Finset (EuclideanSpace ℝ (Fin 2))).card = 2 :=
      Finset.card_pair hne_vec
    calc
      2 = ({!₂[(0 : ℝ), 0], !₂[(1 / 2 : ℝ), 0]} : Finset (EuclideanSpace ℝ (Fin 2))).card :=
        h2.symm
      _ ≤ Us.card := Finset.card_le_card hsub
  have hx_ne : ∃ x ∈ X, x ≠ 0 := by
    refine ⟨!₂[(2 : ℝ), 0], ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
        rw [sq_norm_fin_two]
        norm_num
      nlinarith [norm_nonneg (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
    · intro heq
      have h0 := congr_fun (congrArg WithLp.ofLp heq) 0
      norm_num at h0
  have hX_eq : X = {x | V x ≤ 4} := by
    ext x
    simp only [X, V, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · intro hx
      nlinarith [norm_nonneg x]
    · intro hx
      nlinarith [norm_nonneg x]
  have hzBar : zBar X = 2 := by
    refine le_antisymm ?_ ?_
    · rw [zBar_def]
      refine csSup_le (Set.Nonempty.image _ ⟨0, Metric.mem_closedBall_self (by norm_num)⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      simpa [X, Metric.mem_closedBall, dist_zero_right] using hx
    · have hnorm2 : ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
        have hsq : ‖(!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
          rw [sq_norm_fin_two]
          norm_num
        nlinarith [norm_nonneg (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
      have hmem2 : (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ X := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm2]
      simpa [hnorm2] using norm_le_zBar (isCompact_closedBall 0 2) hmem2
  have hV_lip_all : ∀ y z : EuclideanSpace ℝ (Fin 2),
      |V y - V z| ≤ 1 * (‖y‖ + ‖z‖) * ‖y - z‖ := by
    intro y z
    have heq : V y - V z = (‖y‖ + ‖z‖) * (‖y‖ - ‖z‖) := by
      dsimp only [V]
      ring
    rw [heq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg z)), one_mul]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le y z)
      (add_nonneg (norm_nonneg y) (norm_nonneg z))
  have hlyap : IsFCSLyapunov f V X U uBar 1 1 (15 / 16) 1 1 :=
    { alpha1_pos := by norm_num
      alpha2_pos := by norm_num
      alpha3_pos := by norm_num
      alpha4_pos := by norm_num
      Lv_nonneg := by norm_num
      X_nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      X_compact := isCompact_closedBall 0 2
      U_nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      U_compact := isCompact_closedBall 0 1
      f_zero := by simp [f]
      uBar_mem := fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        dsimp only [uBar]
        rw [norm_smul, Real.norm_eq_abs]
        norm_num
        linarith
      lyap_lower := fun x _ ↦ by simp [V]
      lyap_upper := fun x _ ↦ by simp [V]
      lyap_decay := fun x _ ↦ by
        have hfx : f x (uBar x) = (1 / 4 : ℝ) • x := by
          dsimp only [f, uBar]
          rw [← add_smul]
          norm_num
        dsimp only [V]
        rw [hfx, norm_smul, Real.norm_of_nonneg (by norm_num)]
        nlinarith [sq_nonneg ‖x‖]
      lyap_lip := fun x _ y _ ↦ hV_lip_all x y
      f_lip := fun x _ u₁ _ u₂ _ ↦ by
        have hsub : f x u₁ - f x u₂ = u₁ - u₂ := by
          dsimp only [f]
          abel
        rw [hsub, one_mul] }
  have hquant : HasQuantizationError U Us (3 / 4) := by
    refine hasQuantizationError_iff.mpr ⟨hUs, ?_, ?_⟩
    · intro ui hui
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hui) with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      have ha_le : a ^ 2 ≤ 1 / 4 := by
        simp only [grid, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> norm_num
      have hb_le : b ^ 2 ≤ 1 / 4 := by
        simp only [grid, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl <;> norm_num
      have hsq : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 1 := by
        rw [sq_norm_fin_two]
        have h0 : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl
        have h1 : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl
        rw [h0, h1]
        linarith
      rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg (!₂[a, b] : EuclideanSpace ℝ (Fin 2))]
    · intro u hu
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      have hu0 : |u 0| ≤ 1 := (PiLp.norm_apply_le u 0).trans hu
      have hu1 : |u 1| ≤ 1 := (PiLp.norm_apply_le u 1).trans hu
      obtain ⟨a, ha, hda⟩ := exists_grid_dist_le_half hu0
      obtain ⟨b, hb, hdb⟩ := exists_grid_dist_le_half hu1
      refine ⟨!₂[a, b], Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, ?_⟩
      have hsq : ‖u - (!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (3 / 4) ^ 2 := by
        rw [sq_norm_fin_two]
        have h0 : (u - (!₂[a, b] : EuclideanSpace ℝ (Fin 2))) 0 = u 0 - a := rfl
        have h1 : (u - (!₂[a, b] : EuclideanSpace ℝ (Fin 2))) 1 = u 1 - b := rfl
        rw [h0, h1]
        have hda2 : (u 0 - a) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [abs_le.mp hda]
        have hdb2 : (u 1 - b) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [abs_le.mp hdb]
        linarith
      nlinarith [norm_nonneg (u - (!₂[a, b] : EuclideanSpace ℝ (Fin 2)))]
  have hinv_q : Dynamics.IsPositiveInvariantSet (fun x ↦ f x (fcsControlLaw Us hUs uBar x)) X X :=
    isPositiveInvariantSet_sublevel_of_quantized hlyap hX_eq hUs hquant hx_ne
      (fun y _ z _ ↦ hV_lip_all y z) (by rw [hzBar]; norm_num)
  have hinv_nom : ∀ x ∈ X, f x (uBar x) ∈ X := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have hfx : f x (uBar x) = (1 / 4 : ℝ) • x := by
      dsimp only [f, uBar]
      rw [← add_smul]
      norm_num
    rw [hfx, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hult : ∀ x₀ ∈ X,
      limsup (fun k ↦ ‖fcsTrajectory f Us hUs uBar x₀ k‖) atTop ≤
        Real.sqrt (2 * 1 * 1 * 1 * zBar X * (3 / 4) / (1 * (15 / 16))) :=
    fun x₀ hx₀ ↦ fcs_mpc_ultimate_boundedness hlyap hUs hquant hinv_q hinv_nom hx₀
  have hstrict : Real.sqrt (2 * 1 * 1 * 1 * zBar X * (3 / 4) / (1 * (15 / 16))) < zBar X := by
    rw [hzBar]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨X, U, Us, hUs, 1, 1, 15 / 16, 1, 1, 3 / 4, by norm_num, hx_ne, hcard,
    hlyap, hquant, hinv_q, hinv_nom, hult, hstrict⟩

end StabilityTheorems

end Papers.arxiv_2407_07281
