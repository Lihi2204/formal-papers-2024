module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oday Hazaimah, "Polytropic Dynamical Systems with Time Singularity", arXiv:2405.08736 (v1),
https://arxiv.org/abs/2405.08736 (DOI: 10.34198/ejms.14324). Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md (modules under Papers/arxiv_2405_08736/). -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Lane–Emden Euler Discretization and Convergence Analysis

Formalization of Section 3.2 and Section 4 of Oday Hazaimah,
*Polytropic Dynamical Systems with Time Singularity* (`arXiv:2405.08736`):

- **Singular drift ODE and variable-step forward Euler scheme (§3.2–§4)**:
  the endpoint-singular second-order equation
  `x''(t) = (-a(t, x(t)) / (1 - t)) * x'(t) + g(t, x(t)) = â(t, x(t), x'(t))` on `[0, 1)`,
  the adaptive variable-step mesh `t_{n+1} = t_n + ĥ * (1 - t_{n+1})` (`t_0 = 0`, closed form
  `1 - t_n = (1 + ĥ)^{-n}`), and the forward Euler iterates `(y_n, y'_n)` (`Eq. (9)`).
- **Fundamental discrete inequalities (Lemmas 4.1–4.2)**:
  `Papers.arxiv_2405_08736.rpow_one_add_le_exp` (`0 ≤ (1 + x) ^ m ≤ exp (m * x)` for `x ≥ -1`,
  `m > 0`), `Papers.arxiv_2405_08736.discrete_gronwall_geometric` (sharp repaired Lemma 4.2 for
  `M₁ > 0`), and explicit counterexamples (`mainlemma_counterexample_neg_M1`,
  `Papers.arxiv_2405_08736.mainlemma_counterexample_zero_M2`) showing why the published range
  `M₁ ≥ -1` fails for `M₁ < 0` (and divides by zero at `M₁ = 0`).
- **Local truncation error and difference estimates (§4)**:
  exact local truncation definitions (`Papers.arxiv_2405_08736.localTruncVel`,
  `Papers.arxiv_2405_08736.localTruncPos`), Lipschitz-type increment bound
  (`Papers.arxiv_2405_08736.abs_drift_sub_le`), and `O(ĥ²)` local truncation bounds for
  `L_n^{(1)}` and `L_n^{(2)}` (`Papers.arxiv_2405_08736.abs_localTruncVel_le`,
  `Papers.arxiv_2405_08736.abs_localTruncPos_le`) derived from genuine 2D partial derivatives
  `a₁ = ∂_t a`, `a₂ = ∂_x a`, `g₁ = ∂_t g`, `g₂ = ∂_x g`.
- **Global uniform convergence theorem (Theorem 4.3, `\label{mainthm}`)**:
  `Papers.arxiv_2405_08736.eulerSingular_uniform_convergence`, proving that under the Section 4
  `C¹([0, 1) × ℝ)` partial-derivative, Lipschitz, and boundedness hypotheses `(17a)`–`(17d)` and
  `|x'(t)| ≤ A₁`, for every `δ ∈ (0, 1)` there exist constants `C > 0` and `h₀ > 0` (explicitly
  expressed in terms of the ODE bounds and `δ`) such that for all `0 < ĥ ≤ h₀` and all `n : ℕ`
  with `t_n < 1 - δ`, the global pointwise error satisfies
  `‖(x(t_n) - y_n, x'(t_n) - y'_n)‖ ≤ C * ĥ` and
  `‖(x(t_n) - y_n, x'(t_n) - y'_n)‖ ^ 2 ≤ C ^ 2 * ĥ ^ 2`, together with concrete analytical
  witnesses on both nonlinear time- and state-dependent
  (`Papers.arxiv_2405_08736.eulerSingular_witness_nonlinear`) and closed-form quadratic
  (`Papers.arxiv_2405_08736.eulerSingular_witness_quad`) singular Lane–Emden equations.

## Main declarations

- `Papers.arxiv_2405_08736.singularDrift`, `Papers.arxiv_2405_08736.singularDrift_def`:
  `â(t, x, v) = (-a(t, x) / (1 - t)) * v + g(t, x)`.
- `Papers.arxiv_2405_08736.variableMesh`, `Papers.arxiv_2405_08736.variableMesh_def`,
  `Papers.arxiv_2405_08736.variableMesh_zero`, `Papers.arxiv_2405_08736.variableMesh_succ`,
  `Papers.arxiv_2405_08736.variableMesh_succ_implicit`,
  `Papers.arxiv_2405_08736.one_sub_variableMesh`, `Papers.arxiv_2405_08736.variableStep`,
  `Papers.arxiv_2405_08736.variableStep_def`,
  `Papers.arxiv_2405_08736.variableStep_div_one_sub_succ`:
  adaptive mesh `t_n = 1 - (1 + ĥ)^{-n}` and step size `h_{n+1} = ĥ (1 - t_{n+1})`.
- `Papers.arxiv_2405_08736.forwardEulerPair`, `Papers.arxiv_2405_08736.forwardEulerPair_zero`,
  `Papers.arxiv_2405_08736.forwardEulerPair_succ`:
  forward Euler iterates `(y_n, y'_n)` on the adaptive mesh.
- `Papers.arxiv_2405_08736.rpow_one_add_le_exp`: Lemma 4.1 (`\label{binomialexponential}`).
- `Papers.arxiv_2405_08736.discrete_gronwall_geometric`: Lemma 4.2 (`\label{mainlemma}`, repaired
  for `M₁ > 0`; see `README.md`).
- `Papers.arxiv_2405_08736.mainlemma_counterexample_neg_M1`,
  `Papers.arxiv_2405_08736.mainlemma_counterexample_zero_M2`:
  counterexamples for Lemma 4.2 when `-1 ≤ M₁ < 0`.
- `Papers.arxiv_2405_08736.abs_drift_sub_le`: difference estimate Eq. `\eqref{differencea^}`.
- `Papers.arxiv_2405_08736.localTruncVel`, `Papers.arxiv_2405_08736.localTruncVel_def`,
  `Papers.arxiv_2405_08736.localTruncPos`, `Papers.arxiv_2405_08736.localTruncPos_def`,
  `Papers.arxiv_2405_08736.abs_localTruncVel_le`,
  `Papers.arxiv_2405_08736.abs_localTruncPos_le`: local truncation errors and `O(ĥ²)` bounds.
- `Papers.arxiv_2405_08736.eulerSingular_uniform_convergence`: Theorem 4.3 (`\label{mainthm}`).
- `Papers.arxiv_2405_08736.eulerSingular_witness_nonlinear`: nonlinear time- and state-dependent
  witness with `a(t, y) = 1 + t * sin y`, `g(t, y) = -2 * t * sin y`, `x(t) = (1 - t) ^ 2`, and
  all nine constants `C₀..C₅, A₁, T₁, T₂` strictly positive.
- `Papers.arxiv_2405_08736.eulerSingular_witness_quad`: closed-form witness with `a(t, x) = 2`,
  `g(t, x) = 0`, `x(t) = (1 - (1 - t) ^ 3) / 3`.

## Source correspondence

- `Polytropic_Dynamical_Systems_with_Time_Singularity.tex`:
  - Eq. `\eqref{Lane}`: `Papers.arxiv_2405_08736.singularDrift`.
  - Eq. `\eqref{stepsize}`: `Papers.arxiv_2405_08736.variableMesh`,
    `Papers.arxiv_2405_08736.variableMesh_succ_implicit`, `Papers.arxiv_2405_08736.variableStep`.
  - Eq. `\eqref{numerical value y}`: `Papers.arxiv_2405_08736.forwardEulerPair`.
  - Eq. `\eqref{differencea^}`: `Papers.arxiv_2405_08736.abs_drift_sub_le`.
  - Lemma 4.1 (`\label{binomialexponential}`): `Papers.arxiv_2405_08736.rpow_one_add_le_exp`.
  - Lemma 4.2 (`\label{mainlemma}` / `\label{4.1}`):
    `Papers.arxiv_2405_08736.discrete_gronwall_geometric` (with counterexamples
    `Papers.arxiv_2405_08736.mainlemma_counterexample_neg_M1`,
    `Papers.arxiv_2405_08736.mainlemma_counterexample_zero_M2`).
  - Theorem 4.3 (`\label{mainthm}`): `Papers.arxiv_2405_08736.eulerSingular_uniform_convergence`.
-/

@[expose] public section

open Filter MeasureTheory Set intervalIntegral
open scoped Real Topology

namespace Papers.arxiv_2405_08736

/-! ### 1. Singular Drift, Adaptive Mesh, and Forward Euler Scheme -/

/-- The right-hand side `â(t, x, v) = (-a(t, x) / (1 - t)) * v + g(t, x)` of the singular
Lane–Emden-type ODE `x''(t) = â(t, x(t), x'(t))` on `[0, 1)`. -/
noncomputable def singularDrift (a g : ℝ → ℝ → ℝ) (t x v : ℝ) : ℝ :=
  (-a t x / (1 - t)) * v + g t x

/-- Unfolded formula for `Papers.arxiv_2405_08736.singularDrift`. -/
theorem singularDrift_def (a g : ℝ → ℝ → ℝ) (t x v : ℝ) :
    singularDrift a g t x v = (-a t x / (1 - t)) * v + g t x := rfl

/-- Adaptive variable-step mesh nodes `t_n` defined by `t_0 = 0` and
`t_{n+1} = t_n + ĥ * (1 - t_{n+1})`, with closed form `t_n = 1 - (1 + ĥ)⁻ⁿ`. -/
noncomputable def variableMesh (hHat : ℝ) (n : ℕ) : ℝ :=
  1 - (1 + hHat)⁻¹ ^ n

/-- Unfolded formula for `Papers.arxiv_2405_08736.variableMesh`. -/
theorem variableMesh_def (hHat : ℝ) (n : ℕ) :
    variableMesh hHat n = 1 - (1 + hHat)⁻¹ ^ n := rfl

@[simp, grind =]
theorem variableMesh_zero (hHat : ℝ) : variableMesh hHat 0 = 0 := by
  simp [variableMesh_def]

/-- Distance from the singular endpoint `t = 1`: `1 - t_n = (1 + ĥ)⁻ⁿ`. -/
@[simp, grind =]
theorem one_sub_variableMesh (hHat : ℝ) (n : ℕ) :
    1 - variableMesh hHat n = (1 + hHat)⁻¹ ^ n := by
  rw [variableMesh_def]; ring

/-- Closed-form forward recurrence `t_{n+1} = (t_n + ĥ) / (1 + ĥ)` for `ĥ > 0`. -/
theorem variableMesh_succ {hHat : ℝ} (hh : 0 < hHat) (n : ℕ) :
    variableMesh hHat (n + 1) = (variableMesh hHat n + hHat) / (1 + hHat) := by
  have h1 : 1 + hHat ≠ 0 := by linarith
  rw [variableMesh_def, variableMesh_def, pow_succ]
  field_simp [h1]
  ring

/-- Implicit variable-step recurrence `t_{n+1} = t_n + ĥ * (1 - t_{n+1})`. -/
theorem variableMesh_succ_implicit {hHat : ℝ} (hh : 0 < hHat) (n : ℕ) :
    variableMesh hHat (n + 1) = variableMesh hHat n + hHat * (1 - variableMesh hHat (n + 1)) := by
  have h1 : 1 + hHat ≠ 0 := by linarith
  rw [variableMesh_succ hh]
  field_simp [h1]
  ring

/-- Every adaptive mesh node satisfies `0 ≤ t_n < 1` when `ĥ > 0`. -/
theorem variableMesh_mem_Ico {hHat : ℝ} (hh : 0 < hHat) (n : ℕ) :
    variableMesh hHat n ∈ Ico (0 : ℝ) 1 := by
  rw [variableMesh_def]
  have h1 : 0 < 1 + hHat := by linarith
  have hinv_pos : 0 < (1 + hHat)⁻¹ := inv_pos.mpr h1
  have hinv_le : (1 + hHat)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨sub_nonneg.mpr (pow_le_one₀ hinv_pos.le hinv_le), sub_lt_self 1 (pow_pos hinv_pos n)⟩

/-- Variable step size `h_{n+1} = t_{n+1} - t_n`. -/
noncomputable def variableStep (hHat : ℝ) (n : ℕ) : ℝ :=
  variableMesh hHat (n + 1) - variableMesh hHat n

/-- Unfolded formula for `Papers.arxiv_2405_08736.variableStep`. -/
theorem variableStep_def (hHat : ℝ) (n : ℕ) :
    variableStep hHat n = variableMesh hHat (n + 1) - variableMesh hHat n := rfl

/-- Exact step-size formula `h_{n+1} = ĥ * (1 - t_{n+1})`. -/
theorem variableStep_eq_mul_one_sub {hHat : ℝ} (hh : 0 < hHat) (n : ℕ) :
    variableStep hHat n = hHat * (1 - variableMesh hHat (n + 1)) := by
  have h := variableMesh_succ_implicit hh n
  rw [variableStep_def]; linarith

/-- Ratio identity `h_{n+1} / (1 - t_{n+1}) = ĥ` for `ĥ > 0`. -/
theorem variableStep_div_one_sub_succ {hHat : ℝ} (hh : 0 < hHat) (n : ℕ) :
    variableStep hHat n / (1 - variableMesh hHat (n + 1)) = hHat := by
  have hpos : 0 < 1 - variableMesh hHat (n + 1) :=
    sub_pos.mpr (variableMesh_mem_Ico hh (n + 1)).2
  rw [variableStep_eq_mul_one_sub hh, mul_div_cancel_right₀ hHat hpos.ne']

/-- Ratio bound `h_{n+1} / (1 - t_n) = ĥ / (1 + ĥ) ≤ ĥ` for `ĥ > 0`. -/
theorem variableStep_div_one_sub_le {hHat : ℝ} (hh : 0 < hHat) (n : ℕ) :
    variableStep hHat n / (1 - variableMesh hHat n) ≤ hHat := by
  have h1 : 0 < 1 + hHat := by linarith
  have hpow : 0 < (1 + hHat)⁻¹ ^ n := pow_pos (inv_pos.mpr h1) n
  rw [variableStep_eq_mul_one_sub hh, one_sub_variableMesh, one_sub_variableMesh, pow_succ,
    mul_div_assoc, show (1 + hHat)⁻¹ ^ n * (1 + hHat)⁻¹ / (1 + hHat)⁻¹ ^ n = (1 + hHat)⁻¹ by
      field_simp [hpow.ne']]
  exact mul_le_of_le_one_right hh.le (inv_le_one_of_one_le₀ (by linarith))

/-- Step size bounds `0 < h_{n+1} ≤ ĥ` for `ĥ > 0`. -/
theorem variableStep_pos_and_le {hHat : ℝ} (hh : 0 < hHat) (n : ℕ) :
    0 < variableStep hHat n ∧ variableStep hHat n ≤ hHat := by
  have hmem := variableMesh_mem_Ico hh (n + 1)
  rw [variableStep_eq_mul_one_sub hh]
  exact ⟨mul_pos hh (sub_pos.mpr hmem.2),
    mul_le_of_le_one_right hh.le (by linarith [hmem.1])⟩

/-- Strict monotonicity of the adaptive mesh `t_n < t_{n+1}` for `ĥ > 0`. -/
theorem variableMesh_lt_succ {hHat : ℝ} (hh : 0 < hHat) (n : ℕ) :
    variableMesh hHat n < variableMesh hHat (n + 1) := by
  linarith [(variableStep_pos_and_le hh n).1, variableStep_def hHat n]

/-- Forward Euler iterates `(y_n, y'_n)` for the singular second-order system on the adaptive mesh
with initial state `(y₀, v₀)`. -/
noncomputable def forwardEulerPair (a g : ℝ → ℝ → ℝ) (hHat y₀ v₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (y₀, v₀)
  | n + 1 =>
    let p := forwardEulerPair a g hHat y₀ v₀ n
    let h := variableStep hHat n
    (p.1 + p.2 * h, p.2 + singularDrift a g (variableMesh hHat n) p.1 p.2 * h)

@[simp, grind =]
theorem forwardEulerPair_zero (a g : ℝ → ℝ → ℝ) (hHat y₀ v₀ : ℝ) :
    forwardEulerPair a g hHat y₀ v₀ 0 = (y₀, v₀) := rfl

@[simp, grind =]
theorem forwardEulerPair_succ (a g : ℝ → ℝ → ℝ) (hHat y₀ v₀ : ℝ) (n : ℕ) :
    forwardEulerPair a g hHat y₀ v₀ (n + 1) =
      ((forwardEulerPair a g hHat y₀ v₀ n).1 +
          (forwardEulerPair a g hHat y₀ v₀ n).2 * variableStep hHat n,
       (forwardEulerPair a g hHat y₀ v₀ n).2 +
          singularDrift a g (variableMesh hHat n)
            (forwardEulerPair a g hHat y₀ v₀ n).1
            (forwardEulerPair a g hHat y₀ v₀ n).2 * variableStep hHat n) := rfl

/-! ### 2. Fundamental Discrete Inequalities -/

/-- Exponential upper bound for real powers: for every `x ≥ -1` and `m > 0`,
`0 ≤ (1 + x) ^ m ≤ exp (m * x)`. -/
theorem rpow_one_add_le_exp {x m : ℝ} (hx : -1 ≤ x) (hm : 0 < m) :
    0 ≤ (1 + x) ^ m ∧ (1 + x) ^ m ≤ Real.exp (m * x) := by
  have h1x : 0 ≤ 1 + x := by linarith
  refine ⟨Real.rpow_nonneg h1x m, ?_⟩
  have hle : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc (1 + x) ^ m ≤ (Real.exp x) ^ m := Real.rpow_le_rpow h1x hle hm.le
    _ = Real.exp (x * m) := (Real.exp_mul x m).symm
    _ = Real.exp (m * x) := by ring_nf

/-- Discrete geometric Grönwall inequality for positive growth rate `M₁ > 0`:
if `M₁ > 0`, `M₂ ≥ 0`, `a 0 ≥ 0`, and `a (n + 1) ≤ (1 + M₁) * a n + M₂` for all `n < N`, then
`a (n + 1) ≤ exp ((N + 1) * M₁) * (M₂ / M₁ + a 0) - M₂ / M₁` for every `n < N`. -/
theorem discrete_gronwall_geometric {M₁ M₂ : ℝ} {N : ℕ} {a : ℕ → ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂) (ha₀ : 0 ≤ a 0)
    (hstep : ∀ n < N, a (n + 1) ≤ (1 + M₁) * a n + M₂) :
    ∀ n < N, a (n + 1) ≤ Real.exp (((N + 1 : ℕ) : ℝ) * M₁) * (M₂ / M₁ + a 0) - M₂ / M₁ := by
  have h1M₁ : 0 ≤ 1 + M₁ := by linarith
  have hpow_step : ∀ k ≤ N,
      a k ≤ (1 + M₁) ^ k * (M₂ / M₁ + a 0) - M₂ / M₁ := by
    intro k hk
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, add_sub_cancel_left, le_refl]
    | succ k ih =>
      have hk_lt : k < N := hk
      have hprev := ih (Nat.le_of_succ_le hk)
      calc a (k + 1) ≤ (1 + M₁) * a k + M₂ := hstep k hk_lt
        _ ≤ (1 + M₁) * ((1 + M₁) ^ k * (M₂ / M₁ + a 0) - M₂ / M₁) + M₂ :=
            add_le_add_left (mul_le_mul_of_nonneg_left hprev h1M₁) M₂
        _ = (1 + M₁) ^ (k + 1) * (M₂ / M₁ + a 0) - M₂ / M₁ := by
            rw [pow_succ']
            field_simp [hM₁.ne']
            ring
  intro n hn
  have hn1_le : n + 1 ≤ N := hn
  have h1 := hpow_step (n + 1) hn1_le
  have hpos_coeff : 0 ≤ M₂ / M₁ + a 0 := add_nonneg (div_nonneg hM₂ hM₁.le) ha₀
  have hpow_le : (1 + M₁) ^ (n + 1) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * M₁) := by
    have h := (rpow_one_add_le_exp (x := M₁) (m := ((n + 1 : ℕ) : ℝ)) (by linarith)
      (by positivity)).2
    rwa [Real.rpow_natCast] at h
  have hexp_le : Real.exp (((n + 1 : ℕ) : ℝ) * M₁) ≤ Real.exp (((N + 1 : ℕ) : ℝ) * M₁) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by omega)) hM₁.le)
  calc a (n + 1)
      ≤ (1 + M₁) ^ (n + 1) * (M₂ / M₁ + a 0) - M₂ / M₁ := h1
    _ ≤ Real.exp (((N + 1 : ℕ) : ℝ) * M₁) * (M₂ / M₁ + a 0) - M₂ / M₁ :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right (hpow_le.trans hexp_le) hpos_coeff) _

/-- Counterexample showing that the discrete geometric Grönwall bound fails at `M₁ = -1`:
for `M₁ = -1`, `M₂ = 1`, `N = 1`, and `a = fun n ↦ if n = 0 then 0 else 1`, all conditions
`-1 ≤ M₁`, `0 ≤ M₂`, `0 ≤ a 0`, and `a (n + 1) ≤ (1 + M₁) a n + M₂` hold, whereas
`exp ((N + 1) * M₁) * (M₂ / M₁ + a 0) - M₂ / M₁ = 1 - exp (-2) < 1 = a 1`. -/
theorem mainlemma_counterexample_neg_M1 :
    ∃ (M₁ M₂ : ℝ) (N : ℕ) (a : ℕ → ℝ),
      -1 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ a 0 ∧
      (∀ n < N, a (n + 1) ≤ (1 + M₁) * a n + M₂) ∧
      ¬ (∀ n < N,
          a (n + 1) ≤ Real.exp (((N + 1 : ℕ) : ℝ) * M₁) * (M₂ / M₁ + a 0) - M₂ / M₁) := by
  refine ⟨-1, 1, 1, fun n ↦ if n = 0 then 0 else 1, le_rfl, zero_le_one, by simp,
    fun n hn ↦ ?_, fun h ↦ ?_⟩
  · have hn0 : n = 0 := by omega
    subst hn0; simp
  · have h0 := h 0 (by norm_num)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.cast_add, Nat.cast_one, div_neg, div_one, add_zero, sub_neg_eq_add] at h0
    have hexp : 0 < Real.exp ((1 + 1 : ℝ) * -1) := Real.exp_pos _
    linarith

/-- Counterexample showing that the discrete geometric Grönwall bound fails for `M₁ ∈ (-1, 0)`
even when `M₂ = 0`: for `M₁ = -1 / 2`, `M₂ = 0`, `N = 1`, `a = fun n ↦ (1 / 2) ^ n`, we have
`a 1 = 1 / 2` while `exp (2 * (-1 / 2)) * 1 = exp (-1) < 1 / 2`. -/
theorem mainlemma_counterexample_zero_M2 :
    ∃ (M₁ M₂ : ℝ) (N : ℕ) (a : ℕ → ℝ),
      -1 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ a 0 ∧
      (∀ n < N, a (n + 1) ≤ (1 + M₁) * a n + M₂) ∧
      ¬ (∀ n < N,
          a (n + 1) ≤ Real.exp (((N + 1 : ℕ) : ℝ) * M₁) * (M₂ / M₁ + a 0) - M₂ / M₁) := by
  refine ⟨-1 / 2, 0, 1, fun n ↦ (1 / 2 : ℝ) ^ n, by norm_num, le_rfl, by simp,
    fun n hn ↦ ?_, fun h ↦ ?_⟩
  · have hn0 : n = 0 := by omega
    subst hn0; norm_num
  · have h0 := h 0 (by norm_num)
    simp only [pow_one, pow_zero, zero_div, zero_add, mul_one, sub_zero,
      Nat.cast_add, Nat.cast_one] at h0
    have hmul : (1 + 1 : ℝ) * (-1 / 2) = -1 := by ring
    rw [hmul, Real.exp_neg] at h0
    have he : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [one_div]; exact inv_strictAnti₀ zero_lt_two he
    linarith

/-! ### 3. Difference Estimate and Local Truncation Error Bounds -/

/-- Increment bound for `singularDrift`: under `|a(t, x)| ≤ C₀`, `|x'| ≤ A₁`, and Lipschitz bounds
`|a(t, y) - a(t, x)| ≤ T₁ |y - x|`, `|g(t, x) - g(t, y)| ≤ T₂ |x - y|` for `t < 1`, we have
`|â(t, x, x') - â(t, y, y')| ≤ (C₀ |x' - y'| + A₁ T₁ |x - y| + T₁ |x - y| |x' - y'|) / (1 - t)
  + T₂ |x - y|`. -/
theorem abs_drift_sub_le {a g : ℝ → ℝ → ℝ} {t x x' y y' C₀ A₁ T₁ T₂ : ℝ}
    (ht : t < 1) (ha_bdd : |a t x| ≤ C₀) (hx'_bdd : |x'| ≤ A₁)
    (ha_lip : |a t y - a t x| ≤ T₁ * |y - x|) (hg_lip : |g t x - g t y| ≤ T₂ * |x - y|) :
    |singularDrift a g t x x' - singularDrift a g t y y'| ≤
      C₀ * |x' - y'| / (1 - t) + A₁ * T₁ * |x - y| / (1 - t) +
        T₁ * |x - y| * |x' - y'| / (1 - t) + T₂ * |x - y| := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have hdecomp : singularDrift a g t x x' - singularDrift a g t y y' =
      (a t y * y' - a t x * x') / (1 - t) + (g t x - g t y) := by
    rw [singularDrift_def, singularDrift_def]; field_simp [h1t.ne']; ring
  have hprod : a t y * y' - a t x * x' =
      a t x * (y' - x') + x' * (a t y - a t x) + (a t y - a t x) * (y' - x') := by ring
  have hprod_le : |a t y * y' - a t x * x'| ≤
      C₀ * |x' - y'| + A₁ * T₁ * |x - y| + T₁ * |x - y| * |x' - y'| := by
    rw [hprod]
    have htri1 :=
      abs_add_le (a t x * (y' - x') + x' * (a t y - a t x)) ((a t y - a t x) * (y' - x'))
    have htri2 := abs_add_le (a t x * (y' - x')) (x' * (a t y - a t x))
    rw [abs_mul] at htri1
    rw [abs_mul, abs_mul] at htri2
    have h1 : |a t x| * |y' - x'| ≤ C₀ * |x' - y'| := by
      rw [abs_sub_comm y' x']; exact mul_le_mul_of_nonneg_right ha_bdd (abs_nonneg _)
    have h2 : |x'| * |a t y - a t x| ≤ A₁ * T₁ * |x - y| := by
      rw [mul_assoc, abs_sub_comm x y]
      exact mul_le_mul hx'_bdd ha_lip (abs_nonneg _) ((abs_nonneg _).trans hx'_bdd)
    have h3 : |a t y - a t x| * |y' - x'| ≤ T₁ * |x - y| * |x' - y'| := by
      rw [abs_sub_comm x y, abs_sub_comm x' y']
      exact mul_le_mul_of_nonneg_right ha_lip (abs_nonneg _)
    linarith
  rw [hdecomp]
  have htri := abs_add_le ((a t y * y' - a t x * x') / (1 - t)) (g t x - g t y)
  rw [abs_div, abs_of_pos h1t] at htri
  have hdiv : |a t y * y' - a t x * x'| / (1 - t) ≤
      (C₀ * |x' - y'| + A₁ * T₁ * |x - y| + T₁ * |x - y| * |x' - y'|) / (1 - t) :=
    div_le_div_of_nonneg_right hprod_le h1t.le
  rw [add_div, add_div] at hdiv
  linarith

/-- Exact local truncation error in position over `[t₀, t₁]`:
`L_n^{(2)} = x(t₁) - x(t₀) - x'(t₀) * (t₁ - t₀)`. -/
noncomputable def localTruncPos (x x' : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  x t₁ - x t₀ - x' t₀ * (t₁ - t₀)

/-- Unfolded formula for `Papers.arxiv_2405_08736.localTruncPos`. -/
theorem localTruncPos_def (x x' : ℝ → ℝ) (t₀ t₁ : ℝ) :
    localTruncPos x x' t₀ t₁ = x t₁ - x t₀ - x' t₀ * (t₁ - t₀) := rfl

/-- Exact local truncation error in velocity over `[t₀, t₁]`:
`L_n^{(1)} = x'(t₁) - x'(t₀) - â(t₀, x(t₀), x'(t₀)) * (t₁ - t₀)`. -/
noncomputable def localTruncVel (a g : ℝ → ℝ → ℝ) (x x' : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  x' t₁ - x' t₀ - singularDrift a g t₀ (x t₀) (x' t₀) * (t₁ - t₀)

/-- Unfolded formula for `Papers.arxiv_2405_08736.localTruncVel`. -/
theorem localTruncVel_def (a g : ℝ → ℝ → ℝ) (x x' : ℝ → ℝ) (t₀ t₁ : ℝ) :
    localTruncVel a g x x' t₀ t₁ =
      x' t₁ - x' t₀ - singularDrift a g t₀ (x t₀) (x' t₀) * (t₁ - t₀) := rfl

/-- `O((t₁ - t₀)² / (1 - t₁))` upper bound for the position local truncation error `L_n^{(2)}`
on `[t₀, t₁] ⊂ [0, 1)`. -/
theorem abs_localTruncPos_le {a g : ℝ → ℝ → ℝ} {x x' : ℝ → ℝ}
    {t₀ t₁ C₀ C₃ A₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < 1)
    (hx_d : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt x (x' s) (Icc t₀ t₁) s)
    (hx'_d : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt x' (singularDrift a g s (x s) (x' s)) (Icc t₀ t₁) s)
    (ha_bdd : ∀ s ∈ Icc t₀ t₁, |a s (x s)| ≤ C₀)
    (hg_bdd : ∀ s ∈ Icc t₀ t₁, |g s (x s)| ≤ C₃)
    (hx'_bdd : ∀ s ∈ Icc t₀ t₁, |x' s| ≤ A₁) :
    |localTruncPos x x' t₀ t₁| ≤
      ((C₀ * A₁ + C₃) / 2) * (t₁ - t₀) ^ 2 / (1 - t₁) := by
  have h1t₁ : 0 < 1 - t₁ := sub_pos.mpr ht₁
  have hA₁_nn : 0 ≤ A₁ := (abs_nonneg _).trans (hx'_bdd t₀ ⟨le_rfl, ht₀₁⟩)
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (ha_bdd t₀ ⟨le_rfl, ht₀₁⟩)
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hg_bdd t₀ ⟨le_rfl, ht₀₁⟩)
  have hbound_drift : ∀ s ∈ Icc t₀ t₁,
      |singularDrift a g s (x s) (x' s)| ≤ (C₀ * A₁ + C₃) / (1 - t₁) := fun s hs ↦ by
    have h1s : 0 < 1 - s := by linarith [hs.2, ht₁]
    have h1s_ge : 1 - t₁ ≤ 1 - s := by linarith [hs.2]
    have h1s_le1 : 1 - t₁ ≤ 1 := by linarith [ht₀, ht₀₁]
    rw [singularDrift_def]
    have htri := abs_add_le ((-a s (x s) / (1 - s)) * x' s) (g s (x s))
    rw [abs_mul, abs_div, abs_neg, abs_of_pos h1s] at htri
    have hterm1 : |a s (x s)| / (1 - s) * |x' s| ≤ C₀ * A₁ / (1 - t₁) := by
      have hnum : |a s (x s)| * |x' s| ≤ C₀ * A₁ :=
        mul_le_mul (ha_bdd s hs) (hx'_bdd s hs) (abs_nonneg _) hC₀_nn
      calc |a s (x s)| / (1 - s) * |x' s| = |a s (x s)| * |x' s| / (1 - s) := by ring
        _ ≤ C₀ * A₁ / (1 - s) := div_le_div_of_nonneg_right hnum h1s.le
        _ ≤ C₀ * A₁ / (1 - t₁) := div_le_div_of_nonneg_left (mul_nonneg hC₀_nn hA₁_nn) h1t₁ h1s_ge
    have hterm2 : |g s (x s)| ≤ C₃ / (1 - t₁) :=
      (hg_bdd s hs).trans (le_div_iff₀ h1t₁ |>.mpr (mul_le_of_le_one_right hC₃_nn h1s_le1))
    rw [add_div]; linarith
  have hx'_cont : ContinuousOn x' (Icc t₀ t₁) := fun s hs ↦ (hx'_d s hs).continuousWithinAt
  have hftc1 : x t₁ - x t₀ = ∫ s in t₀..t₁, x' s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀₁
      (fun s hs ↦ (hx_d s hs).continuousWithinAt)
      (fun s hs ↦ (hx_d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (hx'_cont.intervalIntegrable_of_Icc ht₀₁)
    exact h.symm
  have hsub_int : localTruncPos x x' t₀ t₁ = ∫ s in t₀..t₁, (x' s - x' t₀) := by
    rw [localTruncPos, hftc1, intervalIntegral.integral_sub
      (hx'_cont.intervalIntegrable_of_Icc ht₀₁) continuousOn_const.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hsub_int]
  have hbound_x' : ∀ s ∈ Ioc t₀ t₁, ‖x' s - x' t₀‖ ≤ ((C₀ * A₁ + C₃) / (1 - t₁)) * (s - t₀) := by
    intro s hs
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := x')
      (f' := fun u ↦ singularDrift a g u (x u) (x' u)) (C := (C₀ * A₁ + C₃) / (1 - t₁))
      hx'_d (fun u hu ↦ by simpa [Real.norm_eq_abs] using hbound_drift u hu)
      (convex_Icc t₀ t₁) ⟨le_rfl, ht₀₁⟩ ⟨hs.1.le, hs.2⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1.le)] using hmv
  have hlin_ii : IntervalIntegrable (fun s ↦ ((C₀ * A₁ + C₃) / (1 - t₁)) * (s - t₀))
      volume t₀ t₁ :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable t₀ t₁
  have hle := intervalIntegral.norm_integral_le_of_norm_le ht₀₁ (Eventually.of_forall hbound_x')
    hlin_ii
  have hint_lin : ∫ s in t₀..t₁, ((C₀ * A₁ + C₃) / (1 - t₁)) * (s - t₀) =
      ((C₀ * A₁ + C₃) / 2) * (t₁ - t₀) ^ 2 / (1 - t₁) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t₁)
      (f := fun s : ℝ ↦ ((C₀ * A₁ + C₃) / (1 - t₁)) * (s - t₀) ^ 2 / 2)
      (f' := fun s : ℝ ↦ ((C₀ * A₁ + C₃) / (1 - t₁)) * (s - t₀))
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ r - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
        exact ((((hasDerivAt_pow 2 (s - t₀)).comp s h1).const_mul
          ((C₀ * A₁ + C₃) / (1 - t₁))).div_const 2).congr_deriv (by ring))
      hlin_ii
    rw [hftc]; ring
  simpa [Real.norm_eq_abs, hint_lin] using hle

/-- Two-variable chain rule along a trajectory `u ↦ (u, x u)` on `s ⊆ ℝ` from partial derivatives
`f₁ = ∂_t F`, `f₂ = ∂_y F` with `f₂` continuous on `s ×ˢ univ`. -/
private lemma hasDerivWithinAt_comp_of_partials {F f₁ f₂ : ℝ → ℝ → ℝ} {x x' : ℝ → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hx_d : HasDerivWithinAt x (x' t) s t)
    (hF_t : HasDerivWithinAt (fun u ↦ F u (x t)) (f₁ t (x t)) s t)
    (hF_y : ∀ᶠ u in 𝓝[s] t, ∀ y, HasDerivAt (F u) (f₂ u y) y)
    (hf₂_cont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ f₂ p.1 p.2) (s ×ˢ univ) (t, x t)) :
    HasDerivWithinAt (fun u ↦ F u (x u)) (f₁ t (x t) + f₂ t (x t) * x' t) s t := by
  have h1 : HasDerivWithinAt (fun u ↦ F u (x t) + f₂ t (x t) * (x u - x t))
      (f₁ t (x t) + f₂ t (x t) * x' t) s t :=
    hF_t.add ((hx_d.sub_const (x t)).const_mul (f₂ t (x t)))
  rw [hasDerivWithinAt_iff_isLittleO] at h1 ⊢
  have hdiff : (fun u ↦ F u (x u) - F t (x t) - (u - t) • (f₁ t (x t) + f₂ t (x t) * x' t)) =
      (fun u ↦ (F u (x t) + f₂ t (x t) * (x u - x t)) - (F t (x t) + f₂ t (x t) * (x t - x t)) -
        (u - t) • (f₁ t (x t) + f₂ t (x t) * x' t)) +
      (fun u ↦ F u (x u) - F u (x t) - f₂ t (x t) * (x u - x t)) := by
    ext u; simp [smul_eq_mul]; ring
  rw [hdiff]
  refine h1.add ?_
  have hsmall : Asymptotics.IsLittleO (𝓝[s] t)
      (fun u ↦ F u (x u) - F u (x t) - f₂ t (x t) * (x u - x t))
      (fun u ↦ x u - x t) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont_at : ContinuousWithinAt (fun p : ℝ × ℝ ↦ f₂ p.1 p.2 - f₂ t (x t))
        (s ×ˢ univ) (t, x t) := hf₂_cont.sub continuousWithinAt_const
    have hball_mem : Metric.ball (0 : ℝ) c ∈ 𝓝 (f₂ t (x t) - f₂ t (x t)) := by
      rw [sub_self]; exact Metric.ball_mem_nhds 0 hc
    have hpre := hcont_at.preimage_mem_nhdsWithin hball_mem
    rw [Metric.mem_nhdsWithin_iff] at hpre
    obtain ⟨δ, hδ, hsub⟩ := hpre
    have hx_ev : ∀ᶠ u in 𝓝[s] t, dist (x u) (x t) < δ :=
      hx_d.continuousWithinAt (Metric.ball_mem_nhds (x t) hδ)
    have hu_ev : ∀ᶠ u in 𝓝[s] t, dist u t < δ :=
      continuousWithinAt_id (Metric.ball_mem_nhds t hδ)
    have hs_ev : ∀ᶠ u in 𝓝[s] t, u ∈ s := self_mem_nhdsWithin
    filter_upwards [hF_y, hx_ev, hu_ev, hs_ev] with u hu_d hxu hut hus
    let g : ℝ → ℝ := fun y ↦ F u y - f₂ t (x t) * y
    let g' : ℝ → ℝ := fun y ↦ f₂ u y - f₂ t (x t)
    have hg_d : ∀ y ∈ Icc (min (x u) (x t)) (max (x u) (x t)),
        HasDerivWithinAt g (g' y) (Icc (min (x u) (x t)) (max (x u) (x t))) y := fun y _ ↦
      ((hu_d y).sub
        (((hasDerivAt_id y).const_mul (f₂ t (x t))).congr_deriv (mul_one _))).hasDerivWithinAt
    have hg_b : ∀ y ∈ Icc (min (x u) (x t)) (max (x u) (x t)), ‖g' y‖ ≤ c := fun y hy ↦ by
      have hydist : dist y (x t) < δ := by
        rw [Real.dist_eq] at hxu ⊢
        have habs := abs_lt.mp hxu
        rcases le_total (x u) (x t) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hy
          exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        · rw [min_eq_right hle, max_eq_left hle] at hy
          exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hmem : (u, y) ∈ Metric.ball (t, x t) δ ∩ (s ×ˢ univ) := by
        refine ⟨?_, hus, trivial⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hut, hydist⟩
      have hin := hsub hmem
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hin
      exact hin.le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_d hg_b
      (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    have heq : g (x u) - g (x t) = F u (x u) - F u (x t) - f₂ t (x t) * (x u - x t) := by
      dsimp [g]; ring
    rwa [heq] at hmv
  exact hsmall.trans_isBigO hx_d.hasFDerivWithinAt.isBigO_sub

/-- Exact derivative of the composite drift `s ↦ â(s, x(s), x'(s))` along a `C²` solution
of `x''(s) = â(s, x(s), x'(s))`, decomposed into the three chain-rule terms. -/
private lemma hasDerivWithinAt_singularDrift_comp {a g a₁ a₂ g₁ g₂ : ℝ → ℝ → ℝ}
    {x x' : ℝ → ℝ} {t₀ t₁ : ℝ} (ht₁ : t₁ < 1)
    (hx'_d : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt x' (singularDrift a g s (x s) (x' s)) (Icc t₀ t₁) s)
    (ha_chain : ∀ s ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun u ↦ a u (x u)) (a₁ s (x s) + a₂ s (x s) * x' s) (Icc t₀ t₁) s)
    (hg_chain : ∀ s ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun u ↦ g u (x u)) (g₁ s (x s) + g₂ s (x s) * x' s) (Icc t₀ t₁) s)
    {s : ℝ} (hs : s ∈ Icc t₀ t₁) :
    HasDerivWithinAt (fun u ↦ singularDrift a g u (x u) (x' u))
      ((-a₁ s (x s) * x' s / (1 - s) - a s (x s) * x' s / (1 - s) ^ 2 + g₁ s (x s)) +
        (-a₂ s (x s) / (1 - s) * (x' s) ^ 2 + g₂ s (x s) * x' s) +
        ((a s (x s)) ^ 2 / (1 - s) ^ 2 * x' s - a s (x s) * g s (x s) / (1 - s)))
      (Icc t₀ t₁) s := by
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr (hs.2.trans_lt ht₁)).ne'
  have hden : HasDerivWithinAt (fun u : ℝ ↦ 1 - u) (-1) (Icc t₀ t₁) s :=
    ((hasDerivAt_id s).const_sub (1 : ℝ)).hasDerivWithinAt
  have hquot : HasDerivWithinAt (fun u ↦ -a u (x u) / (1 - u))
      ((-(a₁ s (x s) + a₂ s (x s) * x' s) * (1 - s) - (-a s (x s)) * (-1)) / (1 - s) ^ 2)
      (Icc t₀ t₁) s :=
    (ha_chain s hs).neg.div hden h1s
  have hterm1 := hquot.mul (hx'_d s hs)
  have hsum := hterm1.add (hg_chain s hs)
  refine hsum.congr_deriv ?_
  rw [singularDrift_def]
  field_simp [h1s]
  ring

/-- `O((t₁ - t₀)² / (1 - t₁)²)` upper bound for the velocity local truncation error `L_n^{(1)}` on
`[t₀, t₁] ⊂ [0, 1)` under partial-derivative regularity `a₁ = ∂_t a`, `a₂ = ∂_x a`,
`g₁ = ∂_t g`, `g₂ = ∂_x g`. -/
theorem abs_localTruncVel_le {a g a₁ a₂ g₁ g₂ : ℝ → ℝ → ℝ}
    {x x' : ℝ → ℝ} {t₀ t₁ C₀ C₁ C₂ C₃ C₄ C₅ A₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < 1)
    (hx_d : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt x (x' s) (Icc t₀ t₁) s)
    (hx'_d : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt x' (singularDrift a g s (x s) (x' s)) (Icc t₀ t₁) s)
    (ha_t : ∀ s ∈ Icc t₀ t₁, ∀ y, HasDerivWithinAt (fun u ↦ a u y) (a₁ s y) (Icc t₀ t₁) s)
    (ha_x : ∀ s ∈ Icc t₀ t₁, ∀ y, HasDerivAt (a s) (a₂ s y) y)
    (ha₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ a₂ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hg_t : ∀ s ∈ Icc t₀ t₁, ∀ y, HasDerivWithinAt (fun u ↦ g u y) (g₁ s y) (Icc t₀ t₁) s)
    (hg_x : ∀ s ∈ Icc t₀ t₁, ∀ y, HasDerivAt (g s) (g₂ s y) y)
    (hg₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g₂ p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (ha_bdd : ∀ s ∈ Icc t₀ t₁, |a s (x s)| ≤ C₀)
    (ha₁_bdd : ∀ s ∈ Icc t₀ t₁, |a₁ s (x s)| ≤ C₁)
    (ha₂_bdd : ∀ s ∈ Icc t₀ t₁, |a₂ s (x s)| ≤ C₂)
    (hg_bdd : ∀ s ∈ Icc t₀ t₁, |g s (x s)| ≤ C₃)
    (hg₁_bdd : ∀ s ∈ Icc t₀ t₁, |g₁ s (x s)| ≤ C₄)
    (hg₂_bdd : ∀ s ∈ Icc t₀ t₁, |g₂ s (x s)| ≤ C₅)
    (hx'_bdd : ∀ s ∈ Icc t₀ t₁, |x' s| ≤ A₁) :
    let B₁ : ℝ := C₁ * A₁ + C₀ * A₁ + C₄ + C₂ * A₁ ^ 2 + C₅ * A₁ + C₀ ^ 2 * A₁ + C₀ * C₃
    |localTruncVel a g x x' t₀ t₁| ≤ (B₁ / 2) * (t₁ - t₀) ^ 2 / (1 - t₁) ^ 2 := by
  intro B₁
  have ha_chain : ∀ s ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun u ↦ a u (x u)) (a₁ s (x s) + a₂ s (x s) * x' s) (Icc t₀ t₁) s :=
    fun s hs ↦ hasDerivWithinAt_comp_of_partials (hx_d s hs) (ha_t s hs (x s))
      (eventually_nhdsWithin_of_forall fun u hu y ↦ ha_x u hu y) (ha₂_cont (s, x s) ⟨hs, trivial⟩)
  have hg_chain : ∀ s ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun u ↦ g u (x u)) (g₁ s (x s) + g₂ s (x s) * x' s) (Icc t₀ t₁) s :=
    fun s hs ↦ hasDerivWithinAt_comp_of_partials (hx_d s hs) (hg_t s hs (x s))
      (eventually_nhdsWithin_of_forall fun u hu y ↦ hg_x u hu y) (hg₂_cont (s, x s) ⟨hs, trivial⟩)
  have h1t₁ : 0 < 1 - t₁ := sub_pos.mpr ht₁
  have h1t₁_le1 : 1 - t₁ ≤ 1 := by linarith
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (ha_bdd t₀ ⟨le_rfl, ht₀₁⟩)
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg _).trans (ha₁_bdd t₀ ⟨le_rfl, ht₀₁⟩)
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (ha₂_bdd t₀ ⟨le_rfl, ht₀₁⟩)
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hg_bdd t₀ ⟨le_rfl, ht₀₁⟩)
  have hC₄_nn : 0 ≤ C₄ := (abs_nonneg _).trans (hg₁_bdd t₀ ⟨le_rfl, ht₀₁⟩)
  have hC₅_nn : 0 ≤ C₅ := (abs_nonneg _).trans (hg₂_bdd t₀ ⟨le_rfl, ht₀₁⟩)
  have hA₁_nn : 0 ≤ A₁ := (abs_nonneg _).trans (hx'_bdd t₀ ⟨le_rfl, ht₀₁⟩)
  let F : ℝ → ℝ := fun u ↦ singularDrift a g u (x u) (x' u)
  let F' : ℝ → ℝ := fun s ↦
    (-a₁ s (x s) * x' s / (1 - s) - a s (x s) * x' s / (1 - s) ^ 2 + g₁ s (x s)) +
      (-a₂ s (x s) / (1 - s) * (x' s) ^ 2 + g₂ s (x s) * x' s) +
      ((a s (x s)) ^ 2 / (1 - s) ^ 2 * x' s - a s (x s) * g s (x s) / (1 - s))
  have hF_d : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt F (F' s) (Icc t₀ t₁) s := fun s hs ↦
    hasDerivWithinAt_singularDrift_comp ht₁ hx'_d ha_chain hg_chain hs
  have hF_cont : ContinuousOn F (Icc t₀ t₁) := fun s hs ↦ (hF_d s hs).continuousWithinAt
  have hF'_bound : ∀ s ∈ Icc t₀ t₁, |F' s| ≤ B₁ / (1 - t₁) ^ 2 := fun s hs ↦ by
    have h1s : 0 < 1 - s := by linarith [hs.2, ht₁]
    have h1s_ge : 1 - t₁ ≤ 1 - s := by linarith [hs.2]
    have h1s_sq_ge : (1 - t₁) ^ 2 ≤ (1 - s) ^ 2 := by nlinarith
    have hinv1 : (1 - s)⁻¹ ≤ (1 - t₁)⁻¹ ^ 2 := by
      have h1 : (1 - s)⁻¹ ≤ (1 - t₁)⁻¹ := inv_anti₀ h1t₁ h1s_ge
      have h2 : (1 - t₁)⁻¹ ≤ (1 - t₁)⁻¹ ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_right (inv_nonneg.mpr h1t₁.le) (one_le_inv₀ h1t₁ |>.mpr h1t₁_le1)
      exact h1.trans h2
    have hinv2 : ((1 - s) ^ 2)⁻¹ ≤ ((1 - t₁) ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos h1t₁) h1s_sq_ge
    have h1_le_inv2 : (1 : ℝ) ≤ ((1 - t₁) ^ 2)⁻¹ :=
      one_le_inv₀ (sq_pos_of_pos h1t₁) |>.mpr (by nlinarith)
    have hdiv1 : ∀ {u M : ℝ}, 0 ≤ M → |u| ≤ M → |u / (1 - s)| ≤ M / (1 - t₁) ^ 2 := by
      intro u M hM hu
      rw [abs_div, abs_of_pos h1s, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul hu hinv1 (inv_nonneg.mpr h1s.le) hM
    have hdiv2 : ∀ {u M : ℝ}, 0 ≤ M → |u| ≤ M → |u / (1 - s) ^ 2| ≤ M / (1 - t₁) ^ 2 := by
      intro u M hM hu
      rw [abs_div, abs_of_pos (sq_pos_of_pos h1s), div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hu hinv2 (inv_nonneg.mpr (sq_nonneg _)) hM
    have hconst : ∀ {u M : ℝ}, 0 ≤ M → |u| ≤ M → |u| ≤ M / (1 - t₁) ^ 2 := by
      intro u M hM hu
      rw [div_eq_mul_inv]
      exact hu.trans (le_mul_of_one_le_right hM h1_le_inv2)
    have ht1 : |-a₁ s (x s) * x' s / (1 - s)| ≤ C₁ * A₁ / (1 - t₁) ^ 2 :=
      hdiv1 (mul_nonneg hC₁_nn hA₁_nn) (by
        rw [abs_mul, abs_neg]; exact mul_le_mul (ha₁_bdd s hs) (hx'_bdd s hs) (abs_nonneg _) hC₁_nn)
    have ht2 : |a s (x s) * x' s / (1 - s) ^ 2| ≤ C₀ * A₁ / (1 - t₁) ^ 2 :=
      hdiv2 (mul_nonneg hC₀_nn hA₁_nn) (by
        rw [abs_mul]; exact mul_le_mul (ha_bdd s hs) (hx'_bdd s hs) (abs_nonneg _) hC₀_nn)
    have ht3 : |g₁ s (x s)| ≤ C₄ / (1 - t₁) ^ 2 := hconst hC₄_nn (hg₁_bdd s hs)
    have ht4 : |-a₂ s (x s) / (1 - s) * (x' s) ^ 2| ≤ C₂ * A₁ ^ 2 / (1 - t₁) ^ 2 := by
      rw [show -a₂ s (x s) / (1 - s) * (x' s) ^ 2 = (-a₂ s (x s) * (x' s) ^ 2) / (1 - s) by ring]
      exact hdiv1 (mul_nonneg hC₂_nn (sq_nonneg A₁)) (by
        rw [abs_mul, abs_neg, abs_pow]
        exact mul_le_mul (ha₂_bdd s hs) (pow_le_pow_left₀ (abs_nonneg _) (hx'_bdd s hs) 2)
          (sq_nonneg _) hC₂_nn)
    have ht5 : |g₂ s (x s) * x' s| ≤ C₅ * A₁ / (1 - t₁) ^ 2 :=
      hconst (mul_nonneg hC₅_nn hA₁_nn) (by
        rw [abs_mul]; exact mul_le_mul (hg₂_bdd s hs) (hx'_bdd s hs) (abs_nonneg _) hC₅_nn)
    have ht6 : |(a s (x s)) ^ 2 / (1 - s) ^ 2 * x' s| ≤ C₀ ^ 2 * A₁ / (1 - t₁) ^ 2 := by
      rw [show (a s (x s)) ^ 2 / (1 - s) ^ 2 * x' s =
        ((a s (x s)) ^ 2 * x' s) / (1 - s) ^ 2 by ring]
      exact hdiv2 (mul_nonneg (sq_nonneg C₀) hA₁_nn) (by
        rw [abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha_bdd s hs) 2) (hx'_bdd s hs)
          (abs_nonneg _) (sq_nonneg C₀))
    have ht7 : |a s (x s) * g s (x s) / (1 - s)| ≤ C₀ * C₃ / (1 - t₁) ^ 2 :=
      hdiv1 (mul_nonneg hC₀_nn hC₃_nn) (by
        rw [abs_mul]; exact mul_le_mul (ha_bdd s hs) (hg_bdd s hs) (abs_nonneg _) hC₀_nn)
    have htri : |F' s| ≤
        |-a₁ s (x s) * x' s / (1 - s)| + |a s (x s) * x' s / (1 - s) ^ 2| + |g₁ s (x s)| +
        |-a₂ s (x s) / (1 - s) * (x' s) ^ 2| + |g₂ s (x s) * x' s| +
        |(a s (x s)) ^ 2 / (1 - s) ^ 2 * x' s| + |a s (x s) * g s (x s) / (1 - s)| := by
      dsimp [F']
      have h1 := abs_add_le
        ((-a₁ s (x s) * x' s / (1 - s) - a s (x s) * x' s / (1 - s) ^ 2 + g₁ s (x s)) +
          (-a₂ s (x s) / (1 - s) * (x' s) ^ 2 + g₂ s (x s) * x' s))
        ((a s (x s)) ^ 2 / (1 - s) ^ 2 * x' s - a s (x s) * g s (x s) / (1 - s))
      have h2 := abs_add_le
        (-a₁ s (x s) * x' s / (1 - s) - a s (x s) * x' s / (1 - s) ^ 2 + g₁ s (x s))
        (-a₂ s (x s) / (1 - s) * (x' s) ^ 2 + g₂ s (x s) * x' s)
      have h3 := abs_add_le
        (-a₁ s (x s) * x' s / (1 - s) - a s (x s) * x' s / (1 - s) ^ 2) (g₁ s (x s))
      have h4 := abs_sub (-a₁ s (x s) * x' s / (1 - s)) (a s (x s) * x' s / (1 - s) ^ 2)
      have h5 := abs_add_le (-a₂ s (x s) / (1 - s) * (x' s) ^ 2) (g₂ s (x s) * x' s)
      have h6 := abs_sub ((a s (x s)) ^ 2 / (1 - s) ^ 2 * x' s) (a s (x s) * g s (x s) / (1 - s))
      linarith
    have hsum_div : B₁ / (1 - t₁) ^ 2 =
        C₁ * A₁ / (1 - t₁) ^ 2 + C₀ * A₁ / (1 - t₁) ^ 2 + C₄ / (1 - t₁) ^ 2 +
        C₂ * A₁ ^ 2 / (1 - t₁) ^ 2 + C₅ * A₁ / (1 - t₁) ^ 2 + C₀ ^ 2 * A₁ / (1 - t₁) ^ 2 +
        C₀ * C₃ / (1 - t₁) ^ 2 := by
      dsimp [B₁]; ring
    linarith
  have hftc : x' t₁ - x' t₀ = ∫ s in t₀..t₁, F s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀₁
      (fun s hs ↦ (hx'_d s hs).continuousWithinAt)
      (fun s hs ↦ (hx'_d s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      (hF_cont.intervalIntegrable_of_Icc ht₀₁)
    exact h.symm
  have hsub_int : localTruncVel a g x x' t₀ t₁ = ∫ s in t₀..t₁, (F s - F t₀) := by
    rw [localTruncVel, hftc, intervalIntegral.integral_sub
      (hF_cont.intervalIntegrable_of_Icc ht₀₁) continuousOn_const.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hsub_int]
  have hbound_F : ∀ s ∈ Ioc t₀ t₁, ‖F s - F t₀‖ ≤ (B₁ / (1 - t₁) ^ 2) * (s - t₀) := fun s hs ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F')
      (C := B₁ / (1 - t₁) ^ 2) hF_d
      (fun u hu ↦ by simpa [Real.norm_eq_abs] using hF'_bound u hu)
      (convex_Icc t₀ t₁) ⟨le_rfl, ht₀₁⟩ ⟨hs.1.le, hs.2⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1.le)] using hmv
  have hlin_ii : IntervalIntegrable (fun s ↦ (B₁ / (1 - t₁) ^ 2) * (s - t₀)) volume t₀ t₁ :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable t₀ t₁
  have hle := intervalIntegral.norm_integral_le_of_norm_le ht₀₁ (Eventually.of_forall hbound_F)
    hlin_ii
  have hint_lin : ∫ s in t₀..t₁, (B₁ / (1 - t₁) ^ 2) * (s - t₀) =
      (B₁ / 2) * (t₁ - t₀) ^ 2 / (1 - t₁) ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t₁)
      (f := fun s : ℝ ↦ (B₁ / (1 - t₁) ^ 2) * (s - t₀) ^ 2 / 2)
      (f' := fun s : ℝ ↦ (B₁ / (1 - t₁) ^ 2) * (s - t₀))
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ r - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
        exact ((((hasDerivAt_pow 2 (s - t₀)).comp s h1).const_mul
          (B₁ / (1 - t₁) ^ 2)).div_const 2).congr_deriv (by ring))
      hlin_ii
    rw [hftc]; ring
  simpa [Real.norm_eq_abs, hint_lin] using hle

/-- 2D Euclidean triangle inequality helper:
`√((a + c)² + (b + d)²) ≤ √(a² + b²) + (|c| + |d|)`. -/
private lemma sqrt_add_sq_le (a b c d : ℝ) :
    Real.sqrt ((a + c) ^ 2 + (b + d) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + (|c| + |d|) := by
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have ha_le : |a| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  have hb_le : |b| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))
  have hac : a * c ≤ r * |c| :=
    (le_abs_self _).trans ((abs_mul a c).le.trans (mul_le_mul_of_nonneg_right ha_le (abs_nonneg c)))
  have hbd : b * d ≤ r * |d| :=
    (le_abs_self _).trans ((abs_mul b d).le.trans (mul_le_mul_of_nonneg_right hb_le (abs_nonneg d)))
  have hcd : c ^ 2 + d ^ 2 ≤ (|c| + |d|) ^ 2 := by
    have hc2 : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
    have hd2 : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
    have hprod : 0 ≤ 2 * (|c| * |d|) := by positivity
    linarith [show (|c| + |d|) ^ 2 = |c| ^ 2 + |d| ^ 2 + 2 * (|c| * |d|) by ring]
  have hsq : (a + c) ^ 2 + (b + d) ^ 2 ≤ (r + (|c| + |d|)) ^ 2 := by
    have hexp1 : (a + c) ^ 2 + (b + d) ^ 2 =
        (a ^ 2 + b ^ 2) + 2 * (a * c + b * d) + (c ^ 2 + d ^ 2) := by
      ring
    have hexp2 : (r + (|c| + |d|)) ^ 2 = r ^ 2 + 2 * (r * |c| + r * |d|) + (|c| + |d|) ^ 2 := by
      ring
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg hr_nn (add_nonneg (abs_nonneg c) (abs_nonneg d))))

/-! ### 4. Global Uniform Convergence on `[0, 1 - δ)` -/

/-- Step count bound for the adaptive mesh: if `0 < ĥ ≤ 1`, `0 < δ < 1`, and
`t_n < 1 - δ`, then `n * ĥ ≤ 2 * (-Real.log δ)`. -/
private lemma mul_variableMesh_step_le_log {hHat δ : ℝ} {n : ℕ}
    (hh0 : 0 < hHat) (hh1 : hHat ≤ 1) (hδ0 : 0 < δ) (ht : variableMesh hHat n < 1 - δ) :
    (n : ℝ) * hHat ≤ 2 * (-Real.log δ) := by
  have hpow : δ < (1 + hHat)⁻¹ ^ n := by
    rw [variableMesh_def] at ht; linarith
  have h1 : 0 < 1 + hHat := by linarith
  have hlog_pow : Real.log δ < Real.log ((1 + hHat)⁻¹ ^ n) :=
    Real.log_lt_log hδ0 hpow
  rw [Real.log_pow, Real.log_inv] at hlog_pow
  have hlog_ge : hHat / 2 ≤ Real.log (1 + hHat) := by
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    rw [Real.log_inv] at hle
    have hfrac : hHat / 2 ≤ 1 - (1 + hHat)⁻¹ := by
      have heq : 1 - (1 + hHat)⁻¹ = hHat / (1 + hHat) := by field_simp [h1.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_left hh0.le h1 (by linarith)
    linarith
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul : (n : ℝ) * (hHat / 2) ≤ (n : ℝ) * Real.log (1 + hHat) :=
    mul_le_mul_of_nonneg_left hlog_ge hn_nn
  linarith

/-- One-step Euclidean error recurrence for the adaptive forward Euler iterates when the current
Euclidean error satisfies `e_n ≤ 1`. -/
private lemma eulerSingular_one_step {a g a₁ a₂ g₁ g₂ : ℝ → ℝ → ℝ}
    {x x' : ℝ → ℝ} {C₀ C₁ C₂ C₃ C₄ C₅ A₁ T₁ T₂ hHat : ℝ}
    (hh_pos : 0 < hHat) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hx_d : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt x (x' t) (Ico 0 1) t)
    (hx'_d : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt x' (singularDrift a g t (x t) (x' t)) (Ico 0 1) t)
    (ha_t : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y, HasDerivWithinAt (fun u ↦ a u y) (a₁ t y) (Ico 0 1) t)
    (ha_x : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y, HasDerivAt (a t) (a₂ t y) y)
    (ha₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ a₂ p.1 p.2) (Ico 0 1 ×ˢ univ))
    (hg_t : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y, HasDerivWithinAt (fun u ↦ g u y) (g₁ t y) (Ico 0 1) t)
    (hg_x : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y, HasDerivAt (g t) (g₂ t y) y)
    (hg₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g₂ p.1 p.2) (Ico 0 1 ×ˢ univ))
    (ha_lip : ∀ t ∈ Ico (0 : ℝ) 1, ∀ u v, |a t u - a t v| ≤ T₁ * |u - v|)
    (hg_lip : ∀ t ∈ Ico (0 : ℝ) 1, ∀ u v, |g t u - g t v| ≤ T₂ * |u - v|)
    (ha_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |a t (x t)| ≤ C₀)
    (ha₁_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |a₁ t (x t)| ≤ C₁)
    (ha₂_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |a₂ t (x t)| ≤ C₂)
    (hg_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |g t (x t)| ≤ C₃)
    (hg₁_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |g₁ t (x t)| ≤ C₄)
    (hg₂_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |g₂ t (x t)| ≤ C₅)
    (hx'_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |x' t| ≤ A₁)
    (n : ℕ)
    (hen_le1 :
      let y := forwardEulerPair a g hHat (x 0) (x' 0) n
      Real.sqrt ((x (variableMesh hHat n) - y.1) ^ 2 + (x' (variableMesh hHat n) - y.2) ^ 2) ≤ 1) :
    let K : ℝ := 1 + C₀ + A₁ * T₁ + T₁ + T₂
    let B₁ : ℝ := C₁ * A₁ + C₀ * A₁ + C₄ + C₂ * A₁ ^ 2 + C₅ * A₁ + C₀ ^ 2 * A₁ + C₀ * C₃
    let B₂ : ℝ := C₀ * A₁ + C₃
    let B : ℝ := (B₁ + B₂) / 2 + 1
    let en :=
      let y := forwardEulerPair a g hHat (x 0) (x' 0) n
      Real.sqrt ((x (variableMesh hHat n) - y.1) ^ 2 + (x' (variableMesh hHat n) - y.2) ^ 2)
    let en1 :=
      let y1 := forwardEulerPair a g hHat (x 0) (x' 0) (n + 1)
      Real.sqrt ((x (variableMesh hHat (n + 1)) - y1.1) ^ 2 +
        (x' (variableMesh hHat (n + 1)) - y1.2) ^ 2)
    en1 ≤ (1 + K * hHat) * en + B * hHat ^ 2 := by
  intro K B₁ B₂ B en en1
  have h0_mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (ha_bdd 0 h0_mem)
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hg_bdd 0 h0_mem)
  have hA₁_nn : 0 ≤ A₁ := (abs_nonneg _).trans (hx'_bdd 0 h0_mem)
  set tn : ℝ := variableMesh hHat n
  set tn1 : ℝ := variableMesh hHat (n + 1)
  set hn1 : ℝ := variableStep hHat n
  have htn_mem : tn ∈ Ico (0 : ℝ) 1 := variableMesh_mem_Ico hh_pos n
  have htn1_mem : tn1 ∈ Ico (0 : ℝ) 1 := variableMesh_mem_Ico hh_pos (n + 1)
  have htn_le : tn ≤ tn1 := (variableMesh_lt_succ hh_pos n).le
  have hIcc_sub : Icc tn tn1 ⊆ Ico (0 : ℝ) 1 := fun s hs ↦
    ⟨htn_mem.1.trans hs.1, hs.2.trans_lt htn1_mem.2⟩
  have hprod_sub : Icc tn tn1 ×ˢ (univ : Set ℝ) ⊆ Ico (0 : ℝ) 1 ×ˢ univ :=
    Set.prod_mono hIcc_sub Subset.rfl
  have hstep_pos : 0 < hn1 := (variableStep_pos_and_le hh_pos n).1
  have hstep_le : hn1 ≤ hHat := (variableStep_pos_and_le hh_pos n).2
  have hratio_n : hn1 / (1 - tn) ≤ hHat := variableStep_div_one_sub_le hh_pos n
  have hratio_n1 : hn1 / (1 - tn1) = hHat := variableStep_div_one_sub_succ hh_pos n
  set y := forwardEulerPair a g hHat (x 0) (x' 0) n
  set eps : ℝ := x tn - y.1
  set eps' : ℝ := x' tn - y.2
  have he_nn : 0 ≤ en := Real.sqrt_nonneg _
  have he_eq : en = Real.sqrt (eps ^ 2 + eps' ^ 2) := rfl
  have heps_le : |eps| ≤ en := by
    rw [he_eq, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg eps'))
  have heps'_le : |eps'| ≤ en := by
    rw [he_eq, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg eps))
  have hL2 : |localTruncPos x x' tn tn1| ≤ (B₂ / 2) * hHat ^ 2 := by
    have h := abs_localTruncPos_le (a := a) (g := g) htn_mem.1 htn_le htn1_mem.2
      (fun u hu ↦ (hx_d u (hIcc_sub hu)).mono hIcc_sub)
      (fun u hu ↦ (hx'_d u (hIcc_sub hu)).mono hIcc_sub)
      (fun u hu ↦ ha_bdd u (hIcc_sub hu))
      (fun u hu ↦ hg_bdd u (hIcc_sub hu))
      (fun u hu ↦ hx'_bdd u (hIcc_sub hu))
    have hhn1_eq : tn1 - tn = hn1 := rfl
    rw [hhn1_eq] at h
    have hfactor : hn1 ^ 2 / (1 - tn1) ≤ hHat ^ 2 := by
      rw [sq, mul_div_assoc, hratio_n1, sq]
      exact mul_le_mul_of_nonneg_right hstep_le hh_pos.le
    calc |localTruncPos x x' tn tn1|
        ≤ (B₂ / 2) * hn1 ^ 2 / (1 - tn1) := h
      _ = (B₂ / 2) * (hn1 ^ 2 / (1 - tn1)) := by ring
      _ ≤ (B₂ / 2) * hHat ^ 2 := mul_le_mul_of_nonneg_left hfactor (by positivity)
  have hL1 : |localTruncVel a g x x' tn tn1| ≤ (B₁ / 2) * hHat ^ 2 := by
    have h := abs_localTruncVel_le htn_mem.1 htn_le htn1_mem.2
      (fun u hu ↦ (hx_d u (hIcc_sub hu)).mono hIcc_sub)
      (fun u hu ↦ (hx'_d u (hIcc_sub hu)).mono hIcc_sub)
      (fun u hu z ↦ (ha_t u (hIcc_sub hu) z).mono hIcc_sub)
      (fun u hu z ↦ ha_x u (hIcc_sub hu) z)
      (ha₂_cont.mono hprod_sub)
      (fun u hu z ↦ (hg_t u (hIcc_sub hu) z).mono hIcc_sub)
      (fun u hu z ↦ hg_x u (hIcc_sub hu) z)
      (hg₂_cont.mono hprod_sub)
      (fun u hu ↦ ha_bdd u (hIcc_sub hu))
      (fun u hu ↦ ha₁_bdd u (hIcc_sub hu))
      (fun u hu ↦ ha₂_bdd u (hIcc_sub hu))
      (fun u hu ↦ hg_bdd u (hIcc_sub hu))
      (fun u hu ↦ hg₁_bdd u (hIcc_sub hu))
      (fun u hu ↦ hg₂_bdd u (hIcc_sub hu))
      (fun u hu ↦ hx'_bdd u (hIcc_sub hu))
    dsimp only at h
    have hhn1_eq : tn1 - tn = hn1 := rfl
    rw [hhn1_eq] at h
    have hfactor : hn1 ^ 2 / (1 - tn1) ^ 2 = hHat ^ 2 := by rw [← div_pow, hratio_n1]
    calc |localTruncVel a g x x' tn tn1|
        ≤ (B₁ / 2) * hn1 ^ 2 / (1 - tn1) ^ 2 := h
      _ = (B₁ / 2) * (hn1 ^ 2 / (1 - tn1) ^ 2) := by ring
      _ = (B₁ / 2) * hHat ^ 2 := by rw [hfactor]
  have hdrift_diff : |singularDrift a g tn (x tn) (x' tn) - singularDrift a g tn y.1 y.2| * hn1 ≤
      (C₀ + A₁ * T₁ + T₁ + T₂) * hHat * en := by
    have hd := abs_drift_sub_le (y' := y.2) htn_mem.2 (ha_bdd tn htn_mem) (hx'_bdd tn htn_mem)
      (ha_lip tn htn_mem y.1 (x tn)) (hg_lip tn htn_mem (x tn) y.1)
    have hprod_le : |eps| * |eps'| ≤ en := by
      calc |eps| * |eps'| ≤ en * en := mul_le_mul heps_le heps'_le (abs_nonneg _) he_nn
        _ ≤ en * 1 := mul_le_mul_of_nonneg_left hen_le1 he_nn
        _ = en := mul_one _
    have h1tn : 0 < 1 - tn := sub_pos.mpr htn_mem.2
    have hmul := mul_le_mul_of_nonneg_right hd hstep_pos.le
    calc |singularDrift a g tn (x tn) (x' tn) - singularDrift a g tn y.1 y.2| * hn1
        ≤ (C₀ * |eps'| / (1 - tn) + A₁ * T₁ * |eps| / (1 - tn) +
            T₁ * |eps| * |eps'| / (1 - tn) + T₂ * |eps|) * hn1 := hmul
      _ = (C₀ * |eps'| + A₁ * T₁ * |eps| + T₁ * (|eps| * |eps'|)) * (hn1 / (1 - tn)) +
            T₂ * |eps| * hn1 := by ring
      _ ≤ (C₀ * en + A₁ * T₁ * en + T₁ * en) * hHat + T₂ * en * hHat := by
          have hsum_e : C₀ * |eps'| + A₁ * T₁ * |eps| + T₁ * (|eps| * |eps'|) ≤
              C₀ * en + A₁ * T₁ * en + T₁ * en := by
            linarith [mul_le_mul_of_nonneg_left heps'_le hC₀_nn,
              mul_le_mul_of_nonneg_left heps_le (mul_nonneg hA₁_nn hT₁),
              mul_le_mul_of_nonneg_left hprod_le hT₁]
          have hpart1 := mul_le_mul hsum_e hratio_n (div_nonneg hstep_pos.le h1tn.le)
            (by positivity)
          have hpart2 : T₂ * |eps| * hn1 ≤ T₂ * en * hHat :=
            mul_le_mul (mul_le_mul_of_nonneg_left heps_le hT₂) hstep_le hstep_pos.le
              (by positivity)
          linarith
      _ = (C₀ + A₁ * T₁ + T₁ + T₂) * hHat * en := by ring
  set Δ₁ : ℝ := eps' * hn1 + localTruncPos x x' tn tn1
  set Δ₂ : ℝ := (singularDrift a g tn (x tn) (x' tn) - singularDrift a g tn y.1 y.2) * hn1 +
      localTruncVel a g x x' tn tn1
  have hnext_pos : x tn1 - (forwardEulerPair a g hHat (x 0) (x' 0) (n + 1)).1 = eps + Δ₁ := by
    rw [forwardEulerPair_succ]
    change x tn1 - (y.1 + y.2 * hn1) = eps + (eps' * hn1 + (x tn1 - x tn - x' tn * (tn1 - tn)))
    have hhn1 : tn1 - tn = hn1 := rfl
    rw [hhn1]; dsimp only [eps, eps']; ring
  have hnext_vel : x' tn1 - (forwardEulerPair a g hHat (x 0) (x' 0) (n + 1)).2 = eps' + Δ₂ := by
    rw [forwardEulerPair_succ]
    change x' tn1 - (y.2 + singularDrift a g tn y.1 y.2 * hn1) =
      eps' + ((singularDrift a g tn (x tn) (x' tn) - singularDrift a g tn y.1 y.2) * hn1 +
        (x' tn1 - x' tn - singularDrift a g tn (x tn) (x' tn) * (tn1 - tn)))
    have hhn1 : tn1 - tn = hn1 := rfl
    rw [hhn1]; dsimp only [eps']; ring
  have hΔ₁_le : |Δ₁| ≤ hHat * en + (B₂ / 2) * hHat ^ 2 := by
    have h1 : |eps' * hn1| ≤ hHat * en := by
      rw [abs_mul, abs_of_pos hstep_pos, mul_comm]
      exact mul_le_mul hstep_le heps'_le (abs_nonneg _) hh_pos.le
    exact (abs_add_le _ _).trans (add_le_add h1 hL2)
  have hΔ₂_le : |Δ₂| ≤ (C₀ + A₁ * T₁ + T₁ + T₂) * hHat * en + (B₁ / 2) * hHat ^ 2 := by
    have h1 : |(singularDrift a g tn (x tn) (x' tn) - singularDrift a g tn y.1 y.2) * hn1| ≤
        (C₀ + A₁ * T₁ + T₁ + T₂) * hHat * en := by
      rwa [abs_mul, abs_of_pos hstep_pos]
    exact (abs_add_le _ _).trans (add_le_add h1 hL1)
  have hB_ge : (B₁ / 2 + B₂ / 2) * hHat ^ 2 ≤ B * hHat ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (sq_nonneg hHat)
  have he_next : en1 = Real.sqrt ((eps + Δ₁) ^ 2 + (eps' + Δ₂) ^ 2) := by
    change Real.sqrt ((x tn1 - (forwardEulerPair a g hHat (x 0) (x' 0) (n + 1)).1) ^ 2 +
      (x' tn1 - (forwardEulerPair a g hHat (x 0) (x' 0) (n + 1)).2) ^ 2) = _
    rw [hnext_pos, hnext_vel]
  rw [he_next]
  have htri := sqrt_add_sq_le eps eps' Δ₁ Δ₂
  rw [← he_eq] at htri
  have halg : en + (hHat * en + (B₂ / 2) * hHat ^ 2 +
      ((C₀ + A₁ * T₁ + T₁ + T₂) * hHat * en + (B₁ / 2) * hHat ^ 2)) =
      (1 + K * hHat) * en + (B₁ / 2 + B₂ / 2) * hHat ^ 2 := by
    dsimp only [K]; ring
  linarith

/-- Uniform global convergence of the adaptive forward Euler method on `[0, 1 - δ)`:
suppose `a, g ∈ C¹([0, 1) × ℝ)` have partial derivatives `a₁ = ∂_t a`, `a₂ = ∂_x a`,
`g₁ = ∂_t g`, `g₂ = ∂_x g`, and `(x, x')` is a `C²` solution of
`x''(t) = (-a(t, x(t)) / (1 - t)) x'(t) + g(t, x(t))` on `[0, 1)` satisfying the state-Lipschitz
conditions on `a` and `g`, boundedness of `a`, `g`, and their partial derivatives along `x`, and
`|x'(t)| ≤ A₁`. Then for every `δ ∈ (0, 1)`, there exist constants `C > 0` and `h₀ > 0` such that
for every `0 < ĥ ≤ h₀` and every `n : ℕ` with `t_n < 1 - δ`, the forward Euler iterates
`(y_n, y'_n)` starting from `(x 0, x' 0)` satisfy both the `O(ĥ²)` squared error bound
`(x(t_n) - y_n) ^ 2 + (x'(t_n) - y'_n) ^ 2 ≤ C ^ 2 * ĥ ^ 2` and the `O(ĥ)` global pointwise
Euclidean error bound `Real.sqrt ((x(t_n) - y_n) ^ 2 + (x'(t_n) - y'_n) ^ 2) ≤ C * ĥ`. -/
theorem eulerSingular_uniform_convergence {a g a₁ a₂ g₁ g₂ : ℝ → ℝ → ℝ}
    {x x' : ℝ → ℝ} {C₀ C₁ C₂ C₃ C₄ C₅ A₁ T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hx_d : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt x (x' t) (Ico 0 1) t)
    (hx'_d : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt x' (singularDrift a g t (x t) (x' t)) (Ico 0 1) t)
    (ha_t : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y, HasDerivWithinAt (fun u ↦ a u y) (a₁ t y) (Ico 0 1) t)
    (ha_x : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y, HasDerivAt (a t) (a₂ t y) y)
    (ha₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ a₂ p.1 p.2) (Ico 0 1 ×ˢ univ))
    (hg_t : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y, HasDerivWithinAt (fun u ↦ g u y) (g₁ t y) (Ico 0 1) t)
    (hg_x : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y, HasDerivAt (g t) (g₂ t y) y)
    (hg₂_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g₂ p.1 p.2) (Ico 0 1 ×ˢ univ))
    (ha_lip : ∀ t ∈ Ico (0 : ℝ) 1, ∀ u v, |a t u - a t v| ≤ T₁ * |u - v|)
    (hg_lip : ∀ t ∈ Ico (0 : ℝ) 1, ∀ u v, |g t u - g t v| ≤ T₂ * |u - v|)
    (ha_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |a t (x t)| ≤ C₀)
    (ha₁_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |a₁ t (x t)| ≤ C₁)
    (ha₂_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |a₂ t (x t)| ≤ C₂)
    (hg_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |g t (x t)| ≤ C₃)
    (hg₁_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |g₁ t (x t)| ≤ C₄)
    (hg₂_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |g₂ t (x t)| ≤ C₅)
    (hx'_bdd : ∀ t ∈ Ico (0 : ℝ) 1, |x' t| ≤ A₁)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ hHat : ℝ, 0 < hHat → hHat ≤ h₀ →
      ∀ n : ℕ, variableMesh hHat n < 1 - δ →
        let y := forwardEulerPair a g hHat (x 0) (x' 0) n
        let errSq := (x (variableMesh hHat n) - y.1) ^ 2 + (x' (variableMesh hHat n) - y.2) ^ 2
        errSq ≤ C ^ 2 * hHat ^ 2 ∧ Real.sqrt errSq ≤ C * hHat := by
  have h0_mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (ha_bdd 0 h0_mem)
  have hC₁_nn : 0 ≤ C₁ := (abs_nonneg _).trans (ha₁_bdd 0 h0_mem)
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (ha₂_bdd 0 h0_mem)
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hg_bdd 0 h0_mem)
  have hC₄_nn : 0 ≤ C₄ := (abs_nonneg _).trans (hg₁_bdd 0 h0_mem)
  have hC₅_nn : 0 ≤ C₅ := (abs_nonneg _).trans (hg₂_bdd 0 h0_mem)
  have hA₁_nn : 0 ≤ A₁ := (abs_nonneg _).trans (hx'_bdd 0 h0_mem)
  set K : ℝ := 1 + C₀ + A₁ * T₁ + T₁ + T₂
  have hK_pos : 0 < K := by positivity
  set B₁ : ℝ := C₁ * A₁ + C₀ * A₁ + C₄ + C₂ * A₁ ^ 2 + C₅ * A₁ + C₀ ^ 2 * A₁ + C₀ * C₃
  set B₂ : ℝ := C₀ * A₁ + C₃
  set B : ℝ := (B₁ + B₂) / 2 + 1
  have hB_pos : 0 < B := by positivity
  set C : ℝ := (B / K) * Real.exp (2 * K * (-Real.log δ))
  have hC_pos : 0 < C := mul_pos (div_pos hB_pos hK_pos) (Real.exp_pos _)
  set h₀ : ℝ := min 1 (1 / C)
  have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (div_pos zero_lt_one hC_pos)
  refine ⟨C, hC_pos, h₀, hh₀_pos, fun hHat hh_pos hh_le ↦ ?_⟩
  have hh_le1 : hHat ≤ 1 := hh_le.trans (min_le_left _ _)
  have hCh_le1 : C * hHat ≤ 1 := by
    have hle : hHat ≤ 1 / C := hh_le.trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left hle hC_pos.le).trans_eq (mul_one_div_cancel hC_pos.ne')
  let e : ℕ → ℝ := fun n ↦
    let y := forwardEulerPair a g hHat (x 0) (x' 0) n
    Real.sqrt ((x (variableMesh hHat n) - y.1) ^ 2 + (x' (variableMesh hHat n) - y.2) ^ 2)
  have he_zero : e 0 = 0 := by simp [e]
  have hmain : ∀ n : ℕ, variableMesh hHat n < 1 - δ →
      e n ≤ (B / K) * ((1 + K * hHat) ^ n - 1) * hHat ∧ e n ≤ C * hHat := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [he_zero, pow_zero, sub_self, mul_zero, zero_mul]
      exact ⟨le_rfl, by positivity⟩
    | succ n ih =>
      intro htn1
      have htn : variableMesh hHat n < 1 - δ :=
        (variableMesh_lt_succ hh_pos n).trans htn1
      obtain ⟨ih_pow, ih_C⟩ := ih htn
      have hen_le1 : e n ≤ 1 := ih_C.trans hCh_le1
      have hstep : e (n + 1) ≤ (1 + K * hHat) * e n + B * hHat ^ 2 :=
        eulerSingular_one_step hh_pos hT₁ hT₂ hx_d hx'_d ha_t ha_x ha₂_cont hg_t hg_x hg₂_cont
          ha_lip hg_lip ha_bdd ha₁_bdd ha₂_bdd hg_bdd hg₁_bdd hg₂_bdd hx'_bdd n hen_le1
      have h1Kh : 0 ≤ 1 + K * hHat := by positivity
      have hpow_bound : e (n + 1) ≤ (B / K) * ((1 + K * hHat) ^ (n + 1) - 1) * hHat := by
        have h1 : (1 + K * hHat) * e n + B * hHat ^ 2 ≤
            (1 + K * hHat) * ((B / K) * ((1 + K * hHat) ^ n - 1) * hHat) + B * hHat ^ 2 :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih_pow h1Kh) _
        have halg : (1 + K * hHat) * ((B / K) * ((1 + K * hHat) ^ n - 1) * hHat) + B * hHat ^ 2 =
            (B / K) * ((1 + K * hHat) ^ (n + 1) - 1) * hHat := by
          rw [pow_succ']
          field_simp [hK_pos.ne']
          ring
        linarith
      have hlog := mul_variableMesh_step_le_log hh_pos hh_le1 hδ0 htn1
      have hpow_exp : (1 + K * hHat) ^ (n + 1) - 1 ≤ Real.exp (2 * K * (-Real.log δ)) := by
        have h1 : (1 + K * hHat) ^ (n + 1) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (K * hHat)) := by
          have hKh_nn : 0 ≤ K * hHat := mul_nonneg hK_pos.le hh_pos.le
          have h := (rpow_one_add_le_exp (x := K * hHat) (m := ((n + 1 : ℕ) : ℝ))
            (by linarith) (by positivity)).2
          rwa [Real.rpow_natCast] at h
        have h2 : ((n + 1 : ℕ) : ℝ) * (K * hHat) ≤ 2 * K * (-Real.log δ) := by
          have := mul_le_mul_of_nonneg_left hlog hK_pos.le
          linarith
        have h3 : Real.exp (((n + 1 : ℕ) : ℝ) * (K * hHat)) ≤ Real.exp (2 * K * (-Real.log δ)) :=
          Real.exp_le_exp.mpr h2
        linarith
      have hC_bound : e (n + 1) ≤ C * hHat := by
        calc e (n + 1)
            ≤ (B / K) * ((1 + K * hHat) ^ (n + 1) - 1) * hHat := hpow_bound
          _ ≤ (B / K) * Real.exp (2 * K * (-Real.log δ)) * hHat :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_exp (div_nonneg hB_pos.le hK_pos.le)) hh_pos.le
          _ = C * hHat := rfl
      exact ⟨hpow_bound, hC_bound⟩
  intro n htn
  have hsqrt := (hmain n htn).2
  refine ⟨?_, hsqrt⟩
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  rw [Real.sq_sqrt (by positivity), mul_pow] at hsq
  exact hsq

/-- Uniform `O(ĥ)` global convergence on `[0, 1 - δ)` for the genuinely nonlinear time- and
state-dependent singular Lane–Emden equation with `a(t, y) = 1 + t * sin y`,
`g(t, y) = -2 * t * sin y`, and exact solution `x(t) = (1 - t) ^ 2` (`x'(t) = -2 * (1 - t)`),
instantiating `Papers.arxiv_2405_08736.eulerSingular_uniform_convergence` with all nine bound
constants `C₀..C₅, A₁, T₁, T₂` strictly positive. -/
theorem eulerSingular_witness_nonlinear {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let a : ℝ → ℝ → ℝ := fun t y ↦ 1 + t * Real.sin y
    let g : ℝ → ℝ → ℝ := fun t y ↦ -2 * t * Real.sin y
    let x : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
    let x' : ℝ → ℝ := fun t ↦ -2 * (1 - t)
    ∃ C > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ hHat : ℝ, 0 < hHat → hHat ≤ h₀ →
      ∀ n : ℕ, variableMesh hHat n < 1 - δ →
        let y := forwardEulerPair a g hHat (x 0) (x' 0) n
        let errSq := (x (variableMesh hHat n) - y.1) ^ 2 + (x' (variableMesh hHat n) - y.2) ^ 2
        errSq ≤ C ^ 2 * hHat ^ 2 ∧ Real.sqrt errSq ≤ C * hHat := by
  intro a g x x'
  have hsin_lip : ∀ u v : ℝ, |Real.sin u - Real.sin v| ≤ |u - v| := fun u v ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.sin) (f' := Real.cos) (C := 1)
      (fun z _ ↦ (Real.hasDerivAt_sin z).hasDerivWithinAt)
      (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)
      (convex_Icc (min u v) (max u v))
      ⟨min_le_right u v, le_max_right u v⟩ ⟨min_le_left u v, le_max_left u v⟩
  refine eulerSingular_uniform_convergence (a := a) (g := g)
    (a₁ := fun _ y ↦ Real.sin y) (a₂ := fun t y ↦ t * Real.cos y)
    (g₁ := fun _ y ↦ -2 * Real.sin y) (g₂ := fun t y ↦ -2 * t * Real.cos y)
    (x := x) (x' := x') (C₀ := 2) (C₁ := 1) (C₂ := 1) (C₃ := 2) (C₄ := 2) (C₅ := 2)
    (A₁ := 2) (T₁ := 1) (T₂ := 2) zero_le_one (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hδ0 hδ1
  · intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    exact (((hasDerivAt_pow 2 (1 - t)).comp t h1).congr_deriv
      (by dsimp [x']; ring)).hasDerivWithinAt
  · intro t ht
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt x' (-2 * (-1)) t := h1.const_mul (-2)
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    rw [singularDrift_def]; dsimp [a, g, x']; field_simp [h1t]; ring
  · intro t _ y
    exact (((hasDerivAt_id t).mul_const (Real.sin y)).const_add 1).congr_deriv
      (one_mul _) |>.hasDerivWithinAt
  · intro t _ y
    exact ((Real.hasDerivAt_sin y).const_mul t).const_add 1
  · exact (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).continuousOn
  · intro t _ y
    exact (((hasDerivAt_id t).const_mul (-2)).mul_const (Real.sin y)).congr_deriv
      (by ring) |>.hasDerivWithinAt
  · intro t _ y
    exact ((Real.hasDerivAt_sin y).const_mul (-2 * t)).congr_deriv (by ring)
  · exact (((continuous_const.mul continuous_fst)).mul
      (Real.continuous_cos.comp continuous_snd)).continuousOn
  · intro t ht u v
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    have hdiff : a t u - a t v = t * (Real.sin u - Real.sin v) := by dsimp [a]; ring
    rw [hdiff, abs_mul, one_mul]
    exact (mul_le_mul htabs (hsin_lip u v) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro t ht u v
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    have hdiff : g t u - g t v = (-2 * t) * (Real.sin u - Real.sin v) := by dsimp [g]; ring
    rw [hdiff, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul htabs (hsin_lip u v) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      zero_le_two
  · intro t ht
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    have hprod : |t * Real.sin (x t)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul htabs (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have htri := abs_add_le 1 (t * Real.sin (x t))
    rw [abs_one] at htri
    linarith
  · intro _ _; exact Real.abs_sin_le_one _
  · intro t ht
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    rw [abs_mul]
    exact (mul_le_mul htabs (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro t ht
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    dsimp [g]; rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul htabs (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one) zero_le_two).trans_eq
      (by ring)
  · intro _ _
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) zero_le_two).trans_eq (mul_one 2)
  · intro t ht
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul htabs (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one) zero_le_two).trans_eq
      (by ring)
  · intro t ht
    dsimp [x']
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos (sub_pos.mpr ht.2)]
    linarith [ht.1]

/-- Uniform `O(ĥ)` global convergence on `[0, 1 - δ)` for the closed-form singular equation
`x''(t) = (-2 / (1 - t)) x'(t)` on `[0, 1)` (`a(t, x) = 2`, `g(t, x) = 0`) with exact solution
`x(t) = (1 - (1 - t) ^ 3) / 3` (`x'(t) = (1 - t) ^ 2`). -/
theorem eulerSingular_witness_quad {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let a : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let x : ℝ → ℝ := fun t ↦ (1 - (1 - t) ^ 3) / 3
    let x' : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
    ∃ C > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∀ hHat : ℝ, 0 < hHat → hHat ≤ h₀ →
      ∀ n : ℕ, variableMesh hHat n < 1 - δ →
        let y := forwardEulerPair a g hHat (x 0) (x' 0) n
        let errSq := (x (variableMesh hHat n) - y.1) ^ 2 + (x' (variableMesh hHat n) - y.2) ^ 2
        errSq ≤ C ^ 2 * hHat ^ 2 ∧ Real.sqrt errSq ≤ C * hHat := by
  intro a g x x'
  refine eulerSingular_uniform_convergence (a := a) (g := g)
    (a₁ := fun _ _ ↦ 0) (a₂ := fun _ _ ↦ 0) (g₁ := fun _ _ ↦ 0) (g₂ := fun _ _ ↦ 0)
    (x := x) (x' := x') (C₀ := 2) (C₁ := 0) (C₂ := 0) (C₃ := 0) (C₄ := 0) (C₅ := 0)
    (A₁ := 1) (T₁ := 0) (T₂ := 0) le_rfl le_rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hδ0 hδ1
  · intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 3) (3 * (1 - t) ^ 2 * (-1)) t :=
      (hasDerivAt_pow 3 (1 - t)).comp t h1
    have h3 : HasDerivAt x ((0 - 3 * (1 - t) ^ 2 * (-1)) / 3) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub h2).div_const 3
    exact (h3.congr_deriv (by dsimp [x']; ring)).hasDerivWithinAt
  · intro t ht
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt x' (2 * (1 - t) ^ 1 * (-1)) t :=
      (hasDerivAt_pow 2 (1 - t)).comp t h1
    have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    rw [singularDrift_def]; dsimp [a, g, x']; field_simp [h1t]; ring
  · intro t _ _; exact (hasDerivAt_const t (2 : ℝ)).hasDerivWithinAt
  · intro _ _ y; exact hasDerivAt_const y (2 : ℝ)
  · exact continuousOn_const
  · intro t _ _; exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · intro _ _ y; exact hasDerivAt_const y (0 : ℝ)
  · exact continuousOn_const
  · intro _ _ _ _; simp [a]
  · intro _ _ _ _; simp [g]
  · intro _ _; norm_num [a]
  · intro _ _; norm_num
  · intro _ _; norm_num
  · intro _ _; norm_num [g]
  · intro _ _; norm_num
  · intro _ _; norm_num
  · intro t ht
    dsimp [x']
    rw [abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ 1 - t := by linarith [ht.2]
    have h1 : 1 - t ≤ 1 := by linarith [ht.1]
    nlinarith

end Papers.arxiv_2405_08736

