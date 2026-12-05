module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golrokh Nouri, Paul Tupper, "Optimal Dosing
   Schedules for Substances Inducing Tolerance", arXiv:2403.10709,
   https://arxiv.org/abs/2403.10709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2403_10709.Dynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Dosing Schedules for Substances Inducing Tolerance

This module formalizes fixed-step forward Euler discretization, the three-week weekly-periodic
caffeine schedule optimization problem, convexity and unboundedness properties, and the
analytical characterization of Condition 1 in Nouri and Tupper (`arXiv:2403.10709`) in Lean with
standard axioms.

## Main declarations

- `eulerStep`, `eulerTrajectory`, `tendsto_eulerTrajectory_of_lipschitzOn`,
  `tendsto_eulerTrajectory_piecewise_const`: fixed-step forward Euler scheme for the four-ODE
  model, with linearity, continuity in schedule weights, positivity, monotonicity, and global
  convergence on Lipschitz and piecewise-constant schedules.
- `dayWindowBasis`, `weeklyScheduleDose`, `week3Time`, `week3Alertness`, `week3AlertnessEuler`,
  `responseMatrix`: three-week 15-minute noon caffeine administration, Week-3 3:00pm alertness,
  Euler convergence, and 7-by-7 linear response matrix.
- `dosingObjective`, `scheduleObjective`, `caffeineWeights`, `dailyConstraintSet`,
  `weeklyConstraintSet`: diminishing-returns objective, constraint polytopes, compactness,
  concavity, maximizer existence, unboundedness without constraints, and single-day concentration
  for the linear objective without square root.
- `responseMatrix_diag_eq`, `responseMatrix_nonneg_of_hasNoTolerance`,
  `responseMatrix_diag_pos_of_hasNoTolerance`,
  `unique_isMaxOn_dailyConstraintSet_of_hasNoTolerance`,
  `unique_isMaxOn_dailyConstraintSet_caffeineNoToleranceParams`: analytical characterization of
  Condition 1 (constant maximal daily dosing without tolerance).

## Source correspondence

- `optimal_consumption.tex` (`arXiv:2403.10709v1`, Section 4):
  - Three-week optimization model, diminishing-returns objective, unconstrained unboundedness,
    linear-objective concentration, and Euler discretization/convergence.
  - Analytical characterization of Condition 1 under daily dose caps without tolerance.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_10709

/-! ### 1. Fixed-step forward Euler discretization, continuity, and convergence -/

/-- One fixed-step forward Euler update of step size `dt` and dosing rate `dose`. -/
def eulerStep (p : SubstanceParams) (dt dose : ℝ) (x : SubstanceState) : SubstanceState :=
  x + dt • vectorField p dose x
/-- Definitional equation for `eulerStep`. -/
theorem eulerStep_def (p : SubstanceParams) (dt dose : ℝ) (x : SubstanceState) :
    eulerStep p dt dose x = x + dt • vectorField p dose x := rfl
@[simp, grind =] theorem eulerStep_conc (p : SubstanceParams) (dt dose : ℝ) (x : SubstanceState) :
    (eulerStep p dt dose x).conc = x.conc + dt * (p.k₁ * (p.k₇ * dose - x.conc)) := by
  simp [eulerStep_def]
@[simp, grind =] theorem eulerStep_concMem (p : SubstanceParams) (dt dose : ℝ)
    (x : SubstanceState) :
    (eulerStep p dt dose x).concMem = x.concMem + dt * (p.k₅ * (x.conc - x.concMem)) := by
  simp [eulerStep_def]
@[simp, grind =] theorem eulerStep_idealEffect (p : SubstanceParams) (dt dose : ℝ)
    (x : SubstanceState) :
    (eulerStep p dt dose x).idealEffect =
      x.idealEffect + dt * (p.k₂ * (p.k₆ * x.conc - x.idealEffect)) := by simp [eulerStep_def]
@[simp, grind =] theorem eulerStep_baselineEffect (p : SubstanceParams) (dt dose : ℝ)
    (x : SubstanceState) :
    (eulerStep p dt dose x).baselineEffect =
      x.baselineEffect + dt * (p.k₃ * (p.baseline₀ - p.k₄ * x.concMem - x.baselineEffect)) := by
  simp [eulerStep_def]
/-- Zero state and zero dose are fixed by `eulerStep` when `p.baseline₀ = 0`. -/
theorem eulerStep_zero_of_baseline₀_zero {p : SubstanceParams} (hp : p.baseline₀ = 0) (dt : ℝ) :
    eulerStep p dt 0 0 = 0 := by ext <;> simp [hp]
/-- Joint additivity of `eulerStep` in `(dose, x)` when `p.baseline₀ = 0`. -/
theorem eulerStep_add_of_baseline₀_zero {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (dt d₁ d₂ : ℝ) (x₁ x₂ : SubstanceState) :
    eulerStep p dt (d₁ + d₂) (x₁ + x₂) = eulerStep p dt d₁ x₁ + eulerStep p dt d₂ x₂ := by
  ext <;> simp [hp] <;> ring
/-- Joint homogeneity of `eulerStep` in `(dose, x)` when `p.baseline₀ = 0`. -/
theorem eulerStep_smul_of_baseline₀_zero {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (dt c dose : ℝ) (x : SubstanceState) :
    eulerStep p dt (c * dose) (c • x) = c • eulerStep p dt dose x := by
  ext <;> simp [hp] <;> ring

/-- Fixed-step forward Euler trajectory starting at `x₀` at time `t₀` with step `dt`. -/
def eulerTrajectory (p : SubstanceParams) (x₀ : SubstanceState) (t₀ dt : ℝ)
    (D : ℝ → ℝ) : ℕ → SubstanceState
  | 0 => x₀
  | n + 1 => eulerStep p dt (D (t₀ + (n : ℝ) * dt)) (eulerTrajectory p x₀ t₀ dt D n)
@[simp, grind =] theorem eulerTrajectory_zero (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ dt : ℝ) (D : ℝ → ℝ) : eulerTrajectory p x₀ t₀ dt D 0 = x₀ := rfl
@[simp, grind =] theorem eulerTrajectory_succ (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ dt : ℝ) (D : ℝ → ℝ) (n : ℕ) :
    eulerTrajectory p x₀ t₀ dt D (n + 1) =
      eulerStep p dt (D (t₀ + (n : ℝ) * dt)) (eulerTrajectory p x₀ t₀ dt D n) := rfl
/-- Definitional recurrence for `eulerTrajectory`. -/
theorem eulerTrajectory_def (p : SubstanceParams) (x₀ : SubstanceState) (t₀ dt : ℝ)
    (D : ℝ → ℝ) (n : ℕ) :
    eulerTrajectory p x₀ t₀ dt D n = match n with
      | 0 => x₀
      | m + 1 => eulerStep p dt (D (t₀ + (m : ℝ) * dt)) (eulerTrajectory p x₀ t₀ dt D m) := by
  cases n <;> rfl
/-- Step-addition semigroup property for `eulerTrajectory`. -/
theorem eulerTrajectory_add_steps (p : SubstanceParams) (x₀ : SubstanceState) (t₀ dt : ℝ)
    (D : ℝ → ℝ) (m n : ℕ) :
    eulerTrajectory p x₀ t₀ dt D (m + n) =
      eulerTrajectory p (eulerTrajectory p x₀ t₀ dt D m) (t₀ + (m : ℝ) * dt) dt D n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, eulerTrajectory_succ, eulerTrajectory_succ, ih]; congr 1; push_cast; ring_nf
/-- Zero initial state and zero dosing yield the zero Euler trajectory when `p.baseline₀ = 0`. -/
theorem eulerTrajectory_zero_of_baseline₀_zero {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (t₀ dt : ℝ) (n : ℕ) : eulerTrajectory p 0 t₀ dt 0 n = 0 := by
  induction n with | zero => simp | succ _ ih => simp [ih, eulerStep_zero_of_baseline₀_zero hp]
/-- Joint additivity of `eulerTrajectory` in `(x₀, D)` when `p.baseline₀ = 0`. -/
theorem eulerTrajectory_add_of_baseline₀_zero {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (x₁ x₂ : SubstanceState) (t₀ dt : ℝ) (D₁ D₂ : ℝ → ℝ) (n : ℕ) :
    eulerTrajectory p (x₁ + x₂) t₀ dt (D₁ + D₂) n =
      eulerTrajectory p x₁ t₀ dt D₁ n + eulerTrajectory p x₂ t₀ dt D₂ n := by
  induction n with | zero => simp | succ _ ih => simp [ih, eulerStep_add_of_baseline₀_zero hp]
/-- Joint homogeneity of `eulerTrajectory` in `(x₀, D)` when `p.baseline₀ = 0`. -/
theorem eulerTrajectory_smul_of_baseline₀_zero {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (c : ℝ) (x₀ : SubstanceState) (t₀ dt : ℝ) (D : ℝ → ℝ) (n : ℕ) :
    eulerTrajectory p (c • x₀) t₀ dt (fun t ↦ c * D t) n = c • eulerTrajectory p x₀ t₀ dt D n := by
  induction n with | zero => simp | succ _ ih => simp [ih, eulerStep_smul_of_baseline₀_zero hp]

/-- Global continuity of all four coordinates of the fixed-step Euler trajectory as functions of
the weekly dosing vector `d : Fin 7 → ℝ` for any schedule basis `φ`. -/
theorem continuous_eulerTrajectory_schedule (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ dt : ℝ) (φ : Fin 7 → ℝ → ℝ) (n : ℕ) :
    Continuous (fun d : Fin 7 → ℝ ↦
        (eulerTrajectory p x₀ t₀ dt (fun t ↦ ∑ j : Fin 7, d j * φ j t) n).conc) ∧
      Continuous (fun d : Fin 7 → ℝ ↦
        (eulerTrajectory p x₀ t₀ dt (fun t ↦ ∑ j : Fin 7, d j * φ j t) n).concMem) ∧
      Continuous (fun d : Fin 7 → ℝ ↦
        (eulerTrajectory p x₀ t₀ dt (fun t ↦ ∑ j : Fin 7, d j * φ j t) n).idealEffect) ∧
      Continuous (fun d : Fin 7 → ℝ ↦
        (eulerTrajectory p x₀ t₀ dt (fun t ↦ ∑ j : Fin 7, d j * φ j t) n).baselineEffect) := by
  induction n with
  | zero =>
    simp only [eulerTrajectory_zero]
    exact ⟨continuous_const, continuous_const, continuous_const, continuous_const⟩
  | succ k ih =>
    rcases ih with ⟨hc, hm, hf, heb⟩
    have hd : Continuous (fun d : Fin 7 → ℝ ↦ ∑ j : Fin 7, d j * φ j (t₀ + (k : ℝ) * dt)) := by
      fun_prop
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [eulerTrajectory_succ, eulerStep_conc,
      eulerStep_concMem, eulerStep_idealEffect, eulerStep_baselineEffect] <;> fun_prop

/-- Continuity of the evaluated Euler effect in `d : Fin 7 → ℝ` whenever `p.cHalf = ⊤`. -/
theorem continuous_effect_eulerTrajectory_of_cHalf_top {p : SubstanceParams}
    (hc : p.cHalf = ⊤) (x₀ : SubstanceState) (t₀ dt : ℝ) (φ : Fin 7 → ℝ → ℝ) (n : ℕ) :
    Continuous (fun d : Fin 7 → ℝ ↦
      effect p (eulerTrajectory p x₀ t₀ dt (fun t ↦ ∑ j : Fin 7, d j * φ j t) n)) := by
  simp_rw [effect_of_cHalf_top hc]
  have h := continuous_eulerTrajectory_schedule p x₀ t₀ dt φ n; exact h.2.2.2.add h.2.2.1

/-- Forward nonnegativity of `conc`, `concMem`, and `idealEffect` along the Euler trajectory under
standard nonnegativity and CFL step-size bounds. -/
theorem eulerTrajectory_nonneg {p : SubstanceParams} {x₀ : SubstanceState}
    {t₀ dt : ℝ} {D : ℝ → ℝ} {n : ℕ}
    (hdt : 0 ≤ dt) (hcfl₁ : dt * p.k₁ ≤ 1) (hcfl₂ : dt * p.k₂ ≤ 1) (hcfl₅ : dt * p.k₅ ≤ 1)
    (hk₁ : 0 ≤ p.k₁) (hk₂ : 0 ≤ p.k₂) (hk₅ : 0 ≤ p.k₅) (hk₆ : 0 ≤ p.k₆) (hk₇ : 0 ≤ p.k₇)
    (hc₀ : 0 ≤ x₀.conc) (hm₀ : 0 ≤ x₀.concMem) (hf₀ : 0 ≤ x₀.idealEffect)
    (hD : ∀ k < n, 0 ≤ D (t₀ + (k : ℝ) * dt)) :
    0 ≤ (eulerTrajectory p x₀ t₀ dt D n).conc ∧ 0 ≤ (eulerTrajectory p x₀ t₀ dt D n).concMem ∧
      0 ≤ (eulerTrajectory p x₀ t₀ dt D n).idealEffect := by
  induction n with
  | zero => exact ⟨hc₀, hm₀, hf₀⟩
  | succ m ih =>
    obtain ⟨hc, hm, hf⟩ := ih fun k hk ↦ hD k (Nat.lt_succ_of_lt hk)
    have hDm : 0 ≤ D (t₀ + (m : ℝ) * dt) := hD m (Nat.lt_succ_self m)
    simp only [eulerTrajectory_succ, eulerStep_conc, eulerStep_concMem, eulerStep_idealEffect]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg hdt (mul_nonneg hk₁ (mul_nonneg hk₇ hDm)),
      mul_nonneg (sub_nonneg.mpr hcfl₁) hc, mul_nonneg hdt (mul_nonneg hk₅ hc),
      mul_nonneg (sub_nonneg.mpr hcfl₅) hm, mul_nonneg hdt (mul_nonneg hk₂ (mul_nonneg hk₆ hc)),
      mul_nonneg (sub_nonneg.mpr hcfl₂) hf]

/-- Continuity on `s` of the evaluated Euler effect in `d : Fin 7 → ℝ` when the Euler memory
denominator stays nonzero. -/
theorem continuousOn_effect_eulerTrajectory {p : SubstanceParams} {s : Set (Fin 7 → ℝ)}
    (x₀ : SubstanceState) (t₀ dt : ℝ) (φ : Fin 7 → ℝ → ℝ) (n : ℕ)
    (hden : ∀ d ∈ s,
      1 + (eulerTrajectory p x₀ t₀ dt (fun t ↦ ∑ j : Fin 7, d j * φ j t) n).concMem *
        (p.cHalf⁻¹).toReal ≠ 0) :
    ContinuousOn (fun d : Fin 7 → ℝ ↦
      effect p (eulerTrajectory p x₀ t₀ dt (fun t ↦ ∑ j : Fin 7, d j * φ j t) n)) s := by
  simp_rw [effect_apply]
  obtain ⟨_, hm, hf, heb⟩ := continuous_eulerTrajectory_schedule p x₀ t₀ dt φ n
  exact heb.continuousOn.add (hf.continuousOn.div
    (continuousOn_const.add (hm.continuousOn.mul continuousOn_const)) hden)

/-- Dose monotonicity of the forward Euler trajectory when long-term tolerance is disabled
(`p.k₄ = 0`). -/
theorem eulerTrajectory_mono {p : SubstanceParams} {x₀ : SubstanceState}
    {t₀ dt : ℝ} {D₁ D₂ : ℝ → ℝ} {n : ℕ} (hk₄ : p.k₄ = 0)
    (hdt : 0 ≤ dt) (hcfl₁ : dt * p.k₁ ≤ 1) (hcfl₂ : dt * p.k₂ ≤ 1) (hcfl₅ : dt * p.k₅ ≤ 1)
    (hk₁ : 0 ≤ p.k₁) (hk₂ : 0 ≤ p.k₂) (hk₅ : 0 ≤ p.k₅) (hk₆ : 0 ≤ p.k₆) (hk₇ : 0 ≤ p.k₇)
    (hD : ∀ k < n, D₁ (t₀ + (k : ℝ) * dt) ≤ D₂ (t₀ + (k : ℝ) * dt)) :
    (eulerTrajectory p x₀ t₀ dt D₁ n).conc ≤ (eulerTrajectory p x₀ t₀ dt D₂ n).conc ∧
      (eulerTrajectory p x₀ t₀ dt D₁ n).concMem ≤ (eulerTrajectory p x₀ t₀ dt D₂ n).concMem ∧
      (eulerTrajectory p x₀ t₀ dt D₁ n).idealEffect ≤
        (eulerTrajectory p x₀ t₀ dt D₂ n).idealEffect ∧
      (eulerTrajectory p x₀ t₀ dt D₁ n).baselineEffect =
        (eulerTrajectory p x₀ t₀ dt D₂ n).baselineEffect := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl, le_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨hc, hm, hf, heb⟩ := ih fun k hk ↦ hD k (Nat.lt_succ_of_lt hk)
    have hDm : D₁ (t₀ + (m : ℝ) * dt) ≤ D₂ (t₀ + (m : ℝ) * dt) := hD m (Nat.lt_succ_self m)
    simp only [eulerTrajectory_succ, eulerStep_conc, eulerStep_concMem,
      eulerStep_idealEffect, eulerStep_baselineEffect, hk₄, zero_mul, sub_zero]
    refine ⟨?_, ?_, ?_, by rw [heb]⟩ <;> nlinarith [
      mul_nonneg hdt (mul_nonneg hk₁ (mul_nonneg hk₇ (sub_nonneg.mpr hDm))),
      mul_nonneg (sub_nonneg.mpr hcfl₁) (sub_nonneg.mpr hc),
      mul_nonneg hdt (mul_nonneg hk₅ (sub_nonneg.mpr hc)),
      mul_nonneg (sub_nonneg.mpr hcfl₅) (sub_nonneg.mpr hm),
      mul_nonneg hdt (mul_nonneg hk₂ (mul_nonneg hk₆ (sub_nonneg.mpr hc))),
      mul_nonneg (sub_nonneg.mpr hcfl₂) (sub_nonneg.mpr hf)]

/-- Monotonicity of `effect p` along the Euler trajectory when `HasNoTolerance p`. -/
theorem effect_eulerTrajectory_mono {p : SubstanceParams} {x₀ : SubstanceState}
    {t₀ dt : ℝ} {D₁ D₂ : ℝ → ℝ} {n : ℕ} (hp : HasNoTolerance p)
    (hdt : 0 ≤ dt) (hcfl₁ : dt * p.k₁ ≤ 1) (hcfl₂ : dt * p.k₂ ≤ 1) (hcfl₅ : dt * p.k₅ ≤ 1)
    (hk₁ : 0 ≤ p.k₁) (hk₂ : 0 ≤ p.k₂) (hk₅ : 0 ≤ p.k₅) (hk₆ : 0 ≤ p.k₆) (hk₇ : 0 ≤ p.k₇)
    (hD : ∀ k < n, D₁ (t₀ + (k : ℝ) * dt) ≤ D₂ (t₀ + (k : ℝ) * dt)) :
    effect p (eulerTrajectory p x₀ t₀ dt D₁ n) ≤ effect p (eulerTrajectory p x₀ t₀ dt D₂ n) := by
  obtain ⟨hk₄, hc⟩ := (hasNoTolerance_iff p).mp hp
  obtain ⟨_, _, hf, heb⟩ := eulerTrajectory_mono hk₄ hdt hcfl₁ hcfl₂ hcfl₅ hk₁ hk₂ hk₅ hk₆ hk₇ hD
  simp only [effect_of_cHalf_top hc]; linarith

/-! #### Convergence of forward Euler to `evolve` -/

private def stateErr (x y : SubstanceState) : ℝ :=
  |x.conc - y.conc| + |x.concMem - y.concMem| +
    |x.idealEffect - y.idealEffect| + |x.baselineEffect - y.baselineEffect|
private lemma stateErr_nonneg (x y : SubstanceState) : 0 ≤ stateErr x y := by
  dsimp [stateErr]; positivity

private lemma discrete_gronwall {e : ℕ → ℝ} {α β₀ β : ℝ} {N : ℕ}
    (hα : 0 ≤ α) (hβ₀ : 0 ≤ β₀) (hβ : 0 ≤ β) (he_nn : ∀ n ≤ N, 0 ≤ e n)
    (hstep : ∀ n < N, e (n + 1) ≤ (1 + α) * e n + (if n = 0 then β₀ else 0) + β) :
    ∀ n ≤ N, e n ≤ Real.exp ((n : ℝ) * α) * (e 0 + β₀ + (n : ℝ) * β) := by
  have hpow : ∀ n ≤ N, e n ≤ (1 + α) ^ n * (e 0 + β₀ + (n : ℝ) * β) := fun n hn ↦ by
    induction n with
    | zero => simpa using le_add_of_nonneg_right (a := e 0) hβ₀
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hn; have ihk := ih hk_le
      have h1a : 1 ≤ 1 + α := by linarith
      have hsk := hstep k hn
      cases k with
      | zero =>
        simp only [ite_true, zero_add, pow_one, Nat.cast_one, one_mul] at hsk ⊢
        nlinarith [he_nn 0 hk_le, le_mul_of_one_le_left hβ₀ h1a, le_mul_of_one_le_left hβ h1a]
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false, add_zero] at hsk
        have hble : β ≤ (1 + α) ^ (m + 2) * β := le_mul_of_one_le_left hβ (one_le_pow₀ h1a)
        have hmul := mul_le_mul_of_nonneg_left ihk (by positivity : 0 ≤ 1 + α)
        rw [← mul_assoc, show (1 + α) * (1 + α) ^ (m + 1) = (1 + α) ^ (m + 2) by ring] at hmul
        calc e (m + 1 + 1) ≤ (1 + α) * e (m + 1) + β := hsk
          _ ≤ (1 + α) ^ (m + 2) * (e 0 + β₀ + ((m + 1 : ℕ) : ℝ) * β) +
              (1 + α) ^ (m + 2) * β := by linarith
          _ = (1 + α) ^ (m + 2) * (e 0 + β₀ + ((m + 2 : ℕ) : ℝ) * β) := by push_cast; ring
  exact fun n hn ↦ (hpow n hn).trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α] : 1 + α ≤ Real.exp α)
      n).trans (by rw [← Real.exp_nat_mul])) (by have := he_nn 0 (Nat.zero_le N); positivity))

private lemma relaxFlow_lip_on_Icc {k y₀ a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hgCont : ContinuousOn g (Icc a b)) :
    ∃ M_y : ℝ, 0 ≤ M_y ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |relaxFlow k y₀ a g s - relaxFlow k y₀ a g t| ≤ M_y * |s - t| := by
  have hy := hasDerivWithinAt_relaxFlow_Icc (k := k) (y₀ := y₀) hab hgCont
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hgCont
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy.1
  refine ⟨|k| * (max Mg 0 + max My 0), by positivity, fun s hs t ht ↦ ?_⟩
  simpa only [Real.norm_eq_abs, dist_eq_norm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hy.2 (fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
        ((Real.norm_eq_abs _ ▸ hMg x hx).trans (le_max_left _ _))
        ((Real.norm_eq_abs _ ▸ hMy x hx).trans (le_max_left _ _)))) (abs_nonneg k))
      (convex_Icc a b) ht hs

private lemma relaxFlow_eq_of_eqOn_Ioo {k y₀ a s : ℝ} {g₁ g₂ : ℝ → ℝ}
    (has : a ≤ s) (hg : EqOn g₁ g₂ (Ioo a s)) :
    relaxFlow k y₀ a g₁ s = relaxFlow k y₀ a g₂ s := by
  rcases eq_or_lt_of_le has with rfl | _
  · simp
  · simp only [relaxFlow_apply]; congr 2; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ s} = 0)] with u hu hmem
    rw [uIoc_of_le has] at hmem; rw [hg ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩]

private lemma evolve_eq_of_eqOn_Ioo {p : SubstanceParams} {y₀ : SubstanceState}
    {a b : ℝ} {D₁ D₂ : ℝ → ℝ} (_hab : a ≤ b) (hD : EqOn D₁ D₂ (Ioo a b)) :
    ∀ s ∈ Icc a b, evolve p y₀ a D₁ s = evolve p y₀ a D₂ s := fun s hs ↦ by
  have hc : ∀ s ∈ Icc a b, (evolve p y₀ a D₁ s).conc = (evolve p y₀ a D₂ s).conc := fun s hs ↦
    relaxFlow_eq_of_eqOn_Ioo hs.1 fun u hu ↦ by rw [hD ⟨hu.1, hu.2.trans_le hs.2⟩]
  have hm : ∀ s ∈ Icc a b, (evolve p y₀ a D₁ s).concMem = (evolve p y₀ a D₂ s).concMem :=
    fun s hs ↦ relaxFlow_congr fun u hu ↦ by
      rw [uIcc_of_le hs.1] at hu; exact hc u ⟨hu.1, hu.2.trans hs.2⟩
  ext
  · exact hc s hs
  · exact hm s hs
  · exact relaxFlow_congr fun u hu ↦ by
      rw [uIcc_of_le hs.1] at hu; exact congrArg (p.k₆ * ·) (hc u ⟨hu.1, hu.2.trans hs.2⟩)
  · exact relaxFlow_congr fun u hu ↦ by
      rw [uIcc_of_le hs.1] at hu
      exact congrArg (fun m ↦ p.baseline₀ - p.k₄ * m) (hm u ⟨hu.1, hu.2.trans hs.2⟩)

private lemma mvt_relax_step' {k y₀ a b L_g M_y : ℝ} {g : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hab : a ≤ b) (hLg : 0 ≤ L_g) (hMy : 0 ≤ M_y)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (ht₁₂ : t₁ < t₂) (hgCont : ContinuousOn g (Icc a b))
    (hgLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g s - g t| ≤ L_g * |s - t|)
    (hLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |relaxFlow k y₀ a g s - relaxFlow k y₀ a g t| ≤ M_y * |s - t|) (u₁ g_u : ℝ) :
    |(u₁ + (t₂ - t₁) * (k * (g_u - u₁))) - relaxFlow k y₀ a g t₂| ≤
      |u₁ - relaxFlow k y₀ a g t₁| +
        (t₂ - t₁) * |k| * (|g_u - g t₁| + |u₁ - relaxFlow k y₀ a g t₁|) +
        (t₂ - t₁) ^ 2 * |k| * (L_g + M_y) := by
  let dt := t₂ - t₁; have hdt : 0 < dt := sub_pos.mpr ht₁₂; let y := relaxFlow k y₀ a g
  have hy := hasDerivWithinAt_relaxFlow_Icc (k := k) (y₀ := y₀) hab hgCont
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope y (fun ξ ↦ k * (g ξ - y ξ)) ht₁₂
    (hy.1.mono (Icc_subset_Icc ht₁.1 ht₂.2)) fun ξ hξ ↦ by
      have hξ' := Set.mem_Ioo.mp hξ
      exact (hy.2 ξ ⟨ht₁.1.trans hξ'.1.le, hξ'.2.le.trans ht₂.2⟩).hasDerivAt
        (Icc_mem_nhds (ht₁.1.trans_lt hξ'.1) (hξ'.2.trans_le ht₂.2))
  have hy₂ : y t₂ = y t₁ + dt * (k * (g ξ - y ξ)) := by
    rw [eq_div_iff (sub_ne_zero.mpr ht₁₂.ne')] at hsl; dsimp [dt]; linarith
  have hξ' := Set.mem_Ioo.mp hξ
  have hξm : ξ ∈ Icc a b := ⟨ht₁.1.trans hξ'.1.le, hξ'.2.le.trans ht₂.2⟩
  have hξd : |ξ - t₁| ≤ dt := by
    rw [abs_of_pos (sub_pos.mpr hξ'.1)]; dsimp [dt]; linarith [hξ'.2]
  have hg_err : |g t₁ - g ξ| ≤ L_g * dt :=
    (hgLip t₁ ht₁ ξ hξm).trans (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hξd) hLg)
  have hy_err : |y ξ - y t₁| ≤ M_y * dt :=
    (hLip ξ hξm t₁ ht₁).trans (mul_le_mul_of_nonneg_left hξd hMy)
  have hsum : |(g_u - g t₁) + (g t₁ - g ξ) + ((y t₁ - u₁) + (y ξ - y t₁))| ≤
      |g_u - g t₁| + |u₁ - y t₁| + (L_g + M_y) * dt := by
    have h1 := abs_add_le ((g_u - g t₁) + (g t₁ - g ξ)) ((y t₁ - u₁) + (y ξ - y t₁))
    have h2 := abs_add_le (g_u - g t₁) (g t₁ - g ξ)
    have h3 := abs_add_le (y t₁ - u₁) (y ξ - y t₁); rw [abs_sub_comm (y t₁) u₁] at h3; linarith
  change |(u₁ + dt * (k * (g_u - u₁))) - y t₂| ≤ _
  rw [show (u₁ + dt * (k * (g_u - u₁))) - y t₂ =
    (u₁ - y t₁) + dt * k * ((g_u - g t₁) + (g t₁ - g ξ) + ((y t₁ - u₁) + (y ξ - y t₁))) by
    rw [hy₂]; ring]
  have htri := abs_add_le (u₁ - y t₁) (dt * k * ((g_u - g t₁) + (g t₁ - g ξ) + ((y t₁ - u₁) +
    (y ξ - y t₁))))
  rw [abs_mul, abs_mul, abs_of_pos hdt] at htri
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ dt * |k|)
  linarith [show |u₁ - y t₁| + dt * |k| * (|g_u - g t₁| + |u₁ - y t₁| + (L_g + M_y) * dt) =
    |u₁ - y t₁| + dt * |k| * (|g_u - g t₁| + |u₁ - y t₁|) + dt ^ 2 * |k| * (L_g + M_y) by ring]

private lemma euler_step_algebra
    {k₁ k₂ k₃ k₄ k₅ k₆ k₇ dt u₁ u₂ u₃ u₄ y₁ y₂ y₃ y₄ y₁' y₂' y₃' y₄'
      du dc b₀ g_f1 g_eb1 d_bound R1 R2 R3 R4 : ℝ} (hdt : 0 ≤ dt)
    (hc : |(u₁ + dt * (k₁ * (k₇ * du - u₁))) - y₁'| ≤
      |u₁ - y₁| + dt * |k₁| * (|k₇ * du - k₇ * dc| + |u₁ - y₁|) + dt ^ 2 * |k₁| * R1)
    (hm : |(u₂ + dt * (k₅ * (u₁ - u₂))) - y₂'| ≤
      |u₂ - y₂| + dt * |k₅| * (|u₁ - y₁| + |u₂ - y₂|) + dt ^ 2 * |k₅| * R2)
    (hf : |(u₃ + dt * (k₂ * (k₆ * u₁ - u₃))) - y₃'| ≤
      |u₃ - y₃| + dt * |k₂| * (|k₆ * u₁ - g_f1| + |u₃ - y₃|) + dt ^ 2 * |k₂| * R3)
    (heb : |(u₄ + dt * (k₃ * (b₀ - k₄ * u₂ - u₄))) - y₄'| ≤
      |u₄ - y₄| + dt * |k₃| * (|b₀ - k₄ * u₂ - g_eb1| + |u₄ - y₄|) + dt ^ 2 * |k₃| * R4)
    (hgf : g_f1 = k₆ * y₁) (hgeb : g_eb1 = b₀ - k₄ * y₂)
    (hd : dt * |k₁| * (|k₇| * |du - dc|) ≤ d_bound) :
    (|(u₁ + dt * (k₁ * (k₇ * du - u₁))) - y₁'| + |(u₂ + dt * (k₅ * (u₁ - u₂))) - y₂'| +
        |(u₃ + dt * (k₂ * (k₆ * u₁ - u₃))) - y₃'| +
        |(u₄ + dt * (k₃ * (b₀ - k₄ * u₂ - u₄))) - y₄'|) ≤
      (1 + (|k₁| + |k₅| + |k₂| * (|k₆| + 1) + |k₃| * (|k₄| + 1)) * dt) *
          (|u₁ - y₁| + |u₂ - y₂| + |u₃ - y₃| + |u₄ - y₄|) +
        d_bound + dt ^ 2 * (|k₁| * R1 + |k₅| * R2 + |k₂| * R3 + |k₃| * R4) := by
  let L_x := |k₁| + |k₅| + |k₂| * (|k₆| + 1) + |k₃| * (|k₄| + 1)
  rw [show |k₇ * du - k₇ * dc| = |k₇| * |du - dc| by
    rw [show k₇ * du - k₇ * dc = k₇ * (du - dc) by ring, abs_mul]] at hc
  rw [show |k₆ * u₁ - g_f1| = |k₆| * |u₁ - y₁| by
    rw [hgf, show k₆ * u₁ - k₆ * y₁ = k₆ * (u₁ - y₁) by ring, abs_mul]] at hf
  rw [show |b₀ - k₄ * u₂ - g_eb1| = |k₄| * |u₂ - y₂| by
    rw [hgeb, show b₀ - k₄ * u₂ - (b₀ - k₄ * y₂) = (-k₄) * (u₂ - y₂) by ring,
      abs_mul, abs_neg]] at heb
  have hL : |k₁| * |u₁ - y₁| + |k₅| * (|u₁ - y₁| + |u₂ - y₂|) +
      |k₂| * (|k₆| * |u₁ - y₁| + |u₃ - y₃|) + |k₃| * (|k₄| * |u₂ - y₂| + |u₄ - y₄|) ≤
      L_x * (|u₁ - y₁| + |u₂ - y₂| + |u₃ - y₃| + |u₄ - y₄|) := by
    have h1 : |k₁| + |k₅| + |k₂| * |k₆| ≤ L_x := by
      dsimp [L_x]; linarith [abs_nonneg k₂, show 0 ≤ |k₃| * (|k₄| + 1) by positivity]
    have h2 : |k₅| + |k₃| * |k₄| ≤ L_x := by
      dsimp [L_x]; linarith [abs_nonneg k₁, abs_nonneg k₃, show 0 ≤ |k₂| * (|k₆| + 1) by positivity]
    have h3 : |k₂| ≤ L_x := by
      dsimp [L_x]; linarith [abs_nonneg k₁, abs_nonneg k₅, show 0 ≤ |k₂| * |k₆| by positivity,
        show 0 ≤ |k₃| * (|k₄| + 1) by positivity]
    have h4 : |k₃| ≤ L_x := by
      dsimp [L_x]; linarith [abs_nonneg k₁, abs_nonneg k₅,
        show 0 ≤ |k₂| * (|k₆| + 1) by positivity, show 0 ≤ |k₃| * |k₄| by positivity]
    nlinarith [abs_nonneg (u₁ - y₁), abs_nonneg (u₂ - y₂),
      abs_nonneg (u₃ - y₃), abs_nonneg (u₄ - y₄)]
  have hLm := mul_le_mul_of_nonneg_left hL hdt
  change _ ≤ _ + d_bound + dt ^ 2 * _
  rw [show (1 + L_x * dt) * (|u₁ - y₁| + |u₂ - y₂| + |u₃ - y₃| + |u₄ - y₄|) =
    (|u₁ - y₁| + |u₂ - y₂| + |u₃ - y₃| + |u₄ - y₄|) +
    dt * (L_x * (|u₁ - y₁| + |u₂ - y₂| + |u₃ - y₃| + |u₄ - y₄|)) by ring]
  simp only [mul_add, mul_assoc] at hc hm hf heb hLm ⊢; linarith only [hc, hm, hf, heb, hd, hLm]

private lemma euler_cascade_error_aux {p : SubstanceParams} {y₀ : SubstanceState}
    {a b L_D δ₀ M_c M_m M_f M_eb L_x L_d R : ℝ} {D_cont g_c g_f g_eb : ℝ → ℝ}
    (hab : a < b) (hL_D : 0 ≤ L_D) (hδ₀ : 0 ≤ δ₀)
    (hMc_nn : 0 ≤ M_c) (hMm_nn : 0 ≤ M_m) (hMf_nn : 0 ≤ M_f) (hMeb_nn : 0 ≤ M_eb)
    (hLx_eq : L_x = |p.k₁| + |p.k₅| + |p.k₂| * (|p.k₆| + 1) + |p.k₃| * (|p.k₄| + 1))
    (hLd_eq : L_d = |p.k₁| * |p.k₇|)
    (hR_eq : R = |p.k₁| * (|p.k₇| * L_D + M_c) + |p.k₅| * (M_c + M_m) +
      |p.k₂| * (|p.k₆| * M_c + M_f) + |p.k₃| * (|p.k₄| * M_m + M_eb))
    (hgcCont : ContinuousOn g_c (Icc a b))
    (hgc1 : ContinuousOn (relaxFlow p.k₁ y₀.conc a g_c) (Icc a b))
    (hgfCont : ContinuousOn g_f (Icc a b)) (hgebCont : ContinuousOn g_eb (Icc a b))
    (hg_c : g_c = fun s ↦ p.k₇ * D_cont s)
    (hg_f : g_f = fun s ↦ p.k₆ * relaxFlow p.k₁ y₀.conc a g_c s)
    (hg_eb : g_eb = fun s ↦ p.baseline₀ - p.k₄ *
      relaxFlow p.k₅ y₀.concMem a (relaxFlow p.k₁ y₀.conc a g_c) s)
    (hgcLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g_c s - g_c t| ≤ (|p.k₇| * L_D) * |s - t|)
    (hMc_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |relaxFlow p.k₁ y₀.conc a g_c s - relaxFlow p.k₁ y₀.conc a g_c t| ≤ M_c * |s - t|)
    (hMm_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |relaxFlow p.k₅ y₀.concMem a (relaxFlow p.k₁ y₀.conc a g_c) s -
        relaxFlow p.k₅ y₀.concMem a (relaxFlow p.k₁ y₀.conc a g_c) t| ≤ M_m * |s - t|)
    (hgfLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g_f s - g_f t| ≤ (|p.k₆| * M_c) * |s - t|)
    (hMf_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |relaxFlow p.k₂ y₀.idealEffect a g_f s - relaxFlow p.k₂ y₀.idealEffect a g_f t| ≤
        M_f * |s - t|)
    (hgebLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |g_eb s - g_eb t| ≤ (|p.k₄| * M_m) * |s - t|)
    (hMeb_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |relaxFlow p.k₃ y₀.baselineEffect a g_eb s - relaxFlow p.k₃ y₀.baselineEffect a g_eb t| ≤
        M_eb * |s - t|)
    {x₀ : SubstanceState} {D : ℝ → ℝ} {N : ℕ} (hN : 0 < N) (hDa : |D a - D_cont a| ≤ δ₀)
    (hDn : ∀ n, 0 < n → n < N → D (a + (n : ℝ) * ((b - a) / N)) =
      D_cont (a + (n : ℝ) * ((b - a) / N)))
    (hEv : ∀ s ∈ Icc a b, evolve p y₀ a D s = evolve p y₀ a D_cont s) {n : ℕ} (hn : n ≤ N) :
    stateErr (eulerTrajectory p x₀ a ((b - a) / N) D n)
        (evolve p y₀ a D (a + (n : ℝ) * ((b - a) / N))) ≤
      Real.exp (L_x * (b - a)) * max 1 ((b - a) * L_d * δ₀ + (b - a) ^ 2 * R) *
        (stateErr x₀ y₀ + 1 / (N : ℝ)) := by
  let dt := (b - a) / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdt_pos : 0 < dt := div_pos (sub_pos.mpr hab) hN_pos
  have hgrid : ∀ m ≤ N, a + (m : ℝ) * dt ∈ Icc a b := fun m hm ↦ by
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hdt_pos.le), ?_⟩
    have hm' : (m : ℝ) * dt ≤ (N : ℝ) * dt :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hdt_pos.le
    have hNdt : (N : ℝ) * dt = b - a := mul_div_cancel₀ _ hN_pos.ne'; linarith
  have hyc : ∀ s, relaxFlow p.k₁ y₀.conc a g_c s = (evolve p y₀ a D_cont s).conc := fun s ↦ by
    rw [evolve_conc, hg_c]
  have hym : ∀ s, relaxFlow p.k₅ y₀.concMem a (relaxFlow p.k₁ y₀.conc a g_c) s =
      (evolve p y₀ a D_cont s).concMem := fun s ↦ by
    rw [evolve_concMem]; exact congrArg (fun f ↦ relaxFlow p.k₅ y₀.concMem a f s) (funext hyc)
  have hyf : ∀ s, relaxFlow p.k₂ y₀.idealEffect a g_f s = (evolve p y₀ a D_cont s).idealEffect :=
    fun s ↦ by
      rw [evolve_idealEffect, hg_f]
      exact congrArg (fun f ↦ relaxFlow p.k₂ y₀.idealEffect a (fun u ↦ p.k₆ * f u) s) (funext hyc)
  have hyeb : ∀ s, relaxFlow p.k₃ y₀.baselineEffect a g_eb s =
      (evolve p y₀ a D_cont s).baselineEffect := fun s ↦ by
    rw [evolve_baselineEffect, hg_eb]
    exact congrArg (fun f ↦ relaxFlow p.k₃ y₀.baselineEffect a (fun u ↦ p.baseline₀ - p.k₄ * f u) s)
      (funext hym)
  let e : ℕ → ℝ := fun m ↦
    stateErr (eulerTrajectory p x₀ a dt D m) (evolve p y₀ a D_cont (a + (m : ℝ) * dt))
  have hstep_gen : ∀ m < N,
      e (m + 1) ≤ (1 + L_x * dt) * e m + (if m = 0 then dt * L_d * δ₀ else 0) + dt ^ 2 * R := by
    intro m hm
    let t₁ := a + (m : ℝ) * dt; let t₂ := a + ((m + 1 : ℕ) : ℝ) * dt
    have ht₁₂ : t₁ < t₂ := by simp only [t₁, t₂, Nat.cast_add, Nat.cast_one]; linarith
    have ht₁ : t₁ ∈ Icc a b := hgrid m hm.le; have ht₂ : t₂ ∈ Icc a b := hgrid (m + 1) hm
    have hdt_eq : t₂ - t₁ = dt := by simp only [t₁, t₂, Nat.cast_add, Nat.cast_one]; ring
    let u := eulerTrajectory p x₀ a dt D m
    have hc := mvt_relax_step' hab.le (by positivity) hMc_nn ht₁ ht₂ ht₁₂ hgcCont hgcLip hMc_lip
      u.conc (p.k₇ * D t₁)
    have hm_s := mvt_relax_step' hab.le hMc_nn hMm_nn ht₁ ht₂ ht₁₂ hgc1 hMc_lip hMm_lip
      u.concMem u.conc
    have hf := mvt_relax_step' hab.le (by positivity) hMf_nn ht₁ ht₂ ht₁₂ hgfCont hgfLip hMf_lip
      u.idealEffect (p.k₆ * u.conc)
    have heb := mvt_relax_step' hab.le (by positivity) hMeb_nn ht₁ ht₂ ht₁₂ hgebCont hgebLip
      hMeb_lip u.baselineEffect (p.baseline₀ - p.k₄ * u.concMem)
    rw [hdt_eq, hyc t₁, hyc t₂] at hc; rw [hdt_eq, hym t₁, hym t₂, hyc t₁] at hm_s
    rw [hdt_eq, hyf t₁, hyf t₂] at hf; rw [hdt_eq, hyeb t₁, hyeb t₂] at heb
    have hD_err : dt * |p.k₁| * (|p.k₇| * |D t₁ - D_cont t₁|) ≤
        if m = 0 then dt * L_d * δ₀ else 0 := by
      cases m with
      | zero =>
        simp only [ite_true, t₁, Nat.cast_zero, zero_mul, add_zero]
        calc dt * |p.k₁| * (|p.k₇| * |D a - D_cont a|) = dt * L_d * |D a - D_cont a| := by
              rw [hLd_eq]; ring
          _ ≤ dt * L_d * δ₀ := mul_le_mul_of_nonneg_left hDa (by rw [hLd_eq]; positivity)
      | succ k =>
        simp only [Nat.succ_ne_zero, ite_false]
        have heq_d : D t₁ = D_cont t₁ := hDn (k + 1) (Nat.succ_pos k) hm
        simp [heq_d]
    have hstep_alg := euler_step_algebra hdt_pos.le
      (by simpa only [congrFun hg_c t₁, mul_assoc] using hc) (by simpa only [mul_assoc] using hm_s)
      (by simpa only [mul_assoc] using hf) (by simpa only [mul_assoc] using heb)
      (by rw [congrFun hg_f t₁, hyc t₁]) (by rw [congrFun hg_eb t₁, hym t₁]) hD_err
    rw [hLx_eq, hR_eq]
    change stateErr (eulerStep p dt (D t₁) u) (evolve p y₀ a D_cont t₂) ≤
      (1 + (|p.k₁| + |p.k₅| + |p.k₂| * (|p.k₆| + 1) + |p.k₃| * (|p.k₄| + 1)) * dt) *
        stateErr u (evolve p y₀ a D_cont t₁) + (if m = 0 then dt * L_d * δ₀ else 0) +
        dt ^ 2 * (|p.k₁| * (|p.k₇| * L_D + M_c) + |p.k₅| * (M_c + M_m) +
          |p.k₂| * (|p.k₆| * M_c + M_f) + |p.k₃| * (|p.k₄| * M_m + M_eb))
    simpa only [stateErr, eulerStep_conc, eulerStep_concMem, eulerStep_idealEffect,
      eulerStep_baselineEffect, mul_assoc] using hstep_alg
  have hLx_nn : 0 ≤ L_x := by rw [hLx_eq]; positivity
  have hLd_nn : 0 ≤ L_d := by rw [hLd_eq]; positivity
  have hR_nn : 0 ≤ R := by rw [hR_eq]; positivity
  have hgr := discrete_gronwall (e := e) (mul_nonneg hLx_nn hdt_pos.le)
    (mul_nonneg (mul_nonneg hdt_pos.le hLd_nn) hδ₀) (mul_nonneg (sq_nonneg dt) hR_nn)
    (fun m _ ↦ stateErr_nonneg _ _) hstep_gen n hn
  rw [show e 0 = stateErr x₀ y₀ by
    simp only [e, Nat.cast_zero, zero_mul, add_zero, eulerTrajectory_zero, evolve_init]] at hgr
  have hNdt : (N : ℝ) * dt = b - a := mul_div_cancel₀ _ hN_pos.ne'
  have hNdt2 : (N : ℝ) * dt ^ 2 = (b - a) ^ 2 / (N : ℝ) := by dsimp [dt]; field_simp [hN_pos.ne']
  have hnα : (n : ℝ) * (L_x * dt) ≤ L_x * (b - a) := by
    have : (n : ℝ) ≤ N := Nat.cast_le.mpr hn
    calc (n : ℝ) * (L_x * dt) ≤ (N : ℝ) * (L_x * dt) := by gcongr
      _ = L_x * (b - a) := by rw [← mul_assoc, mul_comm (N : ℝ) L_x, mul_assoc, hNdt]
  have hnβ : (n : ℝ) * (dt ^ 2 * R) ≤ (b - a) ^ 2 * R / (N : ℝ) := by
    have : (n : ℝ) ≤ N := Nat.cast_le.mpr hn
    calc (n : ℝ) * (dt ^ 2 * R) ≤ (N : ℝ) * (dt ^ 2 * R) := by gcongr
      _ = (b - a) ^ 2 * R / (N : ℝ) := by rw [← mul_assoc, hNdt2]; ring
  let E_x := Real.exp (L_x * (b - a)); let C_inv := (b - a) * L_d * δ₀ + (b - a) ^ 2 * R
  have hinner : stateErr x₀ y₀ + dt * L_d * δ₀ + (n : ℝ) * (dt ^ 2 * R) ≤
      stateErr x₀ y₀ + C_inv * (1 / (N : ℝ)) := by
    have hc1 : dt * L_d * δ₀ + (b - a) ^ 2 * R / (N : ℝ) = C_inv * (1 / (N : ℝ)) := by
      dsimp [dt, C_inv]; ring
    linarith
  have hnn_rhs : 0 ≤ stateErr x₀ y₀ + dt * L_d * δ₀ + (n : ℝ) * (dt ^ 2 * R) :=
    add_nonneg (add_nonneg (stateErr_nonneg _ _) (mul_nonneg (mul_nonneg hdt_pos.le hLd_nn) hδ₀))
      (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (sq_nonneg dt) hR_nn))
  rw [hEv _ (hgrid n hn)]
  calc e n ≤ Real.exp ((n : ℝ) * (L_x * dt)) * (stateErr x₀ y₀ + dt * L_d * δ₀ +
        (n : ℝ) * (dt ^ 2 * R)) := hgr
    _ ≤ E_x * (stateErr x₀ y₀ + C_inv * (1 / (N : ℝ))) :=
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hnα) hnn_rhs).trans
          (mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le)
    _ ≤ E_x * max 1 C_inv * (stateErr x₀ y₀ + 1 / (N : ℝ)) := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [le_mul_of_one_le_left (stateErr_nonneg x₀ y₀) (le_max_left (1 : ℝ) C_inv),
          mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) C_inv) (by positivity : 0 ≤ 1 / (N : ℝ))]

private lemma euler_cascade_error {p : SubstanceParams} {y₀ : SubstanceState}
    {a b L_D δ₀ : ℝ} {D_cont : ℝ → ℝ} (hab : a < b) (hL_D : 0 ≤ L_D) (hδ₀ : 0 ≤ δ₀)
    (hDcCont : ContinuousOn D_cont (Icc a b))
    (hDcLip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |D_cont s - D_cont t| ≤ L_D * |s - t|) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {x₀ : SubstanceState} {D : ℝ → ℝ} {N : ℕ}, 0 < N →
      |D a - D_cont a| ≤ δ₀ →
      (∀ n, 0 < n → n < N → D (a + (n : ℝ) * ((b - a) / N)) =
        D_cont (a + (n : ℝ) * ((b - a) / N))) →
      (∀ s ∈ Icc a b, evolve p y₀ a D s = evolve p y₀ a D_cont s) →
      ∀ n ≤ N,
        stateErr (eulerTrajectory p x₀ a ((b - a) / N) D n)
          (evolve p y₀ a D (a + (n : ℝ) * ((b - a) / N))) ≤
        K * (stateErr x₀ y₀ + 1 / (N : ℝ)) := by
  let g_c : ℝ → ℝ := fun s ↦ p.k₇ * D_cont s
  have hgcCont : ContinuousOn g_c (Icc a b) := continuousOn_const.mul hDcCont
  have hy_c := hasDerivWithinAt_relaxFlow_Icc (k := p.k₁) (y₀ := y₀.conc) hab.le hgcCont
  obtain ⟨M_c, hMc_nn, hMc_lip⟩ := relaxFlow_lip_on_Icc (k := p.k₁) (y₀ := y₀.conc) hab.le hgcCont
  obtain ⟨M_m, hMm_nn, hMm_lip⟩ := relaxFlow_lip_on_Icc (k := p.k₅) (y₀ := y₀.concMem) hab.le hy_c.1
  let g_f : ℝ → ℝ := fun s ↦ p.k₆ * relaxFlow p.k₁ y₀.conc a g_c s
  have hgfCont : ContinuousOn g_f (Icc a b) := continuousOn_const.mul hy_c.1
  obtain ⟨M_f, hMf_nn, hMf_lip⟩ := relaxFlow_lip_on_Icc (k := p.k₂) (y₀ := y₀.idealEffect)
    hab.le hgfCont
  let g_eb : ℝ → ℝ := fun s ↦ p.baseline₀ - p.k₄ *
    relaxFlow p.k₅ y₀.concMem a (relaxFlow p.k₁ y₀.conc a g_c) s
  have hy_m := hasDerivWithinAt_relaxFlow_Icc (k := p.k₅) (y₀ := y₀.concMem) hab.le hy_c.1
  have hgebCont : ContinuousOn g_eb (Icc a b) :=
    continuousOn_const.sub (continuousOn_const.mul hy_m.1)
  obtain ⟨M_eb, hMeb_nn, hMeb_lip⟩ := relaxFlow_lip_on_Icc (k := p.k₃) (y₀ := y₀.baselineEffect)
    hab.le hgebCont
  exact ⟨_, by positivity, fun hN hDa hDn hEv n hn ↦
    euler_cascade_error_aux hab hL_D hδ₀ hMc_nn hMm_nn hMf_nn hMeb_nn rfl rfl rfl
      hgcCont hy_c.1 hgfCont hgebCont rfl rfl rfl
      (fun s hs t ht ↦ by
        rw [show g_c s - g_c t = p.k₇ * (D_cont s - D_cont t) by dsimp [g_c]; ring,
          abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hDcLip s hs t ht) (abs_nonneg _))
      hMc_lip hMm_lip
      (fun s hs t ht ↦ by
        rw [show g_f s - g_f t = p.k₆ * (relaxFlow p.k₁ y₀.conc a g_c s -
          relaxFlow p.k₁ y₀.conc a g_c t) by dsimp [g_f]; ring, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hMc_lip s hs t ht) (abs_nonneg _))
      hMf_lip
      (fun s hs t ht ↦ by
        rw [show g_eb s - g_eb t = (-p.k₄) * (relaxFlow p.k₅ y₀.concMem a
          (relaxFlow p.k₁ y₀.conc a g_c) s - relaxFlow p.k₅ y₀.concMem a
          (relaxFlow p.k₁ y₀.conc a g_c) t) by dsimp [g_eb]; ring, abs_mul, abs_neg, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hMm_lip s hs t ht) (abs_nonneg _))
      hMeb_lip hN hDa hDn hEv hn⟩

private lemma tendsto_coords_of_stateErr {u : ℕ → SubstanceState} {y : SubstanceState}
    (h : Tendsto (fun N ↦ stateErr (u N) y) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (u N).conc) atTop (𝓝 y.conc) ∧
      Tendsto (fun N ↦ (u N).concMem) atTop (𝓝 y.concMem) ∧
      Tendsto (fun N ↦ (u N).idealEffect) atTop (𝓝 y.idealEffect) ∧
      Tendsto (fun N ↦ (u N).baselineEffect) atTop (𝓝 y.baselineEffect) := by
  have squeeze : ∀ (f : ℕ → ℝ) (l : ℝ), (∀ N, |f N - l| ≤ stateErr (u N) y) →
      Tendsto f atTop (𝓝 l) := fun f l hle ↦ tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hle))
  refine ⟨squeeze _ _ fun N ↦ ?_, squeeze _ _ fun N ↦ ?_, squeeze _ _ fun N ↦ ?_,
      squeeze _ _ fun N ↦ ?_⟩ <;> dsimp [stateErr] <;>
    linarith [abs_nonneg ((u N).conc - y.conc), abs_nonneg ((u N).concMem - y.concMem),
      abs_nonneg ((u N).idealEffect - y.idealEffect),
      abs_nonneg ((u N).baselineEffect - y.baselineEffect)]

/-- Global coordinatewise convergence of fixed-step forward Euler on `[a, b]` (`a < b`) to `evolve`
whenever the dosing schedule `D` is Lipschitz on `[a, b]`. -/
theorem tendsto_eulerTrajectory_of_lipschitzOn {p : SubstanceParams} {x₀ : SubstanceState}
    {a b : ℝ} {L : NNReal} {D : ℝ → ℝ} (hab : a < b) (hD : LipschitzOnWith L D (Icc a b)) :
    Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ a ((b - a) / N) D N).conc)
        atTop (𝓝 (evolve p x₀ a D b).conc) ∧
      Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ a ((b - a) / N) D N).concMem)
        atTop (𝓝 (evolve p x₀ a D b).concMem) ∧
      Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ a ((b - a) / N) D N).idealEffect)
        atTop (𝓝 (evolve p x₀ a D b).idealEffect) ∧
      Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ a ((b - a) / N) D N).baselineEffect)
        atTop (𝓝 (evolve p x₀ a D b).baselineEffect) := by
  obtain ⟨K, _, hK⟩ := euler_cascade_error (p := p) (y₀ := x₀) hab L.coe_nonneg le_rfl
    hD.continuousOn (fun s hs t ht ↦ by simpa [Real.dist_eq] using hD.dist_le_mul s hs t ht)
  refine tendsto_coords_of_stateErr (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).const_mul K) (Eventually.of_forall fun _ ↦ stateErr_nonneg _ _)
    (eventually_atTop.mpr ⟨1, fun (N : ℕ) (hN : 1 ≤ N) ↦ by
      have hpt : a + (N : ℝ) * ((b - a) / N) = b := by
        field_simp [(Nat.cast_pos.mpr hN).ne']; ring
      simpa [hpt, stateErr] using
        hK (x₀ := x₀) hN (by simp) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) N le_rfl⟩))

/-- Global coordinatewise convergence of fixed-step forward Euler on `[a, b]` (`a < b`) to `evolve`
under a constant dosing schedule `D = fun _ ↦ c`. -/
theorem tendsto_eulerTrajectory_const {p : SubstanceParams} {x₀ : SubstanceState}
    {a b c : ℝ} (hab : a < b) :
    Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ a ((b - a) / N) (fun _ ↦ c) N).conc)
        atTop (𝓝 (evolve p x₀ a (fun _ ↦ c) b).conc) ∧
      Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ a ((b - a) / N) (fun _ ↦ c) N).concMem)
        atTop (𝓝 (evolve p x₀ a (fun _ ↦ c) b).concMem) ∧
      Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ a ((b - a) / N) (fun _ ↦ c) N).idealEffect)
        atTop (𝓝 (evolve p x₀ a (fun _ ↦ c) b).idealEffect) ∧
      Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ a ((b - a) / N) (fun _ ↦ c) N).baselineEffect)
        atTop (𝓝 (evolve p x₀ a (fun _ ↦ c) b).baselineEffect) :=
  tendsto_eulerTrajectory_of_lipschitzOn hab (LipschitzWith.const c).lipschitzOnWith

/-- Global coordinatewise convergence of fixed-step forward Euler across `M` uniform subintervals
`[q * h, (q + 1) * h]` (`h > 0`) on each open interior `(q * h, (q + 1) * h)` of which `D` is
constant (allowing boundary jumps at grid endpoints). -/
theorem tendsto_eulerTrajectory_piecewise_const {p : SubstanceParams} {x₀ : SubstanceState}
    {h : ℝ} {D : ℝ → ℝ} (hh : 0 < h) (hD_loc : LocallyIntegrable D volume) :
    ∀ M : ℕ,
      (∀ q < M, ∃ c : ℝ, ∀ t ∈ Ioo ((q : ℝ) * h) (((q + 1 : ℕ) : ℝ) * h), D t = c) →
      Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ 0 (h / N) D (M * N)).conc)
          atTop (𝓝 (evolve p x₀ 0 D ((M : ℝ) * h)).conc) ∧
        Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ 0 (h / N) D (M * N)).concMem)
          atTop (𝓝 (evolve p x₀ 0 D ((M : ℝ) * h)).concMem) ∧
        Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ 0 (h / N) D (M * N)).idealEffect)
          atTop (𝓝 (evolve p x₀ 0 D ((M : ℝ) * h)).idealEffect) ∧
        Tendsto (fun N : ℕ ↦ (eulerTrajectory p x₀ 0 (h / N) D (M * N)).baselineEffect)
          atTop (𝓝 (evolve p x₀ 0 D ((M : ℝ) * h)).baselineEffect) := by
  have hmain : ∀ M : ℕ,
      (∀ q < M, ∃ c : ℝ, ∀ t ∈ Ioo ((q : ℝ) * h) (((q + 1 : ℕ) : ℝ) * h), D t = c) →
      Tendsto (fun N : ℕ ↦ stateErr (eulerTrajectory p x₀ 0 (h / N) D (M * N))
        (evolve p x₀ 0 D ((M : ℝ) * h))) atTop (𝓝 0) := fun M ↦ by
    induction M with
    | zero => intro _; simp [stateErr, evolve_init]
    | succ m ih =>
      intro hconst
      have ihm := ih fun q hq ↦ hconst q (Nat.lt_succ_of_lt hq)
      obtain ⟨c, hc⟩ := hconst m (Nat.lt_succ_self m)
      let t₁ : ℝ := (m : ℝ) * h; let t₂ : ℝ := ((m + 1 : ℕ) : ℝ) * h
      have ht₁₂ : t₁ < t₂ := by simp only [t₁, t₂, Nat.cast_add, Nat.cast_one]; linarith
      have hdt_eq : t₂ - t₁ = h := by simp only [t₁, t₂, Nat.cast_add, Nat.cast_one]; ring
      let y₁ := evolve p x₀ 0 D t₁
      obtain ⟨K, _, hK⟩ := euler_cascade_error (p := p) (y₀ := y₁) (a := t₁) (b := t₂)
        (L_D := 0) (δ₀ := |D t₁ - c|) (D_cont := fun _ ↦ c) ht₁₂ le_rfl (abs_nonneg _)
        continuousOn_const (fun _ _ _ _ ↦ by simp)
      have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          tendsto_natCast_atTop_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (ihm.add hinv).const_mul K)
        (Eventually.of_forall fun _ ↦ stateErr_nonneg _ _)
        (eventually_atTop.mpr ⟨1, fun (N : ℕ) (hN : 1 ≤ N) ↦ by
          have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
          have hstart : (0 : ℝ) + ((m * N : ℕ) : ℝ) * (h / N) = t₁ := by
            dsimp [t₁]; push_cast; field_simp [hN_ne]; ring
          have hend : t₁ + (N : ℝ) * (h / N) = t₂ := by
            dsimp [t₁, t₂]; push_cast; field_simp [hN_ne]
          have herr := hK (x₀ := eulerTrajectory p x₀ 0 (h / N) D (m * N)) (D := D) hN
            le_rfl (fun k hk0 hkN ↦ hc _ ⟨by
                rw [hdt_eq]; exact lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr hk0)
                  (div_pos hh (Nat.cast_pos.mpr hN))),
              by rw [hdt_eq]
                 have hk' : (k : ℝ) * (h / N) < (N : ℝ) * (h / N) :=
                   mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkN) (div_pos hh (Nat.cast_pos.mpr hN))
                 have hNdt : (N : ℝ) * (h / N) = h := mul_div_cancel₀ _ hN_ne
                 have ht2' : t₂ = t₁ + h := by simp only [t₁, t₂, Nat.cast_add, Nat.cast_one]; ring
                 linarith⟩)
            (evolve_eq_of_eqOn_Ioo ht₁₂.le fun s hs ↦ hc s hs) N le_rfl
          rw [hdt_eq, hend] at herr
          rw [show (m + 1) * N = m * N + N by ring, eulerTrajectory_add_steps, hstart,
            (evolve_trans p x₀ 0 t₁ t₂ hD_loc).symm]
          simpa [one_div] using herr⟩)
  exact fun M hconst ↦ tendsto_coords_of_stateErr (hmain M hconst)

/-! ### 2. Three-week caffeine schedule, objective function, and constraint sets -/

/-- Unit-cup 15-minute noon dosing basis function on day `j` of each of the three weeks. -/
noncomputable def dayWindowBasis (j : Fin 7) (t : ℝ) : ℝ :=
  ∑ w ∈ Finset.range 3,
    if t ∈ Set.Icc (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720)
        (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 735)
    then (1e5 : ℝ) / 15 else 0
theorem dayWindowBasis_def (j : Fin 7) (t : ℝ) :
    dayWindowBasis j t = ∑ w ∈ Finset.range 3,
      if t ∈ Set.Icc (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720)
          (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 735)
      then (1e5 : ℝ) / 15 else 0 := rfl
theorem dayWindowBasis_nonneg (j : Fin 7) (t : ℝ) : 0 ≤ dayWindowBasis j t :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
theorem locallyIntegrable_dayWindowBasis (j : Fin 7) :
    LocallyIntegrable (dayWindowBasis j) volume := by
  classical
  have hsum : dayWindowBasis j = fun t ↦ ∑ w ∈ Finset.range 3,
      (Set.Icc (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720)
        (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 735)).indicator
        (fun _ ↦ (1e5 : ℝ) / 15) t := by ext t; simp [dayWindowBasis_def, Set.indicator_apply]
  rw [hsum]
  exact locallyIntegrable_finsetSum _ fun _ _ ↦
    (locallyIntegrable_const ((1e5 : ℝ) / 15)).indicator measurableSet_Icc

/-- Weekly-periodic three-week dosing schedule administering `d i` cups on weekday `i`. -/
noncomputable def weeklyScheduleDose (d : Fin 7 → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin 7, d j * dayWindowBasis j t
theorem weeklyScheduleDose_def (d : Fin 7 → ℝ) (t : ℝ) :
    weeklyScheduleDose d t = ∑ j : Fin 7, d j * dayWindowBasis j t := rfl
theorem weeklyScheduleDose_zero (t : ℝ) : weeklyScheduleDose 0 t = 0 := by
  simp [weeklyScheduleDose_def]
theorem weeklyScheduleDose_add (d₁ d₂ : Fin 7 → ℝ) :
    weeklyScheduleDose (d₁ + d₂) = weeklyScheduleDose d₁ + weeklyScheduleDose d₂ := by
  ext t; simp [weeklyScheduleDose_def, add_mul, Finset.sum_add_distrib]
theorem weeklyScheduleDose_smul (c : ℝ) (d : Fin 7 → ℝ) (t : ℝ) :
    weeklyScheduleDose (c • d) t = c * weeklyScheduleDose d t := by
  simp [weeklyScheduleDose_def, Finset.mul_sum, mul_assoc]
theorem weeklyScheduleDose_nonneg {d : Fin 7 → ℝ} (hd : ∀ j, 0 ≤ d j) (t : ℝ) :
    0 ≤ weeklyScheduleDose d t :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (dayWindowBasis_nonneg j t)
theorem locallyIntegrable_weeklyScheduleDose (d : Fin 7 → ℝ) :
    LocallyIntegrable (weeklyScheduleDose d) volume := by
  rw [show weeklyScheduleDose d = fun t ↦ ∑ j : Fin 7, d j • dayWindowBasis j t from rfl]
  exact locallyIntegrable_finsetSum _ fun j _ ↦ (locallyIntegrable_dayWindowBasis j).smul (d j)
@[simp] theorem weeklyScheduleDose_pi_single (j : Fin 7) (t : ℝ) :
    weeklyScheduleDose (Pi.single j 1) t = dayWindowBasis j t := by
  classical
  simp [weeklyScheduleDose_def, Pi.single_apply]

private lemma dayWindowBasis_const_on_quarterHour (j : Fin 7) (q : ℕ) :
    ∃ c : ℝ, ∀ t ∈ Ioo ((q : ℝ) * 15) (((q + 1 : ℕ) : ℝ) * 15), dayWindowBasis j t = c := by
  classical
  refine ⟨∑ _w ∈ Finset.filter (fun w ↦ 96 * (7 * w + j.val) + 48 = q) (Finset.range 3),
    (1e5 : ℝ) / 15, fun t ht ↦ ?_⟩
  simp only [dayWindowBasis_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ if_congr ⟨fun ⟨ha, hb⟩ ↦ ?_, fun heq ↦ ?_⟩ rfl rfl
  · have hlo : (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720) =
        ((96 * (7 * w + j.val) + 48 : ℕ) : ℝ) * 15 := by simp [minutesPerDay_eq]; ring
    have hhi : (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 735) =
        (((96 * (7 * w + j.val) + 48 + 1 : ℕ) : ℝ) * 15) := by simp [minutesPerDay_eq]; ring
    have h1 : q < 96 * (7 * w + j.val) + 48 + 1 := by exact_mod_cast (by linarith [ht.1, hb, hhi] :
      (q : ℝ) < ((96 * (7 * w + j.val) + 48 + 1 : ℕ) : ℝ))
    have h2 : 96 * (7 * w + j.val) + 48 < q + 1 := by exact_mod_cast (by linarith [ht.2, ha, hlo] :
      ((96 * (7 * w + j.val) + 48 : ℕ) : ℝ) < ((q + 1 : ℕ) : ℝ))
    omega
  · subst heq
    have hlo : (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720) =
        ((96 * (7 * w + j.val) + 48 : ℕ) : ℝ) * 15 := by simp [minutesPerDay_eq]; ring
    have hhi : (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 735) =
        (((96 * (7 * w + j.val) + 48 + 1 : ℕ) : ℝ) * 15) := by simp [minutesPerDay_eq]; ring
    exact ⟨by linarith [ht.1, hlo], by linarith [ht.2, hhi]⟩

/-- Measurement time on day `i` of Week 3 at 3:00pm (`900` minutes into day `14 + i`). -/
def week3Time (i : Fin 7) : ℝ := ((14 + i.val : ℕ) : ℝ) * minutesPerDay + 900
theorem week3Time_def (i : Fin 7) :
    week3Time i = ((14 + i.val : ℕ) : ℝ) * minutesPerDay + 900 := rfl
@[simp, grind =] theorem week3Time_eq (i : Fin 7) :
    week3Time i = ((14 + i.val : ℕ) : ℝ) * 1440 + 900 := by simp [week3Time_def]

/-- Exact Week-3 3:00pm alertness on day `i` under weekly schedule `d`. -/
noncomputable def week3Alertness (p : SubstanceParams) (d : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  effect p (evolve p 0 0 (weeklyScheduleDose d) (week3Time i))
theorem week3Alertness_def (p : SubstanceParams) (d : Fin 7 → ℝ) (i : Fin 7) :
    week3Alertness p d i = effect p (evolve p 0 0 (weeklyScheduleDose d) (week3Time i)) := rfl

/-- Fixed-step forward Euler approximation of Week-3 3:00pm alertness using `stepsPerQuarterHour`
substeps per 15-minute interval (`dt = 15 / stepsPerQuarterHour`). -/
noncomputable def week3AlertnessEuler (p : SubstanceParams) (stepsPerQuarterHour : ℕ)
    (d : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  effect p (eulerTrajectory p 0 0 (15 / (stepsPerQuarterHour : ℝ)) (weeklyScheduleDose d)
    (((14 + i.val) * 96 + 60) * stepsPerQuarterHour))
theorem week3AlertnessEuler_def (p : SubstanceParams) (N : ℕ) (d : Fin 7 → ℝ) (i : Fin 7) :
    week3AlertnessEuler p N d i =
      effect p (eulerTrajectory p 0 0 (15 / (N : ℝ)) (weeklyScheduleDose d)
        (((14 + i.val) * 96 + 60) * N)) := rfl

/-- Continuity of `d ↦ week3AlertnessEuler p N d i` when `p.cHalf = ⊤`. -/
theorem continuous_week3AlertnessEuler_of_cHalf_top {p : SubstanceParams}
    (hc : p.cHalf = ⊤) (N : ℕ) (i : Fin 7) :
    Continuous (fun d : Fin 7 → ℝ ↦ week3AlertnessEuler p N d i) :=
  continuous_effect_eulerTrajectory_of_cHalf_top hc 0 0 (15 / (N : ℝ)) dayWindowBasis
    (((14 + i.val) * 96 + 60) * N)

/-- Continuity of `d ↦ week3AlertnessEuler p N d i` on nonnegative schedules under CFL step-size
and parameter nonnegativity conditions. -/
theorem continuousOn_week3AlertnessEuler {p : SubstanceParams} {N : ℕ} (_hN : 0 < N)
    (hcfl₁ : (15 / (N : ℝ)) * p.k₁ ≤ 1) (hcfl₂ : (15 / (N : ℝ)) * p.k₂ ≤ 1)
    (hcfl₅ : (15 / (N : ℝ)) * p.k₅ ≤ 1)
    (hk₁ : 0 ≤ p.k₁) (hk₂ : 0 ≤ p.k₂) (hk₅ : 0 ≤ p.k₅) (hk₆ : 0 ≤ p.k₆) (hk₇ : 0 ≤ p.k₇)
    (i : Fin 7) :
    ContinuousOn (fun d : Fin 7 → ℝ ↦ week3AlertnessEuler p N d i) {d | ∀ j, 0 ≤ d j} := by
  refine continuousOn_effect_eulerTrajectory 0 0 (15 / (N : ℝ)) dayWindowBasis _ fun d hd ↦ ?_
  have hnn := (@eulerTrajectory_nonneg p 0 0 (15 / (N : ℝ)) (weeklyScheduleDose d)
    (((14 + i.val) * 96 + 60) * N) (by positivity) hcfl₁ hcfl₂ hcfl₅ hk₁ hk₂ hk₅ hk₆ hk₇
    zero_conc.ge zero_concMem.ge zero_idealEffect.ge fun _ _ ↦
    weeklyScheduleDose_nonneg hd _).2.1
  change 0 ≤ (eulerTrajectory p 0 0 (15 / (N : ℝ))
    (fun t ↦ ∑ j : Fin 7, d j * dayWindowBasis j t) (((14 + i.val) * 96 + 60) * N)).concMem at hnn
  linarith [mul_nonneg hnn (ENNReal.toReal_nonneg : 0 ≤ (p.cHalf⁻¹).toReal)]

/-- Convergence of the fixed-step Euler Week-3 alertness `week3AlertnessEuler p N d i` to the exact
alertness `week3Alertness p d i` as `N → ∞` whenever the acute-tolerance denominator is nonzero. -/
theorem tendsto_week3AlertnessEuler (p : SubstanceParams) (d : Fin 7 → ℝ) (i : Fin 7)
    (hden : 1 + (evolve p 0 0 (weeklyScheduleDose d) (week3Time i)).concMem *
      (p.cHalf⁻¹).toReal ≠ 0) :
    Tendsto (fun N : ℕ ↦ week3AlertnessEuler p N d i) atTop (𝓝 (week3Alertness p d i)) := by
  have hconv := tendsto_eulerTrajectory_piecewise_const (p := p) (x₀ := 0) (h := 15)
    (D := weeklyScheduleDose d) (by norm_num) (locallyIntegrable_weeklyScheduleDose d)
    ((14 + i.val) * 96 + 60) fun q _ ↦ by
      choose c hc using fun j : Fin 7 ↦ dayWindowBasis_const_on_quarterHour j q
      exact ⟨∑ j : Fin 7, d j * c j, fun t ht ↦ by
        simp only [weeklyScheduleDose_def]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hc j t ht]⟩
  rw [show (((((14 + i.val) * 96 + 60 : ℕ) : ℝ) * 15)) = week3Time i by
    rw [week3Time_eq]; push_cast; ring] at hconv
  simp only [week3AlertnessEuler_def, week3Alertness_def, effect_apply]
  exact hconv.2.2.2.add (hconv.2.2.1.div (tendsto_const_nhds.add (hconv.2.1.mul tendsto_const_nhds))
    hden)

/-- Unconditional convergence of `week3AlertnessEuler p N d i` to `week3Alertness p d i` when
`p.cHalf = ⊤`. -/
theorem tendsto_week3AlertnessEuler_of_cHalf_top {p : SubstanceParams} (hc : p.cHalf = ⊤)
    (d : Fin 7 → ℝ) (i : Fin 7) :
    Tendsto (fun N : ℕ ↦ week3AlertnessEuler p N d i) atTop (𝓝 (week3Alertness p d i)) :=
  tendsto_week3AlertnessEuler p d i (by simp [hc])

/-- Unit-dose 7-by-7 response matrix: Week-3 day-`i` 3:00pm alertness from 1 cup/day on weekday
`j`. -/
noncomputable def responseMatrix (p : SubstanceParams) (i j : Fin 7) : ℝ :=
  week3Alertness p (Pi.single j 1) i
theorem responseMatrix_def (p : SubstanceParams) (i j : Fin 7) :
    responseMatrix p i j = week3Alertness p (Pi.single j 1) i := rfl

private lemma evolve_weeklyScheduleDose_eq_sum {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (d : Fin 7 → ℝ) (t : ℝ) :
    evolve p 0 0 (weeklyScheduleDose d) t =
      ∑ j : Fin 7, d j • evolve p 0 0 (dayWindowBasis j) t := by
  have haux : ∀ s : Finset (Fin 7),
      evolve p 0 0 (∑ j ∈ s, fun u ↦ d j * dayWindowBasis j u) t =
        ∑ j ∈ s, d j • evolve p 0 0 (dayWindowBasis j) t := by
    classical
    intro s; induction s using Finset.induction with
    | empty => simp [evolve_zero_of_baseline₀_zero hp]
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      have hloc₂ : LocallyIntegrable (∑ j ∈ s, fun u ↦ d j * dayWindowBasis j u) volume := by
        rw [show (∑ j ∈ s, fun u ↦ d j * dayWindowBasis j u) =
            fun u ↦ ∑ j ∈ s, d j • dayWindowBasis j u by ext u; simp]
        exact locallyIntegrable_finsetSum s fun j _ ↦
          (locallyIntegrable_dayWindowBasis j).smul (d j)
      have hloc₁ : LocallyIntegrable (fun u ↦ d a * dayWindowBasis a u) volume :=
        (locallyIntegrable_dayWindowBasis a).smul (d a)
      have hadd := evolve_add_of_baseline₀_zero hp 0 0 0 hloc₁ hloc₂ t
      simp only [zero_add] at hadd; rw [hadd, ih]; congr 1
      simpa using evolve_smul_of_baseline₀_zero hp (d a) 0 0 (dayWindowBasis a) t
  rw [show weeklyScheduleDose d =
    ∑ j ∈ (Finset.univ : Finset (Fin 7)), fun s ↦ d j * dayWindowBasis j s by
    ext s; simp [weeklyScheduleDose_def]]; exact haux Finset.univ

/-- Exact linearity of Week-3 alertness in `d` when `p.baseline₀ = 0` and `p.cHalf = ⊤`. -/
theorem week3Alertness_eq_sum {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (hc : p.cHalf = ⊤) (d : Fin 7 → ℝ) (i : Fin 7) :
    week3Alertness p d i = ∑ j : Fin 7, responseMatrix p i j * d j := by
  have heff : ∀ s : Finset (Fin 7), ∀ f : Fin 7 → SubstanceState,
      (∑ j ∈ s, f j).baselineEffect + (∑ j ∈ s, f j).idealEffect =
        ∑ j ∈ s, ((f j).baselineEffect + (f j).idealEffect) := fun s f ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, add_baselineEffect, add_idealEffect, ← ih]
      ring
  simp only [week3Alertness_def, responseMatrix_def, effect_of_cHalf_top hc,
    evolve_weeklyScheduleDose_eq_sum hp d (week3Time i)]
  rw [heff Finset.univ fun j ↦ d j • evolve p 0 0 (dayWindowBasis j) (week3Time i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_baselineEffect, smul_idealEffect]
  rw [show weeklyScheduleDose (Pi.single j 1) = dayWindowBasis j from
    funext (weeklyScheduleDose_pi_single j)]; ring

/-- Continuity of `d ↦ week3Alertness p d i` when `p.baseline₀ = 0` and `p.cHalf = ⊤`. -/
theorem continuous_week3Alertness {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (hc : p.cHalf = ⊤) (i : Fin 7) : Continuous (fun d : Fin 7 → ℝ ↦ week3Alertness p d i) := by
  simp_rw [week3Alertness_eq_sum hp hc]; fun_prop

/-- Weighted diminishing-returns objective, guarding negative alertness via `max (e i) 0`. -/
noncomputable def dosingObjective (w e : Fin 7 → ℝ) : ℝ :=
  ∑ i : Fin 7, w i * Real.sqrt (max (e i) 0)
theorem dosingObjective_def (w e : Fin 7 → ℝ) :
    dosingObjective w e = ∑ i : Fin 7, w i * Real.sqrt (max (e i) 0) := rfl
@[simp] theorem dosingObjective_of_nonneg (w : Fin 7 → ℝ) {e : Fin 7 → ℝ} (he : ∀ i, 0 ≤ e i) :
    dosingObjective w e = ∑ i : Fin 7, w i * Real.sqrt (e i) := by
  simp [dosingObjective_def, max_eq_left (he _)]

/-- Objective evaluated on a weekly dosing schedule `d`. -/
noncomputable def scheduleObjective (p : SubstanceParams) (w d : Fin 7 → ℝ) : ℝ :=
  dosingObjective w (week3Alertness p d)
theorem scheduleObjective_def (p : SubstanceParams) (w d : Fin 7 → ℝ) :
    scheduleObjective p w d = dosingObjective w (week3Alertness p d) := rfl

/-- Day-of-week importance weights: 10 on Monday (`0`) and Thursday (`3`), 0.2 otherwise. -/
noncomputable def caffeineWeights : Fin 7 → ℝ := fun i ↦ if i = 0 ∨ i = 3 then 10 else 0.2
theorem caffeineWeights_def :
    caffeineWeights = fun i : Fin 7 ↦ if i = 0 ∨ i = 3 then 10 else 0.2 := rfl
@[simp, grind =] theorem caffeineWeights_apply (i : Fin 7) :
    caffeineWeights i = if i = 0 ∨ i = 3 then 10 else 0.2 := rfl
@[grind =] theorem caffeineWeights_zero : caffeineWeights 0 = 10 := by
  norm_num [caffeineWeights_apply]
@[grind =] theorem caffeineWeights_three : caffeineWeights 3 = 10 := by
  norm_num [caffeineWeights_apply]
theorem caffeineWeights_pos (i : Fin 7) : 0 < caffeineWeights i := by
  dsimp [caffeineWeights]; split_ifs <;> norm_num
theorem caffeineWeights_nonneg (i : Fin 7) : 0 ≤ caffeineWeights i := (caffeineWeights_pos i).le

/-- Continuity of `d ↦ scheduleObjective p w d` when `p.baseline₀ = 0` and `p.cHalf = ⊤`. -/
theorem continuous_scheduleObjective {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (hc : p.cHalf = ⊤) (w : Fin 7 → ℝ) : Continuous (scheduleObjective p w) := by
  change Continuous fun d : Fin 7 → ℝ ↦ ∑ i : Fin 7, w i * Real.sqrt (max (week3Alertness p d i) 0)
  have hterm : ∀ i : Fin 7, Continuous fun d : Fin 7 → ℝ ↦
      w i * Real.sqrt (max (week3Alertness p d i) 0) := fun i ↦
    continuous_const.mul ((continuous_week3Alertness hp hc i).max continuous_const).sqrt
  fun_prop

/-- Continuity of the fixed-step Euler objective when `p.cHalf = ⊤`. -/
theorem continuous_scheduleObjectiveEuler_of_cHalf_top {p : SubstanceParams}
    (hc : p.cHalf = ⊤) (N : ℕ) (w : Fin 7 → ℝ) :
    Continuous (fun d : Fin 7 → ℝ ↦ dosingObjective w (week3AlertnessEuler p N d)) := by
  simp only [dosingObjective_def]
  have hterm : ∀ i : Fin 7, Continuous fun d : Fin 7 → ℝ ↦
      w i * Real.sqrt (max (week3AlertnessEuler p N d i) 0) := fun i ↦
    continuous_const.mul
      ((continuous_week3AlertnessEuler_of_cHalf_top hc N i).max continuous_const).sqrt
  fun_prop

/-- Daily consumption constraint set `{d | ∀ i, 0 ≤ d i ∧ d i ≤ maxCup}`. -/
def dailyConstraintSet (maxCup : ℝ) : Set (Fin 7 → ℝ) := {d | ∀ i, 0 ≤ d i ∧ d i ≤ maxCup}
theorem dailyConstraintSet_def (maxCup : ℝ) :
    dailyConstraintSet maxCup = {d | ∀ i, 0 ≤ d i ∧ d i ≤ maxCup} := rfl
theorem dailyConstraintSet_eq_Icc (maxCup : ℝ) :
    dailyConstraintSet maxCup = Set.Icc (fun _ ↦ 0) (fun _ ↦ maxCup) := by
  ext d; simp [dailyConstraintSet_def, Pi.le_def, forall_and]
theorem nonempty_dailyConstraintSet {maxCup : ℝ} (hmax : 0 ≤ maxCup) :
    (dailyConstraintSet maxCup).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, hmax⟩⟩
theorem convex_dailyConstraintSet (maxCup : ℝ) : Convex ℝ (dailyConstraintSet maxCup) := by
  rw [dailyConstraintSet_eq_Icc]; exact convex_Icc _ _
theorem isCompact_dailyConstraintSet (maxCup : ℝ) : IsCompact (dailyConstraintSet maxCup) := by
  rw [dailyConstraintSet_eq_Icc]; exact isCompact_Icc

/-- Weekly total consumption constraint set `{d | (∀ i, 0 ≤ d i) ∧ ∑ i, d i ≤ maxWeekly}`. -/
def weeklyConstraintSet (maxWeekly : ℝ) : Set (Fin 7 → ℝ) :=
  {d | (∀ i, 0 ≤ d i) ∧ ∑ i : Fin 7, d i ≤ maxWeekly}
theorem weeklyConstraintSet_def (maxWeekly : ℝ) :
    weeklyConstraintSet maxWeekly = {d | (∀ i, 0 ≤ d i) ∧ ∑ i : Fin 7, d i ≤ maxWeekly} := rfl
theorem nonempty_weeklyConstraintSet {maxWeekly : ℝ} (hmax : 0 ≤ maxWeekly) :
    (weeklyConstraintSet maxWeekly).Nonempty := ⟨0, ⟨fun _ ↦ le_rfl, by simpa using hmax⟩⟩
theorem convex_weeklyConstraintSet (maxWeekly : ℝ) : Convex ℝ (weeklyConstraintSet maxWeekly) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb,
    show a * maxWeekly + b * maxWeekly = maxWeekly by rw [← add_mul, hab, one_mul]]
theorem weeklyConstraintSet_subset_dailyConstraintSet (maxWeekly : ℝ) :
    weeklyConstraintSet maxWeekly ⊆ dailyConstraintSet maxWeekly := fun _ hd i ↦
  ⟨hd.1 i, (Finset.single_le_sum (fun j _ ↦ hd.1 j) (Finset.mem_univ i)).trans hd.2⟩
theorem isCompact_weeklyConstraintSet (maxWeekly : ℝ) : IsCompact (weeklyConstraintSet maxWeekly) :=
  (isCompact_dailyConstraintSet maxWeekly).of_isClosed_subset
    ((by simp_rw [Set.ofPred_forall]
         exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i) :
        IsClosed {d : Fin 7 → ℝ | ∀ i, 0 ≤ d i}).inter
      (isClosed_le (by fun_prop : Continuous fun d : Fin 7 → ℝ ↦ ∑ i : Fin 7, d i)
        continuous_const))
    (weeklyConstraintSet_subset_dailyConstraintSet maxWeekly)

/-- Existence of a global maximizer of `scheduleObjective` on `dailyConstraintSet maxCup`. -/
theorem exists_isMaxOn_dailyConstraintSet {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (hc : p.cHalf = ⊤) (w : Fin 7 → ℝ) {maxCup : ℝ} (hmax : 0 ≤ maxCup) :
    ∃ d ∈ dailyConstraintSet maxCup,
      IsMaxOn (scheduleObjective p w) (dailyConstraintSet maxCup) d :=
  (isCompact_dailyConstraintSet maxCup).exists_isMaxOn (nonempty_dailyConstraintSet hmax)
    (continuous_scheduleObjective hp hc w).continuousOn

/-- Existence of a global maximizer of `scheduleObjective` on `weeklyConstraintSet maxWeekly`. -/
theorem exists_isMaxOn_weeklyConstraintSet {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (hc : p.cHalf = ⊤) (w : Fin 7 → ℝ) {maxWeekly : ℝ} (hmax : 0 ≤ maxWeekly) :
    ∃ d ∈ weeklyConstraintSet maxWeekly,
      IsMaxOn (scheduleObjective p w) (weeklyConstraintSet maxWeekly) d :=
  (isCompact_weeklyConstraintSet maxWeekly).exists_isMaxOn (nonempty_weeklyConstraintSet hmax)
    (continuous_scheduleObjective hp hc w).continuousOn

/-- Concavity of `scheduleObjective p w` on nonnegative-alertness schedules when `w ≥ 0`. -/
theorem concaveOn_scheduleObjective (p : SubstanceParams) {w : Fin 7 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ConcaveOn ℝ {d | p.baseline₀ = 0 ∧ p.cHalf = ⊤ ∧ ∀ i, 0 ≤ week3Alertness p d i}
      (scheduleObjective p w) := by
  by_cases hpc : p.baseline₀ = 0 ∧ p.cHalf = ⊤
  · rcases hpc with ⟨hp, hc⟩
    have hlin_fn : ∀ x y : Fin 7 → ℝ, ∀ a b : ℝ, ∀ i : Fin 7,
        week3Alertness p (a • x + b • y) i =
          a * week3Alertness p x i + b * week3Alertness p y i := fun x y a b i ↦ by
      simp only [week3Alertness_eq_sum hp hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hconv : Convex ℝ {d : Fin 7 → ℝ | p.baseline₀ = 0 ∧ p.cHalf = ⊤ ∧
        ∀ i, 0 ≤ week3Alertness p d i} := fun x hx y hy a b ha hb _ ↦
      ⟨hp, hc, fun i ↦ by
        rw [hlin_fn]; exact add_nonneg (mul_nonneg ha (hx.2.2 i)) (mul_nonneg hb (hy.2.2 i))⟩
    refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [scheduleObjective_def, dosingObjective_of_nonneg w hx.2.2,
      dosingObjective_of_nonneg w hy.2.2, dosingObjective_of_nonneg w (hconv hx hy ha hb hab).2.2,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := Real.mul_self_sqrt (hx.2.2 i); have h2 := Real.mul_self_sqrt (hy.2.2 i)
    have hsq : 0 ≤ a * b * (Real.sqrt (week3Alertness p x i) -
        Real.sqrt (week3Alertness p y i)) ^ 2 := by positivity
    rw [show b = 1 - a by linarith] at hsq ⊢
    have hsqrt_le : a * Real.sqrt (week3Alertness p x i) +
        (1 - a) * Real.sqrt (week3Alertness p y i) ≤
        Real.sqrt (a * week3Alertness p x i + (1 - a) * week3Alertness p y i) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    rw [hlin_fn x y a (1 - a) i]; linarith [mul_le_mul_of_nonneg_left hsqrt_le (hw i)]
  · rw [show {d : Fin 7 → ℝ | p.baseline₀ = 0 ∧ p.cHalf = ⊤ ∧
        ∀ i, 0 ≤ week3Alertness p d i} = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨hp, hc, _⟩ ↦
      hpc ⟨hp, hc⟩]
    exact ⟨convex_empty, fun _ hx ↦ False.elim hx⟩

/-- Unboundedness of `scheduleObjective` over unconstrained nonnegative schedules whenever some
nonnegative schedule achieves a strictly positive objective value. -/
theorem exists_scheduleObjective_gt {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (hc : p.cHalf = ⊤) {w : Fin 7 → ℝ}
    (hwitness : ∃ d₀ : Fin 7 → ℝ, (∀ i, 0 ≤ d₀ i) ∧ 0 < scheduleObjective p w d₀) (M : ℝ) :
    ∃ d : Fin 7 → ℝ, (∀ i, 0 ≤ d i) ∧ M < scheduleObjective p w d := by
  rcases hwitness with ⟨d₀, hd₀_nn, hpos⟩
  let k : ℝ := (max M 0 / scheduleObjective p w d₀ + 1) ^ 2
  refine ⟨k • d₀, fun i ↦ mul_nonneg (sq_nonneg _) (hd₀_nn i), ?_⟩
  have hscale : scheduleObjective p w (k • d₀) = Real.sqrt k * scheduleObjective p w d₀ := by
    simp only [scheduleObjective_def, dosingObjective_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlin : week3Alertness p (k • d₀) i = k * week3Alertness p d₀ i := by
      simp only [week3Alertness_eq_sum hp hc, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, show max (k * week3Alertness p d₀ i) 0 = k * max (week3Alertness p d₀ i) 0 by
      simpa using (mul_max_of_nonneg (week3Alertness p d₀ i) 0 (sq_nonneg _)).symm,
      Real.sqrt_mul (sq_nonneg _)]; ring
  rw [hscale, Real.sqrt_sq (by positivity),
    show (max M 0 / scheduleObjective p w d₀ + 1) * scheduleObjective p w d₀ =
      max M 0 + scheduleObjective p w d₀ by field_simp [hpos.ne']]
  linarith [le_max_left M 0]

/-- Linear objective without square-root diminishing returns. -/
noncomputable def linearScheduleObjective (p : SubstanceParams) (w d : Fin 7 → ℝ) : ℝ :=
  ∑ i : Fin 7, w i * week3Alertness p d i
theorem linearScheduleObjective_def (p : SubstanceParams) (w d : Fin 7 → ℝ) :
    linearScheduleObjective p w d = ∑ i : Fin 7, w i * week3Alertness p d i := rfl

private lemma linearScheduleObjective_eq_sum {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (hc : p.cHalf = ⊤) (w d : Fin 7 → ℝ) :
    linearScheduleObjective p w d =
      ∑ j : Fin 7, (∑ i : Fin 7, w i * responseMatrix p i j) * d j := by
  simp only [linearScheduleObjective_def, week3Alertness_eq_sum hp hc, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Without the square root, whenever at least one weekday has nonnegative marginal return, the
linear objective attains its weekly-budget maximum on a single-day concentrated schedule. -/
theorem isMaxOn_linearScheduleObjective_single_day {p : SubstanceParams}
    (hp : p.baseline₀ = 0) (hc : p.cHalf = ⊤) (w : Fin 7 → ℝ) {maxWeekly : ℝ}
    (hmax : 0 ≤ maxWeekly)
    (hm : ∃ j : Fin 7, 0 ≤ ∑ i : Fin 7, w i * responseMatrix p i j) :
    ∃ jStar : Fin 7,
      maxWeekly • Pi.single jStar 1 ∈ weeklyConstraintSet maxWeekly ∧
        IsMaxOn (linearScheduleObjective p w) (weeklyConstraintSet maxWeekly)
          (maxWeekly • Pi.single jStar 1) := by
  classical
  let m : Fin 7 → ℝ := fun j ↦ ∑ i : Fin 7, w i * responseMatrix p i j
  obtain ⟨jStar, _, hjStar⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  obtain ⟨j₀, hj₀⟩ := hm; have hm_nn : 0 ≤ m jStar := hj₀.trans (hjStar j₀ (Finset.mem_univ j₀))
  refine ⟨jStar, ⟨fun i ↦ ?_, by simp [Pi.single_apply]⟩, fun d hd ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> positivity
  · change linearScheduleObjective p w d ≤
      linearScheduleObjective p w (maxWeekly • Pi.single jStar 1)
    rw [linearScheduleObjective_eq_sum hp hc, linearScheduleObjective_eq_sum hp hc,
      show ∑ j : Fin 7, m j * (maxWeekly • Pi.single jStar 1) j = m jStar * maxWeekly by
        simp [Pi.single_apply, mul_comm]]
    exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hjStar j (Finset.mem_univ j))
      (hd.1 j)).trans ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hd.2 hm_nn))

/-- Uniqueness of the single-day concentrated maximizer for the linear objective when `jStar`
strictly maximizes marginal return with strictly positive return and `maxWeekly > 0`. -/
theorem unique_isMaxOn_linearScheduleObjective_single_day {p : SubstanceParams}
    (hp : p.baseline₀ = 0) (hc : p.cHalf = ⊤) (w : Fin 7 → ℝ) {maxWeekly : ℝ}
    (_hmax : 0 < maxWeekly) {jStar : Fin 7}
    (hm_pos : 0 < ∑ i : Fin 7, w i * responseMatrix p i jStar)
    (huniq : ∀ j : Fin 7, j ≠ jStar →
      (∑ i : Fin 7, w i * responseMatrix p i j) < ∑ i : Fin 7, w i * responseMatrix p i jStar)
    {d : Fin 7 → ℝ} (hd : d ∈ weeklyConstraintSet maxWeekly)
    (hne : d ≠ maxWeekly • Pi.single jStar 1) :
    linearScheduleObjective p w d <
      linearScheduleObjective p w (maxWeekly • Pi.single jStar 1) := by
  classical
  let m : Fin 7 → ℝ := fun j ↦ ∑ i : Fin 7, w i * responseMatrix p i j
  rw [linearScheduleObjective_eq_sum hp hc, linearScheduleObjective_eq_sum hp hc,
    show ∑ j : Fin 7, m j * (maxWeekly • Pi.single jStar 1) j = m jStar * maxWeekly by
      simp [m, Pi.single_apply, mul_comm]]
  have hm_le : ∀ j, m j ≤ m jStar := fun j ↦
    if h : j = jStar then h ▸ le_rfl else (huniq j h).le
  have h1 : ∑ j : Fin 7, m j * d j ≤ m jStar * ∑ j : Fin 7, d j :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hm_le j) (hd.1 j)).trans_eq
      (Finset.mul_sum _ _ _).symm
  by_cases hsum : ∑ j : Fin 7, d j < maxWeekly
  · exact h1.trans_lt (mul_lt_mul_of_pos_left hsum hm_pos)
  · have hsum_eq : ∑ j : Fin 7, d j = maxWeekly := le_antisymm hd.2 (not_lt.mp hsum)
    obtain ⟨j₁, hj₁_ne, hj₁_pos⟩ : ∃ j : Fin 7, j ≠ jStar ∧ 0 < d j := by
      by_contra hnone; push Not at hnone; apply hne; ext j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hj : j = jStar
      · subst hj; simp only [ite_true, mul_one, ← hsum_eq]
        rw [Finset.sum_eq_single j (fun k _ hk ↦ le_antisymm (hnone k hk) (hd.1 k))
          (fun h ↦ False.elim (h (Finset.mem_univ j)))]
      · simp only [hj, ite_false, mul_zero]; exact le_antisymm (hnone j hj) (hd.1 j)
    have hlt := Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hm_le j) (hd.1 j))
      ⟨j₁, Finset.mem_univ j₁, mul_lt_mul_of_pos_right (huniq j₁ hj₁_ne) hj₁_pos⟩
    rw [← Finset.mul_sum, hsum_eq] at hlt; exact hlt

/-! ### 3. Matrix structure and daily-constraint optimality (Conditions 1–2) -/

private lemma dayWindowBasis_zero_of_lt (j : Fin 7) {t : ℝ}
    (ht : t < (j.val : ℝ) * minutesPerDay + 720) : dayWindowBasis j t = 0 := by
  classical
  simp only [dayWindowBasis_def]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  split_ifs with hmem
  · have hw : (j.val : ℝ) * minutesPerDay + 720 ≤
        (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720) := by
      push_cast; nlinarith [minutesPerDay_eq]
    linarith [hmem.1]
  · rfl

private lemma dayWindowBasis_shift (i : Fin 7) (s : ℝ) :
    dayWindowBasis i (s + (i.val : ℝ) * minutesPerDay) = dayWindowBasis 0 s := by
  classical
  simp only [dayWindowBasis_def, Fin.val_zero, add_zero]
  refine Finset.sum_congr rfl fun w _ ↦ if_congr ?_ rfl rfl
  rw [show (((7 * w + i.val : ℕ) : ℝ) * minutesPerDay + 720) =
      ((7 * w : ℕ) : ℝ) * minutesPerDay + 720 + (i.val : ℝ) * minutesPerDay by push_cast; ring,
    show (((7 * w + i.val : ℕ) : ℝ) * minutesPerDay + 735) =
      ((7 * w : ℕ) : ℝ) * minutesPerDay + 735 + (i.val : ℝ) * minutesPerDay by push_cast; ring,
    Set.mem_Icc, Set.mem_Icc]
  constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩

/-- By weekly shift symmetry, all diagonal entries of `responseMatrix p` are equal when
`p.baseline₀ = 0`. -/
theorem responseMatrix_diag_eq {p : SubstanceParams} (hp : p.baseline₀ = 0) (i : Fin 7) :
    responseMatrix p i i = responseMatrix p 0 0 := by
  let δ : ℝ := (i.val : ℝ) * minutesPerDay
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hzero : evolve p 0 0 (dayWindowBasis i) δ = 0 := by
    rw [evolve_eq_of_eqOn_Ioo hδ (fun u hu ↦ dayWindowBasis_zero_of_lt i
      (lt_of_lt_of_le hu.2 (by dsimp [δ]; linarith [minutesPerDay_eq]))) _ ⟨hδ, le_rfl⟩]
    exact evolve_zero_of_baseline₀_zero hp 0 δ
  have hsplit := evolve_trans p 0 0 δ (week3Time i) (locallyIntegrable_dayWindowBasis i)
  rw [hzero] at hsplit
  have heq : evolve p 0 (0 + δ) (fun u ↦ dayWindowBasis 0 (u - δ)) (week3Time 0 + δ) =
      evolve p 0 0 (dayWindowBasis i) (week3Time i) := by
    rw [← hsplit, zero_add, show week3Time 0 + δ = week3Time i by
      simp [week3Time_eq, δ, minutesPerDay_eq]; ring]
    exact evolve_congr p 0 fun u _ ↦ by simpa [δ] using (dayWindowBasis_shift i (u - δ)).symm
  have hshift := evolve_shift p 0 0 δ (dayWindowBasis 0) (week3Time 0); rw [heq] at hshift
  simp only [responseMatrix_def, week3Alertness_def]
  rw [show weeklyScheduleDose (Pi.single i 1) = dayWindowBasis i from
      funext (weeklyScheduleDose_pi_single i),
    show weeklyScheduleDose (Pi.single 0 1) = dayWindowBasis 0 from
      funext (weeklyScheduleDose_pi_single 0), hshift]

/-- All entries of `responseMatrix p` are nonnegative when `HasNoTolerance p` and
`p.baseline₀ = 0`. -/
theorem responseMatrix_nonneg_of_hasNoTolerance {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (hnt : HasNoTolerance p) (hk₁ : 0 ≤ p.k₁) (hk₂ : 0 ≤ p.k₂) (hk₆ : 0 ≤ p.k₆)
    (hk₇ : 0 ≤ p.k₇) (i j : Fin 7) : 0 ≤ responseMatrix p i j := by
  obtain ⟨hk₄, hc⟩ := (hasNoTolerance_iff p).mp hnt
  simp only [responseMatrix_def, week3Alertness_def, effect_of_cHalf_top hc]
  rw [evolve_baselineEffect_eq_baseline₀ p 0 0 _ _ (Or.inl hk₄) (by simp [hp]), hp, zero_add]
  exact evolve_idealEffect_nonneg hk₁ hk₂ hk₆ hk₇ zero_conc.ge zero_idealEffect.ge
    (by rw [week3Time_eq]; positivity) fun s _ ↦ weeklyScheduleDose_nonneg (fun k ↦ by
      classical
      simp only [Pi.single_apply]; split_ifs <;> norm_num) s

/-- Every diagonal entry of `responseMatrix p` is strictly positive under standard positivity and
no-tolerance hypotheses. -/
theorem responseMatrix_diag_pos_of_hasNoTolerance {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (hnt : HasNoTolerance p) (hk₁ : 0 < p.k₁) (hk₂ : 0 < p.k₂) (hk₆ : 0 < p.k₆)
    (hk₇ : 0 < p.k₇) (i : Fin 7) : 0 < responseMatrix p i i := by
  rw [responseMatrix_diag_eq hp i]; obtain ⟨hk₄, hc⟩ := (hasNoTolerance_iff p).mp hnt
  simp only [responseMatrix_def, week3Alertness_def, effect_of_cHalf_top hc]
  rw [show weeklyScheduleDose (Pi.single 0 1) = dayWindowBasis 0 from
      funext (weeklyScheduleDose_pi_single 0),
    evolve_baselineEffect_eq_baseline₀ p 0 0 _ _ (Or.inl hk₄) (by simp [hp]), hp, zero_add]
  let a : ℝ := 14 * 1440 + 720
  have hloc : LocallyIntegrable (fun u ↦ p.k₇ * dayWindowBasis 0 u) volume :=
    (locallyIntegrable_dayWindowBasis 0).smul p.k₇
  have hcnn : ∀ s ≥ 0, 0 ≤ (evolve p 0 0 (dayWindowBasis 0) s).conc := fun s hs ↦
    evolve_conc_nonneg hk₁.le hk₇.le zero_conc.ge hs fun _ _ ↦ dayWindowBasis_nonneg 0 _
  have hbasis : ∀ u ∈ Icc a (a + 15), (1e5 : ℝ) / 15 ≤ dayWindowBasis 0 u := fun u hu ↦ by
    classical
    simp only [dayWindowBasis_def, Fin.val_zero, add_zero]
    have hmem : u ∈ Set.Icc (((7 * 2 : ℕ) : ℝ) * minutesPerDay + 720)
        (((7 * 2 : ℕ) : ℝ) * minutesPerDay + 735) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, minutesPerDay_eq]
      dsimp [a] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 := Finset.single_le_sum (f := fun w ↦
      if u ∈ Set.Icc (((7 * w : ℕ) : ℝ) * minutesPerDay + 720)
          (((7 * w : ℕ) : ℝ) * minutesPerDay + 735)
      then (1e5 : ℝ) / 15 else 0) (fun _ _ ↦ by split_ifs <;> positivity)
      (Finset.mem_range.mpr (by decide : 2 < 3))
    rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)] at h2
  have hcg : ∀ s ∈ Ioo (a + 5) (a + 15),
      p.k₇ * ((1e5 : ℝ) / 15) * (1 - Real.exp (-p.k₁ * 5)) ≤
        (evolve p 0 0 (dayWindowBasis 0) s).conc := fun s hs ↦ by
    have htr : (evolve p 0 0 (dayWindowBasis 0) s).conc = relaxFlow p.k₁
        (evolve p 0 0 (dayWindowBasis 0) a).conc a (fun u ↦ p.k₇ * dayWindowBasis 0 u) s := by
      simpa [evolve_conc] using (relaxFlow_trans p.k₁ 0 0 a s hloc).symm
    rw [htr]
    have hmono := relaxFlow_mono_of_locallyIntegrable hk₁.le (hcnn a (by dsimp [a]; norm_num))
      (by linarith [hs.1]) (locallyIntegrable_const _) hloc fun u hu ↦
      mul_le_mul_of_nonneg_left (hbasis u ⟨hu.1, hu.2.trans hs.2.le⟩) hk₇.le
    rw [relaxFlow_const] at hmono
    have hexp : Real.exp (-p.k₁ * (s - a)) ≤ Real.exp (-p.k₁ * 5) :=
      Real.exp_le_exp.mpr (by nlinarith [hk₁, hs.1])
    linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - Real.exp (-p.k₁ * 5) ≤
      1 - Real.exp (-p.k₁ * (s - a))) (by positivity : 0 ≤ p.k₇ * ((1e5 : ℝ) / 15)), hmono]
  rw [evolve_idealEffect]
  exact relaxFlow_pos_of_pos_on_subinterval hk₂ zero_idealEffect.le
    (by dsimp [a]; norm_num) (by dsimp [a]; norm_num) (by dsimp [a]; norm_num [week3Time_eq])
    ((continuous_const.mul
      (continuous_evolve_conc p 0 0 (locallyIntegrable_dayWindowBasis 0))).locallyIntegrable)
    (fun s hs ↦ mul_nonneg hk₆.le (hcnn s hs.1))
    ⟨_, mul_pos hk₆ (mul_pos (mul_pos hk₇ (by norm_num))
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))),
      fun s hs ↦ mul_le_mul_of_nonneg_left (hcg s hs) hk₆.le⟩

/-- **Condition 1 (general form)**: When long-term and acute tolerance are absent
(`HasNoTolerance p`) and daily weights are strictly positive, the unique maximizer of
`scheduleObjective p w` on `dailyConstraintSet maxCup` is constant maximal daily dosing
`fun _ ↦ maxCup`. -/
theorem unique_isMaxOn_dailyConstraintSet_of_hasNoTolerance {p : SubstanceParams}
    (hp : p.baseline₀ = 0) (hnt : HasNoTolerance p)
    (hk₁ : 0 < p.k₁) (hk₂ : 0 < p.k₂) (hk₆ : 0 < p.k₆) (hk₇ : 0 < p.k₇)
    {w : Fin 7 → ℝ} (hw : ∀ i, 0 < w i) {maxCup : ℝ} (hmax : 0 ≤ maxCup) :
    (fun _ ↦ maxCup) ∈ dailyConstraintSet maxCup ∧
      IsMaxOn (scheduleObjective p w) (dailyConstraintSet maxCup) (fun _ ↦ maxCup) ∧
      ∀ d ∈ dailyConstraintSet maxCup,
        IsMaxOn (scheduleObjective p w) (dailyConstraintSet maxCup) d → d = fun _ ↦ maxCup := by
  have hc : p.cHalf = ⊤ := ((hasNoTolerance_iff p).mp hnt).2
  have hR_nn : ∀ i j, 0 ≤ responseMatrix p i j := fun i j ↦
    responseMatrix_nonneg_of_hasNoTolerance hp hnt hk₁.le hk₂.le hk₆.le hk₇.le i j
  have hR_pos : ∀ i, 0 < responseMatrix p i i := fun i ↦
    responseMatrix_diag_pos_of_hasNoTolerance hp hnt hk₁ hk₂ hk₆ hk₇ i
  have hle : ∀ d ∈ dailyConstraintSet maxCup, ∀ i,
      0 ≤ week3Alertness p d i ∧ week3Alertness p d i ≤ week3Alertness p (fun _ ↦ maxCup) i := by
    intro d hd i; simp only [week3Alertness_eq_sum hp hc]
    exact ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hR_nn i j) (hd j).1,
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hd j).2 (hR_nn i j)⟩
  have hmem : (fun _ : Fin 7 ↦ maxCup) ∈ dailyConstraintSet maxCup := fun _ ↦ ⟨hmax, le_rfl⟩
  refine ⟨hmem, fun d hd ↦ ?_, fun d hd hdmax ↦ ?_⟩
  · change scheduleObjective p w d ≤ scheduleObjective p w (fun _ ↦ maxCup)
    simp only [scheduleObjective_def, dosingObjective_of_nonneg w (fun i ↦ (hle d hd i).1),
      dosingObjective_of_nonneg w (fun i ↦ (hle _ hmem i).1)]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle d hd i).2) (hw i).le
  · by_contra hne
    obtain ⟨i₀, hi₀⟩ : ∃ i, d i < maxCup := by
      by_contra hnone; push Not at hnone; apply hne; ext i; exact le_antisymm (hd i).2 (hnone i)
    have hlt_alert : week3Alertness p d i₀ < week3Alertness p (fun _ ↦ maxCup) i₀ := by
      simp only [week3Alertness_eq_sum hp hc]
      exact Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hd j).2 (hR_nn i₀ j))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hR_pos i₀)⟩
    have hlt_obj : scheduleObjective p w d < scheduleObjective p w (fun _ ↦ maxCup) := by
      simp only [scheduleObjective_def, dosingObjective_of_nonneg w (fun i ↦ (hle d hd i).1),
        dosingObjective_of_nonneg w (fun i ↦ (hle _ hmem i).1)]
      exact Finset.sum_lt_sum
        (fun i _ ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle d hd i).2) (hw i).le)
        ⟨i₀, Finset.mem_univ i₀,
          mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (hle d hd i₀).1 hlt_alert) (hw i₀)⟩
    exact absurd (hdmax hmem) (not_le_of_gt hlt_obj)

/-- **Condition 1**: For `caffeineNoToleranceParams`, `caffeineWeights`, and daily cap `2`,
the unique global maximizer on `dailyConstraintSet 2` is constant 2 cups/day. -/
theorem unique_isMaxOn_dailyConstraintSet_caffeineNoToleranceParams :
    (fun _ : Fin 7 ↦ (2 : ℝ)) ∈ dailyConstraintSet 2 ∧
      IsMaxOn (scheduleObjective caffeineNoToleranceParams caffeineWeights)
        (dailyConstraintSet 2) (fun _ ↦ 2) ∧
      ∀ d ∈ dailyConstraintSet 2,
        IsMaxOn (scheduleObjective caffeineNoToleranceParams caffeineWeights)
          (dailyConstraintSet 2) d → d = fun _ ↦ 2 :=
  unique_isMaxOn_dailyConstraintSet_of_hasNoTolerance caffeineNoToleranceParams_baseline₀
    hasNoTolerance_caffeineNoToleranceParams (by simp; norm_num) (by simp; norm_num)
    (by simp; norm_num) (by simp; norm_num) caffeineWeights_pos (by norm_num)

end Papers.arxiv_2403_10709
