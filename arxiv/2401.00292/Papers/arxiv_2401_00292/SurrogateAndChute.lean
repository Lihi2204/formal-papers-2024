module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Filcek, Janusz Miroforidis, "A
   general framework for providing interval representations of Pareto optimal outcomes for
   large-scale bi- and tri-criteria MIP problems", arXiv:2401.00292,
   https://arxiv.org/abs/2401.00292. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00292.ShellsAndBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Surrogate Relaxation, `FindUpperShell`, and the `Chute` Framework

This module formalizes Section 4 of Filcek and Miroforidis
(`arXiv:2401.00292`):

- **Surrogate relaxation and weak duality (Section 4.1–4.2)**: `surrogateFeasibleSet`,
  `feasibleSet_subset_surrogateFeasibleSet`, positive scaling invariance
  `surrogateFeasibleSet_smul`, `IsValidSurrogateMultipliers`, `surrogate_weak_duality`, and
  `surrogate_dual_le_primal` (`\eqref{surr_rlx_dual}`).
- **`FindUpperShell`**: both the repaired version (`findUpperShell`,
  using strict positivity guard `0 < \lambda'_l - \delta / (k - 1)` and upper bound
  `\min(y^*_{\bar{l}}, f_{\bar{l}}(x))`) and the raw version (`findUpperShellRaw`), together with
  finite termination within `Nat.floor \gamma` iterations, the simplex-sum invariant
  `\sum \lambda'_l = 1`, strict positivity of probing vectors (`findUpperShell_probes_pos`),
  upper-shell validity, and interval soundness.
- **`Chute`, `Chute1`, and `Chute2`**: `chute`, `chute1`, and `chute2` with
  proofs of lower/upper shell validity and interval containment (`\eqref{eq_bounds}`).
- **Compiled-source discrepancy counterexample (abstract level)**: `exists_raw_probe_not_pos`
  (for the
  `< 0` vs `\le 0` loop guard at `k = 3`); concrete bounded 0-1 MOMKP witnesses for both Section
  4.1 `FindUpperShell` errata are in `MOMKPExamples`.

## Source correspondence

- `\label{deriv_SL_SU}`: `MOMIPProblem.surrogateFeasibleSet`,
  `MOMIPProblem.feasibleSet_subset_surrogateFeasibleSet`,
  `MOMIPProblem.isUpperShell_of_isMinOn_surrogate`.
- `\label{FindUpperShell_l}`: `MOMIPProblem.findUpperShellLoop`, `MOMIPProblem.findUpperShell`,
  `MOMIPProblem.findUpperShellRaw`, `MOMIPProblem.findUpperShellLoop_fuel_indep`,
  `MOMIPProblem.findUpperShellLoop_probes_sum_one`, `MOMIPProblem.findUpperShell_probes_pos`,
  `MOMIPProblem.findUpperShell_isUpperShellSet`, `MOMIPProblem.le_findUpperShell_snd`,
  `MOMIPProblem.findUpperShell_snd_le_yStar`.
- `\label{algorithm_CHUTE}`, `\label{Chute}`:
  `MOMIPProblem.surrogate_weak_duality`, `MOMIPProblem.surrogate_dual_le_primal`,
  `MOMIPProblem.chute`, `MOMIPProblem.chute1`, `MOMIPProblem.chute2`,
  `MOMIPProblem.chute_isLowerShell`, `MOMIPProblem.chute_isUpperShellSet`,
  `MOMIPProblem.chute_isUpperShell`, `MOMIPProblem.outcome_mem_chute_intervalRepr`.

## Formalization Notes

Two compiled-source discrepancies in `FindUpperShell` (Section 4.1) are documented in
`README.md#formalization-notes`:
1. Line 6 (`< 0` guard) allows a probing coordinate `\lambda'_l` to hit `0`, contradicting the
   strict positivity claim (`\lambda'_l > 0`); repaired by `< 0` → `\le 0`.
2. Line 13 (`U_{\bar{l}} := f_{\bar{l}}(x)`) can return `U_{\bar{l}} > y^*_{\bar{l}}` when
   `x \in X'_0(\mu) \setminus X_0` satisfies Lemma 1; repaired by
   `\min(y^*_{\bar{l}}, f_{\bar{l}}(x))`.
-/

@[expose] public section

namespace Papers.arxiv_2401_00292

open Multiobjective

namespace MOMIPProblem

/-! ### Surrogate relaxation and surrogate weak duality -/

/-- Valid surrogate multiplier vector `\mu \in ℝ^m`: `\mu_p \ge 0` for all `p` and `\mu \neq 0`.
-/
def IsValidSurrogateMultipliers {m : ℕ} (μ : Fin m → ℝ) : Prop :=
  (∀ p : Fin m, 0 ≤ μ p) ∧ μ ≠ 0

/-- Definitional equality for `IsValidSurrogateMultipliers`. -/
theorem isValidSurrogateMultipliers_def {m : ℕ} (μ : Fin m → ℝ) :
    IsValidSurrogateMultipliers μ = ((∀ p : Fin m, 0 ≤ μ p) ∧ μ ≠ 0) := rfl

/-- Logical characterization of `IsValidSurrogateMultipliers`. -/
@[simp, grind =]
theorem isValidSurrogateMultipliers_iff {m : ℕ} {μ : Fin m → ℝ} :
    IsValidSurrogateMultipliers μ ↔ (∀ p : Fin m, 0 ≤ μ p) ∧ μ ≠ 0 := Iff.rfl

/-- The all-ones multiplier `(1, …, 1)` used in `Chute1` is valid whenever `0 < m`. -/
theorem isValidSurrogateMultipliers_ones {m : ℕ} (hm : 0 < m) :
    IsValidSurrogateMultipliers (fun _ : Fin m ↦ (1 : ℝ)) := by
  refine ⟨fun _ ↦ zero_le_one, fun h ↦ ?_⟩
  have h0 := congrFun h ⟨0, hm⟩
  norm_num at h0

/-- The Euclidean-normalized all-ones vector used as initial multiplier in `Suboptimal`
(`Chute2`) is valid whenever `0 < m`. -/
theorem isValidSurrogateMultipliers_unit {m : ℕ} (hm : 0 < m) :
    IsValidSurrogateMultipliers (fun _ : Fin m ↦ (1 : ℝ) / Real.sqrt m) := by
  refine ⟨fun _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _), fun h ↦ ?_⟩
  have h0 := congrFun h ⟨0, hm⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  simp only [one_div] at h0
  exact hsqrt (inv_eq_zero.mp h0)

/-- The surrogate relaxation feasible set
`X'_0(\mu) := {x \in X | \sum_p \mu_p g_p(x) \le \sum_p \mu_p b_p}`. -/
def surrogateFeasibleSet (P : MOMIPProblem) (μ : Fin P.m → ℝ) :
    Set (Fin (P.n₁ + P.n₂) → ℝ) :=
  {x ∈ P.domain | ∑ p : Fin P.m, μ p * P.g p x ≤ ∑ p : Fin P.m, μ p * P.b p}

/-- Definitional equality for `MOMIPProblem.surrogateFeasibleSet`. -/
theorem surrogateFeasibleSet_def (P : MOMIPProblem) (μ : Fin P.m → ℝ) :
    P.surrogateFeasibleSet μ =
      {x ∈ P.domain | ∑ p : Fin P.m, μ p * P.g p x ≤ ∑ p : Fin P.m, μ p * P.b p} := rfl

/-- Membership characterization for `MOMIPProblem.surrogateFeasibleSet`. -/
@[simp, grind =]
theorem mem_surrogateFeasibleSet_iff {P : MOMIPProblem} {μ : Fin P.m → ℝ}
    {x : Fin (P.n₁ + P.n₂) → ℝ} :
    x ∈ P.surrogateFeasibleSet μ ↔
      x ∈ P.domain ∧ ∑ p : Fin P.m, μ p * P.g p x ≤ ∑ p : Fin P.m, μ p * P.b p := Iff.rfl

/-- Containment `X₀ ⊆ X'_0(\mu)` whenever `\mu_p \ge 0` for all `p`. -/
theorem feasibleSet_subset_surrogateFeasibleSet (P : MOMIPProblem) {μ : Fin P.m → ℝ}
    (hμ : ∀ p : Fin P.m, 0 ≤ μ p) : P.feasibleSet ⊆ P.surrogateFeasibleSet μ :=
  fun _ ⟨hx_dom, hxg⟩ ↦
    ⟨hx_dom, Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hxg p) (hμ p)⟩

/-- Positive scalar invariance `X'_0(c \cdot \mu) = X'_0(\mu)` for `0 < c`. -/
theorem surrogateFeasibleSet_smul (P : MOMIPProblem) (μ : Fin P.m → ℝ) {c : ℝ} (hc : 0 < c) :
    P.surrogateFeasibleSet (c • μ) = P.surrogateFeasibleSet μ := by
  ext x
  simp only [mem_surrogateFeasibleSet_iff, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    mul_le_mul_iff_right₀ hc]

/-- **Surrogate weak duality (general relaxation)**: if `X₀ ⊆ X'` and `x_rel` minimizes
`augChebObj` over `X'`, then its objective value bounds `augChebObj` at any `x_primal ∈ X₀`
from below (`s_{X'} \le s`). -/
theorem weak_duality_of_relaxation {P : MOMIPProblem}
    {X' : Set (Fin (P.n₁ + P.n₂) → ℝ)} (hsub : P.feasibleSet ⊆ X')
    {lam yStar : Fin P.k → ℝ} {ρ : ℝ} {x_rel x_primal : Fin (P.n₁ + P.n₂) → ℝ}
    (hrel : IsMinOn (P.augChebObj lam yStar ρ) X' x_rel) (hprimal : x_primal ∈ P.feasibleSet) :
    P.augChebObj lam yStar ρ x_rel ≤ P.augChebObj lam yStar ρ x_primal :=
  hrel (hsub hprimal)

/-- **Surrogate weak duality (`s(\mu) \le s`)**: for any nonnegative multipliers `\mu \ge 0`, any
minimizer `x_rel` of `augChebObj` over `X'_0(\mu)`, and any primal feasible point `x_primal ∈ X₀`,
we have `s(\mu) \le s`. -/
theorem surrogate_weak_duality {P : MOMIPProblem} {μ : Fin P.m → ℝ}
    (hμ : ∀ p : Fin P.m, 0 ≤ μ p) {lam yStar : Fin P.k → ℝ} {ρ : ℝ}
    {x_rel x_primal : Fin (P.n₁ + P.n₂) → ℝ}
    (hrel : IsMinOn (P.augChebObj lam yStar ρ) (P.surrogateFeasibleSet μ) x_rel)
    (hprimal : x_primal ∈ P.feasibleSet) :
    P.augChebObj lam yStar ρ x_rel ≤ P.augChebObj lam yStar ρ x_primal :=
  weak_duality_of_relaxation (P.feasibleSet_subset_surrogateFeasibleSet hμ) hrel hprimal

/-- **Surrogate dual bound (`\eqref{surr_rlx_dual}`, `s^* \le s`)**: the supremum `s^*` of all
attained surrogate minimum values `s(\mu)` over valid multipliers `\mu \ge 0, \mu \ne 0` is at
most the primal value `P.augChebObj lam yStar ρ x_primal` at any `x_primal ∈ X₀`. -/
theorem surrogate_dual_le_primal {P : MOMIPProblem} (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    {x_primal : Fin (P.n₁ + P.n₂) → ℝ} (hprimal : x_primal ∈ P.feasibleSet)
    (hne : ({v : ℝ | ∃ μ : Fin P.m → ℝ, IsValidSurrogateMultipliers μ ∧
      ∃ x_rel ∈ P.surrogateFeasibleSet μ,
        IsMinOn (P.augChebObj lam yStar ρ) (P.surrogateFeasibleSet μ) x_rel ∧
        P.augChebObj lam yStar ρ x_rel = v}).Nonempty) :
    sSup {v : ℝ | ∃ μ : Fin P.m → ℝ, IsValidSurrogateMultipliers μ ∧
      ∃ x_rel ∈ P.surrogateFeasibleSet μ,
        IsMinOn (P.augChebObj lam yStar ρ) (P.surrogateFeasibleSet μ) x_rel ∧
        P.augChebObj lam yStar ρ x_rel = v} ≤
      P.augChebObj lam yStar ρ x_primal := by
  refine csSup_le hne ?_
  rintro v ⟨μ, hμ, x_rel, _, hmin, rfl⟩
  exact surrogate_weak_duality hμ.1 hmin hprimal

/-- Any minimizer `x'` of `ChebRLX(X'_0(\mu), \lambda')` (with `\mu \ge 0`, `\lambda' \ge 0`,
`0 < \rho`, and `x' ∈ X'_0(\mu)`) forms a singleton upper shell `{x'}`. -/
theorem isUpperShell_of_isMinOn_surrogate {P : MOMIPProblem} (hk : 0 < P.k)
    {μ : Fin P.m → ℝ} (hμ : ∀ p : Fin P.m, 0 ≤ μ p)
    {lam' yStar : Fin P.k → ℝ} (hlam' : ∀ l, 0 ≤ lam' l) {ρ : ℝ} (hρ : 0 < ρ)
    {x' : Fin (P.n₁ + P.n₂) → ℝ} (hx'_mem : x' ∈ P.surrogateFeasibleSet μ)
    (hx' : IsMinOn (P.augChebObj lam' yStar ρ) (P.surrogateFeasibleSet μ) x') :
    P.IsUpperShell {x'} :=
  isUpperShell_singleton_of_isMinOn_relaxation hk
    (P.feasibleSet_subset_surrogateFeasibleSet hμ) hlam' hρ hx'_mem hx'

/-! ### `FindUpperShell` algorithm -/

/-- One probing weight perturbation step: fixes `\bar{l}` and subtracts `\delta / (k - 1)` from
every coordinate `l \ne \bar{l}`. -/
noncomputable def probeStep {k : ℕ} (lam : Fin k → ℝ) (lBar : Fin k) (δ : ℝ) : Fin k → ℝ :=
  fun l ↦ if l = lBar then lam l else lam l - δ / ((k : ℝ) - 1)

/-- Definitional equality for `probeStep`. -/
theorem probeStep_def {k : ℕ} (lam : Fin k → ℝ) (lBar : Fin k) (δ : ℝ) :
    probeStep lam lBar δ = fun l ↦ if l = lBar then lam l else lam l - δ / ((k : ℝ) - 1) := rfl

/-- Evaluation of `probeStep` at `\bar{l}` and at `l \ne \bar{l}`. -/
@[simp, grind =]
theorem probeStep_apply {k : ℕ} (lam : Fin k → ℝ) (lBar : Fin k) (δ : ℝ) (l : Fin k) :
    probeStep lam lBar δ l = if l = lBar then lam l else lam l - δ / ((k : ℝ) - 1) := rfl

/-- Step positivity guard used in `FindUpperShell`: strict (`> 0`) when `strictGuard = true` and
non-strict (`≥ 0`) when `strictGuard = false`. -/
def probeGuard (strictGuard : Bool) (k : ℕ) (lBar : Fin k) (δ : ℝ) (lam' : Fin k → ℝ) : Prop :=
  if strictGuard then ∀ l : Fin k, l ≠ lBar → 0 < lam' l - δ / ((k : ℝ) - 1)
  else ∀ l : Fin k, l ≠ lBar → 0 ≤ lam' l - δ / ((k : ℝ) - 1)

/-- Definitional equality for `probeGuard`. -/
theorem probeGuard_def (strictGuard : Bool) (k : ℕ) (lBar : Fin k) (δ : ℝ) (lam' : Fin k → ℝ) :
    probeGuard strictGuard k lBar δ lam' =
      (if strictGuard then ∀ l : Fin k, l ≠ lBar → 0 < lam' l - δ / ((k : ℝ) - 1)
      else ∀ l : Fin k, l ≠ lBar → 0 ≤ lam' l - δ / ((k : ℝ) - 1)) := rfl

/-- Characterization of `probeGuard true`. -/
@[simp, grind =]
theorem probeGuard_true {k : ℕ} {lBar : Fin k} {δ : ℝ} {lam' : Fin k → ℝ} :
    probeGuard true k lBar δ lam' ↔
      ∀ l : Fin k, l ≠ lBar → 0 < lam' l - δ / ((k : ℝ) - 1) := Iff.rfl

/-- Characterization of `probeGuard false`. -/
@[simp, grind =]
theorem probeGuard_false {k : ℕ} {lBar : Fin k} {δ : ℝ} {lam' : Fin k → ℝ} :
    probeGuard false k lBar δ lam' ↔
      ∀ l : Fin k, l ≠ lBar → 0 ≤ lam' l - δ / ((k : ℝ) - 1) := Iff.rfl

/-- Core loop of `FindUpperShell`, parameterized by `strictGuard`
(`true` for `> 0`, `false` for `\ge 0`) and `capUpper` (`true` for `\min(y^*_{\bar{l}},
f_{\bar{l}}(x))`, `false` for raw `f_{\bar{l}}(x)`). -/
noncomputable def findUpperShellLoop (strictGuard capUpper : Bool) (P : MOMIPProblem)
    (yStar L : Fin P.k → ℝ) (lBar : Fin P.k) (δ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) (lam' : Fin P.k → ℝ) :
    ℕ → Finset (Fin (P.n₁ + P.n₂) → ℝ) × ℝ
  | 0 => (S_U, yStar lBar)
  | fuel + 1 =>
    let _ := Classical.propDecidable (probeGuard strictGuard P.k lBar δ lam')
    if lam' lBar < 1 then
      if probeGuard strictGuard P.k lBar δ lam' then
        let lamNext := probeStep lam' lBar δ
        let x := solveRLX lamNext
        let S_U' := insert x S_U
        let _ := Classical.propDecidable (P.IsUpperBoundSource L x lBar)
        if P.IsUpperBoundSource L x lBar then
          (S_U', cond capUpper (min (yStar lBar) (P.f lBar x)) (P.f lBar x))
        else
          findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX S_U'
            (Function.update lamNext lBar (lamNext lBar + δ)) fuel
      else
        (S_U, yStar lBar)
    else
      (S_U, yStar lBar)

/-- Base case of `findUpperShellLoop` at `fuel = 0`. -/
@[simp]
theorem findUpperShellLoop_zero (strictGuard capUpper : Bool) (P : MOMIPProblem)
    (yStar L : Fin P.k → ℝ) (lBar : Fin P.k) (δ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) (lam' : Fin P.k → ℝ) :
    findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX S_U lam' 0 =
      (S_U, yStar lBar) := rfl

/-- Step equation of `findUpperShellLoop` at `fuel + 1`. -/
theorem findUpperShellLoop_succ (strictGuard capUpper : Bool) (P : MOMIPProblem)
    (yStar L : Fin P.k → ℝ) (lBar : Fin P.k) (δ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) (lam' : Fin P.k → ℝ) (fuel : ℕ) :
    findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX S_U lam' (fuel + 1) =
      (let _ := Classical.propDecidable (probeGuard strictGuard P.k lBar δ lam')
      if lam' lBar < 1 then
        if probeGuard strictGuard P.k lBar δ lam' then
          let lamNext := probeStep lam' lBar δ
          let x := solveRLX lamNext
          let S_U' := insert x S_U
          let _ := Classical.propDecidable (P.IsUpperBoundSource L x lBar)
          if P.IsUpperBoundSource L x lBar then
            (S_U', cond capUpper (min (yStar lBar) (P.f lBar x)) (P.f lBar x))
          else
            findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX S_U'
              (Function.update lamNext lBar (lamNext lBar + δ)) fuel
        else
          (S_U, yStar lBar)
      else
        (S_U, yStar lBar)) := rfl

/-- Initial shifted probing vector `\lambda' := \lambda` with `\lambda'_{\bar{l}} :=
\lambda_{\bar{l}} + \delta`. -/
noncomputable def initProbeWeights {k : ℕ} (lam : Fin k → ℝ) (lBar : Fin k) (δ : ℝ) :
    Fin k → ℝ :=
  Function.update lam lBar (lam lBar + δ)

/-- Definitional equality for `initProbeWeights`. -/
theorem initProbeWeights_def {k : ℕ} (lam : Fin k → ℝ) (lBar : Fin k) (δ : ℝ) :
    initProbeWeights lam lBar δ = Function.update lam lBar (lam lBar + δ) := rfl

/-- Repaired `FindUpperShell` algorithm: uses the strict positivity
guard `0 < \lambda'_l - \delta / (k - 1)` and caps accepted upper bounds by `y^*_{\bar{l}}`. -/
noncomputable def findUpperShell (P : MOMIPProblem) (lam yStar L : Fin P.k → ℝ) (γ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) (lBar : Fin P.k) :
    Finset (Fin (P.n₁ + P.n₂) → ℝ) × ℝ :=
  let δ := (1 - lam lBar) / γ
  findUpperShellLoop true true P yStar L lBar δ solveRLX ∅
    (initProbeWeights lam lBar δ) (Nat.floor γ + 1)

/-- Definitional equality for `MOMIPProblem.findUpperShell`. -/
theorem findUpperShell_def (P : MOMIPProblem) (lam yStar L : Fin P.k → ℝ) (γ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) (lBar : Fin P.k) :
    P.findUpperShell lam yStar L γ solveRLX lBar =
      let δ := (1 - lam lBar) / γ
      findUpperShellLoop true true P yStar L lBar δ solveRLX ∅
        (initProbeWeights lam lBar δ) (Nat.floor γ + 1) := rfl

/-- Raw `FindUpperShell` matching the pseudocode of `\label{FindUpperShell_l}` (`< 0` break,
so `\ge 0` continuation, and unguarded `U_{\bar{l}} := f_{\bar{l}}(x)`). -/
noncomputable def findUpperShellRaw (P : MOMIPProblem) (lam yStar L : Fin P.k → ℝ) (γ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) (lBar : Fin P.k) :
    Finset (Fin (P.n₁ + P.n₂) → ℝ) × ℝ :=
  let δ := (1 - lam lBar) / γ
  findUpperShellLoop false false P yStar L lBar δ solveRLX ∅
    (initProbeWeights lam lBar δ) (Nat.floor γ + 1)

/-- Definitional equality for `MOMIPProblem.findUpperShellRaw`. -/
theorem findUpperShellRaw_def (P : MOMIPProblem) (lam yStar L : Fin P.k → ℝ) (γ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) (lBar : Fin P.k) :
    P.findUpperShellRaw lam yStar L γ solveRLX lBar =
      let δ := (1 - lam lBar) / γ
      findUpperShellLoop false false P yStar L lBar δ solveRLX ∅
        (initProbeWeights lam lBar δ) (Nat.floor γ + 1) := rfl

/-- Predicate recording every probing weight vector `lamNext` queried by `findUpperShellLoop`. -/
def ProbedWeights (strictGuard : Bool) (P : MOMIPProblem) (L : Fin P.k → ℝ) (lBar : Fin P.k)
    (δ : ℝ) (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (lam' w : Fin P.k → ℝ) : ℕ → Prop
  | 0 => False
  | fuel + 1 =>
    lam' lBar < 1 ∧
      probeGuard strictGuard P.k lBar δ lam' ∧
        let lamNext := probeStep lam' lBar δ
        (w = lamNext ∨
          (¬ P.IsUpperBoundSource L (solveRLX lamNext) lBar ∧
            ProbedWeights strictGuard P L lBar δ solveRLX
              (Function.update lamNext lBar (lamNext lBar + δ)) w fuel))

/-- Every element in the `Finset` returned by `findUpperShellLoop` either belonged to the initial
`S_U` or equals `solveRLX w` for a probed weight vector `w`. -/
theorem mem_findUpperShellLoop_fst (strictGuard capUpper : Bool) (P : MOMIPProblem)
    (yStar L : Fin P.k → ℝ) (lBar : Fin P.k) (δ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    ∀ (fuel : ℕ) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) (lam' : Fin P.k → ℝ)
      (x : Fin (P.n₁ + P.n₂) → ℝ),
      x ∈ (findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX S_U lam' fuel).1 →
      x ∈ S_U ∨ ∃ w, ProbedWeights strictGuard P L lBar δ solveRLX lam' w fuel ∧ solveRLX w = x
  | 0, _, _, _, hx => Or.inl hx
  | fuel + 1, S_U, lam', x, hx => by
    dsimp only [findUpperShellLoop] at hx
    split_ifs at hx with h1 h2 h3
    · rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact Or.inr ⟨probeStep lam' lBar δ, ⟨h1, h2, Or.inl rfl⟩, rfl⟩
      · exact Or.inl hxS
    · rcases mem_findUpperShellLoop_fst strictGuard capUpper P yStar L lBar δ solveRLX
          fuel _ _ x hx with hxins | ⟨w, hw, rfl⟩
      · rcases Finset.mem_insert.mp hxins with rfl | hxS
        · exact Or.inr ⟨probeStep lam' lBar δ, ⟨h1, h2, Or.inl rfl⟩, rfl⟩
        · exact Or.inl hxS
      · exact Or.inr ⟨w, ⟨h1, h2, Or.inr ⟨h3, hw⟩⟩, rfl⟩
    · exact Or.inl hx
    · exact Or.inl hx

/-- **Termination / fuel-independence of `findUpperShellLoop`**: whenever
`1 ≤ lam' lBar + (fuel : ℝ) * δ` with `0 ≤ δ`, adding extra fuel does not change the result; in
particular `Nat.floor γ + 1` iterations always suffice. -/
theorem findUpperShellLoop_fuel_indep (strictGuard capUpper : Bool) (P : MOMIPProblem)
    (yStar L : Fin P.k → ℝ) (lBar : Fin P.k) {δ : ℝ} (hδ : 0 ≤ δ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    ∀ (fuel extra : ℕ) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) (lam' : Fin P.k → ℝ),
      1 ≤ lam' lBar + (fuel : ℝ) * δ →
      findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX S_U lam'
          (fuel + extra) =
        findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX S_U lam' fuel
  | 0, extra, S_U, lam', hge => by
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hge ⊢
    have hnot : ¬ lam' lBar < 1 := not_lt.mpr hge
    cases extra with
    | zero => rfl
    | succ m =>
      dsimp only [findUpperShellLoop]
      simp [hnot]
  | fuel + 1, extra, S_U, lam', hge => by
    rw [Nat.succ_add]
    dsimp only [findUpperShellLoop]
    split_ifs with h1 h2 h3
    · rfl
    · refine findUpperShellLoop_fuel_indep strictGuard capUpper P yStar L lBar hδ solveRLX
        fuel extra _ _ ?_
      simp only [Function.update_self, probeStep_apply, ↓reduceIte]
      push_cast at hge ⊢
      linarith
    · rfl
    · rfl

/-- Exact termination bound for `findUpperShell`: with `δ = (1 - lam lBar) / γ`, `0 < γ`, and
`lam lBar < 1`, the `while` loop never executes more than `Nat.floor γ` probing evaluations, so
`fuel ≥ Nat.floor γ + 1` gives identical results. -/
theorem findUpperShell_terminates (strictGuard capUpper : Bool) (P : MOMIPProblem)
    (lam yStar L : Fin P.k → ℝ) {γ : ℝ} (hγ : 0 < γ) (lBar : Fin P.k)
    (hlam_lt : lam lBar < 1) (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    {fuel : ℕ} (hfuel : Nat.floor γ + 1 ≤ fuel) :
    let δ := (1 - lam lBar) / γ
    findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX ∅
        (initProbeWeights lam lBar δ) fuel =
      findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX ∅
        (initProbeWeights lam lBar δ) (Nat.floor γ + 1) := by
  intro δ
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlam_lt) hγ
  have hge : 1 ≤ (initProbeWeights lam lBar δ) lBar + ((Nat.floor γ + 1 : ℕ) : ℝ) * δ := by
    rw [initProbeWeights_def, Function.update_self]
    have hfloor : γ < (Nat.floor γ : ℝ) + 1 := Nat.lt_floor_add_one γ
    have h1 : (1 : ℝ) < ((Nat.floor γ : ℝ) + 1) / γ := (one_lt_div hγ).mpr hfloor
    have h2 : 1 - lam lBar < ((Nat.floor γ : ℝ) + 1) * δ := by
      have : ((Nat.floor γ : ℝ) + 1) * δ = (((Nat.floor γ : ℝ) + 1) / γ) * (1 - lam lBar) := by
        dsimp [δ]
        ring
      rw [this]
      exact lt_mul_of_one_lt_left (sub_pos.mpr hlam_lt) h1
    push_cast
    linarith
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hfuel
  exact findUpperShellLoop_fuel_indep strictGuard capUpper P yStar L lBar hδ_pos.le solveRLX
    (Nat.floor γ + 1) extra ∅ (initProbeWeights lam lBar δ) hge

/-- **Simplex sum invariant**: if `2 ≤ P.k` and `∑ l, lam l = 1`, then every probing weight
vector `w` queried by `findUpperShellLoop` satisfies `∑ l, w l = 1`. -/
theorem findUpperShellLoop_probes_sum_one (strictGuard : Bool) {P : MOMIPProblem}
    (hk : 2 ≤ P.k) {L : Fin P.k → ℝ} {lBar : Fin P.k} (δ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    ∀ (fuel : ℕ) (lam' w : Fin P.k → ℝ),
      ∑ l : Fin P.k, lam' l = 1 + δ →
      ProbedWeights strictGuard P L lBar δ solveRLX lam' w fuel →
      ∑ l : Fin P.k, w l = 1
  | 0, _, _, _, hw => False.elim hw
  | fuel + 1, lam', w, hsum, hw => by
    have hk_sub : (P.k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ P.k := by exact_mod_cast hk
      linarith
    have hprobe_sum : ∑ l : Fin P.k, probeStep lam' lBar δ l = 1 := by
      have hsplit1 :
          ∑ l : Fin P.k, probeStep lam' lBar δ l =
            probeStep lam' lBar δ lBar + ∑ l ∈ Finset.univ.erase lBar, probeStep lam' lBar δ l :=
        (Finset.add_sum_erase Finset.univ (probeStep lam' lBar δ) (Finset.mem_univ lBar)).symm
      have hsplit2 :
          ∑ l : Fin P.k, lam' l =
            lam' lBar + ∑ l ∈ Finset.univ.erase lBar, lam' l :=
        (Finset.add_sum_erase Finset.univ lam' (Finset.mem_univ lBar)).symm
      have herase :
          ∑ l ∈ Finset.univ.erase lBar, probeStep lam' lBar δ l =
            ∑ l ∈ Finset.univ.erase lBar, lam' l -
              ((Finset.univ.erase lBar).card : ℝ) * (δ / ((P.k : ℝ) - 1)) := by
        have hcongr :
            ∑ l ∈ Finset.univ.erase lBar, probeStep lam' lBar δ l =
              ∑ l ∈ Finset.univ.erase lBar, (lam' l - δ / ((P.k : ℝ) - 1)) :=
          Finset.sum_congr rfl fun l hl ↦ by
            simp only [probeStep_apply, ite_eq_right_iff]
            exact fun h ↦ (Finset.ne_of_mem_erase hl h).elim
        rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.erase lBar).card : ℝ) = (P.k : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ lBar), Finset.card_fin]
        have hk1 : 1 ≤ P.k := Nat.one_le_of_lt hk
        rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [hsplit1, herase, hcard, mul_div_cancel₀ _ hk_sub]
      simp only [probeStep_apply, ↓reduceIte]
      linarith [hsplit2, hsum]
    rcases hw with ⟨_, _, rfl | ⟨_, hrec⟩⟩
    · exact hprobe_sum
    · refine findUpperShellLoop_probes_sum_one strictGuard hk δ solveRLX fuel _ w ?_ hrec
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lBar), Function.update_self]
      have herase :
          ∑ l ∈ Finset.univ.erase lBar, Function.update (probeStep lam' lBar δ) lBar
              (probeStep lam' lBar δ lBar + δ) l =
            ∑ l ∈ Finset.univ.erase lBar, probeStep lam' lBar δ l :=
        Finset.sum_congr rfl fun l hl ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
      rw [herase]
      have hsplit :
          ∑ l : Fin P.k, probeStep lam' lBar δ l =
            probeStep lam' lBar δ lBar + ∑ l ∈ Finset.univ.erase lBar, probeStep lam' lBar δ l :=
        (Finset.add_sum_erase Finset.univ (probeStep lam' lBar δ) (Finset.mem_univ lBar)).symm
      linarith

/-- Simplex sum invariant for `findUpperShell` and `findUpperShellRaw`: if `2 ≤ P.k` and
`∑ l, lam l = 1`, every probing vector `w` satisfies `∑ l, w l = 1`. -/
theorem findUpperShell_probes_sum_one (strictGuard : Bool) {P : MOMIPProblem} (hk : 2 ≤ P.k)
    {lam L : Fin P.k → ℝ} {lBar : Fin P.k} (δ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (hsum : ∑ l : Fin P.k, lam l = 1) {fuel : ℕ} {w : Fin P.k → ℝ}
    (hw : ProbedWeights strictGuard P L lBar δ solveRLX (initProbeWeights lam lBar δ) w fuel) :
    ∑ l : Fin P.k, w l = 1 := by
  refine findUpperShellLoop_probes_sum_one strictGuard hk δ solveRLX fuel _ w ?_ hw
  rw [initProbeWeights_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lBar),
    Function.update_self]
  have herase :
      ∑ l ∈ Finset.univ.erase lBar, Function.update lam lBar (lam lBar + δ) l =
        ∑ l ∈ Finset.univ.erase lBar, lam l :=
    Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
  rw [herase]
  have hsplit : ∑ l : Fin P.k, lam l = lam lBar + ∑ l ∈ Finset.univ.erase lBar, lam l :=
    (Finset.add_sum_erase Finset.univ lam (Finset.mem_univ lBar)).symm
  linarith

/-- **Strict positivity invariant for repaired `FindUpperShell`**: with `strictGuard = true`,
`0 < lam lBar`, and `0 < δ`, every probing vector `w` has `∀ l, 0 < w l`. -/
theorem findUpperShellLoop_probes_pos {P : MOMIPProblem} {L : Fin P.k → ℝ} {lBar : Fin P.k}
    {δ : ℝ} (hδ : 0 < δ) (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    ∀ (fuel : ℕ) (lam' w : Fin P.k → ℝ),
      0 < lam' lBar →
      ProbedWeights true P L lBar δ solveRLX lam' w fuel →
      ∀ l : Fin P.k, 0 < w l
  | 0, _, _, _, hw => False.elim hw
  | fuel + 1, lam', w, hpos, hw => by
    rcases hw with ⟨_, hok, rfl | ⟨_, hrec⟩⟩
    · rw [probeGuard_true] at hok
      intro l
      by_cases hl : l = lBar
      · subst hl; simp [hpos]
      · simp only [probeStep_apply, hl, ↓reduceIte]
        exact hok l hl
    · refine findUpperShellLoop_probes_pos hδ solveRLX fuel _ w ?_ hrec
      simp only [Function.update_self, probeStep_apply, ↓reduceIte]
      linarith

/-- **Strict positivity invariant for `findUpperShell`**: with `0 < lam lBar` and `0 < δ`, every
probing vector `w` queried by `findUpperShell` satisfies `∀ l, 0 < w l`. -/
theorem findUpperShell_probes_pos {P : MOMIPProblem} {lam L : Fin P.k → ℝ} {lBar : Fin P.k}
    {δ : ℝ} (hδ : 0 < δ) (hlam_pos : 0 < lam lBar)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    {fuel : ℕ} {w : Fin P.k → ℝ}
    (hw : ProbedWeights true P L lBar δ solveRLX (initProbeWeights lam lBar δ) w fuel) :
    ∀ l : Fin P.k, 0 < w l := by
  refine findUpperShellLoop_probes_pos hδ solveRLX fuel _ w ?_ hw
  rw [initProbeWeights_def, Function.update_self]
  linarith

/-- Nonnegativity invariant for raw `FindUpperShell` (`strictGuard = false`): with `0 < lam lBar`
and `0 < δ`, every probing vector `w` satisfies `∀ l, 0 ≤ w l` (with `0` strictly positive at
`lBar` and possibly `0` off `lBar`). -/
theorem findUpperShellRaw_probes_nonneg {P : MOMIPProblem} {L : Fin P.k → ℝ} {lBar : Fin P.k}
    {δ : ℝ} (hδ : 0 < δ) (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    ∀ (fuel : ℕ) (lam' w : Fin P.k → ℝ),
      0 < lam' lBar →
      ProbedWeights false P L lBar δ solveRLX lam' w fuel →
      ∀ l : Fin P.k, 0 ≤ w l
  | 0, _, _, _, hw => False.elim hw
  | fuel + 1, lam', w, hpos, hw => by
    rcases hw with ⟨_, hok, rfl | ⟨_, hrec⟩⟩
    · rw [probeGuard_false] at hok
      intro l
      by_cases hl : l = lBar
      · subst hl; simp [hpos.le]
      · simp only [probeStep_apply, hl, ↓reduceIte]
        exact hok l hl
    · refine findUpperShellRaw_probes_nonneg hδ solveRLX fuel _ w ?_ hrec
      simp only [Function.update_self, probeStep_apply, ↓reduceIte]
      linarith

/-- **Upper-shell soundness for `FindUpperShell`**: if `solveRLX` returns a minimizer of
`ChebRLX(X', w)` on a relaxation `X' ⊇ X₀` for every probed weight vector `w`, and all probed
elements lie in `X'`, then the returned set `S^{\bar{l}}_U` is an upper-shell set
(`IsUpperShellSet`), because any two `ChebRLX` minimizers for `0 < ρ` are mutually non-dominated.
-/
theorem findUpperShellLoop_isUpperShellSet (strictGuard capUpper : Bool) {P : MOMIPProblem}
    (hk : 0 < P.k) {X' : Set (Fin (P.n₁ + P.n₂) → ℝ)} (hsub : P.feasibleSet ⊆ X')
    {yStar L : Fin P.k → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {lBar : Fin P.k}
    {δ : ℝ} (hδ : 0 < δ) {lam : Fin P.k → ℝ} (hlam_pos : 0 < lam lBar)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (hsolve_mem : ∀ w : Fin P.k → ℝ, (∀ l, 0 ≤ w l) → solveRLX w ∈ X')
    (hsolve_min : ∀ w : Fin P.k → ℝ, (∀ l, 0 ≤ w l) →
      IsMinOn (P.augChebObj w yStar ρ) X' (solveRLX w))
    (fuel : ℕ) :
    P.IsUpperShellSet
      (findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX ∅
        (initProbeWeights lam lBar δ) fuel).1 := by
  have hinit_pos : 0 < initProbeWeights lam lBar δ lBar := by
    rw [initProbeWeights_def, Function.update_self]
    linarith
  have hw_nonneg : ∀ w, ProbedWeights strictGuard P L lBar δ solveRLX
      (initProbeWeights lam lBar δ) w fuel → ∀ l, 0 ≤ w l := fun w hw ↦ by
    cases strictGuard
    · exact findUpperShellRaw_probes_nonneg hδ solveRLX fuel _ w hinit_pos hw
    · exact fun l ↦ (findUpperShellLoop_probes_pos hδ solveRLX fuel _ w hinit_pos hw l).le
  refine ⟨fun x hx x' hx' hdom ↦ ?_, fun x hx xStar hxStar hdom ↦ ?_⟩
  · rcases mem_findUpperShellLoop_fst strictGuard capUpper P yStar L lBar δ solveRLX
        fuel ∅ (initProbeWeights lam lBar δ) x hx with hx_emp | ⟨w, hw, rfl⟩
    · exact (Finset.notMem_empty _ hx_emp).elim
    · rcases mem_findUpperShellLoop_fst strictGuard capUpper P yStar L lBar δ solveRLX
          fuel ∅ (initProbeWeights lam lBar δ) x' hx' with hx'_emp | ⟨w', hw', rfl⟩
      · exact (Finset.notMem_empty _ hx'_emp).elim
      · have hmin := hsolve_min w (hw_nonneg w hw)
        have hmem' := hsolve_mem w' (hw_nonneg w' hw')
        exact not_lt_of_ge (hmin hmem') (augChebObj_lt_of_dominates hk (hw_nonneg w hw) hρ hdom)
  · rcases mem_findUpperShellLoop_fst strictGuard capUpper P yStar L lBar δ solveRLX
        fuel ∅ (initProbeWeights lam lBar δ) x hx with hx_emp | ⟨w, hw, rfl⟩
    · exact (Finset.notMem_empty _ hx_emp).elim
    · exact lemma2_not_dominated_of_isMinOn_relaxation hk hsub (hw_nonneg w hw) hρ
        (hsolve_min w (hw_nonneg w hw)) (paretoSet_subset_feasibleSet P hxStar) hdom

/-- Soundness of the scalar upper bound returned by `findUpperShellLoop`: whenever every probed
point is not dominated by `xOpt ∈ N`, `L ≤ f(xOpt)`, and `f_{\bar{l}}(xOpt) ≤ y^*_{\bar{l}}`,
the returned bound `U` satisfies `f_{\bar{l}}(xOpt) ≤ U`. -/
theorem le_findUpperShellLoop_snd (strictGuard capUpper : Bool) {P : MOMIPProblem}
    {yStar L : Fin P.k → ℝ} {lBar : Fin P.k} {δ : ℝ}
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    {xOpt : Fin (P.n₁ + P.n₂) → ℝ} (hxOpt : xOpt ∈ P.paretoSet)
    (hL : ∀ l : Fin P.k, L l ≤ P.f l xOpt) (hy : P.f lBar xOpt ≤ yStar lBar) :
    ∀ (fuel : ℕ) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) (lam' : Fin P.k → ℝ),
      (∀ w, ProbedWeights strictGuard P L lBar δ solveRLX lam' w fuel →
        ¬ P.Dominates xOpt (solveRLX w)) →
      P.f lBar xOpt ≤
        (findUpperShellLoop strictGuard capUpper P yStar L lBar δ solveRLX S_U lam' fuel).2
  | 0, _, _, _ => hy
  | fuel + 1, S_U, lam', hndom => by
    dsimp only [findUpperShellLoop]
    split_ifs with h1 h2 h3
    · have hnd := hndom (probeStep lam' lBar δ) ⟨h1, h2, Or.inl rfl⟩
      have hf_le : P.f lBar xOpt ≤ P.f lBar (solveRLX (probeStep lam' lBar δ)) := by
        by_contra hlt
        push Not at hlt
        have hle : ∀ l : Fin P.k, P.f l (solveRLX (probeStep lam' lBar δ)) ≤ P.f l xOpt :=
          fun l ↦ by
            by_cases hl : l = lBar
            · subst hl; exact hlt.le
            · exact (h3.2 l hl).trans (hL l)
        exact hnd (dominates_iff_exists_lt.mpr ⟨hle, lBar, hlt⟩)
      cases capUpper
      · exact hf_le
      · exact le_min hy hf_le
    · refine le_findUpperShellLoop_snd strictGuard capUpper solveRLX hxOpt hL hy fuel _ _ ?_
      intro w hw
      exact hndom w ⟨h1, h2, Or.inr ⟨h3, hw⟩⟩
    · exact hy
    · exact hy

/-- When `capUpper = true` (`findUpperShell`), the returned upper bound never exceeds
`y^*_{\bar{l}}` (matching Section 4.1, immediately following Algorithm `FindUpperShell`). -/
theorem findUpperShellLoop_snd_le_yStar (strictGuard : Bool) (P : MOMIPProblem)
    (yStar L : Fin P.k → ℝ) (lBar : Fin P.k) (δ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    ∀ (fuel : ℕ) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) (lam' : Fin P.k → ℝ),
      (findUpperShellLoop strictGuard true P yStar L lBar δ solveRLX S_U lam' fuel).2 ≤
        yStar lBar
  | 0, _, _ => le_rfl
  | fuel + 1, S_U, lam' => by
    dsimp only [findUpperShellLoop]
    split_ifs with h1 h2 h3
    · exact min_le_left _ _
    · exact findUpperShellLoop_snd_le_yStar strictGuard P yStar L lBar δ solveRLX fuel _ _
    · exact le_rfl
    · exact le_rfl

/-- **Main soundness theorem for repaired `findUpperShell`**:
1. `S^{\bar{l}}_U` is an upper-shell set (`IsUpperShellSet`),
2. `f_{\bar{l}}(xOpt) ≤ U_{\bar{l}}`,
3. `U_{\bar{l}} ≤ y^*_{\bar{l}}`. -/
theorem findUpperShell_sound {P : MOMIPProblem} (hk : 0 < P.k)
    {X' : Set (Fin (P.n₁ + P.n₂) → ℝ)} (hsub : P.feasibleSet ⊆ X')
    {lam yStar L : Fin P.k → ℝ} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    {lBar : Fin P.k} (hlam_pos : 0 < lam lBar) (hlam_lt : lam lBar < 1)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (hsolve_mem : ∀ w : Fin P.k → ℝ, (∀ l, 0 < w l) → solveRLX w ∈ X')
    (hsolve_min : ∀ w : Fin P.k → ℝ, (∀ l, 0 < w l) →
      IsMinOn (P.augChebObj w yStar ρ) X' (solveRLX w))
    {xOpt : Fin (P.n₁ + P.n₂) → ℝ} (hxOpt : xOpt ∈ P.paretoSet)
    (hL : ∀ l : Fin P.k, L l ≤ P.f l xOpt) (hy : P.f lBar xOpt ≤ yStar lBar) :
    let res := P.findUpperShell lam yStar L γ solveRLX lBar
    P.IsUpperShellSet res.1 ∧ P.f lBar xOpt ≤ res.2 ∧ res.2 ≤ yStar lBar := by
  let δ := (1 - lam lBar) / γ
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlam_lt) hγ
  have hinit_pos : 0 < initProbeWeights lam lBar δ lBar := by
    rw [initProbeWeights_def, Function.update_self]
    linarith
  have hw_pos : ∀ w, ProbedWeights true P L lBar δ solveRLX
      (initProbeWeights lam lBar δ) w (Nat.floor γ + 1) → ∀ l, 0 < w l := fun w hw ↦
    findUpperShellLoop_probes_pos hδ solveRLX (Nat.floor γ + 1) _ w hinit_pos hw
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x hx x' hx' hdom ↦ ?_, fun x hx xStar hxStar hdom ↦ ?_⟩
    · rcases mem_findUpperShellLoop_fst true true P yStar L lBar δ solveRLX
          (Nat.floor γ + 1) ∅ (initProbeWeights lam lBar δ) x hx with hx_emp | ⟨w, hw, rfl⟩
      · exact (Finset.notMem_empty _ hx_emp).elim
      · rcases mem_findUpperShellLoop_fst true true P yStar L lBar δ solveRLX
            (Nat.floor γ + 1) ∅ (initProbeWeights lam lBar δ) x' hx' with hx'_emp | ⟨w', hw', rfl⟩
        · exact (Finset.notMem_empty _ hx'_emp).elim
        · have hw_nn : ∀ l, 0 ≤ w l := fun l ↦ (hw_pos w hw l).le
          exact not_lt_of_ge (hsolve_min w (hw_pos w hw) (hsolve_mem w' (hw_pos w' hw')))
            (augChebObj_lt_of_dominates hk hw_nn hρ hdom)
    · rcases mem_findUpperShellLoop_fst true true P yStar L lBar δ solveRLX
          (Nat.floor γ + 1) ∅ (initProbeWeights lam lBar δ) x hx with hx_emp | ⟨w, hw, rfl⟩
      · exact (Finset.notMem_empty _ hx_emp).elim
      · exact lemma2_not_dominated_of_isMinOn_relaxation hk hsub
          (fun l ↦ (hw_pos w hw l).le) hρ (hsolve_min w (hw_pos w hw))
          (paretoSet_subset_feasibleSet P hxStar) hdom
  · refine le_findUpperShellLoop_snd true true solveRLX hxOpt hL hy (Nat.floor γ + 1) ∅
        (initProbeWeights lam lBar δ) fun w hw ↦ ?_
    exact lemma2_not_dominated_of_isMinOn_relaxation hk hsub
      (fun l ↦ (hw_pos w hw l).le) hρ (hsolve_min w (hw_pos w hw))
      (paretoSet_subset_feasibleSet P hxOpt)
  · exact findUpperShellLoop_snd_le_yStar true P yStar L lBar δ solveRLX (Nat.floor γ + 1) ∅
      (initProbeWeights lam lBar δ)

/-- Condition guaranteeing that `findUpperShell` executes at least one probe, making `S^{\bar{l}}_U`
nonempty (`IsUpperShell`). -/
theorem findUpperShell_nonempty_of_first_step (P : MOMIPProblem) (lam yStar L : Fin P.k → ℝ)
    {γ : ℝ} (_hγ : 0 < γ) (lBar : Fin P.k)
    (hstep1 : lam lBar + (1 - lam lBar) / γ < 1)
    (hstep2 : ∀ l : Fin P.k, l ≠ lBar →
      0 < lam l - ((1 - lam lBar) / γ) / ((P.k : ℝ) - 1))
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    (P.findUpperShell lam yStar L γ solveRLX lBar).1.Nonempty := by
  rw [findUpperShell_def]
  set δ := (1 - lam lBar) / γ
  have hlt1 : (initProbeWeights lam lBar δ) lBar < 1 := by
    rw [initProbeWeights_def, Function.update_self]
    exact hstep1
  have hok : probeGuard true P.k lBar δ (initProbeWeights lam lBar δ) := by
    rw [probeGuard_true]
    intro l hl
    rw [initProbeWeights_def, Function.update_of_ne hl]
    exact hstep2 l hl
  have haux :
      ∀ (fuel : ℕ) (S_U : Finset (Fin (P.n₁ + P.n₂) → ℝ)) (lam' : Fin P.k → ℝ),
        S_U.Nonempty →
        (findUpperShellLoop true true P yStar L lBar δ solveRLX S_U lam' fuel).1.Nonempty := by
    intro fuel
    induction fuel with
    | zero => intro S_U lam' hne; exact hne
    | succ fuel ih =>
      intro S_U lam' hne
      dsimp only [findUpperShellLoop]
      split_ifs with _ _ _
      · exact Finset.insert_nonempty _ _
      · exact ih _ _ (Finset.insert_nonempty _ _)
      · exact hne
      · exact hne
  dsimp only [findUpperShellLoop]
  simp only [hlt1, hok, ↓reduceIte]
  split_ifs
  · exact Finset.insert_nonempty _ _
  · exact haux _ _ _ (Finset.insert_nonempty _ _)

/-! ### `Chute`, `Chute1`, and `Chute2` algorithms -/

/-- Generic `Chute` algorithm: computes lower shell `S_L = {INC^\lambda}`,
lower bounds `L(S_L, \lambda)`, per-coordinate upper shells `S^l_U` and upper bounds `U_l` via
`findUpperShell`, and returns `(S_L, S_U, R(S_L, S_U, \lambda))`. -/
noncomputable def chute (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (priorUpper : Fin P.k → ℝ) (lBarOpt : Fin P.k → Option ℝ)
    (incumbent : Fin (P.n₁ + P.n₂) → ℝ) (γ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    Finset (Fin (P.n₁ + P.n₂) → ℝ) × Finset (Fin (P.n₁ + P.n₂) → ℝ) × (Fin P.k → Set ℝ) :=
  let S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ) := {incumbent}
  let L := P.lowerBoundVec S_L lam yStar ρ priorUpper lBarOpt
  let S_U := Finset.univ.biUnion fun lBar : Fin P.k ↦
    (P.findUpperShell lam yStar L γ solveRLX lBar).1
  let U := fun lBar : Fin P.k ↦ (P.findUpperShell lam yStar L γ solveRLX lBar).2
  (S_L, S_U, intervalRepr L U)

/-- Definitional equality for `MOMIPProblem.chute`. -/
theorem chute_def (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (priorUpper : Fin P.k → ℝ) (lBarOpt : Fin P.k → Option ℝ)
    (incumbent : Fin (P.n₁ + P.n₂) → ℝ) (γ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    P.chute lam yStar ρ priorUpper lBarOpt incumbent γ solveRLX =
      (let S_L : Finset (Fin (P.n₁ + P.n₂) → ℝ) := {incumbent}
      let L := P.lowerBoundVec S_L lam yStar ρ priorUpper lBarOpt
      let S_U := Finset.univ.biUnion fun lBar : Fin P.k ↦
        (P.findUpperShell lam yStar L γ solveRLX lBar).1
      let U := fun lBar : Fin P.k ↦ (P.findUpperShell lam yStar L γ solveRLX lBar).2
      (S_L, S_U, intervalRepr L U)) := rfl

/-- `Chute1` (Section 4.2): `Chute` instantiated with uniform surrogate multipliers
`\mu = (1, …, 1)`. -/
noncomputable def chute1 (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (priorUpper : Fin P.k → ℝ) (lBarOpt : Fin P.k → Option ℝ)
    (incumbent : Fin (P.n₁ + P.n₂) → ℝ) (γ : ℝ)
    (solveSurr1 : (Fin P.m → ℝ) → (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    Finset (Fin (P.n₁ + P.n₂) → ℝ) × Finset (Fin (P.n₁ + P.n₂) → ℝ) × (Fin P.k → Set ℝ) :=
  P.chute lam yStar ρ priorUpper lBarOpt incumbent γ (solveSurr1 (fun _ ↦ 1))

/-- Definitional equality for `MOMIPProblem.chute1`. -/
theorem chute1_def (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (priorUpper : Fin P.k → ℝ) (lBarOpt : Fin P.k → Option ℝ)
    (incumbent : Fin (P.n₁ + P.n₂) → ℝ) (γ : ℝ)
    (solveSurr1 : (Fin P.m → ℝ) → (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    P.chute1 lam yStar ρ priorUpper lBarOpt incumbent γ solveSurr1 =
      P.chute lam yStar ρ priorUpper lBarOpt incumbent γ (solveSurr1 (fun _ ↦ 1)) := rfl

/-- `Chute2` (Section 4.2): `Chute` parameterized by a suboptimal surrogate multiplier vector
`\tilde{\mu}` for (`\eqref{surr_rlx_dual}`). -/
noncomputable def chute2 (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (priorUpper : Fin P.k → ℝ) (lBarOpt : Fin P.k → Option ℝ)
    (incumbent : Fin (P.n₁ + P.n₂) → ℝ) (γ : ℝ) (μTilde : Fin P.m → ℝ)
    (solveSurr : (Fin P.m → ℝ) → (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    Finset (Fin (P.n₁ + P.n₂) → ℝ) × Finset (Fin (P.n₁ + P.n₂) → ℝ) × (Fin P.k → Set ℝ) :=
  P.chute lam yStar ρ priorUpper lBarOpt incumbent γ (solveSurr μTilde)

/-- Definitional equality for `MOMIPProblem.chute2`. -/
theorem chute2_def (P : MOMIPProblem) (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (priorUpper : Fin P.k → ℝ) (lBarOpt : Fin P.k → Option ℝ)
    (incumbent : Fin (P.n₁ + P.n₂) → ℝ) (γ : ℝ) (μTilde : Fin P.m → ℝ)
    (solveSurr : (Fin P.m → ℝ) → (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    P.chute2 lam yStar ρ priorUpper lBarOpt incumbent γ μTilde solveSurr =
      P.chute lam yStar ρ priorUpper lBarOpt incumbent γ (solveSurr μTilde) := rfl

/-- The lower shell returned by `chute` is valid whenever `incumbent ∈ X₀`. -/
theorem chute_isLowerShell {P : MOMIPProblem} (lam yStar : Fin P.k → ℝ) (ρ : ℝ)
    (priorUpper : Fin P.k → ℝ) (lBarOpt : Fin P.k → Option ℝ)
    {incumbent : Fin (P.n₁ + P.n₂) → ℝ} (hinc : incumbent ∈ P.feasibleSet) (γ : ℝ)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    P.IsLowerShell (P.chute lam yStar ρ priorUpper lBarOpt incumbent γ solveRLX).1 :=
  isLowerShell_singleton hinc

/-- Helper bounding `ProbedWeights` positivity for all `lBar` inside `chute`. -/
private theorem chute_biUnion_isUpperShellSet {P : MOMIPProblem} (hk : 0 < P.k)
    {X' : Set (Fin (P.n₁ + P.n₂) → ℝ)} (hsub : P.feasibleSet ⊆ X')
    {lam yStar L : Fin P.k → ℝ} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_lt : ∀ l, lam l < 1)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (hsolve_mem : ∀ w : Fin P.k → ℝ, (∀ l, 0 < w l) → solveRLX w ∈ X')
    (hsolve_min : ∀ w : Fin P.k → ℝ, (∀ l, 0 < w l) →
      IsMinOn (P.augChebObj w yStar ρ) X' (solveRLX w)) :
    P.IsUpperShellSet
      (Finset.univ.biUnion fun lBar : Fin P.k ↦
        (P.findUpperShell lam yStar L γ solveRLX lBar).1) := by
  have hw_pos : ∀ (lBar : Fin P.k) (w : Fin P.k → ℝ),
      ProbedWeights true P L lBar ((1 - lam lBar) / γ) solveRLX
        (initProbeWeights lam lBar ((1 - lam lBar) / γ)) w (Nat.floor γ + 1) →
      ∀ l, 0 < w l := by
    intro lBar w hw
    have hδ : 0 < (1 - lam lBar) / γ := div_pos (sub_pos.mpr (hlam_lt lBar)) hγ
    have hinit : 0 < initProbeWeights lam lBar ((1 - lam lBar) / γ) lBar := by
      rw [initProbeWeights_def, Function.update_self]
      linarith [hlam_pos lBar]
    exact findUpperShellLoop_probes_pos hδ solveRLX (Nat.floor γ + 1) _ w hinit hw
  have hmem : ∀ x ∈ (Finset.univ.biUnion fun lBar : Fin P.k ↦
      (P.findUpperShell lam yStar L γ solveRLX lBar).1),
      ∃ (lBar : Fin P.k) (w : Fin P.k → ℝ),
        ProbedWeights true P L lBar ((1 - lam lBar) / γ) solveRLX
          (initProbeWeights lam lBar ((1 - lam lBar) / γ)) w (Nat.floor γ + 1) ∧
        solveRLX w = x := by
    intro x hx
    obtain ⟨lBar, _, hxl⟩ := Finset.mem_biUnion.mp hx
    rw [findUpperShell_def] at hxl
    rcases mem_findUpperShellLoop_fst true true P yStar L lBar ((1 - lam lBar) / γ) solveRLX
        (Nat.floor γ + 1) ∅ _ x hxl with hx_emp | ⟨w, hw, rfl⟩
    · exact (Finset.notMem_empty _ hx_emp).elim
    · exact ⟨lBar, w, hw, rfl⟩
  refine ⟨fun x hx x' hx' hdom ↦ ?_, fun x hx xStar hxStar hdom ↦ ?_⟩
  · obtain ⟨lBar, w, hw, rfl⟩ := hmem x hx
    obtain ⟨lBar', w', hw', rfl⟩ := hmem x' hx'
    have hw_p := hw_pos lBar w hw
    exact not_lt_of_ge (hsolve_min w hw_p (hsolve_mem w' (hw_pos lBar' w' hw')))
      (augChebObj_lt_of_dominates hk (fun l ↦ (hw_p l).le) hρ hdom)
  · obtain ⟨lBar, w, hw, rfl⟩ := hmem x hx
    have hw_p := hw_pos lBar w hw
    exact lemma2_not_dominated_of_isMinOn_relaxation hk hsub (fun l ↦ (hw_p l).le) hρ
      (hsolve_min w hw_p) (paretoSet_subset_feasibleSet P hxStar) hdom

/-- The upper shell `S_U` returned by `chute` is an upper-shell set (`IsUpperShellSet`). -/
theorem chute_isUpperShellSet {P : MOMIPProblem} (hk : 0 < P.k)
    {X' : Set (Fin (P.n₁ + P.n₂) → ℝ)} (hsub : P.feasibleSet ⊆ X')
    {lam yStar priorUpper : Fin P.k → ℝ} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (lBarOpt : Fin P.k → Option ℝ) (incumbent : Fin (P.n₁ + P.n₂) → ℝ)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_lt : ∀ l, lam l < 1)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (hsolve_mem : ∀ w : Fin P.k → ℝ, (∀ l, 0 < w l) → solveRLX w ∈ X')
    (hsolve_min : ∀ w : Fin P.k → ℝ, (∀ l, 0 < w l) →
      IsMinOn (P.augChebObj w yStar ρ) X' (solveRLX w)) :
    P.IsUpperShellSet (P.chute lam yStar ρ priorUpper lBarOpt incumbent γ solveRLX).2.1 := by
  rw [chute_def]
  exact chute_biUnion_isUpperShellSet hk hsub hρ hγ hlam_pos hlam_lt solveRLX hsolve_mem hsolve_min

/-- When at least one coordinate executes a first probe, `chute` produces a nonempty upper shell
`IsUpperShell P S_U`. -/
theorem chute_isUpperShell {P : MOMIPProblem} (hk : 0 < P.k)
    {X' : Set (Fin (P.n₁ + P.n₂) → ℝ)} (hsub : P.feasibleSet ⊆ X')
    {lam yStar priorUpper : Fin P.k → ℝ} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (lBarOpt : Fin P.k → Option ℝ) (incumbent : Fin (P.n₁ + P.n₂) → ℝ)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_lt : ∀ l, lam l < 1)
    (hprobe : ∃ lBar : Fin P.k, lam lBar + (1 - lam lBar) / γ < 1 ∧
      ∀ l : Fin P.k, l ≠ lBar → 0 < lam l - ((1 - lam lBar) / γ) / ((P.k : ℝ) - 1))
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (hsolve_mem : ∀ w : Fin P.k → ℝ, (∀ l, 0 < w l) → solveRLX w ∈ X')
    (hsolve_min : ∀ w : Fin P.k → ℝ, (∀ l, 0 < w l) →
      IsMinOn (P.augChebObj w yStar ρ) X' (solveRLX w)) :
    P.IsUpperShell (P.chute lam yStar ρ priorUpper lBarOpt incumbent γ solveRLX).2.1 := by
  refine ⟨?_, chute_isUpperShellSet hk hsub hρ hγ lBarOpt incumbent hlam_pos hlam_lt solveRLX
    hsolve_mem hsolve_min⟩
  obtain ⟨lBar, hstep1, hstep2⟩ := hprobe
  rw [chute_def]
  set L := P.lowerBoundVec {incumbent} lam yStar ρ priorUpper lBarOpt
  obtain ⟨x, hx⟩ := findUpperShell_nonempty_of_first_step P lam yStar L hγ lBar hstep1 hstep2
    solveRLX
  exact ⟨x, Finset.mem_biUnion.mpr ⟨lBar, Finset.mem_univ lBar, hx⟩⟩

/-- **Interval containment for `Chute` (`\eqref{eq_bounds}`)**: for any minimizer `xOpt` of
`P.augChebObj lam yStar ρ` on `X₀`, the interval representation returned by `chute` contains
`P.outcome xOpt` in every coordinate, and every upper bound satisfies `U_l ≤ y*_l`. -/
theorem outcome_mem_chute_intervalRepr {P : MOMIPProblem} (hk : 0 < P.k)
    {X' : Set (Fin (P.n₁ + P.n₂) → ℝ)} (hsub : P.feasibleSet ⊆ X')
    {lam yStar priorUpper : Fin P.k → ℝ} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    {lBarOpt : Fin P.k → Option ℝ} {incumbent : Fin (P.n₁ + P.n₂) → ℝ}
    (hinc : incumbent ∈ P.feasibleSet)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_lt : ∀ l, lam l < 1)
    (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ)
    (hsolve_mem : ∀ w : Fin P.k → ℝ, (∀ l, 0 < w l) → solveRLX w ∈ X')
    (hsolve_min : ∀ w : Fin P.k → ℝ, (∀ l, 0 < w l) →
      IsMinOn (P.augChebObj w yStar ρ) X' (solveRLX w))
    {xOpt : Fin (P.n₁ + P.n₂) → ℝ} (hxOpt_feas : xOpt ∈ P.feasibleSet)
    (hxOpt_min : IsMinOn (P.augChebObj lam yStar ρ) P.feasibleSet xOpt)
    (hprior : ∀ l : Fin P.k, P.f l xOpt ≤ priorUpper l)
    (hlBar : ∀ (l : Fin P.k) (lb : ℝ), lBarOpt l = some lb → lb ≤ P.f l xOpt)
    (hy : ∀ l : Fin P.k, P.f l xOpt ≤ yStar l) :
    let res := P.chute lam yStar ρ priorUpper lBarOpt incumbent γ solveRLX
    ∀ l : Fin P.k, P.outcome xOpt l ∈ res.2.2 l := by
  have hxOpt_po : xOpt ∈ P.paretoSet :=
    mem_paretoSet_iff.mpr
      (isParetoOptimal_of_isMinOn_augChebObj hk (fun l ↦ (hlam_pos l).le) hρ hxOpt_feas hxOpt_min)
  have hS_L : P.IsLowerShell {incumbent} := isLowerShell_singleton hinc
  have hL_all : ∀ l : Fin P.k,
      P.lowerBoundVec {incumbent} lam yStar ρ priorUpper lBarOpt l ≤ P.f l xOpt := fun l ↦
    lowerBoundCoord_le hk hS_L (add_pos (hlam_pos l) hρ) hρ.le
      (fun r _ ↦ hprior r) (hlBar l) hxOpt_min
  intro res l
  dsimp only [res, chute]
  rw [mem_intervalRepr_iff, outcome_apply]
  have hsound := findUpperShell_sound hk hsub hρ hγ (hlam_pos l) (hlam_lt l) solveRLX hsolve_mem
    hsolve_min hxOpt_po hL_all (hy l)
  exact ⟨hL_all l, hsound.2.1⟩

/-! ### Abstract counterexamples for `README.md#formalization-notes` discrepancies in
`FindUpperShell` -/

/-- **Erratum 1 (abstract probe positivity failure)**: at `k = 3`, `\lambda = (1/2, 1/8, 3/8)`,
`\gamma = 2`, `\bar{l} = 0`, the raw `FindUpperShell` guard (`< 0` break / `\ge 0` continue) does
not break on the first iteration and queries `w = (3/4, 0, 1/4)`, violating `\lambda'_l > 0` at
`l = 1`. -/
theorem exists_raw_probe_not_pos (P : MOMIPProblem) (hk : P.k = 3)
    (L : Fin P.k → ℝ) (solveRLX : (Fin P.k → ℝ) → Fin (P.n₁ + P.n₂) → ℝ) :
    let lam : Fin P.k → ℝ := fun l ↦
      if l.val = 0 then (1 : ℝ) / 2 else if l.val = 1 then 1 / 8 else 3 / 8
    let lBar : Fin P.k := ⟨0, by omega⟩
    let δ := (1 - lam lBar) / 2
    ∃ w : Fin P.k → ℝ,
      ProbedWeights false P L lBar δ solveRLX (initProbeWeights lam lBar δ) w
        (Nat.floor (2 : ℝ) + 1) ∧
      w ⟨1, by omega⟩ = 0 := by
  intro lam lBar δ
  let lam' := initProbeWeights lam lBar δ
  let w := probeStep lam' lBar δ
  have hlam0 : lam lBar = 1 / 2 := by simp [lam, lBar]
  have hδ : δ = 1 / 4 := by dsimp [δ]; rw [hlam0]; norm_num
  have hstep : δ / ((P.k : ℝ) - 1) = 1 / 8 := by rw [hδ, hk]; norm_num
  have hlt : lam' lBar < 1 := by
    dsimp [lam', initProbeWeights]
    rw [Function.update_self, hlam0, hδ]
    norm_num
  have hok : probeGuard false P.k lBar δ lam' := probeGuard_false.mpr fun l hl ↦ by
    have hne0 : l.val ≠ 0 := fun h ↦ hl (Fin.ext h)
    dsimp [lam', initProbeWeights]
    rw [Function.update_of_ne hl, hstep]
    have hlt_k : l.val < 3 := hk ▸ l.isLt
    have h12 : l.val = 1 ∨ l.val = 2 := by omega
    rcases h12 with h1 | h2
    · simp only [lam, h1, ↓reduceIte]; norm_num
    · simp only [lam, hne0, show ¬ l.val = 1 by omega, ↓reduceIte]; norm_num
  have hw1 : w ⟨1, by omega⟩ = 0 := by
    dsimp [w, probeStep, lam', initProbeWeights]
    have hne : (⟨1, by omega⟩ : Fin P.k) ≠ lBar := by
      intro h; have := congrArg Fin.val h; simp [lBar] at this
    rw [ite_eq_right (fun h ↦ (hne h).elim), Function.update_of_ne hne, hstep]
    simp [lam]
  refine ⟨w, ?_, hw1⟩
  have hfloor : Nat.floor (2 : ℝ) + 1 = 3 := by norm_num
  rw [hfloor]
  exact ⟨hlt, hok, Or.inl rfl⟩

end MOMIPProblem

end Papers.arxiv_2401_00292
