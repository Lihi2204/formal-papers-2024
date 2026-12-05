module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K. Befekadu, "Further extensions
   on the successive approximation method for hierarchical optimal control problems and its
   application to learning", arXiv:2411.15889 (v1), https://arxiv.org/abs/2411.15889. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_15889.ProblemStatement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Intermediate State Methods, Control Concatenation, and Statement Counterexamples

This module formalizes under standard Lean axioms the uniform time-grid and intermediate state
framework of Getachew K. Befekadu, *"Further extensions on the successive approximation method for
hierarchical optimal control problems and its application to learning"*, `arXiv:2411.15889v1`:
uniform time grids, convex-combination intermediate states, scaled subinterval cost functionals,
piecewise control concatenation, average subinterval gradient-norm bounds and convergence, and
concrete counterexamples demonstrating the follower and leader intermediate-state discrepancies.
Repaired multiple-shooting cost decompositions and shifted adjoint shooting targets are formalized
in `Papers.«arxiv-2411.15889».MultipleShooting`.

## Main declarations

* `Papers.«arxiv-2411.15889».timeStep`, `Papers.«arxiv-2411.15889».gridTime`,
  `Papers.«arxiv-2411.15889».followerIntermState`, `Papers.«arxiv-2411.15889».leaderIntermState`,
  `Papers.«arxiv-2411.15889».scaledWeight`, `Papers.«arxiv-2411.15889».subintervalFollowerCost`,
  `Papers.«arxiv-2411.15889».totalDecomposedFollowerCost`,
  `Papers.«arxiv-2411.15889».subintervalLeaderCost`.
* `Papers.«arxiv-2411.15889».concatSubintervalControls`,
  `Papers.«arxiv-2411.15889».eqOn_concatSubintervalControls`,
  `Papers.«arxiv-2411.15889».isAdmissibleControl_concatSubintervalControls`,
  `Papers.«arxiv-2411.15889».sum_intervalIntegral_gridTime`,
  `Papers.«arxiv-2411.15889».avgSubintervalGradNorm`,
  `Papers.«arxiv-2411.15889».avgSubintervalGradNorm_le`,
  `Papers.«arxiv-2411.15889».tendsto_avgSubintervalGradNorm_zero`.
* `Papers.«arxiv-2411.15889».errata_intermediateState_follower_counterexample`,
  `Papers.«arxiv-2411.15889».errata_leader_subinterval_constraint_infeasible`.

## Source correspondence

* Section 3.2 (`\label{S3.2}`–`\label{S3.2.2}`), `\label{Eq3.7}`–`\label{Eq3.10}`,
  `ALGORITHM - 2`, Remark 3 (`\label{R3}`).
-/

@[expose] public section

open Bornology Filter Function InnerProductSpace MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_15889

local notation "Euc[" p "]" => EuclideanSpace ℝ (Fin p)

/-! ### Uniform time grid, intermediate states, and subinterval functionals -/

section GridAndIntermediateStates

/-- Uniform subinterval step size `δ = T / N` on `[0, T]` with `N` subintervals. -/
noncomputable def timeStep (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)
theorem timeStep_def (T : ℝ) (N : ℕ) : timeStep T N = T / (N : ℝ) := rfl
@[simp, grind =] theorem timeStep_apply (T : ℝ) (N : ℕ) : timeStep T N = T / (N : ℝ) := rfl

/-- Positivity of `timeStep T N` for `0 < T` and `0 < N`. -/
theorem timeStep_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) : 0 < timeStep T N :=
  div_pos hT (Nat.cast_pos.mpr hN)
/-- Nonnegativity of `timeStep T N` for `0 ≤ T`. -/
theorem timeStep_nonneg {T : ℝ} (N : ℕ) (hT : 0 ≤ T) : 0 ≤ timeStep T N :=
  div_nonneg hT (Nat.cast_nonneg N)

/-- Uniform time-grid node `t_k = k * (T / N)`. -/
noncomputable def gridTime (T : ℝ) (N k : ℕ) : ℝ := (k : ℝ) * timeStep T N
theorem gridTime_def (T : ℝ) (N k : ℕ) : gridTime T N k = (k : ℝ) * timeStep T N := rfl
@[grind =] theorem gridTime_apply (T : ℝ) (N k : ℕ) :
    gridTime T N k = (k : ℝ) * (T / (N : ℝ)) := rfl
/-- The initial grid node `t_0` equals `0`. -/
@[simp, grind =] theorem gridTime_zero (T : ℝ) (N : ℕ) : gridTime T N 0 = 0 := by
  simp [gridTime_def]
/-- The terminal grid node `t_N` equals `T` when `0 < N`. -/
theorem gridTime_self (T : ℝ) {N : ℕ} (hN : 0 < N) : gridTime T N N = T := by
  rw [gridTime_apply, mul_div_cancel₀ T (Nat.cast_pos.mpr hN).ne']
/-- Adjacent grid nodes differ by `timeStep T N`. -/
theorem gridTime_succ_sub (T : ℝ) (N k : ℕ) :
    gridTime T N (k + 1) - gridTime T N k = timeStep T N := by
  rw [gridTime_def, gridTime_def, Nat.cast_add, Nat.cast_one]; ring
/-- Monotonicity of `k ↦ gridTime T N k` when `0 ≤ T`. -/
theorem gridTime_le_gridTime {T : ℝ} (N : ℕ) {j k : ℕ} (hT : 0 ≤ T) (hjk : j ≤ k) :
    gridTime T N j ≤ gridTime T N k :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) (timeStep_nonneg N hT)
/-- Every grid node `t_k` with `k ≤ N` and `0 < N` lies in `[0, T]` when `0 ≤ T`. -/
theorem gridTime_mem_Icc {T : ℝ} {N k : ℕ} (hT : 0 ≤ T) (hN : 0 < N) (hk : k ≤ N) :
    gridTime T N k ∈ Icc 0 T :=
  ⟨by simpa only [gridTime_zero] using gridTime_le_gridTime N hT (Nat.zero_le k),
    by simpa only [gridTime_self T hN] using gridTime_le_gridTime N hT hk⟩

variable {p : ℕ}

/-- Follower convex-combination intermediate state `((T - t) / T) • θ(t) + (t / T) • p₂(t)`. -/
noncomputable def followerIntermState (T : ℝ) (θ p₂ : ℝ → Euc[p]) (t : ℝ) : Euc[p] :=
  ((T - t) / T) • θ t + (t / T) • p₂ t
theorem followerIntermState_def (T : ℝ) (θ p₂ : ℝ → Euc[p]) :
    followerIntermState T θ p₂ = fun t ↦ ((T - t) / T) • θ t + (t / T) • p₂ t := rfl
@[simp, grind =] theorem followerIntermState_apply (T : ℝ) (θ p₂ : ℝ → Euc[p]) (t : ℝ) :
    followerIntermState T θ p₂ t = ((T - t) / T) • θ t + (t / T) • p₂ t := rfl
/-- At `t = 0` (`T ≠ 0`), `followerIntermState T θ p₂ 0` coincides with `θ 0`. -/
theorem followerIntermState_zero {T : ℝ} (θ p₂ : ℝ → Euc[p]) (hT : T ≠ 0) :
    followerIntermState T θ p₂ 0 = θ 0 := by
  rw [followerIntermState_apply, sub_zero, div_self hT, zero_div, one_smul, zero_smul, add_zero]
/-- At `t = T` (`T ≠ 0`), `followerIntermState T θ p₂ T` coincides with `p₂ T`. -/
theorem followerIntermState_final {T : ℝ} (θ p₂ : ℝ → Euc[p]) (hT : T ≠ 0) :
    followerIntermState T θ p₂ T = p₂ T := by
  rw [followerIntermState_apply, sub_self, zero_div, div_self hT, zero_smul, one_smul, zero_add]

/-- Leader convex-combination intermediate state `((T - t) / T) • θ(t) + (t / T) • p₁(t)`. -/
noncomputable def leaderIntermState (T : ℝ) (θ p₁ : ℝ → Euc[p]) (t : ℝ) : Euc[p] :=
  ((T - t) / T) • θ t + (t / T) • p₁ t
theorem leaderIntermState_def (T : ℝ) (θ p₁ : ℝ → Euc[p]) :
    leaderIntermState T θ p₁ = fun t ↦ ((T - t) / T) • θ t + (t / T) • p₁ t := rfl
@[simp, grind =] theorem leaderIntermState_apply (T : ℝ) (θ p₁ : ℝ → Euc[p]) (t : ℝ) :
    leaderIntermState T θ p₁ t = ((T - t) / T) • θ t + (t / T) • p₁ t := rfl
/-- At `t = 0` (`T ≠ 0`), `leaderIntermState T θ p₁ 0` coincides with `θ 0`. -/
theorem leaderIntermState_zero {T : ℝ} (θ p₁ : ℝ → Euc[p]) (hT : T ≠ 0) :
    leaderIntermState T θ p₁ 0 = θ 0 := by
  rw [leaderIntermState_apply, sub_zero, div_self hT, zero_div, one_smul, zero_smul, add_zero]
/-- At `t = T` (`T ≠ 0`), `leaderIntermState T θ p₁ T` coincides with `p₁ T`. -/
theorem leaderIntermState_final {T : ℝ} (θ p₁ : ℝ → Euc[p]) (hT : T ≠ 0) :
    leaderIntermState T θ p₁ T = p₁ T := by
  rw [leaderIntermState_apply, sub_self, zero_div, div_self hT, zero_smul, one_smul, zero_add]

/-- Subinterval-scaled regularization parameter `(δ / T) * γ`. -/
noncomputable def scaledWeight (T : ℝ) (N : ℕ) (γ : ℝ) : ℝ := (timeStep T N / T) * γ
theorem scaledWeight_def (T : ℝ) (N : ℕ) (γ : ℝ) :
    scaledWeight T N γ = (timeStep T N / T) * γ := rfl
@[simp, grind =] theorem scaledWeight_apply (T : ℝ) (N : ℕ) (γ : ℝ) :
    scaledWeight T N γ = (T / (N : ℝ) / T) * γ := rfl

/-- Subinterval follower cost functional `J₂^k` on `[t_k, t_{k+1}]` starting from `m_init` with
terminal target penalty toward `m_target`. -/
noncomputable def subintervalFollowerCost (J₀ : Euc[p] → ℝ) (T α β : ℝ) (N k : ℕ) (Ω₂ : Set ℝ)
    (u_lead u₂ : ℝ → Euc[p]) (m_init m_target : Euc[p]) : ℝ :=
  let θ_k := controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1)) m_init
    (fun t ↦ u_lead t + Ω₂.indicator u₂ t)
  (1 / 2 : ℝ) * ‖m_target - θ_k (gridTime T N (k + 1))‖ ^ 2 +
    ∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
      ((scaledWeight T N α / 2) * ‖θ_k t‖ ^ 2 + (scaledWeight T N β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2)
theorem subintervalFollowerCost_def (J₀ : Euc[p] → ℝ) (T α β : ℝ) (N k : ℕ) (Ω₂ : Set ℝ)
    (u_lead u₂ : ℝ → Euc[p]) (m_init m_target : Euc[p]) :
    subintervalFollowerCost J₀ T α β N k Ω₂ u_lead u₂ m_init m_target =
      (1 / 2 : ℝ) * ‖m_target - controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1))
          m_init (fun t ↦ u_lead t + Ω₂.indicator u₂ t) (gridTime T N (k + 1))‖ ^ 2 +
        ∫ t in (gridTime T N k)..(gridTime T N (k + 1)), ((scaledWeight T N α / 2) *
          ‖controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1)) m_init
            (fun t ↦ u_lead t + Ω₂.indicator u₂ t) t‖ ^ 2 +
          (scaledWeight T N β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2) := rfl
@[grind =] theorem subintervalFollowerCost_apply (J₀ : Euc[p] → ℝ) (T α β : ℝ) (N k : ℕ)
    (Ω₂ : Set ℝ) (u_lead u₂ : ℝ → Euc[p]) (m_init m_target : Euc[p]) :
    subintervalFollowerCost J₀ T α β N k Ω₂ u_lead u₂ m_init m_target =
      (1 / 2 : ℝ) * ‖m_target - controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1))
          m_init (fun t ↦ u_lead t + Ω₂.indicator u₂ t) (gridTime T N (k + 1))‖ ^ 2 +
        ∫ t in (gridTime T N k)..(gridTime T N (k + 1)), ((scaledWeight T N α / 2) *
          ‖controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1)) m_init
            (fun t ↦ u_lead t + Ω₂.indicator u₂ t) t‖ ^ 2 +
          (scaledWeight T N β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2) := rfl

/-- Aggregated decomposed follower cost `(T / δ) * ∑ k < N, J₂^k` across all subintervals. -/
noncomputable def totalDecomposedFollowerCost (J₀ : Euc[p] → ℝ) (T α β : ℝ) (N : ℕ) (Ω₂ : Set ℝ)
    (u_lead u₂ : ℝ → Euc[p]) (m : ℕ → Euc[p]) : ℝ :=
  (T / timeStep T N) * ∑ k ∈ Finset.range N,
    subintervalFollowerCost J₀ T α β N k Ω₂ u_lead u₂ (m k) (m (k + 1))
theorem totalDecomposedFollowerCost_def (J₀ : Euc[p] → ℝ) (T α β : ℝ) (N : ℕ) (Ω₂ : Set ℝ)
    (u_lead u₂ : ℝ → Euc[p]) (m : ℕ → Euc[p]) :
    totalDecomposedFollowerCost J₀ T α β N Ω₂ u_lead u₂ m = (T / timeStep T N) *
      ∑ k ∈ Finset.range N, subintervalFollowerCost J₀ T α β N k Ω₂ u_lead u₂ (m k) (m (k + 1)) :=
  rfl
@[grind =] theorem totalDecomposedFollowerCost_apply (J₀ : Euc[p] → ℝ) (T α β : ℝ) (N : ℕ)
    (Ω₂ : Set ℝ) (u_lead u₂ : ℝ → Euc[p]) (m : ℕ → Euc[p]) :
    totalDecomposedFollowerCost J₀ T α β N Ω₂ u_lead u₂ m = (T / timeStep T N) *
      ∑ k ∈ Finset.range N, subintervalFollowerCost J₀ T α β N k Ω₂ u_lead u₂ (m k) (m (k + 1)) :=
  rfl
/-- Nonnegativity of `subintervalFollowerCost` when `0 ≤ T`, `0 ≤ α`, and `0 ≤ β`. -/
theorem subintervalFollowerCost_nonneg (J₀ : Euc[p] → ℝ) {T α β : ℝ} (N k : ℕ) (Ω₂ : Set ℝ)
    (u_lead u₂ : ℝ → Euc[p]) (m_init m_target : Euc[p]) (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ subintervalFollowerCost J₀ T α β N k Ω₂ u_lead u₂ m_init m_target := by
  rw [subintervalFollowerCost_def]
  have hwα := scaledWeight_def T N α ▸ mul_nonneg (div_nonneg (timeStep_nonneg N hT) hT) hα
  have hwβ := scaledWeight_def T N β ▸ mul_nonneg (div_nonneg (timeStep_nonneg N hT) hT) hβ
  exact add_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (gridTime_le_gridTime N hT (Nat.le_succ k)) fun _ _ ↦ by
      positivity)
/-- Nonnegativity of `totalDecomposedFollowerCost` when `0 ≤ T`, `0 ≤ α`, and `0 ≤ β`. -/
theorem totalDecomposedFollowerCost_nonneg (J₀ : Euc[p] → ℝ) {T α β : ℝ} (N : ℕ) (Ω₂ : Set ℝ)
    (u_lead u₂ : ℝ → Euc[p]) (m : ℕ → Euc[p]) (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ totalDecomposedFollowerCost J₀ T α β N Ω₂ u_lead u₂ m :=
  mul_nonneg (div_nonneg hT (timeStep_nonneg N hT))
    (Finset.sum_nonneg fun k _ ↦ subintervalFollowerCost_nonneg J₀ N k Ω₂ u_lead u₂ _ _ hT hα hβ)

/-- Subinterval leader cost functional `J₁^k` on `[t_k, t_{k+1}]` starting from `m_init`. -/
noncomputable def subintervalLeaderCost (J₀ : Euc[p] → ℝ) (T : ℝ) (N k : ℕ) (Ω₁ : Set ℝ)
    (u₁ u_fol : ℝ → Euc[p]) (m_init : Euc[p]) : ℝ :=
  (timeStep T N / (2 * T)) * ∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
    ‖controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1)) m_init
      (fun s ↦ Ω₁.indicator u₁ s + u_fol s) t‖ ^ 2
theorem subintervalLeaderCost_def (J₀ : Euc[p] → ℝ) (T : ℝ) (N k : ℕ) (Ω₁ : Set ℝ)
    (u₁ u_fol : ℝ → Euc[p]) (m_init : Euc[p]) : subintervalLeaderCost J₀ T N k Ω₁ u₁ u_fol m_init =
      (timeStep T N / (2 * T)) * ∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
        ‖controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1)) m_init
          (fun s ↦ Ω₁.indicator u₁ s + u_fol s) t‖ ^ 2 := rfl
@[grind =] theorem subintervalLeaderCost_apply (J₀ : Euc[p] → ℝ) (T : ℝ) (N k : ℕ) (Ω₁ : Set ℝ)
    (u₁ u_fol : ℝ → Euc[p]) (m_init : Euc[p]) : subintervalLeaderCost J₀ T N k Ω₁ u₁ u_fol m_init =
      (timeStep T N / (2 * T)) * ∫ t in (gridTime T N k)..(gridTime T N (k + 1)),
        ‖controlledTrajectory J₀ (gridTime T N k) (gridTime T N (k + 1)) m_init
          (fun s ↦ Ω₁.indicator u₁ s + u_fol s) t‖ ^ 2 := rfl

end GridAndIntermediateStates

/-! ### Piecewise control concatenation and subinterval integral identities -/

section ConcatAndAverageGrad

/-- Piecewise control concatenation across `[t_k, t_{k+1})` for `k < N`. -/
noncomputable def concatSubintervalControls {p : ℕ} (T : ℝ) (N : ℕ)
    (uSub : ℕ → ℝ → Euc[p]) (t : ℝ) : Euc[p] :=
  ∑ k ∈ Finset.range N, (Ico (gridTime T N k) (gridTime T N (k + 1))).indicator (uSub k) t
theorem concatSubintervalControls_def {p : ℕ} (T : ℝ) (N : ℕ) (uSub : ℕ → ℝ → Euc[p]) :
    concatSubintervalControls T N uSub = fun t ↦ ∑ k ∈ Finset.range N,
      (Ico (gridTime T N k) (gridTime T N (k + 1))).indicator (uSub k) t := rfl
@[simp, grind =] theorem concatSubintervalControls_apply {p : ℕ} (T : ℝ) (N : ℕ)
    (uSub : ℕ → ℝ → Euc[p]) (t : ℝ) : concatSubintervalControls T N uSub t = ∑ k ∈ Finset.range N,
      (Ico (gridTime T N k) (gridTime T N (k + 1))).indicator (uSub k) t := rfl

private lemma iUnion_Ico_gridTime {T : ℝ} (N n : ℕ) (hT : 0 ≤ T) :
    (⋃ k ∈ Finset.range n, Ico (gridTime T N k) (gridTime T N (k + 1))) =
      Ico 0 (gridTime T N n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (⋃ k ∈ Finset.range (n + 1), Ico (gridTime T N k) (gridTime T N (k + 1))) =
        (⋃ k ∈ Finset.range n, Ico (gridTime T N k) (gridTime T N (k + 1))) ∪
          Ico (gridTime T N n) (gridTime T N (n + 1)) := by
      ext x; simp only [mem_iUnion, Finset.mem_range, mem_union]
      refine ⟨fun ⟨k, hk, hxk⟩ ↦ ?_, fun h ↦ ?_⟩
      · exact (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk)).elim
          (fun hlt ↦ Or.inl ⟨k, hlt, hxk⟩) (fun heq ↦ Or.inr (heq ▸ hxk))
      · exact h.elim (fun ⟨k, hk, hxk⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, hxk⟩)
          fun hxn ↦ ⟨n, Nat.lt_succ_self n, hxn⟩
    rw [hsplit, ih]
    exact Ico_union_Ico_eq_Ico
      (by simpa only [gridTime_zero] using gridTime_le_gridTime N hT (Nat.zero_le n))
      (gridTime_le_gridTime N hT (Nat.le_succ n))

/-- On each half-open subinterval `[t_k, t_{k+1})` (`k < N`, `0 ≤ T`),
`concatSubintervalControls T N uSub` coincides with `uSub k`. -/
theorem eqOn_concatSubintervalControls {p : ℕ} {T : ℝ} {N k : ℕ}
    (uSub : ℕ → ℝ → Euc[p]) (hT : 0 ≤ T) (hk : k < N) :
    EqOn (concatSubintervalControls T N uSub) (uSub k)
      (Ico (gridTime T N k) (gridTime T N (k + 1))) := by
  intro t ht; rw [concatSubintervalControls_apply, Finset.sum_eq_single k]
  · exact indicator_of_mem ht (uSub k)
  · intro j _ hjk; refine indicator_of_notMem (f := uSub j) fun hjt ↦ ?_
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · linarith [gridTime_le_gridTime N hT (Nat.succ_le_of_lt hlt), hjt.2, ht.1]
    · exact hjk rfl
    · linarith [gridTime_le_gridTime N hT (Nat.succ_le_of_lt hgt), ht.2, hjt.1]
  · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot

/-- Concatenating admissible subinterval controls yields an admissible control on `[0, T]`. -/
theorem isAdmissibleControl_concatSubintervalControls {p : ℕ} {T : ℝ} {N : ℕ} {U : Set Euc[p]}
    {uSub : ℕ → ℝ → Euc[p]} (hT : 0 ≤ T) (hN : 0 < N)
    (hu : ∀ k < N, IsAdmissibleControl T U (uSub k)) :
    IsAdmissibleControl T U (concatSubintervalControls T N uSub) := by
  rw [isAdmissibleControl_iff, concatSubintervalControls_def]
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ∑ k ∈ Finset.range N,
        (Ico (gridTime T N k) (gridTime T N (k + 1))).indicator (uSub k) t)
      (volume.restrict (Icc 0 T)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦
      (hu k (Finset.mem_range.mp hk)).aestronglyMeasurable.indicator measurableSet_Ico
  have hlp : ∀ s : Finset ℕ, (∀ k ∈ s, k < N) → MemLp
      (fun t ↦ ∑ k ∈ s, (Ico (gridTime T N k) (gridTime T N (k + 1))).indicator (uSub k) t)
      ⊤ (volume.restrict (Icc 0 T)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs; simp_rw [Finset.sum_insert ha]
      exact (MemLp.indicator measurableSet_Ico.nullMeasurableSet
        (hu a (hs a (Finset.mem_insert_self a s))).memLp_top).add
        (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
  refine ⟨hmeas, hlp (Finset.range N) fun k hk ↦ Finset.mem_range.mp hk, ?_⟩
  have hae_lt : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ico 0 T := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
    refine measure_mono_null (t := {T}) (fun t ⟨ht_not, ht_mem⟩ ↦ ?_) (measure_singleton T)
    rw [Set.mem_ofPred_eq, mem_Ico, not_and_or, not_lt] at ht_not
    exact ht_not.elim (fun hbad ↦ absurd ht_mem.1 hbad)
      fun hge ↦ mem_singleton_iff.mpr (le_antisymm ht_mem.2 hge)
  have hae_all : ∀ s : Finset ℕ, (∀ k ∈ s, k < N) →
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k ∈ s, uSub k t ∈ U := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro _; exact Eventually.of_forall fun _ _ hk ↦ absurd hk (Finset.notMem_empty _)
    | @insert a s ha ih =>
      intro hs
      filter_upwards [(hu a (hs a (Finset.mem_insert_self a s))).ae_mem,
        ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)] with t ha_mem hs_mem k hk
      exact (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ ha_mem) (hs_mem k)
  filter_upwards [hae_lt, hae_all (Finset.range N) fun _ hk ↦ Finset.mem_range.mp hk]
    with t ht hall
  have hunion : t ∈ ⋃ k ∈ Finset.range N, Ico (gridTime T N k) (gridTime T N (k + 1)) := by
    rwa [iUnion_Ico_gridTime N N hT, gridTime_self T hN]
  rcases mem_iUnion₂.mp hunion with ⟨k, hk, htk⟩
  change concatSubintervalControls T N uSub t ∈ U
  rw [eqOn_concatSubintervalControls uSub hT (Finset.mem_range.mp hk) htk]
  exact hall k hk

/-- Exact interval-integral decomposition over the uniform grid `0 = t_0 < t_1 < ... < t_N = T`. -/
theorem sum_intervalIntegral_gridTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {N : ℕ} {f : ℝ → E} (hT : 0 ≤ T) (hN : 0 < N) (hf : IntegrableOn f (Icc 0 T) volume) :
    (∑ k ∈ Finset.range N, ∫ t in (gridTime T N k)..(gridTime T N (k + 1)), f t) =
      ∫ t in 0..T, f t := by
  have hstep : ∀ n ≤ N, (∑ k ∈ Finset.range n,
      ∫ t in (gridTime T N k)..(gridTime T N (k + 1)), f t) = ∫ t in 0..(gridTime T N n), f t := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn; have hn_le := Nat.le_of_succ_le hn
      have h0n := (gridTime_mem_Icc hT hN hn_le).1
      have hnn1 := gridTime_le_gridTime N hT (Nat.le_succ n)
      have hn1T := (gridTime_mem_Icc hT hN hn).2
      rw [Finset.sum_range_succ, ih hn_le, intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h0n).mpr
          (hf.mono_set (Icc_subset_Icc_right (hnn1.trans hn1T))))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hnn1).mpr
          (hf.mono_set (Icc_subset_Icc h0n hn1T)))]
  simpa only [gridTime_self T hN] using hstep N le_rfl

/-- Time-averaged sum of subinterval $L^1$ gradient norms
`(1 / T) * ∑ k < N, ∫_{t_k}^{t_{k+1}} ‖g‖`. -/
noncomputable def avgSubintervalGradNorm {p : ℕ} (T : ℝ) (N : ℕ) (g : ℝ → Euc[p]) : ℝ :=
  (1 / T) * ∑ k ∈ Finset.range N, ∫ t in (gridTime T N k)..(gridTime T N (k + 1)), ‖g t‖
theorem avgSubintervalGradNorm_def {p : ℕ} (T : ℝ) (N : ℕ) (g : ℝ → Euc[p]) :
    avgSubintervalGradNorm T N g =
      (1 / T) * ∑ k ∈ Finset.range N, ∫ t in (gridTime T N k)..(gridTime T N (k + 1)), ‖g t‖ := rfl
@[simp, grind =] theorem avgSubintervalGradNorm_apply {p : ℕ} (T : ℝ) (N : ℕ) (g : ℝ → Euc[p]) :
    avgSubintervalGradNorm T N g =
      T⁻¹ * ∑ k ∈ Finset.range N, ∫ t in (gridTime T N k)..(gridTime T N (k + 1)), ‖g t‖ := by
  simp [avgSubintervalGradNorm_def]

/-- Nonnegativity of `avgSubintervalGradNorm T N g` for `0 ≤ T`. -/
theorem avgSubintervalGradNorm_nonneg {p : ℕ} {T : ℝ} (N : ℕ) (g : ℝ → Euc[p]) (hT : 0 ≤ T) :
    0 ≤ avgSubintervalGradNorm T N g :=
  mul_nonneg (one_div_nonneg.mpr hT) (Finset.sum_nonneg fun k _ ↦
    intervalIntegral.integral_nonneg (gridTime_le_gridTime N hT (Nat.le_succ k))
      fun _ _ ↦ norm_nonneg _)

/-- Cauchy–Schwarz upper bound controlling `avgSubintervalGradNorm T N g` by `(1 / √T) * ‖g‖_{L^2}`
for `0 < T`, `0 < N`, and `g ∈ L^2([0, T])`. -/
theorem avgSubintervalGradNorm_le {p : ℕ} {T : ℝ} {N : ℕ} {g : ℝ → Euc[p]}
    (hT : 0 < T) (hN : 0 < N) (hg : MemLp g 2 (volume.restrict (Icc 0 T))) :
    avgSubintervalGradNorm T N g ≤ (1 / Real.sqrt T) * Real.sqrt (∫ t in 0..T, ‖g t‖ ^ 2) := by
  have hfin : Fact (volume (Icc 0 T) < ⊤) := ⟨measure_Icc_lt_top⟩
  have _ : IsFiniteMeasure (volume.restrict (Icc 0 T)) := isFiniteMeasure_restrict.mpr hfin.out.ne
  have hg1 : IntegrableOn (fun t ↦ ‖g t‖) (Icc 0 T) volume := (hg.integrable one_le_two).norm
  have hg2 := hg.integrable_norm_pow two_ne_zero
  rw [avgSubintervalGradNorm_def, sum_intervalIntegral_gridTime hT.le hN hg1]
  set B : ℝ := ∫ t in 0..T, ‖g t‖; set A : ℝ := ∫ t in 0..T, ‖g t‖ ^ 2
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ norm_nonneg _
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hg2
  have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hg1
  set μ : ℝ := B / T
  have hquad_nn : 0 ≤ ∫ t in 0..T, (‖g t‖ - μ) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hquad_eq : (∫ t in 0..T, (‖g t‖ - μ) ^ 2) = A - B ^ 2 / T := by
    rw [funext fun t ↦ show (‖g t‖ - μ) ^ 2 = (‖g t‖ ^ 2 - 2 * μ * ‖g t‖) + μ ^ 2 by ring,
      intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * μ))) intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * μ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp only [μ]; field_simp [hT.ne']; ring
  have hsq_le : ((1 / T) * B) ^ 2 ≤ ((1 / Real.sqrt T) * Real.sqrt A) ^ 2 := by
    rw [show ((1 / T) * B) ^ 2 = (B ^ 2 / T) / T by field_simp [hT.ne'],
      mul_pow, div_pow, one_pow, Real.sq_sqrt hT.le, Real.sq_sqrt hA, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith [hquad_nn, hquad_eq]) hT.le
  nlinarith [sq_nonneg ((1 / Real.sqrt T) * Real.sqrt A - (1 / T) * B),
    mul_nonneg (div_nonneg (zero_le_one' ℝ) hT.le) hB,
    show 0 ≤ (1 / Real.sqrt T) * Real.sqrt A by positivity]

/-- Convergence of `avgSubintervalGradNorm T N (gSeq n)` to `0` whenever the $L^2([0, T])$ squared
norms `∫ t in 0..T, ‖gSeq n t‖ ^ 2` converge to `0`. -/
theorem tendsto_avgSubintervalGradNorm_zero {p : ℕ} {T : ℝ} {N : ℕ} {gSeq : ℕ → ℝ → Euc[p]}
    (hT : 0 < T) (hN : 0 < N) (hg : ∀ n, MemLp (gSeq n) 2 (volume.restrict (Icc 0 T)))
    (htend : Tendsto (fun n ↦ ∫ t in 0..T, ‖gSeq n t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ avgSubintervalGradNorm T N (gSeq n)) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ avgSubintervalGradNorm_nonneg N (gSeq n) hT.le)
    (fun n ↦ avgSubintervalGradNorm_le hT hN (hg n))
    (by simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp htend).const_mul (1 / Real.sqrt T))

end ConcatAndAverageGrad

/-! ### Concrete statement-discrepancy counterexamples -/

section Counterexamples

private lemma empiricalLoss_zero_const_eq_zero :
    empiricalLoss (p := 1) (m₁ := 1) (fun _ _ ↦ (0 : ℝ)) sqErrorLoss
      (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) = fun _ ↦ 0 := by
  ext θ; simp [empiricalLoss_apply, sqErrorLoss_apply]
private lemma gradient_zero_fn (p : ℕ) : gradient (fun _ : Euc[p] ↦ (0 : ℝ)) = 0 :=
  funext fun θ ↦ (hasGradientAt_const θ (0 : ℝ)).gradient
private lemma integral_quad (a b c₀ c₁ c₂ : ℝ) :
    (∫ t in a..b, (c₀ + c₁ * t + c₂ * t ^ 2)) =
      (c₀ * b + c₁ / 2 * b ^ 2 + c₂ / 3 * b ^ 3) -
        (c₀ * a + c₁ / 2 * a ^ 2 + c₂ / 3 * a ^ 3) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
    ((((hasDerivAt_id x).const_mul c₀).add
      ((hasDerivAt_pow 2 x).const_mul (c₁ / 2))).add
      ((hasDerivAt_pow 3 x).const_mul (c₂ / 3))).congr_deriv (by norm_num; ring))
    ((intervalIntegrable_const.add ((continuous_id.intervalIntegrable a b).const_mul c₁)).add
      (((continuous_pow 2).intervalIntegrable a b).const_mul c₂))
private lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ + c₁ * ε + c₂ * ε ^ 2) c₁ 0 :=
  (((hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).const_mul c₁)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂)).congr_deriv (by ring)

private lemma eqOn_controlledTrajectory_const_of_grad_zero {p : ℕ} {J₀ : Euc[p] → ℝ}
    {a b : ℝ} (x₀ : Euc[p]) (hab : a ≤ b) (hgrad : gradient J₀ = 0) :
    EqOn (controlledTrajectory J₀ a b x₀ (0 : ℝ → Euc[p])) (fun _ ↦ x₀) (Icc a b) := by
  have hL : LipschitzWith 0 (gradient J₀) := hgrad ▸ LipschitzWith.const 0
  have hz : IntegrableOn (0 : ℝ → Euc[p]) (Icc a b) volume := integrableOn_zero
  refine (eqOn_controlledTrajectory_of_isControlledTrajectoryOn hab hL hz ?_).symm
  rw [isControlledTrajectoryOn_iff_eq_add_intervalIntegral hab hL hz]
  exact ⟨continuousOn_const, fun t _ ↦ by simp [hgrad]⟩

/-- Concrete one-dimensional (`p = 1`, `m₁ = 1`, `T = 1`, `N = 2`, `α = 1`, `β = 1`,
`U = Metric.closedBall 0 1`) counterexample satisfying all standing assumptions where, for both
`Ω₂ = Icc 0 1` and `Ω₂ = univ`, along `u₁ = 0`, `u₂ = 0`, `θ₀ = EuclideanSpace.single 0 1`, and the
exact backward costate `p₂`: `followerReducedCost = 1 / 2`, `totalDecomposedFollowerCost` at `m₂` is
`65 / 64` whereas `m_alt` achieves `29 / 36 < 65 / 64`, and directional derivatives along `η` at `0`
are `1 / 8` globally versus `27 / 32` on subinterval `k = 1`. -/
theorem errata_intermediateState_follower_counterexample :
    let J₀ : Euc[1] → ℝ := empiricalLoss (fun _ _ ↦ (0 : ℝ)) sqErrorLoss
      (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ)))
    let U : Set Euc[1] := Metric.closedBall 0 1
    let θ₀ : Euc[1] := EuclideanSpace.single 0 1
    let θ : ℝ → Euc[1] := controlledTrajectory J₀ 0 1 θ₀ 0
    let p₂ : ℝ → Euc[1] := fun t ↦ (1 - t) • θ₀
    let m₂ : ℕ → Euc[1] := fun k ↦ followerIntermState 1 θ p₂ (gridTime 1 2 k)
    let m_alt : ℕ → Euc[1] := fun k ↦
      if k = 0 then θ₀ else if k = 1 then EuclideanSpace.single 0 (4 / 9 : ℝ) else 0
    let η : ℝ → Euc[1] := (Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ θ₀)
    IsCompact U ∧ U.Nonempty ∧ (∀ x : Euc[1], Convex ℝ (velocitySet J₀ U x)) ∧
      (∀ (x₀ : Euc[1]) (u : ℝ → Euc[1]), IsAdmissibleControl 1 U u →
        ∃ x, IsControlledTrajectoryOn J₀ 0 1 x₀ u x ∧
          ∀ x', IsControlledTrajectoryOn J₀ 0 1 x₀ u x' → EqOn x' x (Icc 0 1)) ∧
      p₂ 1 = 0 ∧ (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p₂ (-(1 : ℝ) • θ t) t) ∧
      m_alt 0 = m₂ 0 ∧ m_alt 2 = m₂ 2 ∧
      ∀ Ω₂ ∈ ({Icc (0 : ℝ) 1, univ} : Set (Set ℝ)),
        followerReducedCost J₀ 1 1 1 ∅ Ω₂ θ₀ 0 0 = 1 / 2 ∧
        totalDecomposedFollowerCost J₀ 1 1 1 2 Ω₂ 0 0 m₂ = 65 / 64 ∧
        totalDecomposedFollowerCost J₀ 1 1 1 2 Ω₂ 0 0 m₂ ≠
          followerReducedCost J₀ 1 1 1 ∅ Ω₂ θ₀ 0 0 ∧
        totalDecomposedFollowerCost J₀ 1 1 1 2 Ω₂ 0 0 m_alt = 29 / 36 ∧
        totalDecomposedFollowerCost J₀ 1 1 1 2 Ω₂ 0 0 m_alt <
          totalDecomposedFollowerCost J₀ 1 1 1 2 Ω₂ 0 0 m₂ ∧
        HasDerivAt (fun ε : ℝ ↦ followerReducedCost J₀ 1 1 1 ∅ Ω₂ θ₀ 0 (ε • η)) (1 / 8) 0 ∧
        HasDerivAt (fun ε : ℝ ↦ (1 / timeStep 1 2) *
          subintervalFollowerCost J₀ 1 1 1 2 1 Ω₂ 0 (ε • η) (m₂ 1) (m₂ 2)) (27 / 32) 0 := by
  intro J₀ U θ₀ θ p₂ m₂ m_alt η
  have hJ₀_zero : J₀ = fun _ ↦ 0 := empiricalLoss_zero_const_eq_zero
  have hgrad0 : gradient J₀ = 0 := hJ₀_zero ▸ gradient_zero_fn 1
  have hL : LipschitzWith 0 (gradient J₀) := hgrad0 ▸ LipschitzWith.const 0
  have hθ₀_norm : ‖θ₀‖ = 1 := by simp [θ₀]
  have hθ_eq : EqOn θ (fun _ ↦ θ₀) (Icc 0 1) :=
    eqOn_controlledTrajectory_const_of_grad_zero θ₀ zero_le_one hgrad0
  have hp₂_1 : p₂ 1 = 0 := by simp [p₂]
  have hp₂_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p₂ (-(1 : ℝ) • θ t) t := fun t ht ↦ by
    simpa only [hθ_eq ht, neg_smul, one_smul] using
      ((hasDerivAt_id' t).const_sub (1 : ℝ)).smul_const θ₀
  have hg1 : gridTime 1 2 1 = 1 / 2 := by rw [gridTime_apply]; norm_num
  have hg2 : gridTime 1 2 2 = 1 := by rw [gridTime_apply]; norm_num
  have hm₂_0 : m₂ 0 = θ₀ := by
    dsimp only [m₂]; rw [gridTime_zero, followerIntermState_zero _ _ one_ne_zero,
      hθ_eq ⟨le_rfl, zero_le_one⟩]
  have hm₂_1 : m₂ 1 = (3 / 4 : ℝ) • θ₀ := by
    dsimp only [m₂, p₂]
    rw [hg1, followerIntermState_apply, hθ_eq ⟨by norm_num, by norm_num⟩, smul_smul, ← add_smul]
    congr 1; norm_num
  have hm₂_2 : m₂ 2 = 0 := by
    dsimp only [m₂]; rw [hg2, followerIntermState_final _ _ one_ne_zero, hp₂_1]
  have hm_alt_0 : m_alt 0 = m₂ 0 := by simp [m_alt, hm₂_0]
  have hm_alt_2 : m_alt 2 = m₂ 2 := by simp [m_alt, hm₂_2]
  refine ⟨isCompact_closedBall 0 1, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    fun x ↦ (convex_velocitySet_iff J₀ U x).mpr (convex_closedBall 0 1),
    fun x₀ u hu ↦ ⟨controlledTrajectory J₀ 0 1 x₀ u,
      isControlledTrajectoryOn_controlledTrajectory x₀ zero_le_one hL hu.integrableOn,
      fun _ hx' ↦ eqOn_controlledTrajectory_of_isControlledTrajectoryOn zero_le_one hL
        hu.integrableOn hx'⟩,
    hp₂_1, hp₂_deriv, hm_alt_0, hm_alt_2, fun Ω₂ hΩ₂_mem ↦ ?_⟩
  have hΩ₂_sub : Icc (0 : ℝ) 1 ⊆ Ω₂ := by
    rcases hΩ₂_mem with rfl | rfl <;> [exact Subset.rfl; exact subset_univ _]
  have hsp0 : splitControl ∅ Ω₂ (0 : ℝ → Euc[1]) 0 = 0 := by ext t; simp [splitControl_apply]
  have hred_val : followerReducedCost J₀ 1 1 1 ∅ Ω₂ θ₀ 0 0 = 1 / 2 := by
    rw [followerReducedCost_apply, hsp0]
    have hcongr : EqOn (fun t ↦ (1 / 2 : ℝ) * ‖θ t‖ ^ 2 +
        (1 / 2 : ℝ) * ‖Ω₂.indicator (0 : ℝ → Euc[1]) t‖ ^ 2) (fun _ ↦ (1 / 2 : ℝ)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; intro t ht; dsimp only; rw [hθ_eq ht, hθ₀_norm]; simp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]; norm_num
  have hsub_zero_eval : ∀ (k : ℕ) (x y : Euc[1]),
      subintervalFollowerCost J₀ 1 1 1 2 k Ω₂ 0 0 x y =
        (1 / 2 : ℝ) * ‖y - x‖ ^ 2 + (1 / 8 : ℝ) * ‖x‖ ^ 2 := by
    intro k x y
    have hle := gridTime_le_gridTime 2 zero_le_one (Nat.le_succ k)
    have htr := eqOn_controlledTrajectory_const_of_grad_zero x hle hgrad0
    rw [subintervalFollowerCost_def,
      show (fun t : ℝ ↦ (0 : ℝ → Euc[1]) t + Ω₂.indicator (0 : ℝ → Euc[1]) t) = 0 by ext t; simp,
      htr (right_mem_Icc.mpr hle)]
    have hc : EqOn (fun t ↦ (scaledWeight 1 2 1 / 2) *
        ‖controlledTrajectory J₀ (gridTime 1 2 k) (gridTime 1 2 (k + 1)) x 0 t‖ ^ 2 +
        (scaledWeight 1 2 1 / 2) * ‖Ω₂.indicator (0 : ℝ → Euc[1]) t‖ ^ 2)
        (fun _ ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2) (uIcc (gridTime 1 2 k) (gridTime 1 2 (k + 1))) := by
      rw [uIcc_of_le hle]; intro t ht; dsimp only
      rw [htr ht, scaledWeight_apply, indicator_zero', Pi.zero_apply, norm_zero]
      dsimp only; norm_num
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const,
      gridTime_succ_sub, timeStep_apply, smul_eq_mul]; ring
  have hnorm_smul : ∀ a : ℝ, ‖a • θ₀‖ = |a| := fun a ↦ by
    rw [norm_smul, Real.norm_eq_abs, hθ₀_norm, mul_one]
  have hnorm_smul_sq : ∀ a : ℝ, ‖a • θ₀‖ ^ 2 = a ^ 2 := fun a ↦ by rw [hnorm_smul, sq_abs]
  have hnorm_sub1 : ∀ a : ℝ, ‖a • θ₀ - θ₀‖ = |a - 1| := fun a ↦ by
    simpa only [one_smul] using (by rw [← sub_smul, hnorm_smul] : ‖a • θ₀ - (1 : ℝ) • θ₀‖ = |a - 1|)
  have htot_m₂ : totalDecomposedFollowerCost J₀ 1 1 1 2 Ω₂ 0 0 m₂ = 65 / 64 := by
    rw [totalDecomposedFollowerCost_def, Finset.sum_range_succ, Finset.sum_range_one,
      hsub_zero_eval 0, hsub_zero_eval 1, hm₂_0, hm₂_1, hm₂_2, timeStep_apply,
      hnorm_sub1, zero_sub, norm_neg, hnorm_smul, hθ₀_norm]; norm_num
  have htot_alt : totalDecomposedFollowerCost J₀ 1 1 1 2 Ω₂ 0 0 m_alt = 29 / 36 := by
    have hm_alt_1 : m_alt 1 = (4 / 9 : ℝ) • θ₀ := by
      dsimp only [m_alt, θ₀]; ext i; fin_cases i; simp
    rw [totalDecomposedFollowerCost_def, Finset.sum_range_succ, Finset.sum_range_one,
      hsub_zero_eval 0, hsub_zero_eval 1, hm_alt_0, hm₂_0, hm_alt_1, hm_alt_2, hm₂_2,
      timeStep_apply, hnorm_sub1, zero_sub, norm_neg, hnorm_smul, hθ₀_norm]; norm_num
  have hη_mem : ∀ (ε t : ℝ), t ∈ Icc (1 / 2 : ℝ) 1 → (ε • η) t = ε • θ₀ := fun ε t ht ↦ by
    dsimp only [η]; rw [Pi.smul_apply, indicator_of_mem ht (fun _ ↦ θ₀)]
  have hη_notMem : ∀ (ε t : ℝ), t ∉ Icc (1 / 2 : ℝ) 1 → (ε • η) t = 0 := fun ε t ht ↦ by
    dsimp only [η]; rw [Pi.smul_apply, indicator_of_notMem ht (fun _ ↦ θ₀), smul_zero]
  have hind_η : ∀ ε : ℝ, Ω₂.indicator (ε • η) = ε • η := fun ε ↦ funext fun t ↦ by
    by_cases ht : t ∈ Icc (1 / 2 : ℝ) 1
    · exact indicator_of_mem (hΩ₂_sub ⟨by linarith [ht.1], ht.2⟩) (ε • η)
    · by_cases h2 : t ∈ Ω₂
      · exact indicator_of_mem h2 (ε • η)
      · rw [indicator_of_notMem h2 (ε • η), hη_notMem ε t ht]
  have hη_int : ∀ (ε a b : ℝ), IntegrableOn (ε • η) (Icc a b) volume := fun ε a b ↦
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc).smul ε
  have hint_le_half : ∀ (ε t : ℝ), t ∈ Icc (0 : ℝ) (1 / 2) →
      (∫ s in (0 : ℝ)..t, (ε • η) s) = 0 := by
    intro ε t ht
    have hae : ∀ᵐ s : ℝ, s ∈ uIoc 0 t → (ε • η) s = 0 := by
      filter_upwards [show ∀ᵐ s : ℝ, s ≠ 1 / 2 by simp [ae_iff, measure_singleton]] with s hne hs
      rw [uIoc_of_le ht.1] at hs
      exact hη_notMem ε s fun hmem ↦ hne (le_antisymm (hs.2.trans ht.2) hmem.1)
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have hint_ge_half : ∀ (ε t : ℝ), t ∈ Icc (1 / 2 : ℝ) 1 →
      (∫ s in (0 : ℝ)..t, (ε • η) s) = (ε * (t - 1 / 2)) • θ₀ := by
    intro ε t ht
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr (hη_int ε 0 (1 / 2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hη_int ε (1 / 2) t)),
      hint_le_half ε (1 / 2) ⟨by norm_num, le_rfl⟩, zero_add]
    have hc : EqOn (ε • η) (fun _ ↦ ε • θ₀) (uIcc (1 / 2) t) := by
      rw [uIcc_of_le ht.1]; intro s hs; exact hη_mem ε s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_smul]
    congr 1; ring
  have htr_glob_eq : ∀ (ε t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      controlledTrajectory J₀ 0 1 θ₀ (ε • η) t = θ₀ + ∫ s in (0 : ℝ)..t, (ε • η) s := by
    intro ε t ht
    rw [controlledTrajectory_eq_add_intervalIntegral θ₀ zero_le_one hL (hη_int ε 0 1) t ht]
    simp [hgrad0]
  have hd_global : HasDerivAt
      (fun ε : ℝ ↦ followerReducedCost J₀ 1 1 1 ∅ Ω₂ θ₀ 0 (ε • η)) (1 / 8) 0 := by
    have heval : (fun ε : ℝ ↦ followerReducedCost J₀ 1 1 1 ∅ Ω₂ θ₀ 0 (ε • η)) =
        fun ε : ℝ ↦ 1 / 2 + (1 / 8) * ε + (13 / 48) * ε ^ 2 := funext fun ε ↦ by
      have hsp_ε : splitControl ∅ Ω₂ (0 : ℝ → Euc[1]) (ε • η) = ε • η := by
        ext s; simp [splitControl_apply, hind_η ε]
      rw [followerReducedCost_apply, hsp_ε, hind_η ε]
      have hη_lp : MemLp (ε • η) 2 (volume.restrict (Icc 0 1)) :=
        (MemLp.indicator measurableSet_Icc.nullMeasurableSet (memLp_const θ₀)).const_smul ε
      have hf_int : IntegrableOn (fun t ↦ (1 / 2 : ℝ) *
          ‖controlledTrajectory J₀ 0 1 θ₀ (ε • η) t‖ ^ 2 + (1 / 2 : ℝ) * ‖(ε • η) t‖ ^ 2)
          (Icc 0 1) volume :=
        ((((continuousOn_controlledTrajectory J₀ 0 1 θ₀ (ε • η)).norm.pow 2).const_mul
          (1 / 2)).integrableOn_compact isCompact_Icc).add
          ((hη_lp.integrable_norm_pow two_ne_zero).const_mul (1 / 2))
      rw [← sum_intervalIntegral_gridTime zero_le_one (N := 2) (by norm_num) hf_int,
        Finset.sum_range_succ, Finset.sum_range_one, gridTime_zero, hg1, hg2]
      have hae0 : ∀ᵐ t : ℝ, t ∈ uIoc 0 (1 / 2) → (1 / 2 : ℝ) *
          ‖controlledTrajectory J₀ 0 1 θ₀ (ε • η) t‖ ^ 2 + (1 / 2 : ℝ) * ‖(ε • η) t‖ ^ 2 =
          1 / 2 := by
        filter_upwards [show ∀ᵐ t : ℝ, t ≠ 1 / 2 by simp [ae_iff, measure_singleton]] with t hne ht
        rw [uIoc_of_le (by norm_num)] at ht
        have hnot : t ∉ Icc (1 / 2 : ℝ) 1 := fun hmem ↦ hne (le_antisymm ht.2 hmem.1)
        rw [htr_glob_eq ε t ⟨ht.1.le, by linarith [ht.2]⟩, hint_le_half ε t ⟨ht.1.le, ht.2⟩,
          hη_notMem ε t hnot]
        simp [hθ₀_norm]
      have hc1 : EqOn (fun t ↦ (1 / 2 : ℝ) *
          ‖controlledTrajectory J₀ 0 1 θ₀ (ε • η) t‖ ^ 2 + (1 / 2 : ℝ) * ‖(ε • η) t‖ ^ 2)
          (fun t ↦ (1 / 2 - 1 / 2 * ε + 5 / 8 * ε ^ 2) +
            (ε - 1 / 2 * ε ^ 2) * t + (1 / 2 * ε ^ 2) * t ^ 2)
          (uIcc (1 / 2 : ℝ) 1) := by
        rw [uIcc_of_le (by norm_num)]; intro t ht; dsimp only
        rw [htr_glob_eq ε t ⟨by linarith [ht.1], ht.2⟩, hint_ge_half ε t ht,
          (by rw [add_smul, one_smul] :
            (1 + ε * (t - 1 / 2)) • θ₀ = θ₀ + (ε * (t - 1 / 2)) • θ₀).symm,
          hη_mem ε t ht, hnorm_smul_sq, hnorm_smul_sq]
        ring
      rw [intervalIntegral.integral_congr_ae hae0, intervalIntegral.integral_const,
        intervalIntegral.integral_congr hc1, integral_quad, smul_eq_mul]; ring
    rw [heval]; exact hasDerivAt_quad_zero _ _ _
  have hd_sub_27 : HasDerivAt (fun ε : ℝ ↦ (1 / timeStep 1 2) *
      subintervalFollowerCost J₀ 1 1 1 2 1 Ω₂ 0 (ε • η) (m₂ 1) (m₂ 2)) (27 / 32) 0 := by
    have htr_half : ∀ (ε : ℝ), ∀ t ∈ Icc (1 / 2 : ℝ) 1,
        controlledTrajectory J₀ (1 / 2) 1 (m₂ 1) (ε • η) t =
          (3 / 4 + ε * (t - 1 / 2)) • θ₀ := by
      intro ε t ht
      rw [controlledTrajectory_eq_add_intervalIntegral (m₂ 1) (by norm_num) hL (hη_int ε _ _) t ht]
      have hc : EqOn (fun s ↦ -gradient J₀
          (controlledTrajectory J₀ (1 / 2) 1 (m₂ 1) (ε • η) s) + (ε • η) s)
          (fun _ ↦ ε • θ₀) (uIcc (1 / 2) t) := by
        rw [uIcc_of_le ht.1]; intro s hs; dsimp only
        rw [hgrad0, Pi.zero_apply, neg_zero, zero_add, hη_mem ε s ⟨hs.1, hs.2.trans ht.2⟩]
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, hm₂_1,
        smul_smul, ← add_smul]
      congr 1; ring
    have heval : (fun ε : ℝ ↦ (1 / timeStep 1 2) *
        subintervalFollowerCost J₀ 1 1 1 2 1 Ω₂ 0 (ε • η) (m₂ 1) (m₂ 2)) =
        fun ε : ℝ ↦ 45 / 64 + (27 / 32) * ε + (25 / 48) * ε ^ 2 := funext fun ε ↦ by
      have hu_eq : (fun t : ℝ ↦ (0 : ℝ → Euc[1]) t + Ω₂.indicator (ε • η) t) = ε • η := by
        ext t; simp [hind_η ε]
      rw [subintervalFollowerCost_def, hg1, hg2, hu_eq, hind_η ε,
        htr_half ε 1 ⟨by norm_num, le_rfl⟩, hm₂_2, zero_sub, norm_neg, hnorm_smul_sq,
        timeStep_apply]
      have hc : EqOn (fun t ↦ (scaledWeight 1 2 1 / 2) *
          ‖controlledTrajectory J₀ (1 / 2) 1 (m₂ 1) (ε • η) t‖ ^ 2 +
          (scaledWeight 1 2 1 / 2) * ‖(ε • η) t‖ ^ 2)
          (fun t ↦ (9 / 64 - 3 / 16 * ε + 5 / 16 * ε ^ 2) +
            (3 / 8 * ε - 1 / 4 * ε ^ 2) * t + (1 / 4 * ε ^ 2) * t ^ 2)
          (uIcc (1 / 2 : ℝ) 1) := by
        rw [uIcc_of_le (by norm_num)]; intro t ht; dsimp only
        rw [htr_half ε t ht, hη_mem ε t ht, scaledWeight_apply, hnorm_smul_sq, hnorm_smul_sq]
        ring
      rw [intervalIntegral.integral_congr hc, integral_quad]; ring
    rw [heval]; exact hasDerivAt_quad_zero _ _ _
  exact ⟨hred_val, htot_m₂, by linarith, htot_alt, by linarith, hd_global, hd_sub_27⟩

/-- Concrete one-dimensional (`p = 1`, `T = 1`, `N = 2`, `U = Metric.closedBall 0 (1 / 4)`,
`J₀ = 0`, `θ₀ = EuclideanSpace.single 0 2`, `Φ θ = θ 0`) infeasibility counterexample: for every
admissible control `u₁` (`IsAdmissibleControl 1 U u₁`) with forward trajectory `θ` and exact
backward leader costate `p₁`, the interior subinterval endpoint constraint at `k = 0`
(`t₁ = gridTime 1 2 1 = 1 / 2`) fails (`leaderIntermState 1 θ p₁ (gridTime 1 2 1) ≠
-gradient Φ (θ (gridTime 1 2 1))`). -/
theorem errata_leader_subinterval_constraint_infeasible :
    let J₀ : Euc[1] → ℝ := 0
    let U : Set Euc[1] := Metric.closedBall 0 (1 / 4 : ℝ)
    let θ₀ : Euc[1] := EuclideanSpace.single 0 (2 : ℝ)
    let Φ : Euc[1] → ℝ := fun θ ↦ θ 0
    IsCompact U ∧ U.Nonempty ∧ (∀ x : Euc[1], Convex ℝ (velocitySet J₀ U x)) ∧
      ∀ (u₁ : ℝ → Euc[1]), IsAdmissibleControl 1 U u₁ →
        let θ := controlledTrajectory J₀ 0 1 θ₀ u₁
        ∀ p₁ : ℝ → Euc[1], (∀ t ∈ Icc (0 : ℝ) 1, p₁ t = -gradient Φ (θ 1) + ∫ s in t..1, θ s) →
          leaderIntermState 1 θ p₁ (gridTime 1 2 1) ≠ -gradient Φ (θ (gridTime 1 2 1)) := by
  intro J₀ U θ₀ Φ
  refine ⟨isCompact_closedBall 0 (1 / 4), ⟨0, Metric.mem_closedBall_self (by positivity)⟩,
    fun x ↦ (convex_velocitySet_iff J₀ U x).mpr (convex_closedBall 0 (1 / 4)), ?_⟩
  intro u₁ hu₁ θ p₁ hp₁
  set e₀ : Euc[1] := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hΦ_eq : Φ = fun x ↦ inner ℝ e₀ x := by ext x; simp [Φ, e₀, EuclideanSpace.inner_single_left]
  have hgradΦ : ∀ x : Euc[1], gradient Φ x = e₀ := fun x ↦ by
    rw [hΦ_eq]; exact (hasGradientAt_iff_hasFDerivAt.mpr (toDual ℝ Euc[1] e₀).hasFDerivAt).gradient
  have hgradJ₀ : gradient J₀ = 0 := gradient_zero_fn 1
  have hL : LipschitzWith 0 (gradient J₀) := hgradJ₀ ▸ LipschitzWith.const 0
  have hz_int : IntegrableOn (0 : ℝ → Euc[1]) (Icc 0 1) volume := integrableOn_zero
  have hθ0_const := eqOn_controlledTrajectory_const_of_grad_zero θ₀ zero_le_one hgradJ₀
  have hθ_ge : ∀ t ∈ Icc (0 : ℝ) 1, (7 / 4 : ℝ) ≤ inner ℝ e₀ (θ t) := by
    intro t ht
    have hgr := norm_controlledTrajectory_sub_le θ₀ θ₀ zero_le_one hL hu₁.integrableOn hz_int t ht
    rw [hθ0_const ht] at hgr
    simp only [NNReal.coe_zero, sub_self, norm_zero, zero_add, sub_zero, zero_mul, Real.exp_zero,
      mul_one, Pi.zero_apply] at hgr
    have hae : ∀ᵐ s ∂volume.restrict (Icc 0 1), ‖u₁ s‖ ≤ (1 / 4 : ℝ) := by
      filter_upwards [hu₁.ae_mem] with s hs
      dsimp only [U] at hs; simpa only [Metric.mem_closedBall, dist_zero_right] using hs
    have h1 := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu₁.integrableOn.norm)
    have h2 : (∫ s in (0 : ℝ)..1, ‖u₁ s‖) ≤ 1 / 4 := by
      simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_ae_restrict zero_le_one
          ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hu₁.integrableOn.norm)
          intervalIntegrable_const hae
    have hdiff_le : |inner ℝ e₀ (θ t - θ₀)| ≤ 1 / 4 := (abs_real_inner_le_norm _ _).trans
      ((by rw [he₀_norm, one_mul] : ‖e₀‖ * ‖θ t - θ₀‖ = ‖θ t - θ₀‖).le.trans
        (hgr.trans (h1.trans h2)))
    have hθ₀_in : inner ℝ e₀ θ₀ = 2 := by simp [e₀, θ₀, EuclideanSpace.inner_single_left]
    have hlin : inner ℝ e₀ (θ t - θ₀) = inner ℝ e₀ (θ t) - 2 := by rw [inner_sub_right, hθ₀_in]
    linarith [(abs_le.mp (hlin ▸ hdiff_le)).1]
  have hg1 : gridTime 1 2 1 = 1 / 2 := by rw [gridTime_apply]; norm_num
  have hp₁_half : (-1 / 8 : ℝ) ≤ inner ℝ e₀ (p₁ (1 / 2)) := by
    rw [hp₁ (1 / 2) ⟨by norm_num, by norm_num⟩, hgradΦ, inner_add_right, inner_neg_right,
      real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    have hi_θ : IntervalIntegrable θ volume (1 / 2) 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
        (((continuousOn_controlledTrajectory J₀ 0 1 θ₀ u₁).mono
          (Icc_subset_Icc_left (by norm_num))).integrableOn_compact isCompact_Icc)
    change -1 / 8 ≤ -1 + innerSL ℝ e₀ (∫ s in (1 / 2 : ℝ)..1, θ s)
    rw [← (innerSL ℝ e₀).intervalIntegral_comp_comm hi_θ]
    have hint_ge : (7 / 8 : ℝ) ≤ ∫ s in (1 / 2 : ℝ)..1, innerSL ℝ e₀ (θ s) := by
      rw [show (7 / 8 : ℝ) = ∫ _ in (1 / 2 : ℝ)..1, (7 / 4 : ℝ) by
        rw [intervalIntegral.integral_const]; norm_num]
      exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (((innerSL ℝ e₀).continuous.comp_continuousOn
          ((continuousOn_controlledTrajectory J₀ 0 1 θ₀ u₁).mono
            (Icc_subset_Icc_left (by norm_num)))).intervalIntegrable_of_Icc (by norm_num))
        fun s hs ↦ hθ_ge s ⟨by linarith [hs.1], hs.2⟩
    linarith
  intro heq; have hlhs := congrArg (inner ℝ e₀) heq
  rw [hg1, leaderIntermState_apply, hgradΦ, inner_add_right, inner_smul_right, inner_smul_right,
    inner_neg_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow] at hlhs
  linarith [hθ_ge (1 / 2) ⟨by norm_num, by norm_num⟩, hp₁_half]

end Counterexamples

end Papers.arxiv_2411_15889
