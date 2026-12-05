module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Siong Yow, Chunbo Li, "D&A: Resource
   Optimisation in Personalised PageRank Computations Using Multi-Core Machines",
   arXiv:2407.00068 (v1), https://arxiv.org/abs/2407.00068. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Core Query Scheduling Model and Cochran Sample Size Estimation

This module formalizes Problem 1 (`prob:minimising_cores`, Section I) and Cochran's sample size
estimation formula (`eqn:sample_size` and `eqn:sample_size_example`, Section II) from
`arXiv:2407.00068v1` (*D&A: Resource Optimisation in Personalised PageRank Computations Using
Multi-Core Machines* by Kai Siong Yow and Chunbo Li).

## Main declarations

* `Papers.«arxiv-2407.00068».IsFeasibleCoreAllocation`,
  `Papers.«arxiv-2407.00068».IsMinFeasibleCoreCount`,
  `Papers.«arxiv-2407.00068».IsMinFeasibleCoreCount.unique`,
  `Papers.«arxiv-2407.00068».exists_isMinFeasibleCoreCount`, and
  `Papers.«arxiv-2407.00068».sum_queryTime_le_mul_of_isFeasibleCoreAllocation`: Multi-core
  scheduling feasibility, existence and uniqueness of the minimum feasible core count, and the
  total-work bound from Problem 1.
* `Papers.«arxiv-2407.00068».cochranSampleSize` and
  `Papers.«arxiv-2407.00068».cochranSampleSizeNat`: Cochran's sample size formula
  $s = \frac{Z^2 p (1 - p)}{e^2}$ from Equation (1) and its ceiling.
* `Papers.«arxiv-2407.00068».cochranSampleSize_le_half` and
  `Papers.«arxiv-2407.00068».cochranSampleSize_eq_half_iff`: Conservative maximization of Cochran's
  sample size formula at $p = 1 / 2$.
* `Papers.«arxiv-2407.00068».cochranSampleSize_mono_zScore` and
  `Papers.«arxiv-2407.00068».cochranSampleSize_anti_samplingError`: Monotonicity with respect to
  the $z$-score and acceptable sampling error.
* `Papers.«arxiv-2407.00068».cochranSampleSize_example_value`,
  `Papers.«arxiv-2407.00068».cochranSampleSize_example_round_two_decimals`, and
  `Papers.«arxiv-2407.00068».cochranSampleSize_example_ceil`: The worked 99% confidence example
  ($Z = 2.576$, $p = 0.50$, $e = 0.05$) yielding $663.5776 \approx 663.58$ and ceiling $664$.

## Source correspondence

* `prob:minimising_cores` (Section I, Problem 1, lines 96–98 of `arXiv:2407.00068v1`):
  `IsFeasibleCoreAllocation`, `IsMinFeasibleCoreCount`, `IsMinFeasibleCoreCount.unique`,
  `exists_isMinFeasibleCoreCount`, `sum_queryTime_le_mul_of_isFeasibleCoreAllocation`.
* `eqn:sample_size` (Section II, Equation (1), lines 117–122 of `arXiv:2407.00068v1`):
  `cochranSampleSize`, `cochranSampleSizeNat`, `cochranSampleSize_nonneg`,
  `cochranSampleSize_pos`, `cochranSampleSize_half`, `cochranSampleSize_le_half`,
  `cochranSampleSize_eq_half_iff`, `cochranSampleSize_mono_zScore`,
  `cochranSampleSize_anti_samplingError`.
* `eqn:sample_size_example` (Section II, Equation (2), lines 127–130 of `arXiv:2407.00068v1`):
  `cochranSampleSize_example_value`, `cochranSampleSize_example_round_two_decimals`,
  `cochranSampleSize_example_ceil`.
-/

public section

namespace Papers.arxiv_2407_00068

open scoped BigOperators

/-! ## Section I: Multi-Core Query Workload Model (Problem 1) -/

/-- A parallel schedule assigning each of `X` queries (with individual processing times
`queryTime : Fin X → ℝ`) to one of `C` cores completes within duration `T` if `0 < C` and
every assigned core's cumulative execution load is at most `T`. -/
def IsFeasibleCoreAllocation {X C : ℕ} (assign : Fin X → Fin C) (queryTime : Fin X → ℝ)
    (T : ℝ) : Prop :=
  0 < C ∧ ∀ j : Fin C, (∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j), queryTime i) ≤ T

theorem isFeasibleCoreAllocation_def {X C : ℕ} (assign : Fin X → Fin C)
    (queryTime : Fin X → ℝ) (T : ℝ) :
    IsFeasibleCoreAllocation assign queryTime T ↔
      0 < C ∧ ∀ j : Fin C, (∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j), queryTime i) ≤ T := by
  rfl

/-- Problem 1 (`prob:minimising_cores`): `C` is the minimum number of cores for which there exists
a feasible core allocation completing all `X` queries within time `T`. -/
def IsMinFeasibleCoreCount {X : ℕ} (queryTime : Fin X → ℝ) (T : ℝ) (C : ℕ) : Prop :=
  (∃ assign : Fin X → Fin C, IsFeasibleCoreAllocation assign queryTime T) ∧
    ∀ C' : ℕ, (∃ assign' : Fin X → Fin C', IsFeasibleCoreAllocation assign' queryTime T) → C ≤ C'

theorem isMinFeasibleCoreCount_def {X : ℕ} (queryTime : Fin X → ℝ) (T : ℝ) (C : ℕ) :
    IsMinFeasibleCoreCount queryTime T C ↔
      (∃ assign : Fin X → Fin C, IsFeasibleCoreAllocation assign queryTime T) ∧
        ∀ C' : ℕ,
          (∃ assign' : Fin X → Fin C', IsFeasibleCoreAllocation assign' queryTime T) → C ≤ C' := by
  rfl

/-- The minimum feasible core count in Problem 1 (`prob:minimising_cores`) is unique. -/
theorem IsMinFeasibleCoreCount.unique {X C₁ C₂ : ℕ} {queryTime : Fin X → ℝ} {T : ℝ}
    (h₁ : IsMinFeasibleCoreCount queryTime T C₁)
    (h₂ : IsMinFeasibleCoreCount queryTime T C₂) : C₁ = C₂ :=
  le_antisymm (h₁.2 C₂ h₂.1) (h₂.2 C₁ h₁.1)

/-- Non-vacuity and well-posedness of Problem 1 (`prob:minimising_cores`): whenever `0 < X` and
every individual query processing time is at most `T`, assigning one query per core yields a
feasible `X`-core allocation, so a minimum feasible core count `C ≤ X` exists. -/
theorem exists_isMinFeasibleCoreCount {X : ℕ} (hX : 0 < X) (queryTime : Fin X → ℝ) {T : ℝ}
    (hq : ∀ i : Fin X, queryTime i ≤ T) :
    ∃ C : ℕ, IsMinFeasibleCoreCount queryTime T C ∧ C ≤ X := by
  classical
  have hX_feas : ∃ assign : Fin X → Fin X, IsFeasibleCoreAllocation assign queryTime T := by
    refine ⟨fun i ↦ i, hX, fun j ↦ ?_⟩
    have hfilt : Finset.univ.filter (fun i : Fin X ↦ i = j) = {j} := by
      ext i
      simp
    rw [hfilt, Finset.sum_singleton]
    exact hq j
  have hex : ∃ C : ℕ, ∃ assign : Fin X → Fin C, IsFeasibleCoreAllocation assign queryTime T :=
    ⟨X, hX_feas⟩
  exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun C' hC' ↦ Nat.find_min' hex hC'⟩,
    Nat.find_min' hex hX_feas⟩

/-- Total processing time across all `X` queries is bounded by `C * T` under any feasible
`C`-core allocation within time `T`. -/
theorem sum_queryTime_le_mul_of_isFeasibleCoreAllocation {X C : ℕ} (assign : Fin X → Fin C)
    (queryTime : Fin X → ℝ) (T : ℝ) (hfeas : IsFeasibleCoreAllocation assign queryTime T) :
    ∑ i : Fin X, queryTime i ≤ (C : ℝ) * T := by
  have hpart :
      ∑ i : Fin X, queryTime i =
        ∑ j : Fin C, ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j), queryTime i := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := assign)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  calc
    ∑ j : Fin C, ∑ i ∈ Finset.univ.filter (fun i ↦ assign i = j), queryTime i ≤
        ∑ _j : Fin C, T := Finset.sum_le_sum fun j _ ↦ hfeas.2 j
    _ = (C : ℝ) * T := by simp

/-! ## Section II: Sample Size Estimation (Equations (1) and (2)) -/

/-- Cochran's sample size formula $s = \frac{Z^2 \cdot p \cdot (1 - p)}{e^2}$ from Equation (1)
(`eqn:sample_size`), where `Z` is the standard score ($z$-score), `p` is the population
proportion, and `e` is the acceptable sampling error. -/
noncomputable def cochranSampleSize (Z p e : ℝ) : ℝ :=
  (Z ^ 2 * p * (1 - p)) / e ^ 2

theorem cochranSampleSize_def (Z p e : ℝ) :
    cochranSampleSize Z p e = (Z ^ 2 * p * (1 - p)) / e ^ 2 := by
  rfl

/-- Discrete integer sample size $\lceil s \rceil$ obtained by rounding up Cochran's sample size
formula (`eqn:sample_size`). -/
noncomputable def cochranSampleSizeNat (Z p e : ℝ) : ℕ :=
  ⌈cochranSampleSize Z p e⌉₊

theorem cochranSampleSizeNat_def (Z p e : ℝ) :
    cochranSampleSizeNat Z p e = ⌈cochranSampleSize Z p e⌉₊ := by
  rfl

/-- Cochran's sample size formula is nonnegative whenever $p \in [0, 1]$. -/
theorem cochranSampleSize_nonneg (Z : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : ℝ) :
    0 ≤ cochranSampleSize Z p e := by
  rw [cochranSampleSize]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- Cochran's sample size formula is strictly positive for $Z \ne 0$, $p \in (0, 1)$, and
$e \ne 0$. -/
theorem cochranSampleSize_pos {Z p e : ℝ} (hZ : Z ≠ 0) (hp0 : 0 < p) (hp1 : p < 1)
    (he : e ≠ 0) : 0 < cochranSampleSize Z p e := by
  rw [cochranSampleSize]
  have hZ2 : 0 < Z ^ 2 := sq_pos_of_ne_zero hZ
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  positivity

/-- At the conservative proportion $p = 1/2 = 0.50$, Cochran's sample size formula simplifies to
$\frac{Z^2}{4 e^2}$. -/
theorem cochranSampleSize_half (Z e : ℝ) :
    cochranSampleSize Z (1 / 2) e = Z ^ 2 / (4 * e ^ 2) := by
  rw [cochranSampleSize]
  ring

/-- Setting $p = 0.50 = 1/2$ generates the largest sample size in Equation (1) (`eqn:sample_size`)
over all proportions $p \in \mathbb{R}$. -/
theorem cochranSampleSize_le_half (Z p e : ℝ) :
    cochranSampleSize Z p e ≤ cochranSampleSize Z (1 / 2) e := by
  rw [cochranSampleSize, cochranSampleSize]
  have hnum : Z ^ 2 * p * (1 - p) ≤ Z ^ 2 * (1 / 2) * (1 - 1 / 2) := by
    have : Z ^ 2 * (1 / 2) * (1 - 1 / 2) - Z ^ 2 * p * (1 - p) =
        Z ^ 2 * (p - 1 / 2) ^ 2 := by ring
    linarith [mul_nonneg (sq_nonneg Z) (sq_nonneg (p - 1 / 2))]
  exact div_le_div_of_nonneg_right hnum (sq_nonneg e)

/-- When $Z \ne 0$ and $e \ne 0$, Cochran's sample size formula achieves its maximum value
`cochranSampleSize Z (1 / 2) e` if and only if $p = 1 / 2$. -/
theorem cochranSampleSize_eq_half_iff {Z p e : ℝ} (hZ : Z ≠ 0) (he : e ≠ 0) :
    cochranSampleSize Z p e = cochranSampleSize Z (1 / 2) e ↔ p = 1 / 2 := by
  constructor
  · intro h
    rw [cochranSampleSize, cochranSampleSize] at h
    have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
    have hnum : Z ^ 2 * p * (1 - p) = Z ^ 2 * (1 / 2) * (1 - 1 / 2) :=
      (div_left_inj₀ he2).mp h
    have hsq : Z ^ 2 * (p - 1 / 2) ^ 2 = 0 := by linarith
    have hp : (p - 1 / 2) ^ 2 = 0 :=
      (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hZ)
    linarith [sq_eq_zero_iff.mp hp]
  · rintro rfl
    rfl

/-- Increasing the $z$-score magnitude increases Cochran's sample size when $p \in [0, 1]$. -/
theorem cochranSampleSize_mono_zScore {Z₁ Z₂ p : ℝ} (hZ0 : 0 ≤ Z₁) (hZ : Z₁ ≤ Z₂)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : ℝ) :
    cochranSampleSize Z₁ p e ≤ cochranSampleSize Z₂ p e := by
  rw [cochranSampleSize, cochranSampleSize]
  have hZsq : Z₁ ^ 2 ≤ Z₂ ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hZ0, abs_of_nonneg (hZ0.trans hZ)]
    exact hZ
  have hp : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hnum : Z₁ ^ 2 * p * (1 - p) ≤ Z₂ ^ 2 * p * (1 - p) := by
    nlinarith
  exact div_le_div_of_nonneg_right hnum (sq_nonneg e)

/-- Reducing the acceptable sampling error $e > 0$ increases Cochran's sample size when
$p \in [0, 1]$. -/
theorem cochranSampleSize_anti_samplingError (Z : ℝ) {p e₁ e₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (he₁ : 0 < e₁) (he : e₁ ≤ e₂) :
    cochranSampleSize Z p e₂ ≤ cochranSampleSize Z p e₁ := by
  rw [cochranSampleSize, cochranSampleSize]
  have hnum : 0 ≤ Z ^ 2 * p * (1 - p) := by
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  have hesq : e₁ ^ 2 ≤ e₂ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos he₁, abs_of_pos (he₁.trans_le he)]; exact he)
  exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos he₁) hesq

/-- Worked example in Equation (2) (`eqn:sample_size_example`): for a 99% confidence interval
($Z = 2.576$), population proportion $p = 0.50$, and acceptable sampling error $e = 0.05$,
the exact value of Cochran's formula is $663.5776$. -/
theorem cochranSampleSize_example_value :
    cochranSampleSize (2576 / 1000) (50 / 100) (5 / 100) = 6635776 / 10000 := by
  rw [cochranSampleSize]
  norm_num

/-- The worked example in Equation (2) (`eqn:sample_size_example`) differs from $663.58$ by
$0.0024 < 0.005$, confirming the two-decimal rounding $663.58$. -/
theorem cochranSampleSize_example_round_two_decimals :
    |cochranSampleSize (2576 / 1000) (50 / 100) (5 / 100) - 66358 / 100| < 5 / 1000 := by
  rw [cochranSampleSize_example_value]
  norm_num

/-- Rounding up the worked example in Equation (2) (`eqn:sample_size_example`) yields the integer
sample size $s = 664$. -/
theorem cochranSampleSize_example_ceil :
    cochranSampleSizeNat (2576 / 1000) (50 / 100) (5 / 100) = 664 := by
  rw [cochranSampleSizeNat, cochranSampleSize_example_value, Nat.ceil_eq_iff (by norm_num)]
  norm_num

end Papers.arxiv_2407_00068
