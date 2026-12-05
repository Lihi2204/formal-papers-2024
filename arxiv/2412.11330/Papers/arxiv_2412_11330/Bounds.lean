module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vinit Ranjan, Jisun Park, Stefano Gualandi, Andrea Lodi, and Bartolomeo Stellato,
"Exact Verification of First-Order Methods via Mixed-Integer Linear Programming",
arXiv:2412.11330, https://arxiv.org/abs/2412.11330.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Positivity

/-!
# Scalability Improvements: Bound Tightening and Sequential Propagation

Formalization of Section 3 (`sec:scalability`) of Ranjan, Park, Gualandi, Lodi, and Stellato,
*Exact Verification of First-Order Methods via Mixed-Integer Linear Programming*
(`arXiv:2412.11330`).

## Main declarations

- **Interval propagation (`subsec:bound_tightening`)**:
  - `Papers.arxiv_2412_11330.absMatrix`: entrywise absolute value of a real matrix.
  - `Papers.arxiv_2412_11330.affineLowerBound`,
    `Papers.arxiv_2412_11330.affineUpperBound`: tight componentwise interval bounds for
    an affine map `y ↦ B *ᵥ y` on a box `[lb, ub]`.
  - `Papers.arxiv_2412_11330.affine_interval_bounds_sound`: soundness of interval
    propagation for explicit affine steps.
  - `Papers.arxiv_2412_11330.affine_interval_lowerBound_attained`,
    `Papers.arxiv_2412_11330.affine_interval_upperBound_attained`: exact componentwise
    sharpness (attainment) of affine interval propagation.
  - `Papers.arxiv_2412_11330.implicit_affine_interval_bounds_sound`: interval bounds
    for implicit affine steps `M *ᵥ w = B *ᵥ y` with invertible `M`.
  - `Papers.arxiv_2412_11330.monotone_step_interval_bounds`,
    `Papers.arxiv_2412_11330.interval_propagation_chain`: interval propagation for
    coordinatewise monotone (piecewise-affine) steps and multi-step composition.
- **Operator theory based bounds (`prop:fp_bound_prop`, `prob:initrad_milp`,
  `eq:tightest_preprocess_bound`)**:
  - `Papers.arxiv_2412_11330.fixed_point_bound_propagation`: componentwise iterate
    bounds from an `ℓ∞` fixed-point residual bound.
  - `Papers.arxiv_2412_11330.contractive_iterate_dist_fixed_point`,
    `Papers.arxiv_2412_11330.contractive_fixed_point_residual_le_one_add`,
    `Papers.arxiv_2412_11330.contractive_fixed_point_residual_le_two`,
    `Papers.arxiv_2412_11330.contractive_operator_bound_propagation`: geometric
    convergence, residual bounds, and iterate box propagation for `β`-contractive operators.
  - `Papers.arxiv_2412_11330.IsAveraged`,
    `Papers.arxiv_2412_11330.averaged_fixed_point_residual_l2_le`,
    `Papers.arxiv_2412_11330.averaged_fixed_point_residual_le`,
    `Papers.arxiv_2412_11330.averaged_operator_bound_propagation`,
    `Papers.arxiv_2412_11330.sublinear_bound_strictAnti`,
    `Papers.arxiv_2412_11330.sublinear_operator_bound_propagation`: Krasnosel'skii–Mann
    `O(1 / k^(1/2))` fixed-point residual decay for `θ`-averaged operators and general
    `(D / k^q) * R` sublinear operator bound propagation.
  - `Papers.arxiv_2412_11330.pi_norm_le_l2_norm`,
    `Papers.arxiv_2412_11330.l2_norm_le_l1_norm`,
    `Papers.arxiv_2412_11330.initial_radius_l2_le_l1_milp`: `ℓ∞ ≤ ℓ2 ≤ ℓ1` norm
    comparisons justifying the `ℓ1` initial-radius MILP upper bound.
  - `Papers.arxiv_2412_11330.tightest_preprocess_bounds`: componentwise sharpest
    combination of interval-propagation and operator-theory bounds.
- **Optimization-based bound tightening (`prob:optboundtightLP`)**:
  - `Papers.arxiv_2412_11330.ObbtFeasibleTrajectory`,
    `Papers.arxiv_2412_11330.obbtConvexHullFeasible`: relaxed trajectory set for OBBT
    under general graph-containing step relaxations and the convex hull relaxation.
  - `Papers.arxiv_2412_11330.obbtLowerBound`,
    `Papers.arxiv_2412_11330.obbtUpperBound`,
    `Papers.arxiv_2412_11330.obbt_bounds_sound`,
    `Papers.arxiv_2412_11330.obbt_bounds_tighten`: soundness and tightening of OBBT
    lower and upper bounds.
  - `Papers.arxiv_2412_11330.obbtStep`,
    `Papers.arxiv_2412_11330.obbtIterate`,
    `Papers.arxiv_2412_11330.obbtIterate_sound`,
    `Papers.arxiv_2412_11330.obbtIterate_monotone`,
    `Papers.arxiv_2412_11330.obbtBoxConvexHullStep`,
    `Papers.arxiv_2412_11330.obbtBoxIterate`,
    `Papers.arxiv_2412_11330.obbtBoxIterate_true_sound`,
    `Papers.arxiv_2412_11330.obbtBoxIterate_monotone`: multi-round monotonicity and
    soundness of iterated OBBT with fixed or box-tightened convex-hull step relaxations.
- **Sequential propagation between consecutive iterations (`prop:bound_postprocess`)**:
  - `Papers.arxiv_2412_11330.bound_postprocess`,
    `Papers.arxiv_2412_11330.verification_bound_postprocess`: cumulative box bounds on
    `s K` from sequential worst-case residuals `δ 0, …, δ (K - 1)`.
  - `Papers.arxiv_2412_11330.sequential_warm_start_extend`,
    `Papers.arxiv_2412_11330.sequential_warm_start_residual_le_sup`: one-step
    extension of feasible trajectories and warm-start lower bound on the worst-case residual.
- **Non-vacuity witnesses**:
  - `Papers.arxiv_2412_11330.strict_tightening_witness_fin2`: concrete `Fin 2`
    contractive linear map demonstrating strict tightening of the combined preprocessing bound over
    interval propagation alone.
  - `Papers.arxiv_2412_11330.obbt_strict_tightening_witness_fin2`: concrete `Fin 2`
    coupled linear map demonstrating strict tightening of convex-hull OBBT lower and upper bounds
    over multi-step interval propagation.

## Source correspondence

- `subsec:bound_tightening` (Interval propagation, lines 808–814): `absMatrix`,
  `affineLowerBound`, `affineUpperBound`, `affine_interval_bounds_sound`,
  `affine_interval_lowerBound_attained`, `affine_interval_upperBound_attained`,
  `implicit_affine_interval_bounds_sound`, `monotone_step_interval_bounds`,
  `interval_propagation_chain`.
- `prop:fp_bound_prop` (lines 819–830): `fixed_point_bound_propagation`.
- Contractive operator residual bound (lines 831–834): `contractive_iterate_dist_fixed_point`,
  `contractive_fixed_point_residual_le_one_add`, `contractive_fixed_point_residual_le_two`,
  `contractive_operator_bound_propagation`.
- Averaged / sublinear operator residual bound (lines 835–836): `IsAveraged`,
  `averaged_fixed_point_residual_l2_le`, `averaged_fixed_point_residual_le`,
  `averaged_operator_bound_propagation`, `sublinear_bound_strictAnti`,
  `sublinear_operator_bound_propagation`.
- `prob:initrad_milp` (lines 837–841): `pi_norm_le_l2_norm`, `l2_norm_le_l1_norm`,
  `initial_radius_l2_le_l1_milp`.
- `eq:tightest_preprocess_bound` (lines 847–850): `tightest_preprocess_bounds`.
- `prob:optboundtightLP` (lines 853–866): `ObbtFeasibleTrajectory`, `obbtConvexHullFeasible`,
  `obbtLowerBound`, `obbtUpperBound`, `obbt_bounds_sound`, `obbt_bounds_tighten`, `obbtStep`,
  `obbtIterate`, `obbtIterate_sound`, `obbtIterate_monotone`, `obbtBoxConvexHullStep`,
  `obbtBoxIterate`, `obbtBoxIterate_true_sound`, `obbtBoxIterate_monotone`,
  `obbt_strict_tightening_witness_fin2`.
- `prop:bound_postprocess` (lines 875–888): `bound_postprocess`, `verification_bound_postprocess`.
- Sequential warm-start feasibility (line 806): `sequential_warm_start_extend`,
  `sequential_warm_start_residual_le_sup`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2412_11330

@[expose] public section

open scoped Matrix BigOperators

/-! ### Section 3.1: Interval Propagation -/

section IntervalPropagation

/-- Entrywise absolute value of a real `d × m` matrix. -/
def absMatrix {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of (fun i j ↦ |B i j|)

@[simp]
theorem absMatrix_apply {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (j : Fin m) :
    absMatrix B i j = |B i j| := rfl

/-- Componentwise interval-propagation lower bound
`(1 / 2) • (B *ᵥ (ub + lb) - |B| *ᵥ (ub - lb))` for `B *ᵥ y` over `y ∈ [lb, ub]`. -/
noncomputable def affineLowerBound {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (lb ub : Fin m → ℝ) : Fin d → ℝ :=
  (1 / 2 : ℝ) • (B *ᵥ (ub + lb) - (absMatrix B) *ᵥ (ub - lb))

/-- Componentwise interval-propagation upper bound
`(1 / 2) • (B *ᵥ (ub + lb) + |B| *ᵥ (ub - lb))` for `B *ᵥ y` over `y ∈ [lb, ub]`. -/
noncomputable def affineUpperBound {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (lb ub : Fin m → ℝ) : Fin d → ℝ :=
  (1 / 2 : ℝ) • (B *ᵥ (ub + lb) + (absMatrix B) *ᵥ (ub - lb))

/-- Definitional unfolding of `affineLowerBound`. -/
theorem affineLowerBound_def {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) (lb ub : Fin m → ℝ) :
    affineLowerBound B lb ub = (1 / 2 : ℝ) • (B *ᵥ (ub + lb) - (absMatrix B) *ᵥ (ub - lb)) := rfl

/-- Definitional unfolding of `affineUpperBound`. -/
theorem affineUpperBound_def {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) (lb ub : Fin m → ℝ) :
    affineUpperBound B lb ub = (1 / 2 : ℝ) • (B *ᵥ (ub + lb) + (absMatrix B) *ᵥ (ub - lb)) := rfl

@[simp]
theorem affineLowerBound_apply {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (lb ub : Fin m → ℝ) (i : Fin d) :
    affineLowerBound B lb ub i =
      (1 / 2 : ℝ) * (∑ j : Fin m, B i j * (ub j + lb j) -
        ∑ j : Fin m, |B i j| * (ub j - lb j)) := by
  simp [affineLowerBound, Matrix.mulVec, dotProduct]

@[simp]
theorem affineUpperBound_apply {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (lb ub : Fin m → ℝ) (i : Fin d) :
    affineUpperBound B lb ub i =
      (1 / 2 : ℝ) * (∑ j : Fin m, B i j * (ub j + lb j) +
        ∑ j : Fin m, |B i j| * (ub j - lb j)) := by
  simp [affineUpperBound, Matrix.mulVec, dotProduct]

private lemma scalar_affine_interval_bounds (a l u y : ℝ) (hly : l ≤ y) (hyu : y ≤ u) :
    (1 / 2 : ℝ) * (a * (u + l) - |a| * (u - l)) ≤ a * y ∧
      a * y ≤ (1 / 2 : ℝ) * (a * (u + l) + |a| * (u - l)) := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    constructor <;> nlinarith
  · rw [abs_of_nonpos ha]
    constructor <;> nlinarith

/-- Soundness of affine interval propagation: if `y ∈ [lb, ub]` componentwise, then
`B *ᵥ y` lies componentwise in `[affineLowerBound B lb ub, affineUpperBound B lb ub]`. -/
theorem affine_interval_bounds_sound {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (lb ub y : Fin m → ℝ) (hy : ∀ j, lb j ≤ y j ∧ y j ≤ ub j) :
    ∀ i, affineLowerBound B lb ub i ≤ (B *ᵥ y) i ∧ (B *ᵥ y) i ≤ affineUpperBound B lb ub i := by
  intro i
  rw [affineLowerBound_apply, affineUpperBound_apply]
  have hmul : (B *ᵥ y) i = ∑ j : Fin m, B i j * y j := rfl
  rw [hmul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun j _ ↦ (scalar_affine_interval_bounds (B i j) (lb j) (ub j) (y j)
      (hy j).1 (hy j).2).1
  · exact Finset.sum_le_sum fun j _ ↦ (scalar_affine_interval_bounds (B i j) (lb j) (ub j) (y j)
      (hy j).1 (hy j).2).2

/-- Sharpness of the affine interval-propagation lower bound: when `lb ≤ ub` componentwise, for
each output coordinate `i` there exists `y ∈ [lb, ub]` attaining `affineLowerBound B lb ub i`. -/
theorem affine_interval_lowerBound_attained {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (lb ub : Fin m → ℝ) (hlu : ∀ j, lb j ≤ ub j) (i : Fin d) :
    ∃ y : Fin m → ℝ, (∀ j, lb j ≤ y j ∧ y j ≤ ub j) ∧
      (B *ᵥ y) i = affineLowerBound B lb ub i := by
  classical
  refine ⟨fun j ↦ if 0 ≤ B i j then lb j else ub j, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs
    · exact ⟨le_rfl, hlu j⟩
    · exact ⟨hlu j, le_rfl⟩
  · rw [affineLowerBound_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    change ∑ j : Fin m, B i j * (if 0 ≤ B i j then lb j else ub j) = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [abs_of_nonneg h]
      ring
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring

/-- Sharpness of the affine interval-propagation upper bound: when `lb ≤ ub` componentwise, for
each output coordinate `i` there exists `y ∈ [lb, ub]` attaining `affineUpperBound B lb ub i`. -/
theorem affine_interval_upperBound_attained {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ)
    (lb ub : Fin m → ℝ) (hlu : ∀ j, lb j ≤ ub j) (i : Fin d) :
    ∃ y : Fin m → ℝ, (∀ j, lb j ≤ y j ∧ y j ≤ ub j) ∧
      (B *ᵥ y) i = affineUpperBound B lb ub i := by
  classical
  refine ⟨fun j ↦ if 0 ≤ B i j then ub j else lb j, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs
    · exact ⟨hlu j, le_rfl⟩
    · exact ⟨le_rfl, hlu j⟩
  · rw [affineUpperBound_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    change ∑ j : Fin m, B i j * (if 0 ≤ B i j then ub j else lb j) = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rw [abs_of_nonneg h]
      ring
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring

/-- Soundness of interval propagation for an implicit affine step `M *ᵥ w = B *ᵥ y` with
invertible left-hand-side matrix `M`: `w` lies componentwise in
`[affineLowerBound (M⁻¹ * B) lb ub, affineUpperBound (M⁻¹ * B) lb ub]`. -/
theorem implicit_affine_interval_bounds_sound {d m : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (lb ub y : Fin m → ℝ) (w : Fin d → ℝ)
    (hM : IsUnit M.det) (heq : M *ᵥ w = B *ᵥ y)
    (hy : ∀ j, lb j ≤ y j ∧ y j ≤ ub j) :
    ∀ i, affineLowerBound (M⁻¹ * B) lb ub i ≤ w i ∧
      w i ≤ affineUpperBound (M⁻¹ * B) lb ub i := by
  have hw : w = (M⁻¹ * B) *ᵥ y := by
    calc w = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (M⁻¹ * M) *ᵥ w := by rw [Matrix.nonsing_inv_mul M hM]
      _ = M⁻¹ *ᵥ (M *ᵥ w) := (Matrix.mulVec_mulVec w M⁻¹ M).symm
      _ = M⁻¹ *ᵥ (B *ᵥ y) := by rw [heq]
      _ = (M⁻¹ * B) *ᵥ y := Matrix.mulVec_mulVec y M⁻¹ B
  rw [hw]
  exact affine_interval_bounds_sound (M⁻¹ * B) lb ub y hy

/-- Interval propagation through a coordinatewise monotonically nondecreasing step `φ`:
if `v ∈ [lb, ub]` componentwise, then `φ v ∈ [φ lb, φ ub]` componentwise. -/
theorem monotone_step_interval_bounds {d m : ℕ}
    (φ : (Fin m → ℝ) → (Fin d → ℝ)) (hmono : Monotone φ)
    (lb ub v : Fin m → ℝ) (hv : ∀ j, lb j ≤ v j ∧ v j ≤ ub j) :
    ∀ i, φ lb i ≤ φ v i ∧ φ v i ≤ φ ub i := by
  have hlv : lb ≤ v := fun j ↦ (hv j).1
  have hvu : v ≤ ub := fun j ↦ (hv j).2
  intro i
  exact ⟨hmono hlv i, hmono hvu i⟩

/-- Multi-step chaining of sound box propagators: if each step `k < K` maps boxes `[lb k, ub k]`
into `[lb (k + 1), ub (k + 1)]` along `T k`, then any trajectory starting in `[lb 0, ub 0]`
remains inside `[lb K, ub K]` at step `K`. -/
theorem interval_propagation_chain {d : ℕ}
    (T : ℕ → (Fin d → ℝ) → (Fin d → ℝ))
    (s lb ub : ℕ → (Fin d → ℝ)) (K : ℕ)
    (hstep : ∀ k < K, s (k + 1) = T k (s k))
    (hprop : ∀ k < K, ∀ v : Fin d → ℝ,
      (∀ i, lb k i ≤ v i ∧ v i ≤ ub k i) →
      ∀ i, lb (k + 1) i ≤ T k v i ∧ T k v i ≤ ub (k + 1) i)
    (h0 : ∀ i, lb 0 i ≤ s 0 i ∧ s 0 i ≤ ub 0 i) :
    ∀ k ≤ K, ∀ i, lb k i ≤ s k i ∧ s k i ≤ ub k i := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hklt : k < K := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hklt)
    rw [hstep k hklt]
    exact hprop k hklt (s k) hprev

end IntervalPropagation

/-! ### Section 3.1: Operator Theory Based Bounds -/

section OperatorTheoryBounds

/-- Fixed-point residual bound propagation: if `‖s_curr - s_prev‖ ≤ α` (in the `ℓ∞` norm on
`Fin d → ℝ`) and `s_prev ∈ [lb, ub]` componentwise, then `s_curr ∈ [lb - α, ub + α]`
componentwise. -/
theorem fixed_point_bound_propagation {d : ℕ}
    (s_prev s_curr lb ub : Fin d → ℝ) (α : ℝ)
    (hres : ‖s_curr - s_prev‖ ≤ α)
    (hprev : ∀ i, lb i ≤ s_prev i ∧ s_prev i ≤ ub i) :
    ∀ i, lb i - α ≤ s_curr i ∧ s_curr i ≤ ub i + α := by
  intro i
  have hi : |s_curr i - s_prev i| ≤ α := by
    have h1 : ‖(s_curr - s_prev) i‖ ≤ ‖s_curr - s_prev‖ := norm_le_pi_norm (s_curr - s_prev) i
    simpa [Real.norm_eq_abs] using h1.trans hres
  rw [abs_le] at hi
  have hp := hprev i
  constructor <;> linarith

/-- Geometric distance-to-fixed-point decay for a `β`-contractive operator `T` with fixed point
`sStar`: `‖T^[k] s0 - sStar‖ ≤ β ^ k * ‖s0 - sStar‖`. -/
theorem contractive_iterate_dist_fixed_point {E : Type*} [SeminormedAddCommGroup E]
    (T : E → E) (β : ℝ) (hβ0 : 0 ≤ β)
    (hcontr : ∀ u v : E, ‖T u - T v‖ ≤ β * ‖u - v‖)
    (s0 sStar : E) (hfix : T sStar = sStar) (k : ℕ) :
    ‖T^[k] s0 - sStar‖ ≤ β ^ k * ‖s0 - sStar‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    calc ‖T (T^[k] s0) - sStar‖
        = ‖T (T^[k] s0) - T sStar‖ := by rw [hfix]
      _ ≤ β * ‖T^[k] s0 - sStar‖ := hcontr (T^[k] s0) sStar
      _ ≤ β * (β ^ k * ‖s0 - sStar‖) := mul_le_mul_of_nonneg_left ih hβ0
      _ = β * β ^ k * ‖s0 - sStar‖ := (mul_assoc _ _ _).symm

/-- Fixed-point residual bound for a `β`-contractive operator `T` with fixed point `sStar`:
`‖T^[k + 1] s0 - T^[k] s0‖ ≤ (1 + β) * β ^ k * ‖s0 - sStar‖`. -/
theorem contractive_fixed_point_residual_le_one_add {E : Type*} [SeminormedAddCommGroup E]
    (T : E → E) (β : ℝ) (hβ0 : 0 ≤ β)
    (hcontr : ∀ u v : E, ‖T u - T v‖ ≤ β * ‖u - v‖)
    (s0 sStar : E) (hfix : T sStar = sStar) (k : ℕ) :
    ‖T^[k + 1] s0 - T^[k] s0‖ ≤ (1 + β) * β ^ k * ‖s0 - sStar‖ := by
  have hk := contractive_iterate_dist_fixed_point T β hβ0 hcontr s0 sStar hfix k
  have hk1 := contractive_iterate_dist_fixed_point T β hβ0 hcontr s0 sStar hfix (k + 1)
  have htri : ‖T^[k + 1] s0 - T^[k] s0‖ ≤
      ‖T^[k + 1] s0 - sStar‖ + ‖T^[k] s0 - sStar‖ := by
    calc ‖T^[k + 1] s0 - T^[k] s0‖
        = ‖(T^[k + 1] s0 - sStar) - (T^[k] s0 - sStar)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖T^[k + 1] s0 - sStar‖ + ‖T^[k] s0 - sStar‖ := norm_sub_le _ _
  calc ‖T^[k + 1] s0 - T^[k] s0‖
      ≤ ‖T^[k + 1] s0 - sStar‖ + ‖T^[k] s0 - sStar‖ := htri
    _ ≤ β ^ (k + 1) * ‖s0 - sStar‖ + β ^ k * ‖s0 - sStar‖ := add_le_add hk1 hk
    _ = (1 + β) * β ^ k * ‖s0 - sStar‖ := by rw [pow_succ]; ring

/-- Coarse `2 * β ^ k * ‖s0 - sStar‖` fixed-point residual bound for a `β`-contractive operator
with `0 ≤ β < 1` and fixed point `sStar`. -/
theorem contractive_fixed_point_residual_le_two {E : Type*} [SeminormedAddCommGroup E]
    (T : E → E) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hcontr : ∀ u v : E, ‖T u - T v‖ ≤ β * ‖u - v‖)
    (s0 sStar : E) (hfix : T sStar = sStar) (k : ℕ) :
    ‖T^[k + 1] s0 - T^[k] s0‖ ≤ 2 * β ^ k * ‖s0 - sStar‖ := by
  have h1 := contractive_fixed_point_residual_le_one_add T β hβ0 hcontr s0 sStar hfix k
  have hnonneg : 0 ≤ β ^ k * ‖s0 - sStar‖ := mul_nonneg (pow_nonneg hβ0 k) (norm_nonneg _)
  have hcoef : (1 + β) * (β ^ k * ‖s0 - sStar‖) ≤ 2 * (β ^ k * ‖s0 - sStar‖) :=
    mul_le_mul_of_nonneg_right (by linarith) hnonneg
  linarith [h1, hcoef]

/-- Standard `ℓ∞ ≤ ℓ2` norm comparison on `Fin d → ℝ`. -/
theorem pi_norm_le_l2_norm {d : ℕ} (v : Fin d → ℝ) :
    ‖v‖ ≤ Real.sqrt (∑ i : Fin d, (v i) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)

/-- Standard `ℓ2 ≤ ℓ1` norm comparison on `Fin d → ℝ`. -/
theorem l2_norm_le_l1_norm {d : ℕ} (v : Fin d → ℝ) :
    Real.sqrt (∑ i : Fin d, (v i) ^ 2) ≤ ∑ i : Fin d, |v i| := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, |v i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)
  refine Real.sqrt_le_iff.2 ⟨hsum_nonneg, ?_⟩
  calc ∑ i : Fin d, (v i) ^ 2
      = ∑ i : Fin d, |v i| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ (sq_abs (v i)).symm
    _ ≤ (∑ i : Fin d, |v i|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        have hdiag : ∑ i : Fin d, |v i| ^ 2 = ∑ i : Fin d, |v i| * |v i| :=
          Finset.sum_congr rfl fun i _ ↦ sq |v i|
        rw [hdiag]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.single_le_sum (f := fun j ↦ |v i| * |v j|)
          (fun j _ ↦ mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j)))
          (Finset.mem_univ i)

/-- Operator-theory iterate bound propagation for a `β`-contractive operator (`0 ≤ β < 1`) with
fixed point `sStar` and Euclidean initial-distance upper bound `R`: if `T^[k] s0 ∈ [lb, ub]`, then
`T^[k + 1] s0 ∈ [lb - 2 * β ^ k * R, ub + 2 * β ^ k * R]`. -/
theorem contractive_operator_bound_propagation {d : ℕ}
    (T : (Fin d → ℝ) → (Fin d → ℝ)) (β R : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hcontr : ∀ u v : Fin d → ℝ, ‖T u - T v‖ ≤ β * ‖u - v‖)
    (s0 sStar lb ub : Fin d → ℝ) (hfix : T sStar = sStar)
    (hR : Real.sqrt (∑ i : Fin d, (s0 i - sStar i) ^ 2) ≤ R) (k : ℕ)
    (hprev : ∀ i, lb i ≤ T^[k] s0 i ∧ T^[k] s0 i ≤ ub i) :
    ∀ i, lb i - 2 * β ^ k * R ≤ T^[k + 1] s0 i ∧
      T^[k + 1] s0 i ≤ ub i + 2 * β ^ k * R := by
  have hres := contractive_fixed_point_residual_le_two T β hβ0 hβ1 hcontr s0 sStar hfix k
  have hnorm_le_R : ‖s0 - sStar‖ ≤ R := (pi_norm_le_l2_norm (s0 - sStar)).trans hR
  have hcoef : 0 ≤ 2 * β ^ k := mul_nonneg (by norm_num) (pow_nonneg hβ0 k)
  have hres_R : ‖T^[k + 1] s0 - T^[k] s0‖ ≤ 2 * β ^ k * R :=
    hres.trans (mul_le_mul_of_nonneg_left hnorm_le_R hcoef)
  exact fixed_point_bound_propagation (T^[k] s0) (T^[k + 1] s0) lb ub (2 * β ^ k * R) hres_R hprev

/-- An operator `T : (Fin d → ℝ) → (Fin d → ℝ)` is `θ`-averaged (`θ ∈ (0, 1)`) if
`T = (1 - θ) • id + θ • N` for an operator `N` that is nonexpansive in the Euclidean `ℓ2` norm. -/
def IsAveraged {d : ℕ} (θ : ℝ) (T : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  0 < θ ∧ θ < 1 ∧ ∃ N : (Fin d → ℝ) → (Fin d → ℝ),
    (∀ u v : Fin d → ℝ,
      Real.sqrt (∑ i : Fin d, (N u i - N v i) ^ 2) ≤
        Real.sqrt (∑ i : Fin d, (u i - v i) ^ 2)) ∧
    ∀ u : Fin d → ℝ, T u = (1 - θ) • u + θ • N u

theorem isAveraged_iff {d : ℕ} (θ : ℝ) (T : (Fin d → ℝ) → (Fin d → ℝ)) :
    IsAveraged θ T ↔ 0 < θ ∧ θ < 1 ∧ ∃ N : (Fin d → ℝ) → (Fin d → ℝ),
      (∀ u v : Fin d → ℝ,
        Real.sqrt (∑ i : Fin d, (N u i - N v i) ^ 2) ≤
          Real.sqrt (∑ i : Fin d, (u i - v i) ^ 2)) ∧
      ∀ u : Fin d → ℝ, T u = (1 - θ) • u + θ • N u := Iff.rfl

private lemma averaged_sq_diff_le {d : ℕ} {θ : ℝ} {T : (Fin d → ℝ) → (Fin d → ℝ)}
    (havg : IsAveraged θ T) (u v : Fin d → ℝ) :
    ∑ i : Fin d, (T u i - T v i) ^ 2 +
        ((1 - θ) / θ) * ∑ i : Fin d, ((T u i - u i) - (T v i - v i)) ^ 2 ≤
      ∑ i : Fin d, (u i - v i) ^ 2 := by
  rcases havg with ⟨hθ0, hθ1, N, hN, hT⟩
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
  have hN_sq : ∑ i : Fin d, (N u i - N v i) ^ 2 ≤ ∑ i : Fin d, (u i - v i) ^ 2 :=
    (Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).1 (hN u v)
  have hident : ∑ i : Fin d, (T u i - T v i) ^ 2 +
      ((1 - θ) / θ) * ∑ i : Fin d, ((T u i - u i) - (T v i - v i)) ^ 2 =
      (1 - θ) * ∑ i : Fin d, (u i - v i) ^ 2 + θ * ∑ i : Fin d, (N u i - N v i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hTu : T u i = (1 - θ) * u i + θ * N u i := by simp [hT u]
    have hTv : T v i = (1 - θ) * v i + θ * N v i := by simp [hT v]
    rw [hTu, hTv]
    field_simp [hθ_ne]
    ring
  rw [hident]
  have h1θ : 0 ≤ 1 - θ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hN_sq (le_of_lt hθ0)]

/-- Krasnosel'skii–Mann Euclidean fixed-point residual decay for a `θ`-averaged operator `T` with
fixed point `sStar`: the `ℓ2` norm of `T^[k + 1] s0 - T^[k] s0` is bounded by
`(√(θ / (1 - θ)) / (k + 1) ^ (1 / 2)) * ‖s0 - sStar‖₂`. -/
theorem averaged_fixed_point_residual_l2_le {d : ℕ}
    (T : (Fin d → ℝ) → (Fin d → ℝ)) (θ : ℝ) (havg : IsAveraged θ T)
    (s0 sStar : Fin d → ℝ) (hfix : T sStar = sStar) (k : ℕ) :
    Real.sqrt (∑ i : Fin d, (T^[k + 1] s0 i - T^[k] s0 i) ^ 2) ≤
      (Real.sqrt (θ / (1 - θ)) / ((k + 1 : ℝ) ^ (1 / 2 : ℝ))) *
        Real.sqrt (∑ i : Fin d, (s0 i - sStar i) ^ 2) := by
  have hθ0 : 0 < θ := havg.1
  have hθ1 : 0 < 1 - θ := sub_pos.2 havg.2.1
  let rSq : ℕ → ℝ := fun j ↦ ∑ i : Fin d, (T^[j + 1] s0 i - T^[j] s0 i) ^ 2
  let dSq : ℕ → ℝ := fun j ↦ ∑ i : Fin d, (T^[j] s0 i - sStar i) ^ 2
  have hdescent : ∀ j : ℕ, dSq (j + 1) + ((1 - θ) / θ) * rSq j ≤ dSq j := by
    intro j
    have hstep := averaged_sq_diff_le havg (T^[j] s0) sStar
    simpa [dSq, rSq, Function.iterate_succ_apply', hfix] using hstep
  have htel : ∀ m : ℕ, dSq m + ((1 - θ) / θ) * ∑ j ∈ Finset.range m, rSq j ≤ dSq 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hdescent m]
  have hr_mono_step : ∀ j : ℕ, rSq (j + 1) ≤ rSq j := by
    intro j
    have hstep := averaged_sq_diff_le havg (T^[j + 1] s0) (T^[j] s0)
    have hnonneg : 0 ≤ ((1 - θ) / θ) *
        ∑ i : Fin d, ((T (T^[j + 1] s0) i - T^[j + 1] s0 i) -
          (T (T^[j] s0) i - T^[j] s0 i)) ^ 2 :=
      mul_nonneg (div_nonneg hθ1.le hθ0.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hle : ∑ i : Fin d, (T (T^[j + 1] s0) i - T (T^[j] s0) i) ^ 2 ≤
        ∑ i : Fin d, (T^[j + 1] s0 i - T^[j] s0 i) ^ 2 := by linarith
    simpa [rSq, Function.iterate_succ_apply'] using hle
  have hr_antitone : ∀ {j m : ℕ}, j ≤ m → rSq m ≤ rSq j := by
    intro j m hjm
    induction hjm with
    | refl => exact le_rfl
    | @step n _ ih => exact (hr_mono_step n).trans ih
  have hsum_lb : (k + 1 : ℝ) * rSq k ≤ ∑ j ∈ Finset.range (k + 1), rSq j := by
    calc (k + 1 : ℝ) * rSq k
        = ∑ _ ∈ Finset.range (k + 1), rSq k := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (k + 1), rSq j :=
          Finset.sum_le_sum fun j hj ↦ hr_antitone (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hd_nonneg : 0 ≤ dSq (k + 1) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc_pos : 0 < ((1 - θ) / θ) * (k + 1 : ℝ) := by positivity
  have hmul_bound : (((1 - θ) / θ) * (k + 1 : ℝ)) * rSq k ≤ dSq 0 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_lb (div_nonneg hθ1.le hθ0.le)
    have h2 := htel (k + 1)
    linarith
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hr_bound : rSq k ≤ ((θ / (1 - θ)) / (k + 1 : ℝ)) * dSq 0 := by
    refine le_of_mul_le_mul_left ?_ hc_pos
    have hcancel : (((1 - θ) / θ) * (k + 1 : ℝ)) * (((θ / (1 - θ)) / (k + 1 : ℝ)) * dSq 0) =
        dSq 0 := by
      field_simp [ne_of_gt hθ0, ne_of_gt hθ1, ne_of_gt hk_pos]
    linarith
  have hcoef_nonneg : 0 ≤ (θ / (1 - θ)) / (k + 1 : ℝ) := by positivity
  have hsqrt := Real.sqrt_le_sqrt hr_bound
  rw [Real.sqrt_mul hcoef_nonneg, Real.sqrt_div (div_nonneg hθ0.le hθ1.le),
    Real.sqrt_eq_rpow (k + 1 : ℝ)] at hsqrt
  exact hsqrt

/-- Sublinear `O(1 / k^(1/2))` `ℓ∞` fixed-point residual bound for a `θ`-averaged operator `T` with
fixed point `sStar`. -/
theorem averaged_fixed_point_residual_le {d : ℕ}
    (T : (Fin d → ℝ) → (Fin d → ℝ)) (θ : ℝ) (havg : IsAveraged θ T)
    (s0 sStar : Fin d → ℝ) (hfix : T sStar = sStar) (k : ℕ) :
    ‖T^[k + 1] s0 - T^[k] s0‖ ≤
      (Real.sqrt (θ / (1 - θ)) / ((k + 1 : ℝ) ^ (1 / 2 : ℝ))) *
        Real.sqrt (∑ i : Fin d, (s0 i - sStar i) ^ 2) :=
  (pi_norm_le_l2_norm (T^[k + 1] s0 - T^[k] s0)).trans
    (averaged_fixed_point_residual_l2_le T θ havg s0 sStar hfix k)

/-- Strict monotonicity (decrease) of the sublinear residual bounding sequence
`k ↦ (D / (k + 1) ^ q) * R` when `0 < D`, `0 < q`, and `0 < R`. -/
theorem sublinear_bound_strictAnti {D q R : ℝ} (hD : 0 < D) (hq : 0 < q) (hR : 0 < R) :
    StrictAnti (fun k : ℕ ↦ (D / ((k + 1 : ℝ) ^ q)) * R) := by
  intro k₁ k₂ hk
  have hk1_pos : (0 : ℝ) < (k₁ + 1 : ℝ) := by positivity
  have hk_lt : (k₁ + 1 : ℝ) < (k₂ + 1 : ℝ) := by exact_mod_cast Nat.add_lt_add_right hk 1
  have hrpow_lt : (k₁ + 1 : ℝ) ^ q < (k₂ + 1 : ℝ) ^ q :=
    Real.rpow_lt_rpow hk1_pos.le hk_lt hq
  have hrpow1_pos : 0 < (k₁ + 1 : ℝ) ^ q := Real.rpow_pos_of_pos hk1_pos q
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hD hrpow1_pos hrpow_lt) hR

/-- Operator-theory iterate bound propagation under a general sublinear residual rate
`‖T^[k + 1] s0 - T^[k] s0‖ ≤ (D / (k + 1) ^ q) * ‖s0 - sStar‖₂` and Euclidean initial-distance
bound `‖s0 - sStar‖₂ ≤ R`. -/
theorem sublinear_operator_bound_propagation {d : ℕ}
    (T : (Fin d → ℝ) → (Fin d → ℝ)) (D q R : ℝ) (hD : 0 ≤ D)
    (s0 sStar lb ub : Fin d → ℝ) (k : ℕ)
    (hres : ‖T^[k + 1] s0 - T^[k] s0‖ ≤
      (D / ((k + 1 : ℝ) ^ q)) * Real.sqrt (∑ i : Fin d, (s0 i - sStar i) ^ 2))
    (hR : Real.sqrt (∑ i : Fin d, (s0 i - sStar i) ^ 2) ≤ R)
    (hprev : ∀ i, lb i ≤ T^[k] s0 i ∧ T^[k] s0 i ≤ ub i) :
    ∀ i, lb i - (D / ((k + 1 : ℝ) ^ q)) * R ≤ T^[k + 1] s0 i ∧
      T^[k + 1] s0 i ≤ ub i + (D / ((k + 1 : ℝ) ^ q)) * R := by
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hcoef_nonneg : 0 ≤ D / ((k + 1 : ℝ) ^ q) :=
    div_nonneg hD (Real.rpow_nonneg hk_pos.le q)
  have hres_R : ‖T^[k + 1] s0 - T^[k] s0‖ ≤ (D / ((k + 1 : ℝ) ^ q)) * R :=
    hres.trans (mul_le_mul_of_nonneg_left hR hcoef_nonneg)
  exact fixed_point_bound_propagation (T^[k] s0) (T^[k + 1] s0) lb ub
    ((D / ((k + 1 : ℝ) ^ q)) * R) hres_R hprev

/-- Operator-theory iterate bound propagation for a `θ`-averaged operator `T` with fixed point
`sStar` and Euclidean initial-distance bound `R`, instantiating the `(D / k ^ q) * R` bound with
`D = √(θ / (1 - θ))` and `q = 1 / 2`. -/
theorem averaged_operator_bound_propagation {d : ℕ}
    (T : (Fin d → ℝ) → (Fin d → ℝ)) (θ R : ℝ) (havg : IsAveraged θ T)
    (s0 sStar lb ub : Fin d → ℝ) (hfix : T sStar = sStar)
    (hR : Real.sqrt (∑ i : Fin d, (s0 i - sStar i) ^ 2) ≤ R) (k : ℕ)
    (hprev : ∀ i, lb i ≤ T^[k] s0 i ∧ T^[k] s0 i ≤ ub i) :
    ∀ i, lb i - (Real.sqrt (θ / (1 - θ)) / ((k + 1 : ℝ) ^ (1 / 2 : ℝ))) * R ≤
        T^[k + 1] s0 i ∧
      T^[k + 1] s0 i ≤
        ub i + (Real.sqrt (θ / (1 - θ)) / ((k + 1 : ℝ) ^ (1 / 2 : ℝ))) * R :=
  sublinear_operator_bound_propagation T (Real.sqrt (θ / (1 - θ))) (1 / 2) R
    (Real.sqrt_nonneg _) s0 sStar lb ub k
    (averaged_fixed_point_residual_le T θ havg s0 sStar hfix k) hR hprev

/-- Any upper bound `R_l1` on the `ℓ1` initial-radius MILP
`max { ∑ i, |s0 i - sStar i| | sStar = T sStar x, s0 ∈ S, x ∈ X }` is also an upper bound on
the Euclidean initial radius `√(∑ i, (s0 i - sStar i) ^ 2)` over all feasible `(s0, x, sStar)`. -/
theorem initial_radius_l2_le_l1_milp {d p : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ)) (R_l1 : ℝ)
    (hR : ∀ s0 ∈ S, ∀ x ∈ X, ∀ sStar : Fin d → ℝ,
      sStar = T sStar x → ∑ i : Fin d, |s0 i - sStar i| ≤ R_l1) :
    ∀ s0 ∈ S, ∀ x ∈ X, ∀ sStar : Fin d → ℝ,
      sStar = T sStar x → Real.sqrt (∑ i : Fin d, (s0 i - sStar i) ^ 2) ≤ R_l1 := by
  intro s0 hs0 x hx sStar hfix
  exact (l2_norm_le_l1_norm (s0 - sStar)).trans (hR s0 hs0 x hx sStar hfix)

/-- Tightest preprocessing bound combining interval-propagation and operator-theory bounds:
componentwise `max (lb_ip i) (lb_ot i) ≤ s i ≤ min (ub_ip i) (ub_ot i)`. -/
theorem tightest_preprocess_bounds {d : ℕ}
    (s lb_ip ub_ip lb_ot ub_ot : Fin d → ℝ)
    (hip : ∀ i, lb_ip i ≤ s i ∧ s i ≤ ub_ip i)
    (hot : ∀ i, lb_ot i ≤ s i ∧ s i ≤ ub_ot i) :
    ∀ i, max (lb_ip i) (lb_ot i) ≤ s i ∧ s i ≤ min (ub_ip i) (ub_ot i) := by
  intro i
  exact ⟨max_le (hip i).1 (hot i).1, le_min (hip i).2 (hot i).2⟩

end OperatorTheoryBounds

/-! ### Section 3.1: Optimization-Based Bound Tightening (OBBT) -/

section OBBT

/-- Feasibility predicate for a trajectory `s : Fin (K + 1) → (Fin d → ℝ)` and parameter `x`
in the optimization-based bound tightening (OBBT) relaxation with step relaxation sets `R_step`
and box bounds `[lb, ub]`. -/
def ObbtFeasibleTrajectory {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) : Prop :=
  s 0 ∈ S ∧ x ∈ X ∧
    (∀ k : Fin (K + 1), ∀ i : Fin d, lb k i ≤ s k i ∧ s k i ≤ ub k i) ∧
    (∀ k : Fin K, (s k.castSucc, s k.succ) ∈ R_step k x)

theorem obbtFeasibleTrajectory_iff {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) :
    ObbtFeasibleTrajectory S X R_step lb ub s x ↔
      s 0 ∈ S ∧ x ∈ X ∧
        (∀ k : Fin (K + 1), ∀ i : Fin d, lb k i ≤ s k i ∧ s k i ≤ ub k i) ∧
        (∀ k : Fin K, (s k.castSucc, s k.succ) ∈ R_step k x) := Iff.rfl

/-- Convex-hull OBBT relaxation trajectory feasibility: each consecutive pair
`(s k, s (k + 1))` belongs to `convexHull ℝ { (u, v) | v = T u x }`. -/
def obbtConvexHullFeasible {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) : Prop :=
  ObbtFeasibleTrajectory S X
    (fun _ x ↦ convexHull ℝ { uv : (Fin d → ℝ) × (Fin d → ℝ) | uv.2 = T uv.1 x })
    lb ub s x

/-- Definitional unfolding of `obbtConvexHullFeasible`. -/
theorem obbtConvexHullFeasible_def {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) :
    obbtConvexHullFeasible T S X lb ub s x =
      ObbtFeasibleTrajectory S X
        (fun _ x ↦ convexHull ℝ { uv : (Fin d → ℝ) × (Fin d → ℝ) | uv.2 = T uv.1 x })
        lb ub s x := rfl

/-- Set of attainable values of coordinate `i` at step `k` over all OBBT-feasible trajectories. -/
def obbtCoordValues {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (k : Fin (K + 1)) (i : Fin d) : Set ℝ :=
  { t : ℝ | ∃ s x, ObbtFeasibleTrajectory S X R_step lb ub s x ∧ s k i = t }

@[simp]
theorem mem_obbtCoordValues {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (k : Fin (K + 1)) (i : Fin d) (t : ℝ) :
    t ∈ obbtCoordValues S X R_step lb ub k i ↔
      ∃ s x, ObbtFeasibleTrajectory S X R_step lb ub s x ∧ s k i = t := Iff.rfl

/-- OBBT tightened lower bound on coordinate `i` of iterate `k`: the infimum of `s k i` over
all OBBT-feasible trajectories (bounded below by `lb k i` whenever the OBBT feasible set is
nonempty, and defaulting to `0` on an empty feasible set). -/
noncomputable def obbtLowerBound {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (k : Fin (K + 1)) (i : Fin d) : ℝ :=
  sInf (obbtCoordValues S X R_step lb ub k i)

/-- OBBT tightened upper bound on coordinate `i` of iterate `k`: the supremum of `s k i` over
all OBBT-feasible trajectories (bounded above by `ub k i` whenever the OBBT feasible set is
nonempty, and defaulting to `0` on an empty feasible set). -/
noncomputable def obbtUpperBound {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (k : Fin (K + 1)) (i : Fin d) : ℝ :=
  sSup (obbtCoordValues S X R_step lb ub k i)

/-- Definitional unfolding of `obbtLowerBound`. -/
theorem obbtLowerBound_def {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (k : Fin (K + 1)) (i : Fin d) :
    obbtLowerBound S X R_step lb ub k i = sInf (obbtCoordValues S X R_step lb ub k i) := rfl

/-- Definitional unfolding of `obbtUpperBound`. -/
theorem obbtUpperBound_def {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (k : Fin (K + 1)) (i : Fin d) :
    obbtUpperBound S X R_step lb ub k i = sSup (obbtCoordValues S X R_step lb ub k i) := rfl

/-- Every true trajectory `s k.succ = T (s k.castSucc) x` satisfying the current box bounds is
feasible for any OBBT step relaxation containing the graph of `T`. -/
theorem true_trajectory_obbt_feasible {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (hgraph : ∀ k : Fin K, ∀ x ∈ X, ∀ u : Fin d → ℝ, (u, T u x) ∈ R_step k x)
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ)
    (hs0 : s 0 ∈ S) (hx : x ∈ X)
    (hstep : ∀ k : Fin K, s k.succ = T (s k.castSucc) x)
    (hbox : ∀ k : Fin (K + 1), ∀ i : Fin d, lb k i ≤ s k i ∧ s k i ≤ ub k i) :
    ObbtFeasibleTrajectory S X R_step lb ub s x := by
  refine ⟨hs0, hx, hbox, fun k ↦ ?_⟩
  rw [hstep k]
  exact hgraph k x hx (s k.castSucc)

/-- Every true trajectory satisfying the current box bounds is feasible for the convex-hull OBBT
relaxation. -/
theorem true_trajectory_obbtConvexHull_feasible {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ)
    (hs0 : s 0 ∈ S) (hx : x ∈ X)
    (hstep : ∀ k : Fin K, s k.succ = T (s k.castSucc) x)
    (hbox : ∀ k : Fin (K + 1), ∀ i : Fin d, lb k i ≤ s k i ∧ s k i ≤ ub k i) :
    obbtConvexHullFeasible T S X lb ub s x :=
  true_trajectory_obbt_feasible T S X _
    (fun _ _ _ _ ↦ subset_convexHull ℝ _ rfl) lb ub s x hs0 hx hstep hbox

private lemma obbtCoordValues_bddBelow {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (k : Fin (K + 1)) (i : Fin d) :
    BddBelow (obbtCoordValues S X R_step lb ub k i) :=
  ⟨lb k i, fun _ ⟨_, _, hfeas, hEq⟩ ↦ hEq ▸ (hfeas.2.2.1 k i).1⟩

private lemma obbtCoordValues_bddAbove {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (k : Fin (K + 1)) (i : Fin d) :
    BddAbove (obbtCoordValues S X R_step lb ub k i) :=
  ⟨ub k i, fun _ ⟨_, _, hfeas, hEq⟩ ↦ hEq ▸ (hfeas.2.2.1 k i).2⟩

/-- Soundness of OBBT bounds: every OBBT-feasible trajectory (and hence every true trajectory
satisfying the current box bounds under a graph-containing relaxation) satisfies
`obbtLowerBound ≤ s k i ≤ obbtUpperBound`. -/
theorem obbt_bounds_sound {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ)
    (hfeas : ObbtFeasibleTrajectory S X R_step lb ub s x) :
    ∀ k : Fin (K + 1), ∀ i : Fin d,
      obbtLowerBound S X R_step lb ub k i ≤ s k i ∧
        s k i ≤ obbtUpperBound S X R_step lb ub k i := by
  intro k i
  have hmem : s k i ∈ obbtCoordValues S X R_step lb ub k i := ⟨s, x, hfeas, rfl⟩
  exact ⟨csInf_le (obbtCoordValues_bddBelow S X R_step lb ub k i) hmem,
    le_csSup (obbtCoordValues_bddAbove S X R_step lb ub k i) hmem⟩

/-- Tightening property of OBBT: whenever the OBBT feasible set is nonempty, the tightened bounds
are at least as tight as the input box `[lb, ub]`. -/
theorem obbt_bounds_tighten {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (hne : ∃ s x, ObbtFeasibleTrajectory S X R_step lb ub s x) :
    ∀ k : Fin (K + 1), ∀ i : Fin d,
      lb k i ≤ obbtLowerBound S X R_step lb ub k i ∧
        obbtUpperBound S X R_step lb ub k i ≤ ub k i := by
  rcases hne with ⟨s0, x0, hfeas0⟩
  intro k i
  have hne_vals : (obbtCoordValues S X R_step lb ub k i).Nonempty := ⟨s0 k i, s0, x0, hfeas0, rfl⟩
  refine ⟨le_csInf hne_vals fun _ ⟨s, _, hfeas, hEq⟩ ↦ hEq ▸ (hfeas.2.2.1 k i).1,
    csSup_le hne_vals fun _ ⟨s, _, hfeas, hEq⟩ ↦ hEq ▸ (hfeas.2.2.1 k i).2⟩

/-- Soundness and tightening of convex-hull OBBT bounds at the final iterate `Fin.last K`
for any true trajectory `s k.succ = T (s k.castSucc) x`. -/
theorem obbtConvexHull_final_sound_and_tighten {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ)
    (hs0 : s 0 ∈ S) (hx : x ∈ X)
    (hstep : ∀ k : Fin K, s k.succ = T (s k.castSucc) x)
    (hbox : ∀ k : Fin (K + 1), ∀ i : Fin d, lb k i ≤ s k i ∧ s k i ≤ ub k i) :
    let R_conv : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      fun _ x ↦ convexHull ℝ { uv : (Fin d → ℝ) × (Fin d → ℝ) | uv.2 = T uv.1 x }
    ∀ i : Fin d,
      lb (Fin.last K) i ≤ obbtLowerBound S X R_conv lb ub (Fin.last K) i ∧
      obbtLowerBound S X R_conv lb ub (Fin.last K) i ≤ s (Fin.last K) i ∧
      s (Fin.last K) i ≤ obbtUpperBound S X R_conv lb ub (Fin.last K) i ∧
      obbtUpperBound S X R_conv lb ub (Fin.last K) i ≤ ub (Fin.last K) i := by
  intro R_conv i
  have hfeas : ObbtFeasibleTrajectory S X R_conv lb ub s x :=
    true_trajectory_obbtConvexHull_feasible T S X lb ub s x hs0 hx hstep hbox
  have hsound := obbt_bounds_sound S X R_conv lb ub s x hfeas (Fin.last K) i
  have htight := obbt_bounds_tighten S X R_conv lb ub ⟨s, x, hfeas⟩ (Fin.last K) i
  exact ⟨htight.1, hsound.1, hsound.2, htight.2⟩

/-- One round of optimization-based bound tightening mapping `(lb, ub)` to the tightened pair
`(obbtLowerBound S X R_step lb ub, obbtUpperBound S X R_step lb ub)`. -/
noncomputable def obbtStep {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (bounds : (Fin (K + 1) → (Fin d → ℝ)) × (Fin (K + 1) → (Fin d → ℝ))) :
    (Fin (K + 1) → (Fin d → ℝ)) × (Fin (K + 1) → (Fin d → ℝ)) :=
  (obbtLowerBound S X R_step bounds.1 bounds.2, obbtUpperBound S X R_step bounds.1 bounds.2)

@[simp]
theorem obbtStep_fst {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (bounds : (Fin (K + 1) → (Fin d → ℝ)) × (Fin (K + 1) → (Fin d → ℝ))) :
    (obbtStep S X R_step bounds).1 = obbtLowerBound S X R_step bounds.1 bounds.2 := rfl

@[simp]
theorem obbtStep_snd {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (bounds : (Fin (K + 1) → (Fin d → ℝ)) × (Fin (K + 1) → (Fin d → ℝ))) :
    (obbtStep S X R_step bounds).2 = obbtUpperBound S X R_step bounds.1 bounds.2 := rfl

/-- Result of `r` rounds of OBBT starting from initial box bounds `(lb0, ub0)`. -/
noncomputable def obbtIterate {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb0 ub0 : Fin (K + 1) → (Fin d → ℝ)) (r : ℕ) :
    (Fin (K + 1) → (Fin d → ℝ)) × (Fin (K + 1) → (Fin d → ℝ)) :=
  (obbtStep S X R_step)^[r] (lb0, ub0)

@[simp]
theorem obbtIterate_zero {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb0 ub0 : Fin (K + 1) → (Fin d → ℝ)) :
    obbtIterate S X R_step lb0 ub0 0 = (lb0, ub0) := rfl

@[simp]
theorem obbtIterate_succ {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb0 ub0 : Fin (K + 1) → (Fin d → ℝ)) (r : ℕ) :
    obbtIterate S X R_step lb0 ub0 (r + 1) =
      obbtStep S X R_step (obbtIterate S X R_step lb0 ub0 r) :=
  Function.iterate_succ_apply' _ _ _

/-- Multi-round soundness of iterated OBBT: every trajectory feasible in the initial box remains
feasible and bounded by `obbtIterate S X R_step lb0 ub0 r` after any number `r` of OBBT rounds. -/
theorem obbtIterate_sound {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb0 ub0 : Fin (K + 1) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ)
    (hfeas0 : ObbtFeasibleTrajectory S X R_step lb0 ub0 s x) (r : ℕ) :
    ObbtFeasibleTrajectory S X R_step
      (obbtIterate S X R_step lb0 ub0 r).1 (obbtIterate S X R_step lb0 ub0 r).2 s x := by
  induction r with
  | zero => exact hfeas0
  | succ r ih =>
    rw [obbtIterate_succ]
    refine ⟨ih.1, ih.2.1, ?_, ih.2.2.2⟩
    exact obbt_bounds_sound S X R_step _ _ s x ih

/-- Multi-round monotonicity of iterated OBBT: whenever at least one trajectory is feasible in the
initial box, each round of OBBT monotonically shrinks the bounding box (lower bounds increase and
upper bounds decrease). -/
theorem obbtIterate_monotone {d p K : ℕ}
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (R_step : Fin K → (Fin p → ℝ) → Set ((Fin d → ℝ) × (Fin d → ℝ)))
    (lb0 ub0 : Fin (K + 1) → (Fin d → ℝ))
    (hne : ∃ s x, ObbtFeasibleTrajectory S X R_step lb0 ub0 s x) :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ k : Fin (K + 1), ∀ i : Fin d,
      (obbtIterate S X R_step lb0 ub0 r₁).1 k i ≤ (obbtIterate S X R_step lb0 ub0 r₂).1 k i ∧
      (obbtIterate S X R_step lb0 ub0 r₂).2 k i ≤ (obbtIterate S X R_step lb0 ub0 r₁).2 k i := by
  rcases hne with ⟨s0, x0, hfeas0⟩
  intro r₁ r₂ hr k i
  induction hr with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step m _ ih =>
    have hfeas_m := obbtIterate_sound S X R_step lb0 ub0 s0 x0 hfeas0 m
    have htight := obbt_bounds_tighten S X R_step _ _ ⟨s0, x0, hfeas_m⟩ k i
    rw [obbtIterate_succ, obbtStep_fst, obbtStep_snd]
    exact ⟨ih.1.trans htight.1, htight.2.trans ih.2⟩

/-- Box-restricted convex-hull step relaxation for multi-round OBBT: at step `k`, takes the convex
hull of the graph of `T (·, x)` restricted to the current input box `[lb k.castSucc, ub k.castSucc]`
so that tightening `[lb, ub]` sharpens the LP relaxation in subsequent rounds. -/
def obbtBoxConvexHullStep {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (k : Fin K) (x : Fin p → ℝ) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  convexHull ℝ { uv : (Fin d → ℝ) × (Fin d → ℝ) |
    (∀ i : Fin d, lb k.castSucc i ≤ uv.1 i ∧ uv.1 i ≤ ub k.castSucc i) ∧ uv.2 = T uv.1 x }

/-- Definitional unfolding of `obbtBoxConvexHullStep`. -/
theorem obbtBoxConvexHullStep_def {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (lb ub : Fin (K + 1) → (Fin d → ℝ))
    (k : Fin K) (x : Fin p → ℝ) :
    obbtBoxConvexHullStep T lb ub k x =
      convexHull ℝ { uv : (Fin d → ℝ) × (Fin d → ℝ) |
        (∀ i : Fin d, lb k.castSucc i ≤ uv.1 i ∧ uv.1 i ≤ ub k.castSucc i) ∧
          uv.2 = T uv.1 x } := rfl

/-- Result of `r` rounds of box-tightened convex-hull OBBT starting from `(lb0, ub0)`, rebuilding
the convex-hull relaxation over the updated box at each round. -/
noncomputable def obbtBoxIterate {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (lb0 ub0 : Fin (K + 1) → (Fin d → ℝ)) (r : ℕ) :
    (Fin (K + 1) → (Fin d → ℝ)) × (Fin (K + 1) → (Fin d → ℝ)) :=
  (fun bounds ↦ obbtStep S X (obbtBoxConvexHullStep T bounds.1 bounds.2) bounds)^[r] (lb0, ub0)

@[simp]
theorem obbtBoxIterate_zero {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (lb0 ub0 : Fin (K + 1) → (Fin d → ℝ)) :
    obbtBoxIterate T S X lb0 ub0 0 = (lb0, ub0) := rfl

@[simp]
theorem obbtBoxIterate_succ {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (lb0 ub0 : Fin (K + 1) → (Fin d → ℝ)) (r : ℕ) :
    obbtBoxIterate T S X lb0 ub0 (r + 1) =
      let b := obbtBoxIterate T S X lb0 ub0 r
      obbtStep S X (obbtBoxConvexHullStep T b.1 b.2) b :=
  Function.iterate_succ_apply' _ _ _

/-- Multi-round soundness of box-tightened convex-hull OBBT: every true trajectory initially
contained in `[lb0, ub0]` remains feasible and bounded by `obbtBoxIterate T S X lb0 ub0 r` after
every round `r`. -/
theorem obbtBoxIterate_true_sound {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (lb0 ub0 : Fin (K + 1) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ)
    (hs0 : s 0 ∈ S) (hx : x ∈ X)
    (hstep : ∀ k : Fin K, s k.succ = T (s k.castSucc) x)
    (hbox0 : ∀ k : Fin (K + 1), ∀ i : Fin d, lb0 k i ≤ s k i ∧ s k i ≤ ub0 k i) (r : ℕ) :
    let b := obbtBoxIterate T S X lb0 ub0 r
    ObbtFeasibleTrajectory S X (obbtBoxConvexHullStep T b.1 b.2) b.1 b.2 s x := by
  induction r with
  | zero =>
    refine ⟨hs0, hx, hbox0, fun k ↦ ?_⟩
    rw [hstep k]
    exact subset_convexHull ℝ _ ⟨hbox0 k.castSucc, rfl⟩
  | succ r ih =>
    dsimp only at ih ⊢
    have hbox_next := obbt_bounds_sound S X
      (obbtBoxConvexHullStep T (obbtBoxIterate T S X lb0 ub0 r).1
        (obbtBoxIterate T S X lb0 ub0 r).2)
      (obbtBoxIterate T S X lb0 ub0 r).1 (obbtBoxIterate T S X lb0 ub0 r).2 s x ih
    rw [obbtBoxIterate_succ]
    refine ⟨hs0, hx, hbox_next, fun k ↦ ?_⟩
    rw [hstep k]
    exact subset_convexHull ℝ _ ⟨hbox_next k.castSucc, rfl⟩

/-- Multi-round monotonicity of box-tightened convex-hull OBBT: whenever at least one true
trajectory lies in the initial box `[lb0, ub0]`, each round monotonically shrinks the box bounds. -/
theorem obbtBoxIterate_monotone {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (lb0 ub0 : Fin (K + 1) → (Fin d → ℝ))
    (hne : ∃ (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ),
      s 0 ∈ S ∧ x ∈ X ∧ (∀ k : Fin K, s k.succ = T (s k.castSucc) x) ∧
      ∀ k : Fin (K + 1), ∀ i : Fin d, lb0 k i ≤ s k i ∧ s k i ≤ ub0 k i) :
    ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ k : Fin (K + 1), ∀ i : Fin d,
      (obbtBoxIterate T S X lb0 ub0 r₁).1 k i ≤ (obbtBoxIterate T S X lb0 ub0 r₂).1 k i ∧
      (obbtBoxIterate T S X lb0 ub0 r₂).2 k i ≤ (obbtBoxIterate T S X lb0 ub0 r₁).2 k i := by
  rcases hne with ⟨s, x, hs0, hx, hstep, hbox0⟩
  intro r₁ r₂ hr k i
  induction hr with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step m _ ih =>
    have hfeas_m := obbtBoxIterate_true_sound T S X lb0 ub0 s x hs0 hx hstep hbox0 m
    have htight := obbt_bounds_tighten S X
      (obbtBoxConvexHullStep T (obbtBoxIterate T S X lb0 ub0 m).1
        (obbtBoxIterate T S X lb0 ub0 m).2)
      (obbtBoxIterate T S X lb0 ub0 m).1 (obbtBoxIterate T S X lb0 ub0 m).2 ⟨s, x, hfeas_m⟩ k i
    rw [obbtBoxIterate_succ, obbtStep_fst, obbtStep_snd]
    exact ⟨ih.1.trans htight.1, htight.2.trans ih.2⟩

end OBBT

/-! ### Section 3.2: Propagation Between Consecutive Iterations -/

section SequentialPropagation

/-- Post-processing iterate bounds across consecutive iterations: if `s 0 ∈ [lb0, ub0]` and
`‖s (k + 1) - s k‖ ≤ δ k` for all `k < K`, then
`lb0 i - ∑ k ∈ Finset.range K, δ k ≤ s K i ≤ ub0 i + ∑ k ∈ Finset.range K, δ k` for every `i`. -/
theorem bound_postprocess {d : ℕ}
    (s : ℕ → (Fin d → ℝ)) (lb0 ub0 : Fin d → ℝ) (δ : ℕ → ℝ) (K : ℕ)
    (hres : ∀ k < K, ‖s (k + 1) - s k‖ ≤ δ k)
    (h0 : ∀ i, lb0 i ≤ s 0 i ∧ s 0 i ≤ ub0 i) :
    ∀ i, lb0 i - ∑ k ∈ Finset.range K, δ k ≤ s K i ∧
      s K i ≤ ub0 i + ∑ k ∈ Finset.range K, δ k := by
  induction K with
  | zero =>
    simpa using h0
  | succ K ih =>
    have hprev := ih (fun k hk ↦ hres k (Nat.lt_succ_of_lt hk))
    have hstep := fixed_point_bound_propagation (s K) (s (K + 1))
      (fun i ↦ lb0 i - ∑ k ∈ Finset.range K, δ k)
      (fun i ↦ ub0 i + ∑ k ∈ Finset.range K, δ k)
      (δ K) (hres K (Nat.lt_succ_self K)) hprev
    intro i
    rw [Finset.sum_range_succ]
    have hi := hstep i
    constructor <;> linarith

/-- One-step extension of a trajectory of length `K` (`Fin (K + 1)`) to length `K + 1`
(`Fin (K + 2)`) by applying `T (·, x)` to the final iterate `s (Fin.last K)`. -/
def extendTrajectory {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) :
    Fin (K + 2) → (Fin d → ℝ) :=
  Fin.snoc s (T (s (Fin.last K)) x)

@[simp]
theorem extendTrajectory_castSucc {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) (k : Fin (K + 1)) :
    extendTrajectory T s x k.castSucc = s k :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin d → ℝ) (T (s (Fin.last K)) x) s k

@[simp]
theorem extendTrajectory_last {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) :
    extendTrajectory T s x (Fin.last (K + 1)) = T (s (Fin.last K)) x :=
  Fin.snoc_last (α := fun _ ↦ Fin d → ℝ) (T (s (Fin.last K)) x) s

/-- Feasibility of a trajectory `s : Fin (K + 1) → (Fin d → ℝ)` for the `K`-step verification
problem `(S, X, T)`. -/
def VerificationFeasible {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) : Prop :=
  s 0 ∈ S ∧ x ∈ X ∧ ∀ k : Fin K, s k.succ = T (s k.castSucc) x

theorem verificationFeasible_iff {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ) :
    VerificationFeasible T S X s x ↔
      s 0 ∈ S ∧ x ∈ X ∧ ∀ k : Fin K, s k.succ = T (s k.castSucc) x := Iff.rfl

/-- Post-processing bounds on the final iterate `s (Fin.last K)` of any `VerificationFeasible`
trajectory from sequential worst-case step residual bounds `δ : Fin K → ℝ`. -/
theorem verification_bound_postprocess {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (lb0 ub0 : Fin d → ℝ) (δ : Fin K → ℝ)
    (hS : ∀ s0 ∈ S, ∀ i, lb0 i ≤ s0 i ∧ s0 i ≤ ub0 i)
    (hδ : ∀ k : Fin K, ∀ s0 ∈ S, ∀ x ∈ X,
      ‖(fun u ↦ T u x)^[k.val + 1] s0 - (fun u ↦ T u x)^[k.val] s0‖ ≤ δ k)
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ)
    (hfeas : VerificationFeasible T S X s x) :
    ∀ i, lb0 i - ∑ k : Fin K, δ k ≤ s (Fin.last K) i ∧
      s (Fin.last K) i ≤ ub0 i + ∑ k : Fin K, δ k := by
  have hs_iter : ∀ k : Fin (K + 1), s k = (fun u ↦ T u x)^[k.val] (s 0) := by
    intro k
    refine Fin.induction ?_ ?_ k
    · rfl
    · intro j ih
      rw [hfeas.2.2 j, ih, Fin.val_castSucc, Fin.val_succ, Function.iterate_succ_apply']
  let δNat : ℕ → ℝ := fun k ↦ if hk : k < K then δ ⟨k, hk⟩ else 0
  have hres : ∀ k < K,
      ‖(fun u ↦ T u x)^[k + 1] (s 0) - (fun u ↦ T u x)^[k] (s 0)‖ ≤ δNat k := by
    intro k hk
    simp only [δNat, hk, ↓reduceDIte]
    exact hδ ⟨k, hk⟩ (s 0) hfeas.1 x hfeas.2.1
  have hpost := bound_postprocess (fun k ↦ (fun u ↦ T u x)^[k] (s 0)) lb0 ub0 δNat K
    hres (hS (s 0) hfeas.1)
  have hsum : ∑ k ∈ Finset.range K, δNat k = ∑ k : Fin K, δ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [δNat, k.isLt]
  intro i
  have hi := hpost i
  rw [hs_iter (Fin.last K), Fin.val_last, ← hsum]
  exact hi

/-- Sequential warm-start feasibility: any feasible trajectory `(s, x)` up to iteration `K`
extends via `extendTrajectory T s x` to a feasible trajectory up to iteration `K + 1`. -/
theorem sequential_warm_start_extend {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ)
    (hfeas : VerificationFeasible T S X s x) :
    VerificationFeasible T S X (extendTrajectory T s x) x := by
  refine ⟨?_, hfeas.2.1, ?_⟩
  · have h0 : (0 : Fin (K + 2)) = (0 : Fin (K + 1)).castSucc := rfl
    rw [h0, extendTrajectory_castSucc]
    exact hfeas.1
  · intro k
    refine Fin.lastCases ?_ ?_ k
    · have hsucc : (Fin.last K).succ = Fin.last (K + 1) := rfl
      rw [hsucc, extendTrajectory_last, extendTrajectory_castSucc]
    · intro j
      have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsucc, extendTrajectory_castSucc, extendTrajectory_castSucc]
      exact hfeas.2.2 j

/-- The residual of the warm-started `(K + 1)`-step trajectory provides a valid lower bound on
the worst-case `(K + 1)`-step residual supremum whenever the residual set is bounded above. -/
theorem sequential_warm_start_residual_le_sup {d p K : ℕ}
    (T : (Fin d → ℝ) → (Fin p → ℝ) → (Fin d → ℝ))
    (S : Set (Fin d → ℝ)) (X : Set (Fin p → ℝ))
    (s : Fin (K + 1) → (Fin d → ℝ)) (x : Fin p → ℝ)
    (hfeas : VerificationFeasible T S X s x)
    (hbdd : BddAbove { r : ℝ | ∃ s' x', VerificationFeasible T S X s' x' ∧
      r = ‖s' (Fin.last (K + 1)) - s' (Fin.last K).castSucc‖ }) :
    ‖T (s (Fin.last K)) x - s (Fin.last K)‖ ≤
      sSup { r : ℝ | ∃ s' x', VerificationFeasible T S X s' x' ∧
        r = ‖s' (Fin.last (K + 1)) - s' (Fin.last K).castSucc‖ } := by
  refine le_csSup hbdd ⟨extendTrajectory T s x, x,
    sequential_warm_start_extend T S X s x hfeas, ?_⟩
  rw [extendTrajectory_last, extendTrajectory_castSucc]

end SequentialPropagation

/-! ### Non-Vacuity Witness: Strict Tightening on `Fin 2` -/

section NonVacuityWitness

/-- Concrete `Fin 2` witness demonstrating strict tightening of the combined preprocessing bound
`max (lb_ip, lb_ot)` and `min (ub_ip, ub_ot)` over interval propagation alone for a contractive
linear map `s ↦ A *ᵥ s` with `A = diag(1/2, 1/2)` on the box `[-1, 1] × [-1, 1]` and initial
iterate `s0 = (1/4, 1/4)`.

For the 1-step iterate `s1 = A *ᵥ s0`, interval propagation from `[-1, 1]²` gives `[-1/2, 1/2]²`,
whereas starting from `s0 = (1/4, 1/4)` with fixed point `0` and contraction factor `β = 1/2`
gives `‖s1 - s0‖ ≤ (1 + 1/2) * (1/2)^0 * ‖s0 - 0‖ = 3/8` (and the sharper bound `2 * (1/2)^1 * 1/4`
at step `k = 2`), yielding operator-theory bounds strictly tighter than interval propagation on the
box `[-1, 1]²` for the second iterate `s2`. -/
theorem strict_tightening_witness_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 0
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun s ↦ A *ᵥ s
    let s0 : Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let lb0 : Fin 2 → ℝ := fun _ ↦ (-1 : ℝ)
    let ub0 : Fin 2 → ℝ := fun _ ↦ (1 : ℝ)
    let lb1_ip := affineLowerBound A lb0 ub0
    let ub1_ip := affineUpperBound A lb0 ub0
    let lb2_ip := affineLowerBound A lb1_ip ub1_ip
    let ub2_ip := affineUpperBound A lb1_ip ub1_ip
    let α2 : ℝ := 2 * (1 / 2 : ℝ) ^ 1 * ‖s0 - 0‖
    let lb1_tight : Fin 2 → ℝ := fun _ ↦ (1 / 8 : ℝ)
    let ub1_tight : Fin 2 → ℝ := fun _ ↦ (1 / 8 : ℝ)
    let lb2_ot : Fin 2 → ℝ := fun i ↦ lb1_tight i - α2
    let ub2_ot : Fin 2 → ℝ := fun i ↦ ub1_tight i + α2
    (∀ u v, ‖T u - T v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖) ∧
    T 0 = 0 ∧
    (∀ i, lb2_ip i ≤ T^[2] s0 i ∧ T^[2] s0 i ≤ ub2_ip i) ∧
    (∀ i, lb2_ot i ≤ T^[2] s0 i ∧ T^[2] s0 i ≤ ub2_ot i) ∧
    (∀ i, lb2_ip i < max (lb2_ip i) (lb2_ot i)) := by
  intro A T s0 lb0 ub0 lb1_ip ub1_ip lb2_ip ub2_ip α2 lb1_tight ub1_tight lb2_ot ub2_ot
  have hT_eval : ∀ v : Fin 2 → ℝ, ∀ i : Fin 2, T v i = (1 / 2 : ℝ) * v i := by
    intro v i
    fin_cases i <;> simp [T, A, Matrix.mulVec, dotProduct]
  have hcontr : ∀ u v : Fin 2 → ℝ, ‖T u - T v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro u v
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have hdiff : (T u - T v) i = (1 / 2 : ℝ) * (u - v) i := by
      simp [hT_eval, mul_sub]
    rw [hdiff, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) i) (by norm_num)
  have hfix : T 0 = 0 := by
    ext i
    simp [hT_eval]
  have hs0_box : ∀ i, lb0 i ≤ s0 i ∧ s0 i ≤ ub0 i := by
    intro i
    simp [lb0, ub0, s0]
    norm_num
  have hs1_ip : ∀ i, lb1_ip i ≤ T s0 i ∧ T s0 i ≤ ub1_ip i :=
    affine_interval_bounds_sound A lb0 ub0 s0 hs0_box
  have hs2_ip : ∀ i, lb2_ip i ≤ T^[2] s0 i ∧ T^[2] s0 i ≤ ub2_ip i :=
    affine_interval_bounds_sound A lb1_ip ub1_ip (T s0) hs1_ip
  have hres2 : ‖T^[2] s0 - T^[1] s0‖ ≤ α2 :=
    contractive_fixed_point_residual_le_two T (1 / 2) (by norm_num) (by norm_num)
      hcontr s0 0 hfix 1
  have hs1_tight : ∀ i, lb1_tight i ≤ T^[1] s0 i ∧ T^[1] s0 i ≤ ub1_tight i := by
    intro i
    simp only [Function.iterate_one, hT_eval, s0, lb1_tight, ub1_tight]
    norm_num
  have hs2_ot : ∀ i, lb2_ot i ≤ T^[2] s0 i ∧ T^[2] s0 i ≤ ub2_ot i :=
    fixed_point_bound_propagation (T^[1] s0) (T^[2] s0) lb1_tight ub1_tight α2 hres2 hs1_tight
  have hnorm_s0 : ‖s0‖ = (1 / 4 : ℝ) := by simp [s0]
  have hα2 : α2 = (1 / 4 : ℝ) := by
    simp [α2, hnorm_s0]
  have hlb1_ip : ∀ i, lb1_ip i = (-1 / 2 : ℝ) := by
    intro i
    fin_cases i <;>
      simp [lb1_ip, affineLowerBound_apply, A, lb0, ub0] <;> norm_num
  have hub1_ip : ∀ i, ub1_ip i = (1 / 2 : ℝ) := by
    intro i
    fin_cases i <;>
      simp [ub1_ip, affineUpperBound_apply, A, lb0, ub0] <;> norm_num
  have hlb2_ip : ∀ i, lb2_ip i = (-1 / 4 : ℝ) := by
    intro i
    fin_cases i <;>
      simp [lb2_ip, affineLowerBound_apply, A, hlb1_ip, hub1_ip] <;> norm_num
  have hstrict : ∀ i, lb2_ip i < max (lb2_ip i) (lb2_ot i) := by
    intro i
    rw [hlb2_ip i, lt_max_iff]
    right
    simp only [lb2_ot, lb1_tight, hα2]
    norm_num
  exact ⟨hcontr, hfix, hs2_ip, hs2_ot, hstrict⟩

/-- Concrete `Fin 2` witness demonstrating strict tightening of convex-hull OBBT lower and upper
bounds over two-step interval propagation for the coupled `1/2`-contractive linear operator
`A = [[1/4, 1/4], [1/4, -1/4]]` on `S = [-1, 1]²`: interval propagation relaxes the intermediate
iterate to `[-1/2, 1/2]²` and yields `[-1/4, 1/4]²` at step `K = 2`, whereas `A² = (1/8) I` yields
exact OBBT bounds `obbtLowerBound = -1/8 > -1/4` and `obbtUpperBound = 1/8 < 1/4`. -/
theorem obbt_strict_tightening_witness_fin2 :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 / 4 : ℝ) else (1 / 4 : ℝ)
    let T : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun u _ ↦ A *ᵥ u
    let S : Set (Fin 2 → ℝ) := { u | ∀ i, (-1 : ℝ) ≤ u i ∧ u i ≤ 1 }
    let X : Set (Fin 1 → ℝ) := {0}
    let lb_ip : Fin 3 → (Fin 2 → ℝ) :=
      ![fun _ ↦ -1,
        affineLowerBound A (fun _ ↦ -1) (fun _ ↦ 1),
        affineLowerBound A (affineLowerBound A (fun _ ↦ -1) (fun _ ↦ 1))
          (affineUpperBound A (fun _ ↦ -1) (fun _ ↦ 1))]
    let ub_ip : Fin 3 → (Fin 2 → ℝ) :=
      ![fun _ ↦ 1,
        affineUpperBound A (fun _ ↦ -1) (fun _ ↦ 1),
        affineUpperBound A (affineLowerBound A (fun _ ↦ -1) (fun _ ↦ 1))
          (affineUpperBound A (fun _ ↦ -1) (fun _ ↦ 1))]
    let R_conv : Fin 2 → (Fin 1 → ℝ) → Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
      fun _ x ↦ convexHull ℝ { uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) | uv.2 = T uv.1 x }
    (∃ s x, ObbtFeasibleTrajectory S X R_conv lb_ip ub_ip s x) ∧
    ∀ i : Fin 2,
      lb_ip (Fin.last 2) i = (-1 / 4 : ℝ) ∧
      ub_ip (Fin.last 2) i = (1 / 4 : ℝ) ∧
      obbtLowerBound S X R_conv lb_ip ub_ip (Fin.last 2) i = (-1 / 8 : ℝ) ∧
      obbtUpperBound S X R_conv lb_ip ub_ip (Fin.last 2) i = (1 / 8 : ℝ) ∧
      lb_ip (Fin.last 2) i < obbtLowerBound S X R_conv lb_ip ub_ip (Fin.last 2) i ∧
      obbtUpperBound S X R_conv lb_ip ub_ip (Fin.last 2) i < ub_ip (Fin.last 2) i := by
  intro A T S X lb_ip ub_ip R_conv
  have hA_sq : ∀ u : Fin 2 → ℝ, ∀ i : Fin 2, (A *ᵥ (A *ᵥ u)) i = (1 / 8 : ℝ) * u i := by
    intro u i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct] <;> ring
  have hconv : ∀ x : Fin 1 → ℝ,
      convexHull ℝ { uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) | uv.2 = T uv.1 x } =
        { uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) | uv.2 = A *ᵥ uv.1 } := by
    intro x
    have hc : Convex ℝ { uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) | uv.2 = A *ᵥ uv.1 } := by
      intro uv1 huv1 uv2 huv2 a b _ _ _
      change a • uv1.2 + b • uv2.2 = A *ᵥ (a • uv1.1 + b • uv2.1)
      change uv1.2 = A *ᵥ uv1.1 at huv1
      change uv2.2 = A *ᵥ uv2.1 at huv2
      rw [huv1, huv2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact hc.convexHull_eq
  have htraj_feas : ∀ u0 : Fin 2 → ℝ, u0 ∈ S →
      ObbtFeasibleTrajectory S X R_conv lb_ip ub_ip ![u0, A *ᵥ u0, A *ᵥ (A *ᵥ u0)] 0 := by
    intro u0 hu0
    have hstep1 := affine_interval_bounds_sound A (fun _ ↦ -1) (fun _ ↦ 1) u0 hu0
    have hstep2 := affine_interval_bounds_sound A
      (affineLowerBound A (fun _ ↦ -1) (fun _ ↦ 1))
      (affineUpperBound A (fun _ ↦ -1) (fun _ ↦ 1)) (A *ᵥ u0) hstep1
    refine true_trajectory_obbtConvexHull_feasible T S X lb_ip ub_ip
      ![u0, A *ᵥ u0, A *ᵥ (A *ᵥ u0)] 0 hu0 rfl ?_ ?_
    · intro k
      fin_cases k <;> rfl
    · intro k
      fin_cases k
      · exact hu0
      · exact hstep1
      · exact hstep2
  have hfeas_neg := htraj_feas (fun _ ↦ -1) (fun _ ↦ ⟨le_rfl, by norm_num⟩)
  have hfeas_pos := htraj_feas (fun _ ↦ 1) (fun _ ↦ ⟨by norm_num, le_rfl⟩)
  refine ⟨⟨![fun _ ↦ -1, A *ᵥ fun _ ↦ -1, A *ᵥ (A *ᵥ fun _ ↦ -1)], 0, hfeas_neg⟩, fun i ↦ ?_⟩
  have hfeas_bounds : ∀ t ∈ obbtCoordValues S X R_conv lb_ip ub_ip (Fin.last 2) i,
      (-1 / 8 : ℝ) ≤ t ∧ t ≤ (1 / 8 : ℝ) := by
    rintro t ⟨s, x, hfeas, rfl⟩
    have h01 : s 1 = A *ᵥ s 0 := by
      have hm : (s 0, s 1) ∈
          convexHull ℝ { uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) | uv.2 = T uv.1 x } := hfeas.2.2.2 0
      rw [hconv x] at hm
      exact hm
    have h12 : s (Fin.last 2) = A *ᵥ s 1 := by
      have hm : (s 1, s (Fin.last 2)) ∈
          convexHull ℝ { uv : (Fin 2 → ℝ) × (Fin 2 → ℝ) | uv.2 = T uv.1 x } := hfeas.2.2.2 1
      rw [hconv x] at hm
      exact hm
    have hs2 : s (Fin.last 2) i = (1 / 8 : ℝ) * s 0 i := by
      rw [h12, h01, hA_sq]
    have hs0 := hfeas.1 i
    rw [hs2]
    constructor <;> linarith
  have hlb_obbt : obbtLowerBound S X R_conv lb_ip ub_ip (Fin.last 2) i = (-1 / 8 : ℝ) := by
    refine le_antisymm ?_ ?_
    · have hle := (obbt_bounds_sound S X R_conv lb_ip ub_ip _ 0 hfeas_neg (Fin.last 2) i).1
      have heval : (![fun _ ↦ -1, A *ᵥ fun _ ↦ -1, A *ᵥ (A *ᵥ fun _ ↦ -1)] :
          Fin 3 → Fin 2 → ℝ) (Fin.last 2) i = (-1 / 8 : ℝ) := by
        change (A *ᵥ (A *ᵥ fun _ ↦ (-1 : ℝ))) i = (-1 / 8 : ℝ)
        rw [hA_sq]
        norm_num
      linarith
    · exact le_csInf ⟨_, _, 0, hfeas_neg, rfl⟩ fun t ht ↦ (hfeas_bounds t ht).1
  have hub_obbt : obbtUpperBound S X R_conv lb_ip ub_ip (Fin.last 2) i = (1 / 8 : ℝ) := by
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨_, _, 0, hfeas_pos, rfl⟩ fun t ht ↦ (hfeas_bounds t ht).2
    · have hge := (obbt_bounds_sound S X R_conv lb_ip ub_ip _ 0 hfeas_pos (Fin.last 2) i).2
      have heval : (![fun _ ↦ 1, A *ᵥ fun _ ↦ 1, A *ᵥ (A *ᵥ fun _ ↦ 1)] :
          Fin 3 → Fin 2 → ℝ) (Fin.last 2) i = (1 / 8 : ℝ) := by
        change (A *ᵥ (A *ᵥ fun _ ↦ (1 : ℝ))) i = (1 / 8 : ℝ)
        rw [hA_sq]
        norm_num
      linarith
  have hlb2 : lb_ip (Fin.last 2) i = (-1 / 4 : ℝ) := by
    change affineLowerBound A (affineLowerBound A (fun _ ↦ -1) (fun _ ↦ 1))
      (affineUpperBound A (fun _ ↦ -1) (fun _ ↦ 1)) i = (-1 / 4 : ℝ)
    fin_cases i <;> simp [affineLowerBound_apply, A] <;> norm_num
  have hub2 : ub_ip (Fin.last 2) i = (1 / 4 : ℝ) := by
    change affineUpperBound A (affineLowerBound A (fun _ ↦ -1) (fun _ ↦ 1))
      (affineUpperBound A (fun _ ↦ -1) (fun _ ↦ 1)) i = (1 / 4 : ℝ)
    fin_cases i <;> simp [affineUpperBound_apply, A] <;> norm_num
  refine ⟨hlb2, hub2, hlb_obbt, hub_obbt, ?_, ?_⟩ <;> linarith

end NonVacuityWitness

end

end Papers.arxiv_2412_11330
