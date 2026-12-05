module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Francis C. Motta, Kevin McGoff, Breschine
Cummins, and Steven B. Haase, "Generalized Measures of Population Synchrony", arXiv:2406.15987
(v1), https://arxiv.org/abs/2406.15987v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2406_15987.Defs
public import Papers.arxiv_2406_15987.DiscreteCircles
public import Papers.arxiv_2406_15987.Examples
public import Papers.arxiv_2406_15987.FiniteLP

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Papers.arxiv_2406_15987.Properties

/-!
# Generalized Measures of Population Synchrony: Dynamics of Synchrony

Formalization of the analytical dynamical models in Section 6.2 of
Francis C. Motta, Kevin McGoff, Breschine Cummins, and Steven B. Haase, *Generalized Measures of
Population Synchrony* (`arXiv:2406.15987v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Section 6.2.1: `phaseShiftEquiv`,
  `populationSynchrony_phaseShift_constVelocity`, `isMin_integral_dist_sq_phaseShift`,
  `isFrechetBarycenter_phaseShift`.
- Section 6.2.2 (`\label{sec:replication}`, Eq. `\eqref{eq:greischar_model}`):
  `greischarMatrix`, `greischarState`, `greischarProbVec`, `greischarMeasure`,
  `discreteCircleShift`, `populationSynchrony_greischarMeasure_one`,
  `populationSynchrony_greischarMeasure_add_four`,
  `populationSynchrony_greischarMeasure_uniform_zero`,
  `populationSynchrony_greischarMeasure_uniform_one`,
  `tendsto_populationSynchrony_greischarMeasure_uniform_one`.
- Section 6.2.3 (`\label{ssec:boundary}`, Fig. `\ref{fig:synchrony_loss_discretization}`):
  `arcUniformMeasure`, `frechetVariance_arcUniformMeasure`,
  `populationSynchrony_arcUniformMeasure`, `discretizeFour`,
  `populationSynchrony_map_discretizeFour_interior`,
  `populationSynchrony_map_discretizeFour_symmetric`,
  `le_populationSynchrony_map_discretizeFour`.

## Source correspondence

- Section 6.2.1: `phaseShiftEquiv`,
  `frechetVariance_phaseShift_constVelocity`, `populationSynchrony_phaseShift_constVelocity`,
  `isMin_integral_dist_sq_phaseShift`, `isFrechetBarycenter_phaseShift`.
- Section 6.2.2 (`\label{sec:replication}`, Eq. `\eqref{eq:greischar_model}`):
  `greischarMatrix`, `greischarState`, `greischarProbVec`, `greischarMeasure`,
  `discreteCircleShift`, `populationSynchrony_greischarMeasure_one`,
  `greischarState_add_four`, `greischarMeasure_add_four`,
  `populationSynchrony_greischarMeasure_add_four`,
  `populationSynchrony_greischarMeasure_uniform_zero`, `greischarProbVec_uniform_one`,
  `populationSynchrony_greischarMeasure_uniform_one`,
  `populationSynchrony_greischarMeasure_uniform_one_pos`,
  `tendsto_populationSynchrony_greischarMeasure_uniform_one`.
- Section 6.2.3 (`\label{ssec:boundary}`, Fig. `\ref{fig:synchrony_loss_discretization}`):
  `arcUniformMeasure`, `frechetVariance_arcUniformMeasure`,
  `populationSynchrony_arcUniformMeasure`, `discretizeFour`,
  `map_discretizeFour_arcUniformMeasure_interior`,
  `populationSynchrony_map_discretizeFour_interior`,
  `map_discretizeFour_arcUniformMeasure_symmetric`,
  `frechetVariance_map_discretizeFour_symmetric`,
  `populationSynchrony_map_discretizeFour_symmetric`, `le_populationSynchrony_map_discretizeFour`.

## Formalization Notes

- Section 6.2.3 (`\label{ssec:boundary}`, `arXiv:2406.15987v1`, line 816): for the uniform
  distribution $\pi(t)$ on $[t, t + 1/8] \pmod{1}$ in `UnitAddCircle`,
  $\mathrm{Var}_{(S^1, d)}(\pi(t)) = (1/8)^2 / 12 = 1 / 768$ and
  $\nu_{(S^1, d)} = \sqrt{3} / 6 = 1 / (2\sqrt{3})$, giving
  $F_{(S^1, d)}(\pi(t)) = 1 - \frac{1 / (16\sqrt{3})}{1 / (2\sqrt{3})} = 7 / 8$, rather than
  the printed value $95 / 96$.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2406_15987

section PhaseOscillators

/-- Translation by phase `θ : ℝ` on `UnitAddCircle` as a surjective isometry. -/
def phaseShiftEquiv (θ : ℝ) : UnitAddCircle ≃ᵢ UnitAddCircle where
  toFun x := x + (θ : UnitAddCircle)
  invFun x := x - (θ : UnitAddCircle)
  left_inv x := add_sub_cancel_right x (θ : UnitAddCircle)
  right_inv x := sub_add_cancel x (θ : UnitAddCircle)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; abel_nf

/-- Definitional unfolding of `phaseShiftEquiv`. -/
theorem phaseShiftEquiv_def (θ : ℝ) :
    (phaseShiftEquiv θ : UnitAddCircle → UnitAddCircle) = fun x ↦ x + (θ : UnitAddCircle) := by
  rfl

/-- Forward evaluation of `phaseShiftEquiv`. -/
@[simp, grind =]
theorem phaseShiftEquiv_apply (θ : ℝ) (x : UnitAddCircle) :
    phaseShiftEquiv θ x = x + (θ : UnitAddCircle) := by
  rfl

/-- Inverse evaluation of `phaseShiftEquiv`. -/
@[simp, grind =]
theorem phaseShiftEquiv_symm_apply (θ : ℝ) (x : UnitAddCircle) :
    (phaseShiftEquiv θ).symm x = x - (θ : UnitAddCircle) := by
  rfl

/-- Composition law for phase shifts on `UnitAddCircle`. -/
theorem phaseShiftEquiv_add (θ₁ θ₂ : ℝ) (x : UnitAddCircle) :
    phaseShiftEquiv (θ₁ + θ₂) x = phaseShiftEquiv θ₂ (phaseShiftEquiv θ₁ x) := by
  simp only [phaseShiftEquiv_apply, AddCircle.coe_add, add_assoc]

/-- The zero phase shift is the identity isometry. -/
@[simp]
theorem phaseShiftEquiv_zero : phaseShiftEquiv 0 = IsometryEquiv.refl UnitAddCircle := by
  ext x; change x + ((0 : ℝ) : UnitAddCircle) = x; simp

private lemma coe_intCast_unitAddCircle (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by simp

/-- Integer phase shifts act as the identity on `UnitAddCircle`. -/
theorem phaseShiftEquiv_intCast (k : ℤ) (x : UnitAddCircle) :
    phaseShiftEquiv (k : ℝ) x = x := by
  simp [coe_intCast_unitAddCircle]

/-- `phaseShiftEquiv θ` is continuous. -/
theorem continuous_phaseShiftEquiv (θ : ℝ) : Continuous (phaseShiftEquiv θ) :=
  (phaseShiftEquiv θ).continuous

/-- `phaseShiftEquiv θ` is Borel measurable. -/
theorem measurable_phaseShiftEquiv (θ : ℝ) : Measurable (phaseShiftEquiv θ) :=
  (phaseShiftEquiv θ).continuous.measurable

/-- Pushing forward a measure on `UnitAddCircle` by `phaseShiftEquiv θ` preserves
`frechetVariance`. -/
theorem frechetVariance_map_phaseShift (μ : Measure UnitAddCircle) (θ : ℝ) :
    frechetVariance (μ.map (phaseShiftEquiv θ)) = frechetVariance μ :=
  frechetVariance_map_isometryEquiv (phaseShiftEquiv θ) μ

/-- Pushing forward a measure on `UnitAddCircle` by `phaseShiftEquiv θ` preserves
`populationSynchrony`. -/
theorem populationSynchrony_map_phaseShift (μ : Measure UnitAddCircle) (θ : ℝ) :
    populationSynchrony (μ.map (phaseShiftEquiv θ)) = populationSynchrony μ :=
  populationSynchrony_map_isometryEquiv (phaseShiftEquiv θ) μ

/-- **Section 6.2.1**: constant-velocity evolution preserves
Fréchet variance. -/
theorem frechetVariance_phaseShift_constVelocity (π₀ : ProbabilityMeasure UnitAddCircle)
    (β t : ℝ) :
    frechetVariance ((π₀ : Measure UnitAddCircle).map (phaseShiftEquiv (β * t))) =
      frechetVariance (π₀ : Measure UnitAddCircle) :=
  frechetVariance_map_phaseShift (π₀ : Measure UnitAddCircle) (β * t)

/-- **Section 6.2.1**: for oscillators moving at common constant
velocity `β`, population synchrony is invariant in time: $F(\pi(t)) = F(\pi(0))$. -/
theorem populationSynchrony_phaseShift_constVelocity (π₀ : ProbabilityMeasure UnitAddCircle)
    (β t : ℝ) :
    populationSynchrony ((π₀ : Measure UnitAddCircle).map (phaseShiftEquiv (β * t))) =
      populationSynchrony (π₀ : Measure UnitAddCircle) :=
  populationSynchrony_map_phaseShift (π₀ : Measure UnitAddCircle) (β * t)

/-- Expected squared distance from a shifted center under a shifted measure equals expected
squared distance from the original center under the original measure. -/
theorem integral_dist_sq_map_phaseShift (μ : Measure UnitAddCircle) (θ : ℝ) (α : UnitAddCircle) :
    ∫ y, dist y (phaseShiftEquiv θ α) ^ 2 ∂(μ.map (phaseShiftEquiv θ)) =
      ∫ x, dist x α ^ 2 ∂μ := by
  rw [integral_map (f := fun y : UnitAddCircle ↦ dist y (phaseShiftEquiv θ α) ^ 2)
    (measurable_phaseShiftEquiv θ).aemeasurable
    ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [(phaseShiftEquiv θ).dist_eq x α]

/-- **Section 6.2.1 (Barycenter covariance, minimizer form)**: if `α₀` minimizes
`∫ x, dist x α ^ 2 ∂π₀`, then `phaseShiftEquiv (β * t) α₀` minimizes
`∫ y, dist y α ^ 2 ∂(π₀.map (phaseShiftEquiv (β * t)))`. -/
theorem isMin_integral_dist_sq_phaseShift (π₀ : ProbabilityMeasure UnitAddCircle)
    (β t : ℝ) {α₀ : UnitAddCircle}
    (hmin : ∀ α : UnitAddCircle,
      ∫ x, dist x α₀ ^ 2 ∂(π₀ : Measure UnitAddCircle) ≤
        ∫ x, dist x α ^ 2 ∂(π₀ : Measure UnitAddCircle)) :
    ∀ α : UnitAddCircle,
      ∫ y, dist y (phaseShiftEquiv (β * t) α₀) ^ 2
          ∂((π₀ : Measure UnitAddCircle).map (phaseShiftEquiv (β * t))) ≤
        ∫ y, dist y α ^ 2 ∂((π₀ : Measure UnitAddCircle).map (phaseShiftEquiv (β * t))) := by
  intro α
  have hL := integral_dist_sq_map_phaseShift (π₀ : Measure UnitAddCircle) (β * t) α₀
  have hR := integral_dist_sq_map_phaseShift (π₀ : Measure UnitAddCircle) (β * t)
    ((phaseShiftEquiv (β * t)).symm α)
  rw [(phaseShiftEquiv (β * t)).apply_symm_apply] at hR
  rw [hL, hR]
  exact hmin ((phaseShiftEquiv (β * t)).symm α)

/-- **Section 6.2.1 (Barycenter covariance, `frechetVariance` attainment)**: if `α₀` attains
`frechetVariance π₀`, then `phaseShiftEquiv (β * t) α₀` attains
`frechetVariance (π₀.map (phaseShiftEquiv (β * t)))`. -/
theorem frechetVariance_eq_integral_phaseShift (π₀ : ProbabilityMeasure UnitAddCircle)
    (β t : ℝ) {α₀ : UnitAddCircle}
    (hα₀ : frechetVariance (π₀ : Measure UnitAddCircle) =
      ∫ x, dist x α₀ ^ 2 ∂(π₀ : Measure UnitAddCircle)) :
    frechetVariance ((π₀ : Measure UnitAddCircle).map (phaseShiftEquiv (β * t))) =
      ∫ y, dist y (phaseShiftEquiv (β * t) α₀) ^ 2
        ∂((π₀ : Measure UnitAddCircle).map (phaseShiftEquiv (β * t))) := by
  rw [frechetVariance_phaseShift_constVelocity,
    integral_dist_sq_map_phaseShift (π₀ : Measure UnitAddCircle) (β * t) α₀, hα₀]

/-- **Section 6.2.1 (Barycenter covariance, `TauCeti.IsFrechetBarycenter` form)**: if `α₀` is a
2-Fréchet barycenter of `π₀`, then `phaseShiftEquiv (β * t) α₀` is a 2-Fréchet barycenter of
`π₀.map (phaseShiftEquiv (β * t))`. -/
theorem isFrechetBarycenter_phaseShift (π₀ : ProbabilityMeasure UnitAddCircle)
    (β t : ℝ) {α₀ : UnitAddCircle}
    (hb : TauCeti.IsFrechetBarycenter 2 (π₀ : Measure UnitAddCircle) α₀) :
    TauCeti.IsFrechetBarycenter 2
      ((π₀ : Measure UnitAddCircle).map (phaseShiftEquiv (β * t)))
      (phaseShiftEquiv (β * t) α₀) := by
  have : IsProbabilityMeasure ((π₀ : Measure UnitAddCircle).map (phaseShiftEquiv (β * t))) :=
    ⟨by rw [Measure.map_apply (measurable_phaseShiftEquiv (β * t)) MeasurableSet.univ]; simp⟩
  rw [isFrechetBarycenter_two_iff] at hb ⊢
  exact frechetVariance_eq_integral_phaseShift π₀ β t hb

end PhaseOscillators

section GreischarModel

/-- The `4 × 4` stage-transition and replication matrix in Eq. `\eqref{eq:greischar_model}`. -/
def greischarMatrix (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then (if i = 3 then s else 1) else 0

/-- Definitional unfolding of `greischarMatrix`. -/
theorem greischarMatrix_def (s : ℝ) :
    greischarMatrix s =
      Matrix.of fun i j ↦ if j = i + 1 then (if i = 3 then s else 1) else 0 := by
  rfl

/-- Entry evaluation for `greischarMatrix`. -/
@[simp, grind =]
theorem greischarMatrix_apply (s : ℝ) (i j : Fin 4) :
    greischarMatrix s i j = if j = i + 1 then (if i = 3 then s else 1) else 0 := by
  rfl

/-- Row-vector multiplication `x ᵥ* greischarMatrix s` shifts stages cyclically and scales
stage `3` by `s`. -/
theorem vecMul_greischarMatrix (s : ℝ) (x : Fin 4 → ℝ) (j : Fin 4) :
    (x ᵥ* greischarMatrix s) j = if j = 0 then s * x 3 else x (j - 1) := by
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, greischarMatrix_apply,
    mul_comm]

/-- Sum of coordinates after one step of `greischarMatrix s`. -/
theorem sum_vecMul_greischarMatrix (s : ℝ) (x : Fin 4 → ℝ) :
    ∑ j : Fin 4, (x ᵥ* greischarMatrix s) j = s * x 3 + x 0 + x 1 + x 2 := by
  simp only [Fin.sum_univ_four, vecMul_greischarMatrix]; norm_num

/-- Time evolution `x(t + 1) = x(t) ᵥ* greischarMatrix s` of the 4-stage Greischar population
count vector (Eq. `\eqref{eq:greischar_model}`). -/
def greischarState (s : ℝ) (x₀ : Fin 4 → ℝ) : ℕ → Fin 4 → ℝ
  | 0 => x₀
  | t + 1 => greischarState s x₀ t ᵥ* greischarMatrix s

/-- Initial state at `t = 0`. -/
@[simp, grind =]
theorem greischarState_zero (s : ℝ) (x₀ : Fin 4 → ℝ) : greischarState s x₀ 0 = x₀ := by
  simp [greischarState]

/-- One-step recurrence for `greischarState`. -/
@[simp, grind =]
theorem greischarState_succ (s : ℝ) (x₀ : Fin 4 → ℝ) (t : ℕ) :
    greischarState s x₀ (t + 1) = greischarState s x₀ t ᵥ* greischarMatrix s := by
  simp [greischarState]

/-- Coordinatewise recurrence for `greischarState`. -/
theorem greischarState_succ_apply (s : ℝ) (x₀ : Fin 4 → ℝ) (t : ℕ) (j : Fin 4) :
    greischarState s x₀ (t + 1) j =
      if j = 0 then s * greischarState s x₀ t 3 else greischarState s x₀ t (j - 1) := by
  rw [greischarState_succ, vecMul_greischarMatrix]

/-- When `s = 1`, each step is a pure cyclic shift `x(t + 1)[j] = x(t)[j - 1]`. -/
theorem greischarState_one_succ (x₀ : Fin 4 → ℝ) (t : ℕ) (j : Fin 4) :
    greischarState 1 x₀ (t + 1) j = greischarState 1 x₀ t (j - 1) := by
  rw [greischarState_succ_apply]
  fin_cases j <;> simp; rfl

/-- **Section 6.2.2 (4-periodicity up to scalar `s`)**:
`greischarState s x₀ (t + 4) = s • greischarState s x₀ t`. -/
theorem greischarState_add_four (s : ℝ) (x₀ : Fin 4 → ℝ) (t : ℕ) :
    greischarState s x₀ (t + 4) = s • greischarState s x₀ t := by
  ext j
  have h1 := greischarState_succ_apply s x₀ t
  have h2 := greischarState_succ_apply s x₀ (t + 1)
  have h3 := greischarState_succ_apply s x₀ (t + 2)
  have h4 := greischarState_succ_apply s x₀ (t + 3) j
  fin_cases j <;> simp only [h4, h3, h2, h1, Pi.smul_apply, smul_eq_mul] <;> norm_num

/-- Nonnegativity of `greischarState` is preserved when `0 ≤ s` and `0 ≤ x₀`. -/
theorem greischarState_nonneg {s : ℝ} (hs : 0 ≤ s) {x₀ : Fin 4 → ℝ} (hnn : ∀ i, 0 ≤ x₀ i)
    (t : ℕ) (i : Fin 4) : 0 ≤ greischarState s x₀ t i := by
  induction t generalizing i with
  | zero => simp [hnn i]
  | succ t ih =>
    rw [greischarState_succ_apply]; split_ifs
    · exact mul_nonneg hs (ih 3)
    · exact ih _

/-- Strict positivity of the total population size `∑ i, greischarState s x₀ t i` for `s > 0`
and nontrivial nonnegative `x₀`. -/
theorem sum_greischarState_pos {s : ℝ} (hs : 0 < s) {x₀ : Fin 4 → ℝ} (hnn : ∀ i, 0 ≤ x₀ i)
    (hpos : 0 < ∑ i : Fin 4, x₀ i) (t : ℕ) :
    0 < ∑ i : Fin 4, greischarState s x₀ t i := by
  induction t with
  | zero => simpa using hpos
  | succ t ih =>
    rw [greischarState_succ, sum_vecMul_greischarMatrix]
    have h0 := greischarState_nonneg hs.le hnn t 0
    have h1 := greischarState_nonneg hs.le hnn t 1
    have h2 := greischarState_nonneg hs.le hnn t 2
    have h3 := greischarState_nonneg hs.le hnn t 3
    have hsum_eq : ∑ i : Fin 4, greischarState s x₀ t i =
        greischarState s x₀ t 0 + greischarState s x₀ t 1 +
          greischarState s x₀ t 2 + greischarState s x₀ t 3 := by
      simp [Fin.sum_univ_four, add_assoc]
    have hle : min s 1 * (∑ i : Fin 4, greischarState s x₀ t i) ≤
        s * greischarState s x₀ t 3 + greischarState s x₀ t 0 +
          greischarState s x₀ t 1 + greischarState s x₀ t 2 := by
      rw [hsum_eq]; nlinarith [min_le_left s 1, min_le_right s 1]
    exact lt_of_lt_of_le (mul_pos (lt_min hs zero_lt_one) ih) hle

/-- Normalized stage proportion vector `π(t) = x(t) / N(t)` in the Greischar model. -/
def greischarProbVec (s : ℝ) (x₀ : Fin 4 → ℝ) (t : ℕ) : Fin 4 → ℝ :=
  fun i ↦ greischarState s x₀ t i / ∑ j : Fin 4, greischarState s x₀ t j

/-- Definitional unfolding of `greischarProbVec`. -/
theorem greischarProbVec_def (s : ℝ) (x₀ : Fin 4 → ℝ) (t : ℕ) :
    greischarProbVec s x₀ t =
      fun i ↦ greischarState s x₀ t i / ∑ j : Fin 4, greischarState s x₀ t j := by
  rfl

/-- Coordinate evaluation of `greischarProbVec`. -/
@[simp, grind =]
theorem greischarProbVec_apply (s : ℝ) (x₀ : Fin 4 → ℝ) (t : ℕ) (i : Fin 4) :
    greischarProbVec s x₀ t i =
      greischarState s x₀ t i / ∑ j : Fin 4, greischarState s x₀ t j := by
  rfl

/-- Coordinates of `greischarProbVec` are nonnegative when `0 ≤ s` and `0 ≤ x₀`. -/
theorem greischarProbVec_nonneg {s : ℝ} (hs : 0 ≤ s) {x₀ : Fin 4 → ℝ} (hnn : ∀ i, 0 ≤ x₀ i)
    (t : ℕ) (i : Fin 4) : 0 ≤ greischarProbVec s x₀ t i :=
  div_nonneg (greischarState_nonneg hs hnn t i)
    (Finset.sum_nonneg fun j _ ↦ greischarState_nonneg hs hnn t j)

/-- Coordinates of `greischarProbVec` sum to `1` when `0 < s` and `x₀` is nontrivial and
nonnegative. -/
theorem sum_greischarProbVec {s : ℝ} (hs : 0 < s) {x₀ : Fin 4 → ℝ} (hnn : ∀ i, 0 ≤ x₀ i)
    (hpos : 0 < ∑ i : Fin 4, x₀ i) (t : ℕ) :
    ∑ i : Fin 4, greischarProbVec s x₀ t i = 1 := by
  simp only [greischarProbVec_apply, ← Finset.sum_div]
  exact div_self (sum_greischarState_pos hs hnn hpos t).ne'

/-- The Greischar population distribution at time `t` as a `ProbabilityMeasure` on
`DiscreteCircleSet 4`. -/
def greischarMeasure (s : ℝ) (x₀ : Fin 4 → ℝ) (hs : 0 < s) (hnn : ∀ i, 0 ≤ x₀ i)
    (hpos : 0 < ∑ i : Fin 4, x₀ i) (t : ℕ) : ProbabilityMeasure (DiscreteCircleSet 4) :=
  measureOfProbVec (discreteCircleEquivFin 4).symm
    (greischarProbVec_nonneg hs.le hnn t) (sum_greischarProbVec hs hnn hpos t)

/-- Probability vector of `greischarMeasure` along `(discreteCircleEquivFin 4).symm`. -/
@[simp]
theorem probVecOfMeasure_greischarMeasure (s : ℝ) (x₀ : Fin 4 → ℝ) (hs : 0 < s)
    (hnn : ∀ i, 0 ≤ x₀ i) (hpos : 0 < ∑ i : Fin 4, x₀ i) (t : ℕ) :
    probVecOfMeasure (discreteCircleEquivFin 4).symm
        (greischarMeasure s x₀ hs hnn hpos t) =
      greischarProbVec s x₀ t :=
  probVecOfMeasure_measureOfProbVec _ _ _

/-- Cyclic step isometry `x ↦ x + 1 / p` on `DiscreteCircleSet p`. -/
def discreteCircleShift (p : ℕ) [NeZero p] : DiscreteCircleSet p ≃ᵢ DiscreteCircleSet p where
  toFun x := discreteCircleEquivFin p ((discreteCircleEquivFin p).symm x + 1)
  invFun x := discreteCircleEquivFin p ((discreteCircleEquivFin p).symm x - 1)
  left_inv x := by simp
  right_inv x := by simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    set i := (discreteCircleEquivFin p).symm x
    set j := (discreteCircleEquivFin p).symm y
    have hx : x = discreteCircleEquivFin p i :=
      ((discreteCircleEquivFin p).apply_symm_apply x).symm
    have hy : y = discreteCircleEquivFin p j :=
      ((discreteCircleEquivFin p).apply_symm_apply y).symm
    conv_rhs => rw [hx, hy]
    rw [dist_discreteCircleSet_fin_sub, dist_discreteCircleSet_fin_sub, add_sub_add_right_eq_sub]

/-- Forward evaluation of `discreteCircleShift`. -/
@[simp, grind =]
theorem discreteCircleShift_apply (p : ℕ) [NeZero p] (x : DiscreteCircleSet p) :
    discreteCircleShift p x =
      discreteCircleEquivFin p ((discreteCircleEquivFin p).symm x + 1) := by
  rfl

/-- Inverse evaluation of `discreteCircleShift`. -/
@[simp, grind =]
theorem discreteCircleShift_symm_apply (p : ℕ) [NeZero p] (x : DiscreteCircleSet p) :
    (discreteCircleShift p).symm x =
      discreteCircleEquivFin p ((discreteCircleEquivFin p).symm x - 1) := by
  rfl

/-- Applying `discreteCircleShift p` to `discreteCircleEquivFin p i` yields
`discreteCircleEquivFin p (i + 1)`. -/
theorem discreteCircleShift_equivFin (p : ℕ) [NeZero p] (i : Fin p) :
    discreteCircleShift p (discreteCircleEquivFin p i) = discreteCircleEquivFin p (i + 1) := by
  simp

private lemma coe_add_one_unitAddCircle_dyn (x : ℝ) :
    ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- On the ambient circle `UnitAddCircle`, `discreteCircleShift p` coincides with
`phaseShiftEquiv (1 / p)`. -/
theorem coe_discreteCircleShift (p : ℕ) [NeZero p] (x : DiscreteCircleSet p) :
    (discreteCircleShift p x : UnitAddCircle) =
      phaseShiftEquiv (1 / (p : ℝ)) (x : UnitAddCircle) := by
  set i := (discreteCircleEquivFin p).symm x
  have hx : (x : UnitAddCircle) = (discreteCircleEquivFin p i : UnitAddCircle) := by
    rw [(discreteCircleEquivFin p).apply_symm_apply x]
  rw [discreteCircleShift_apply, coe_discreteCircleEquivFin, hx, coe_discreteCircleEquivFin,
    phaseShiftEquiv_apply, ← AddCircle.coe_add]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with hwrap | hlt
  · have hzero : i + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one' p, Fin.val_zero]
      rcases lt_or_ge 1 p with hp1 | hp1
      · rw [Nat.mod_eq_of_lt hp1, ← Nat.succ_eq_add_one, hwrap, Nat.mod_self]
      · have : p = 1 := by have := NeZero.pos p; omega
        subst this; simp
    have hsum : ((i : ℕ) : ℝ) / p + 1 / p = 1 := by
      have hcast : ((i : ℕ) : ℝ) + 1 = p := by exact_mod_cast hwrap
      field_simp [hp]; linarith
    have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simp
    rw [hzero, Fin.val_zero, Nat.cast_zero, zero_div, hsum, h10]
  · have hsucc : ((i + 1 : Fin p) : ℕ) = (i : ℕ) + 1 := by
      rw [Fin.val_add, Fin.val_one' p]
      rcases lt_or_ge 1 p with hp1 | hp1
      · rw [Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hlt]
      · omega
    rw [hsucc, Nat.cast_add, Nat.cast_one, add_div]

private lemma measureOfProbVec_eq_of_vec_eq {M : Type*} {p : ℕ} [MeasurableSpace M]
    (e : M ≃ Fin p) {v w : Fin p → ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : ∑ i, v i = 1)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hvw : v = w) :
    measureOfProbVec e hv_nn hv_sum = measureOfProbVec e hw_nn hw_sum := by
  subst hvw; rfl

/-- When `s = 1`, `greischarMeasure` advances by pushing forward along `discreteCircleShift 4`. -/
theorem map_discreteCircleShift_greischarMeasure_one (x₀ : Fin 4 → ℝ) (hnn : ∀ i, 0 ≤ x₀ i)
    (hpos : 0 < ∑ i : Fin 4, x₀ i) (t : ℕ) :
    (greischarMeasure 1 x₀ zero_lt_one hnn hpos t : Measure (DiscreteCircleSet 4)).map
        (discreteCircleShift 4) =
      (greischarMeasure 1 x₀ zero_lt_one hnn hpos (t + 1) : Measure (DiscreteCircleSet 4)) := by
  have : Countable (DiscreteCircleSet 4) := (discreteCircleEquivFin 4).symm.injective.countable
  refine Measure.ext_of_singleton fun y ↦ ?_
  let j := (discreteCircleEquivFin 4).symm y
  have hy : y = discreteCircleEquivFin 4 j := ((discreteCircleEquivFin 4).apply_symm_apply y).symm
  rw [hy,
    Measure.map_apply (discreteCircleShift 4).continuous.measurable (measurableSet_singleton _)]
  have hpre :
      (discreteCircleShift 4) ⁻¹' {discreteCircleEquivFin 4 j} =
        {discreteCircleEquivFin 4 (j - 1)} := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ by
        have h1 : (discreteCircleEquivFin 4).symm z + 1 = j :=
          (discreteCircleEquivFin 4).injective hz
        rw [← eq_sub_of_add_eq h1, (discreteCircleEquivFin 4).apply_symm_apply],
      fun hz ↦ by rw [hz, discreteCircleShift_equivFin, sub_add_cancel]⟩
  rw [hpre]
  simp only [greischarMeasure, coe_measureOfProbVec]
  change (measureOfVec (discreteCircleEquivFin 4).symm (greischarProbVec 1 x₀ t))
      {((discreteCircleEquivFin 4).symm).symm (j - 1)} =
    (measureOfVec (discreteCircleEquivFin 4).symm (greischarProbVec 1 x₀ (t + 1)))
      {((discreteCircleEquivFin 4).symm).symm j}
  rw [measureOfVec_singleton, measureOfVec_singleton]
  congr 1
  simp only [greischarProbVec_apply, greischarState_one_succ]
  congr 1
  exact (Fintype.sum_equiv (Equiv.subRight (1 : Fin 4)) _ (fun x ↦ greischarState 1 x₀ t x)
    fun _ ↦ rfl).symm

/-- **Section 6.2.2 (`s = 1` constant synchrony)**: without replication (`s = 1`), population
synchrony of the 4-stage Greischar model is constant for all `t : ℕ`. -/
theorem populationSynchrony_greischarMeasure_one (x₀ : Fin 4 → ℝ) (hnn : ∀ i, 0 ≤ x₀ i)
    (hpos : 0 < ∑ i : Fin 4, x₀ i) (t : ℕ) :
    populationSynchrony (greischarMeasure 1 x₀ zero_lt_one hnn hpos t :
        Measure (DiscreteCircleSet 4)) =
      populationSynchrony (greischarMeasure 1 x₀ zero_lt_one hnn hpos 0 :
        Measure (DiscreteCircleSet 4)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← map_discreteCircleShift_greischarMeasure_one x₀ hnn hpos t,
      populationSynchrony_map_isometryEquiv (discreteCircleShift 4), ih]

/-- For `s > 0`, `greischarProbVec s x₀` is periodic with period `4`. -/
theorem greischarProbVec_add_four {s : ℝ} (hs : 0 < s) (x₀ : Fin 4 → ℝ) (t : ℕ) :
    greischarProbVec s x₀ (t + 4) = greischarProbVec s x₀ t := by
  ext i
  simp only [greischarProbVec_apply, greischarState_add_four, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hs.ne'

/-- **Section 6.2.2 (Periodicity of normalized distribution)**: for `s > 0`, `greischarMeasure` is
periodic with period `4`. -/
theorem greischarMeasure_add_four {s : ℝ} (hs : 0 < s) (x₀ : Fin 4 → ℝ) (hnn : ∀ i, 0 ≤ x₀ i)
    (hpos : 0 < ∑ i : Fin 4, x₀ i) (t : ℕ) :
    greischarMeasure s x₀ hs hnn hpos (t + 4) = greischarMeasure s x₀ hs hnn hpos t :=
  measureOfProbVec_eq_of_vec_eq (discreteCircleEquivFin 4).symm _ _ _ _
    (greischarProbVec_add_four hs x₀ t)

/-- **Section 6.2.2 (Periodicity of population synchrony)**: for `s > 0`, the population synchrony
of `greischarMeasure` is periodic with period `4`. -/
theorem populationSynchrony_greischarMeasure_add_four {s : ℝ} (hs : 0 < s) (x₀ : Fin 4 → ℝ)
    (hnn : ∀ i, 0 ≤ x₀ i) (hpos : 0 < ∑ i : Fin 4, x₀ i) (t : ℕ) :
    populationSynchrony (greischarMeasure s x₀ hs hnn hpos (t + 4) :
        Measure (DiscreteCircleSet 4)) =
      populationSynchrony (greischarMeasure s x₀ hs hnn hpos t :
        Measure (DiscreteCircleSet 4)) := by
  rw [greischarMeasure_add_four hs x₀ hnn hpos t]

/-- Exact squared normalization constant of `DiscreteCircleSet 4`: `ν^2 = 3 / 32`. -/
theorem syncNormConst_discreteCircleSet_four_sq :
    syncNormConst (DiscreteCircleSet 4) ^ 2 = 3 / 32 := by
  have h := syncNormConst_discreteCircleSet_sq_even (k := 2) (by norm_num)
  norm_num at h; exact h

/-- Exact normalization constant of `DiscreteCircleSet 4`: `ν = √(3 / 32)`. -/
theorem syncNormConst_discreteCircleSet_four :
    syncNormConst (DiscreteCircleSet 4) = Real.sqrt (3 / 32) := by
  have h := congrArg Real.sqrt syncNormConst_discreteCircleSet_four_sq
  rwa [Real.sqrt_sq syncNormConst_nonneg] at h

/-- Starting from the uniform vector `fun _ ↦ 1`, `greischarMeasure` at `t = 0` equals
`discreteCircleUniform 4`. -/
theorem greischarMeasure_uniform_zero {s : ℝ} (hs : 0 < s) :
    greischarMeasure s (fun _ ↦ (1 : ℝ)) hs (fun _ ↦ zero_le_one)
        (by norm_num [Fin.sum_univ_four]) 0 =
      discreteCircleUniform 4 := by
  apply (probabilityMeasureEquivProbVec (discreteCircleEquivFin 4).symm).injective
  ext i
  simp only [probabilityMeasureEquivProbVec_apply, probVecOfMeasure_greischarMeasure,
    probVecOfMeasure_discreteCircleUniform, greischarProbVec_apply, greischarState_zero]
  norm_num [Fin.sum_univ_four]

/-- **Section 6.2.2 (Initially uniform population)**: starting from `x₀ = [1, 1, 1, 1]`, the
initial population synchrony is `0`. -/
theorem populationSynchrony_greischarMeasure_uniform_zero {s : ℝ} (hs : 0 < s) :
    populationSynchrony (greischarMeasure s (fun _ ↦ (1 : ℝ)) hs (fun _ ↦ zero_le_one)
        (by norm_num [Fin.sum_univ_four]) 0 : Measure (DiscreteCircleSet 4)) = 0 := by
  rw [greischarMeasure_uniform_zero hs]
  have hvar : frechetVariance (discreteCircleUniform 4 : Measure (DiscreteCircleSet 4)) =
      3 / 32 := by
    rw [frechetVariance_discreteCircleUniform 4]; norm_num [Finset.sum_range_succ]
  rw [populationSynchrony_eq_one_sub, hvar, syncNormConst_discreteCircleSet_four,
    div_self (Real.sqrt_pos.2 (by norm_num)).ne', sub_self]

/-- At `t = 1` starting from `x₀ = [1, 1, 1, 1]`, `greischarProbVec` equals
`[s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)]`. -/
theorem greischarProbVec_uniform_one (s : ℝ) :
    greischarProbVec s (fun _ ↦ (1 : ℝ)) 1 =
      ![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] := by
  ext i
  have hstate : ∀ j : Fin 4, greischarState s (fun _ ↦ (1 : ℝ)) 1 j = ![s, 1, 1, 1] j := by
    intro j; rw [greischarState_succ_apply]; fin_cases j <;> simp
  simp only [greischarProbVec_apply, hstate, Fin.sum_univ_four]
  fin_cases i <;> simp <;> ring

private lemma sqDistMatrixFin_discreteCircleFour_mulVec (v : Fin 4 → ℝ) :
    sqDistMatrixFin (DiscreteCircleSet 4) (discreteCircleEquivFin 4).symm *ᵥ v =
      ![(v 1 + 4 * v 2 + v 3) / 16, (v 0 + v 2 + 4 * v 3) / 16,
        (4 * v 0 + v 1 + v 3) / 16, (v 0 + 4 * v 1 + v 2) / 16] := by
  ext i
  rw [sqDistMatrixFin_mulVec_apply, Equiv.symm_symm, Fin.sum_univ_four]
  have hentry : ∀ a b : Fin 4,
      dist (discreteCircleEquivFin 4 a) (discreteCircleEquivFin 4 b) ^ 2 =
        ![![0, 1 / 16, 1 / 4, 1 / 16], ![1 / 16, 0, 1 / 16, 1 / 4],
          ![1 / 4, 1 / 16, 0, 1 / 16], ![1 / 16, 1 / 4, 1 / 16, 0]] a b := by
    intro a b; rw [dist_discreteCircleSet_fin]; fin_cases a <;> fin_cases b <;> norm_num
  fin_cases i <;> simp only [hentry] <;> norm_num <;> ring

/-- Explicit Fréchet variance at `t = 1` for `s ≥ 1` starting from `x₀ = [1, 1, 1, 1]`:
`Var(π(1)) = 3 / (8 * (s + 3))`. -/
theorem frechetVariance_greischarMeasure_uniform_one {s : ℝ} (hs1 : 1 ≤ s) :
    frechetVariance (greischarMeasure s (fun _ ↦ (1 : ℝ)) (by linarith) (fun _ ↦ zero_le_one)
        (by norm_num [Fin.sum_univ_four]) 1 : Measure (DiscreteCircleSet 4)) =
      3 / (8 * (s + 3)) := by
  rw [greischarMeasure, frechetVariance_measureOfProbVec, greischarProbVec_uniform_one,
    sqDistMatrixFin_discreteCircleFour_mulVec]
  have hs3 : 0 < s + 3 := by linarith
  have hv :
      ![(![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 1 +
            4 * ![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 2 +
            ![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 3) / 16,
          (![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 0 +
            ![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 2 +
            4 * ![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 3) / 16,
          (4 * ![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 0 +
            ![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 1 +
            ![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 3) / 16,
          (![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 0 +
            4 * ![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 1 +
            ![s / (s + 3), 1 / (s + 3), 1 / (s + 3), 1 / (s + 3)] 2) / 16] =
      ![3 / (8 * (s + 3)), (s + 5) / (16 * (s + 3)),
        (4 * s + 2) / (16 * (s + 3)), (s + 5) / (16 * (s + 3))] := by
    ext k; fin_cases k <;> dsimp <;> field_simp [hs3.ne'] <;> ring
  rw [hv]
  refine le_antisymm (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 0) (le_ciInf fun k ↦ ?_)
  fin_cases k <;> dsimp
  · exact le_rfl
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- **Section 6.2.2 (Closed-form synchrony after replication)**: starting from
`x₀ = [1, 1, 1, 1]` with `s ≥ 1`, at `t = 1` the population synchrony is
`1 - 2 / Real.sqrt (s + 3)`. -/
theorem populationSynchrony_greischarMeasure_uniform_one {s : ℝ} (hs1 : 1 ≤ s) :
    populationSynchrony (greischarMeasure s (fun _ ↦ (1 : ℝ)) (by linarith) (fun _ ↦ zero_le_one)
        (by norm_num [Fin.sum_univ_four]) 1 : Measure (DiscreteCircleSet 4)) =
      1 - 2 / Real.sqrt (s + 3) := by
  have hs3 : 0 < s + 3 := by linarith
  have hsqrt : Real.sqrt (3 / (8 * (s + 3))) / Real.sqrt (3 / 32) = 2 / Real.sqrt (s + 3) := by
    rw [← Real.sqrt_div (by positivity)]
    have hdiv : (3 / (8 * (s + 3))) / (3 / 32) = 2 ^ 2 / (s + 3) := by
      field_simp [hs3.ne']; norm_num
    rw [hdiv, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [populationSynchrony_eq_one_sub, frechetVariance_greischarMeasure_uniform_one hs1,
    syncNormConst_discreteCircleSet_four, hsqrt]

/-- **Section 6.2.2 (Replication induces positive synchrony)**: for `s > 1`, an initially uniform
population reaches strictly positive synchrony at `t = 1`. -/
theorem populationSynchrony_greischarMeasure_uniform_one_pos {s : ℝ} (hs1 : 1 < s) :
    0 < populationSynchrony (greischarMeasure s (fun _ ↦ (1 : ℝ)) (by linarith)
        (fun _ ↦ zero_le_one) (by norm_num [Fin.sum_univ_four]) 1 :
        Measure (DiscreteCircleSet 4)) := by
  rw [populationSynchrony_greischarMeasure_uniform_one hs1.le]
  have hsqrt : 2 < Real.sqrt (s + 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  linarith [(div_lt_one (by linarith)).2 hsqrt]

/-- **Section 6.2.2 (Asymptotic concentration)**: as `s → ∞`, the stage-0 fraction `s / (s + 3)`
at `t = 1` tends to `1`. -/
theorem tendsto_greischarProbVec_uniform_one_zero :
    Tendsto (fun s : ℝ ↦ greischarProbVec s (fun _ ↦ (1 : ℝ)) 1 0) atTop (𝓝 1) := by
  have heq : (fun s : ℝ ↦ greischarProbVec s (fun _ ↦ (1 : ℝ)) 1 0) =
      fun s : ℝ ↦ s / (s + 3) := by
    ext s; rw [greischarProbVec_uniform_one]; simp
  rw [heq]
  have hev : (fun s : ℝ ↦ s / (s + 3)) =ᶠ[atTop] fun s : ℝ ↦ 1 - 3 / (s + 3) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    field_simp [(by linarith : s + 3 ≠ 0)]; ring
  rw [tendsto_congr' hev]
  have hdiv : Tendsto (fun s : ℝ ↦ 3 / (s + 3)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv

/-- **Section 6.2.2 (Asymptotic full synchrony)**: as `s → ∞`, the population synchrony at `t = 1`
starting from the uniform distribution tends to `1`. -/
theorem tendsto_populationSynchrony_greischarMeasure_uniform_one :
    Tendsto (fun s : Set.Ioi (0 : ℝ) ↦
        populationSynchrony (greischarMeasure s.1 (fun _ ↦ (1 : ℝ)) s.2 (fun _ ↦ zero_le_one)
          (by norm_num [Fin.sum_univ_four]) 1 : Measure (DiscreteCircleSet 4)))
      atTop (𝓝 1) := by
  have hev :
      (fun s : Set.Ioi (0 : ℝ) ↦
          populationSynchrony (greischarMeasure s.1 (fun _ ↦ (1 : ℝ)) s.2 (fun _ ↦ zero_le_one)
            (by norm_num [Fin.sum_univ_four]) 1 : Measure (DiscreteCircleSet 4))) =ᶠ[atTop]
        fun s : Set.Ioi (0 : ℝ) ↦ 1 - 2 / Real.sqrt (s.1 + 3) := by
    filter_upwards [eventually_ge_atTop (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))] with s hs
    exact populationSynchrony_greischarMeasure_uniform_one hs
  rw [tendsto_congr' hev]
  have hsub : Tendsto (fun s : Set.Ioi (0 : ℝ) ↦ s.1) atTop atTop :=
    tendsto_atTop.2 fun b ↦
      (eventually_ge_atTop
        ⟨max b 1, Set.mem_Ioi.2 (lt_of_lt_of_le zero_lt_one (le_max_right b 1))⟩
      ).mono fun s hs ↦ le_trans (le_max_left b 1) hs
  have hsqrt : Tendsto (fun s : Set.Ioi (0 : ℝ) ↦ Real.sqrt (s.1 + 3)) atTop atTop := by
    rw [tendsto_atTop]; intro B
    refine (hsub.eventually_ge_atTop (max B 0 ^ 2)).mono fun s hs ↦ ?_
    have h2 : max B 0 ≤ Real.sqrt (s.1 + 3) := by
      rw [← Real.sqrt_sq (le_max_right B 0)]
      exact Real.sqrt_le_sqrt (le_trans hs (by linarith))
    exact le_trans (le_max_left B 0) h2
  have hdiv : Tendsto (fun s : Set.Ioi (0 : ℝ) ↦ 2 / Real.sqrt (s.1 + 3)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hsqrt
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv

end GreischarModel

section BoundaryEffects

private def unitArcBaseMeasure : Measure ℝ :=
  (8 : ℝ≥0∞) • volume.restrict (Set.Ico (0 : ℝ) (1 / 8))

private lemma unitArcBaseMeasure_eq_Icc :
    unitArcBaseMeasure = (8 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 8)) := by
  rw [unitArcBaseMeasure, Measure.restrict_congr_set Ico_ae_eq_Icc]

private lemma isProbabilityMeasure_unitArcBaseMeasure :
    IsProbabilityMeasure unitArcBaseMeasure := by
  refine ⟨?_⟩
  rw [unitArcBaseMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ico, sub_zero, smul_eq_mul,
    show (8 : ℝ≥0∞) * ENNReal.ofReal (1 / 8) =
      ENNReal.ofReal 8 * ENNReal.ofReal (1 / 8) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma measurable_shiftCircleMap (t : ℝ) :
    Measurable (fun x : ℝ ↦ ((t + x : ℝ) : UnitAddCircle)) := by
  have hc : Continuous (fun x : ℝ ↦ ((t + x : ℝ) : UnitAddCircle)) :=
    continuous_quotient_mk'.comp (continuous_const.add continuous_id)
  exact hc.measurable

/-- Uniform probability measure on the arc `[t, t + 1 / 8]` modulo `1` on `UnitAddCircle`
(Section 6.2.3). -/
def arcUniformMeasure (t : ℝ) : ProbabilityMeasure UnitAddCircle :=
  ⟨unitArcBaseMeasure.map (fun x : ℝ ↦ ((t + x : ℝ) : UnitAddCircle)),
    ⟨by
      have : IsProbabilityMeasure unitArcBaseMeasure := isProbabilityMeasure_unitArcBaseMeasure
      rw [Measure.map_apply (measurable_shiftCircleMap t) MeasurableSet.univ]; simp⟩⟩

/-- Definitional unfolding of `arcUniformMeasure`. -/
theorem arcUniformMeasure_def (t : ℝ) :
    (arcUniformMeasure t : Measure UnitAddCircle) =
      ((8 : ℝ≥0∞) • volume.restrict (Set.Ico (0 : ℝ) (1 / 8))).map
        (fun x : ℝ ↦ ((t + x : ℝ) : UnitAddCircle)) := by
  rfl

/-- `arcUniformMeasure t` equals the pushforward of `arcUniformMeasure 0` along
`phaseShiftEquiv t`. -/
theorem arcUniformMeasure_eq_map_phaseShift (t : ℝ) :
    (arcUniformMeasure t : Measure UnitAddCircle) =
      (arcUniformMeasure 0 : Measure UnitAddCircle).map (phaseShiftEquiv t) := by
  change unitArcBaseMeasure.map _ = (unitArcBaseMeasure.map _).map _
  rw [Measure.map_map (measurable_phaseShiftEquiv t) (measurable_shiftCircleMap 0)]
  congr 1; ext x; simp [phaseShiftEquiv_apply, add_comm]

/-- Shifting time by `θ` pushes `arcUniformMeasure t` forward along `phaseShiftEquiv θ`. -/
theorem arcUniformMeasure_add (t θ : ℝ) :
    (arcUniformMeasure (t + θ) : Measure UnitAddCircle) =
      (arcUniformMeasure t : Measure UnitAddCircle).map (phaseShiftEquiv θ) := by
  rw [arcUniformMeasure_eq_map_phaseShift (t + θ), arcUniformMeasure_eq_map_phaseShift t,
    Measure.map_map (measurable_phaseShiftEquiv θ) (measurable_phaseShiftEquiv t)]
  congr 1; ext x; exact phaseShiftEquiv_add t θ x

/-- `arcUniformMeasure` is periodic with period `1`. -/
@[simp]
theorem arcUniformMeasure_add_one (t : ℝ) :
    arcUniformMeasure (t + 1) = arcUniformMeasure t := by
  refine Subtype.ext ?_
  change (arcUniformMeasure (t + 1) : Measure UnitAddCircle) =
    (arcUniformMeasure t : Measure UnitAddCircle)
  rw [arcUniformMeasure_def, arcUniformMeasure_def]
  congr 1; ext x; rw [show t + 1 + x = (t + x) + 1 by ring, coe_add_one_unitAddCircle_dyn]

/-- `arcUniformMeasure` depends only on `Int.fract t`. -/
theorem arcUniformMeasure_fract (t : ℝ) :
    arcUniformMeasure (Int.fract t) = arcUniformMeasure t := by
  refine Subtype.ext ?_
  change (arcUniformMeasure (Int.fract t) : Measure UnitAddCircle) =
    (arcUniformMeasure t : Measure UnitAddCircle)
  rw [arcUniformMeasure_def, arcUniformMeasure_def]
  congr 1; ext x
  have h1 : t + x = (Int.fract t + x) + ((⌊t⌋ : ℤ) : ℝ) := by rw [Int.fract]; ring
  conv_rhs => rw [h1, AddCircle.coe_add, coe_intCast_unitAddCircle, add_zero]

private lemma integral_arcUniformMeasure_zero (f : UnitAddCircle → ℝ) (hf : Continuous f) :
    ∫ y : UnitAddCircle, f y ∂(arcUniformMeasure 0 : Measure UnitAddCircle) =
      8 * ∫ x in (0 : ℝ)..(1 / 8), f (x : UnitAddCircle) := by
  have : IsProbabilityMeasure unitArcBaseMeasure := isProbabilityMeasure_unitArcBaseMeasure
  change ∫ y : UnitAddCircle, f y ∂(unitArcBaseMeasure.map _) = _
  rw [integral_map (f := f) (measurable_shiftCircleMap 0).aemeasurable hf.aestronglyMeasurable]
  simp only [zero_add]
  rw [unitArcBaseMeasure_eq_Icc, integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul,
    intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

private lemma eight_mul_intervalIntegral_sub_sq (c : ℝ) :
    8 * ∫ x in (0 : ℝ)..(1 / 8), (x - c) ^ 2 = (c - 1 / 16) ^ 2 + 1 / 768 := by
  rw [intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ y ^ 2) c, integral_pow]; ring

/-- Fréchet variance of `arcUniformMeasure 0` on `[0, 1/8]` is `1 / 768`. -/
theorem frechetVariance_arcUniformMeasure_zero :
    frechetVariance (arcUniformMeasure 0 : Measure UnitAddCircle) = 1 / 768 := by
  let μ := (arcUniformMeasure 0 : Measure UnitAddCircle)
  refine le_antisymm ?_ ?_
  · have hle := frechetVariance_le_integral μ ((1 / 16 : ℝ) : UnitAddCircle)
    have hint : ∫ y : UnitAddCircle, dist y ((1 / 16 : ℝ) : UnitAddCircle) ^ 2 ∂μ = 1 / 768 := by
      change ∫ y : UnitAddCircle, dist y ((1 / 16 : ℝ) : UnitAddCircle) ^ 2 ∂
          (arcUniformMeasure 0 : Measure UnitAddCircle) = 1 / 768
      rw [integral_arcUniformMeasure_zero (fun y ↦ dist y ((1 / 16 : ℝ) : UnitAddCircle) ^ 2)
        ((continuous_id.dist continuous_const).pow 2)]
      have hcongr :
          ∫ x in (0 : ℝ)..(1 / 8), dist (x : UnitAddCircle) ((1 / 16 : ℝ) : UnitAddCircle) ^ 2 =
            ∫ x in (0 : ℝ)..(1 / 8), (x - 1 / 16) ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have habs : |x - 1 / 16| ≤ 1 - |x - 1 / 16| := by
          have : |x - 1 / 16| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
          linarith
        rw [dist_unitAddCircle_coe_Icc ⟨hx.1, hx.2.trans (by norm_num)⟩
            ⟨by norm_num, by norm_num⟩, min_eq_left habs, sq_abs]
      rw [hcongr, eight_mul_intervalIntegral_sub_sq]; norm_num
    exact hle.trans_eq hint
  · rw [frechetVariance_def]
    refine le_ciInf fun α ↦ ?_
    let c : ℝ := ((AddCircle.equivIco (1 : ℝ) (0 : ℝ) α : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)
    have hc_mem : c ∈ Set.Ico (0 : ℝ) 1 := by
      simpa using (AddCircle.equivIco (1 : ℝ) (0 : ℝ) α).2
    have hc_coe : (c : UnitAddCircle) = α := AddCircle.coe_equivIco
    rw [← hc_coe]
    change 1 / 768 ≤ ∫ y : UnitAddCircle, dist y (c : UnitAddCircle) ^ 2 ∂
      (arcUniformMeasure 0 : Measure UnitAddCircle)
    rw [integral_arcUniformMeasure_zero (fun y ↦ dist y (c : UnitAddCircle) ^ 2)
      ((continuous_id.dist continuous_const).pow 2)]
    rcases le_or_gt c (1 / 2) with hc_le | hc_gt
    · have hcongr : ∫ x in (0 : ℝ)..(1 / 8), dist (x : UnitAddCircle) (c : UnitAddCircle) ^ 2 =
          ∫ x in (0 : ℝ)..(1 / 8), (x - c) ^ 2 := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have habs : |x - c| ≤ 1 - |x - c| := by
          have : |x - c| ≤ 1 / 2 :=
            abs_le.2 ⟨by linarith [hx.1, hc_le], by linarith [hx.2, hc_mem.1]⟩
          linarith
        rw [dist_unitAddCircle_coe_Icc ⟨hx.1, hx.2.trans (by norm_num)⟩
            (Ico_subset_Icc_self hc_mem), min_eq_left habs, sq_abs]
      rw [hcongr, eight_mul_intervalIntegral_sub_sq]
      linarith [sq_nonneg (c - 1 / 16)]
    · rcases le_or_gt (5 / 8) c with hc_ge | hc_lt
      · have hcongr : ∫ x in (0 : ℝ)..(1 / 8), dist (x : UnitAddCircle) (c : UnitAddCircle) ^ 2 =
            ∫ x in (0 : ℝ)..(1 / 8), (x - (c - 1)) ^ 2 := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le (by norm_num)] at hx
          have hsub : 1 - |x - c| ≤ |x - c| := by
            rw [abs_of_nonpos (by linarith [hx.2, hc_ge])]; linarith [hx.2, hc_ge]
          have heq : 1 - |x - c| = x - (c - 1) := by
            rw [abs_of_nonpos (by linarith [hx.2, hc_ge])]; ring
          rw [dist_unitAddCircle_coe_Icc ⟨hx.1, hx.2.trans (by norm_num)⟩
            (Ico_subset_Icc_self hc_mem), min_eq_right hsub, heq]
        rw [hcongr, eight_mul_intervalIntegral_sub_sq]
        linarith [sq_nonneg (c - 1 - 1 / 16)]
      · have hlb : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 8),
            (3 / 8 : ℝ) ^ 2 ≤ dist (x : UnitAddCircle) (c : UnitAddCircle) ^ 2 := fun x hx ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hx
          have hdist_ge : 3 / 8 ≤ dist (x : UnitAddCircle) (c : UnitAddCircle) := by
            rw [dist_unitAddCircle_coe_Icc ⟨hx.1, hx.2.trans (by norm_num)⟩
              (Ico_subset_Icc_self hc_mem), le_min_iff, abs_of_nonpos (by linarith [hx.2, hc_gt])]
            exact ⟨by linarith [hx.2, hc_gt], by linarith [hx.1, hc_lt]⟩
          exact pow_le_pow_left₀ (by norm_num) hdist_ge 2
        have hcont : Continuous (fun x : ℝ ↦ dist (x : UnitAddCircle) (c : UnitAddCircle) ^ 2) :=
          ((continuous_id.dist continuous_const).pow 2).comp continuous_quotient_mk'
        have hint_le := intervalIntegral.integral_mono_on (by norm_num)
          (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable _ _) hlb
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hint_le
        rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hint_le
        norm_num at hint_le
        linarith

/-- **Section 6.2.3**: for every `t : ℝ`, `arcUniformMeasure t` has
constant Fréchet variance `1 / 768`. -/
theorem frechetVariance_arcUniformMeasure (t : ℝ) :
    frechetVariance (arcUniformMeasure t : Measure UnitAddCircle) = 1 / 768 := by
  rw [arcUniformMeasure_eq_map_phaseShift t, frechetVariance_map_isometryEquiv]
  exact frechetVariance_arcUniformMeasure_zero

/-- **Section 6.2.3 (`\label{ssec:boundary}`, correcting source typo `95 / 96`)**: for every
`t : ℝ`, `arcUniformMeasure t` has constant population synchrony `7 / 8`. -/
theorem populationSynchrony_arcUniformMeasure (t : ℝ) :
    populationSynchrony (arcUniformMeasure t : Measure UnitAddCircle) = 7 / 8 := by
  have hsqrt : Real.sqrt (1 / 768 : ℝ) = Real.sqrt 3 / 48 := by
    have hsq : (Real.sqrt 3 / 48 : ℝ) ^ 2 = 1 / 768 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linarith [show (Real.sqrt 3 / 48 : ℝ) ^ 2 = Real.sqrt 3 ^ 2 / 2304 by ring]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [populationSynchrony_eq_one_sub, frechetVariance_arcUniformMeasure,
    syncNormConst_unitAddCircle, hsqrt]
  field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne']
  norm_num

/-- 4-state discretization map `UnitAddCircle → DiscreteCircleSet 4` partitioning `[0, 1)` into
the four equal arcs `[i / 4, (i + 1) / 4)` for `i = 0, 1, 2, 3`. -/
def discretizeFour (x : UnitAddCircle) : DiscreteCircleSet 4 :=
  discreteCircleEquivFin 4
    ⟨Nat.floor (4 * ((AddCircle.measurableEquivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)),
      by
        have hx : ((AddCircle.measurableEquivIco (1 : ℝ) 0 x :
            Set.Ico (0 : ℝ) (0 + 1)) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
          simpa using (AddCircle.measurableEquivIco (1 : ℝ) 0 x).2
        have h4 : 4 * ((AddCircle.measurableEquivIco (1 : ℝ) 0 x :
            Set.Ico (0 : ℝ) (0 + 1)) : ℝ) < ((4 : ℕ) : ℝ) := by norm_num; linarith [hx.2]
        exact (Nat.floor_lt (by linarith [hx.1])).2 h4⟩

/-- Definitional unfolding of `discretizeFour`. -/
theorem discretizeFour_def :
    discretizeFour = fun x : UnitAddCircle ↦
      discreteCircleEquivFin 4
        ⟨Nat.floor
            (4 * ((AddCircle.measurableEquivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)),
          by
            have hx : ((AddCircle.measurableEquivIco (1 : ℝ) 0 x :
                Set.Ico (0 : ℝ) (0 + 1)) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
              simpa using (AddCircle.measurableEquivIco (1 : ℝ) 0 x).2
            have h4 : 4 * ((AddCircle.measurableEquivIco (1 : ℝ) 0 x :
                Set.Ico (0 : ℝ) (0 + 1)) : ℝ) < ((4 : ℕ) : ℝ) := by norm_num; linarith [hx.2]
            exact (Nat.floor_lt (by linarith [hx.1])).2 h4⟩ := by
  rfl

/-- `discretizeFour` is Borel measurable. -/
theorem measurable_discretizeFour : Measurable discretizeFour := by
  have h1 : Measurable
      (fun n : ℕ ↦ discreteCircleEquivFin 4 ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩) :=
    measurable_from_top
  have h2 : Measurable (fun t : ℝ ↦ Nat.floor (4 * t)) :=
    (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
      (continuous_const.mul continuous_id).measurable
  have h3 : Measurable (fun x : UnitAddCircle ↦
      ((AddCircle.measurableEquivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  have hcomp : discretizeFour =
      (fun n : ℕ ↦ discreteCircleEquivFin 4 ⟨n % 4, Nat.mod_lt _ (by norm_num)⟩) ∘
        (fun t : ℝ ↦ Nat.floor (4 * t)) ∘
          (fun x : UnitAddCircle ↦
            ((AddCircle.measurableEquivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)) := by
    ext x
    simp only [Function.comp_apply, discretizeFour]
    have hx : ((AddCircle.measurableEquivIco (1 : ℝ) 0 x :
        Set.Ico (0 : ℝ) (0 + 1)) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
      simpa using (AddCircle.measurableEquivIco (1 : ℝ) 0 x).2
    have h4 : 4 * ((AddCircle.measurableEquivIco (1 : ℝ) 0 x :
        Set.Ico (0 : ℝ) (0 + 1)) : ℝ) < ((4 : ℕ) : ℝ) := by norm_num; linarith [hx.2]
    have hlt : Nat.floor (4 * ((AddCircle.measurableEquivIco (1 : ℝ) 0 x :
        Set.Ico (0 : ℝ) (0 + 1)) : ℝ)) < 4 := (Nat.floor_lt (by linarith [hx.1])).2 h4
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt hlt).symm
  rw [hcomp]
  exact h1.comp (h2.comp h3)

private lemma equivIco_unitAddCircle_coe {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ((AddCircle.measurableEquivIco (1 : ℝ) 0 (x : UnitAddCircle) :
      Set.Ico (0 : ℝ) (0 + 1)) : ℝ) = x := by
  have hx' : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hx
  have hcoe :
      (((AddCircle.equivIco (1 : ℝ) (0 : ℝ) (x : UnitAddCircle) :
        Set.Ico (0 : ℝ) (0 + 1)) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
    AddCircle.coe_equivIco
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (AddCircle.equivIco (1 : ℝ) (0 : ℝ) _).2 hx').1 hcoe

/-- On `[i / 4, (i + 1) / 4)`, `discretizeFour` evaluates to `discreteCircleEquivFin 4 i`. -/
theorem discretizeFour_coe_of_mem_Ico (i : Fin 4) {x : ℝ}
    (hx1 : (i : ℝ) / 4 ≤ x) (hx2 : x < ((i : ℕ) + 1 : ℝ) / 4) :
    discretizeFour (x : UnitAddCircle) = discreteCircleEquivFin 4 i := by
  have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := by
    have hi0 : (0 : ℝ) ≤ (i : ℝ) / 4 := by positivity
    have hi1 : ((i : ℕ) + 1 : ℝ) / 4 ≤ 1 := by
      have : ((i : ℕ) + 1 : ℝ) ≤ 4 := by exact_mod_cast i.isLt
      linarith
    exact ⟨hi0.trans hx1, hx2.trans_le hi1⟩
  simp only [discretizeFour, equivIco_unitAddCircle_coe hx_mem]
  congr 1; apply Fin.ext
  exact (Nat.floor_eq_iff (by linarith [hx_mem.1])).2
    ⟨by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) ≤ 4 * x), by linarith⟩

/-- For any `x : ℝ`, if `Int.fract x ∈ [i / 4, (i + 1) / 4)`, then
`discretizeFour (x : UnitAddCircle) = discreteCircleEquivFin 4 i`. -/
theorem discretizeFour_coe_of_fract_mem_Ico (i : Fin 4) {x : ℝ}
    (hx1 : (i : ℝ) / 4 ≤ Int.fract x) (hx2 : Int.fract x < ((i : ℕ) + 1 : ℝ) / 4) :
    discretizeFour (x : UnitAddCircle) = discreteCircleEquivFin 4 i := by
  have hcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    have h1 : Int.fract x + ((⌊x⌋ : ℤ) : ℝ) = x := Int.fract_add_floor x
    conv_lhs => rw [← h1]
    rw [AddCircle.coe_add, coe_intCast_unitAddCircle, add_zero]
  rw [hcoe]
  exact discretizeFour_coe_of_mem_Ico i hx1 hx2

/-- Equivariance of `discretizeFour` under `1 / 4`-rotation on `UnitAddCircle`. -/
theorem discretizeFour_phaseShift_quarter (x : UnitAddCircle) :
    discretizeFour (phaseShiftEquiv (1 / 4) x) = discreteCircleShift 4 (discretizeFour x) := by
  let r : ℝ := ((AddCircle.measurableEquivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)
  have hr : r ∈ Set.Ico (0 : ℝ) 1 := by
    simpa using (AddCircle.measurableEquivIco (1 : ℝ) 0 x).2
  have hrx : (r : UnitAddCircle) = x := AddCircle.coe_equivIco
  have h4r : 4 * r < ((4 : ℕ) : ℝ) := by norm_num; linarith [hr.2]
  let i : Fin 4 := ⟨Nat.floor (4 * r), (Nat.floor_lt (by linarith [hr.1])).2 h4r⟩
  have hi_lo : (i : ℝ) / 4 ≤ r := by
    have : ((Nat.floor (4 * r) : ℕ) : ℝ) ≤ 4 * r := Nat.floor_le (by linarith [hr.1])
    change ((Nat.floor (4 * r) : ℕ) : ℝ) / 4 ≤ r; linarith
  have hi_hi : r < ((i : ℕ) + 1 : ℝ) / 4 := by
    have : 4 * r < (Nat.floor (4 * r) : ℝ) + 1 := Nat.lt_floor_add_one (4 * r)
    change r < ((Nat.floor (4 * r) : ℕ) + 1 : ℝ) / 4; linarith
  have hdx : discretizeFour x = discreteCircleEquivFin 4 i := by
    rw [← hrx]; exact discretizeFour_coe_of_mem_Ico i hi_lo hi_hi
  rw [hdx, discreteCircleShift_equivFin, ← hrx, phaseShiftEquiv_apply, ← AddCircle.coe_add]
  rcases lt_or_ge r (3 / 4) with hr34 | hr34
  · have hi_lt3 : (i : ℕ) < 3 := by
      by_contra hge; push Not at hge
      have : (3 : ℝ) ≤ (i : ℕ) := by exact_mod_cast hge
      linarith
    have hi1 : ((i + 1 : Fin 4) : ℕ) = (i : ℕ) + 1 := by
      rw [Fin.val_add, Fin.val_one]; exact Nat.mod_eq_of_lt (by omega)
    apply discretizeFour_coe_of_mem_Ico (i + 1) <;>
      rw [hi1, Nat.cast_add, Nat.cast_one] <;> linarith
  · have hi3 : (i : ℕ) = 3 := by
      have h3 : 3 ≤ Nat.floor (4 * r) := Nat.le_floor (by norm_num; linarith)
      have h4 : Nat.floor (4 * r) < 4 := i.isLt
      change Nat.floor (4 * r) = 3; omega
    have hi1 : i + 1 = 0 := Fin.ext (by rw [Fin.val_add, Fin.val_one, hi3]; norm_num)
    rw [hi1, show r + 1 / 4 = (r - 3 / 4) + 1 by ring, coe_add_one_unitAddCircle_dyn]
    exact discretizeFour_coe_of_mem_Ico 0 (by simp; linarith) (by simp; linarith [hr.2])

/-- **Section 6.2.3 (1/4-periodicity under discretization)**: shifting `t` by `1 / 4` preserves
the population synchrony of `(arcUniformMeasure t).map discretizeFour`. -/
theorem populationSynchrony_map_discretizeFour_add_quarter (t : ℝ) :
    populationSynchrony
        ((arcUniformMeasure (t + 1 / 4) : Measure UnitAddCircle).map discretizeFour) =
      populationSynchrony
        ((arcUniformMeasure t : Measure UnitAddCircle).map discretizeFour) := by
  rw [arcUniformMeasure_add t (1 / 4),
    Measure.map_map measurable_discretizeFour (measurable_phaseShiftEquiv (1 / 4))]
  have hcomp :
      discretizeFour ∘ phaseShiftEquiv (1 / 4) = discreteCircleShift 4 ∘ discretizeFour :=
    funext discretizeFour_phaseShift_quarter
  rw [hcomp,
    ← Measure.map_map (discreteCircleShift 4).continuous.measurable measurable_discretizeFour]
  exact populationSynchrony_map_isometryEquiv (discreteCircleShift 4) _

private def twoAdjVec (i : Fin 4) (p : ℝ) : Fin 4 → ℝ :=
  fun j ↦ if j = i then p else if j = i + 1 then 1 - p else 0

private lemma twoAdjVec_nonneg (i : Fin 4) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin 4) :
    0 ≤ twoAdjVec i p j := by
  dsimp [twoAdjVec]; split_ifs <;> linarith

private lemma sum_twoAdjVec (i : Fin 4) (p : ℝ) : ∑ j : Fin 4, twoAdjVec i p j = 1 := by
  fin_cases i <;> simp [twoAdjVec, Fin.sum_univ_four]

private lemma measureOfProbVec_twoAdjVec (i : Fin 4) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (measureOfProbVec (discreteCircleEquivFin 4).symm (twoAdjVec_nonneg i hp0 hp1)
        (sum_twoAdjVec i p) : Measure (DiscreteCircleSet 4)) =
      ENNReal.ofReal p • Measure.dirac (discreteCircleEquivFin 4 i) +
        ENNReal.ofReal (1 - p) • Measure.dirac (discreteCircleEquivFin 4 (i + 1)) := by
  have : Countable (DiscreteCircleSet 4) := (discreteCircleEquivFin 4).symm.injective.countable
  refine Measure.ext_of_singleton fun y ↦ ?_
  set k := (discreteCircleEquivFin 4).symm y
  have hy : y = discreteCircleEquivFin 4 k := ((discreteCircleEquivFin 4).apply_symm_apply y).symm
  rw [hy, coe_measureOfProbVec]
  change measureOfVec (discreteCircleEquivFin 4).symm (twoAdjVec i p)
      {((discreteCircleEquivFin 4).symm).symm k} = _
  rw [measureOfVec_singleton]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hne : i + 1 ≠ i := by fin_cases i <;> decide
  by_cases hki : k = i
  · rw [hki]; simp [twoAdjVec, (discreteCircleEquivFin 4).injective.eq_iff, hne]
  · by_cases hki1 : k = i + 1
    · rw [hki1]; simp [twoAdjVec, (discreteCircleEquivFin 4).injective.eq_iff, hne]
    · simp [twoAdjVec, (discreteCircleEquivFin 4).injective.eq_iff, hki, hki1]

private lemma frechetVariance_twoAdjacent_step (i : Fin 4) (p : ℝ) :
    frechetVariance
        (ENNReal.ofReal p • Measure.dirac (discreteCircleEquivFin 4 (i + 1)) +
          ENNReal.ofReal (1 - p) • Measure.dirac (discreteCircleEquivFin 4 (i + 1 + 1))) =
      frechetVariance
        (ENNReal.ofReal p • Measure.dirac (discreteCircleEquivFin 4 i) +
          ENNReal.ofReal (1 - p) • Measure.dirac (discreteCircleEquivFin 4 (i + 1))) := by
  have hm : Measurable (discreteCircleShift 4) := (discreteCircleShift 4).continuous.measurable
  have hmap :
      (ENNReal.ofReal p • Measure.dirac (discreteCircleEquivFin 4 i) +
          ENNReal.ofReal (1 - p) • Measure.dirac (discreteCircleEquivFin 4 (i + 1))).map
          (discreteCircleShift 4) =
        ENNReal.ofReal p • Measure.dirac (discreteCircleEquivFin 4 (i + 1)) +
          ENNReal.ofReal (1 - p) • Measure.dirac (discreteCircleEquivFin 4 (i + 1 + 1)) := by
    rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
      discreteCircleShift_equivFin, discreteCircleShift_equivFin]
  rw [← hmap, frechetVariance_map_isometryEquiv (discreteCircleShift 4)]

/-- Exact Fréchet variance of a two-adjacent-state distribution `p δ_i + (1 - p) δ_{i+1}` on
`DiscreteCircleSet 4`: `Var = min p (1 - p) / 16`. -/
theorem frechetVariance_twoAdjacent_discreteCircleFour (i : Fin 4) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    frechetVariance
        (ENNReal.ofReal p • Measure.dirac (discreteCircleEquivFin 4 i) +
          ENNReal.ofReal (1 - p) • Measure.dirac (discreteCircleEquivFin 4 (i + 1))) =
      min p (1 - p) / 16 := by
  have h0 :
      frechetVariance
          (ENNReal.ofReal p • Measure.dirac (discreteCircleEquivFin 4 0) +
            ENNReal.ofReal (1 - p) • Measure.dirac (discreteCircleEquivFin 4 1)) =
        min p (1 - p) / 16 := by
    have h1 : (0 : Fin 4) + 1 = 1 := rfl
    rw [← h1, ← measureOfProbVec_twoAdjVec 0 hp0 hp1, frechetVariance_measureOfProbVec,
      sqDistMatrixFin_discreteCircleFour_mulVec]
    have hv :
        ![(twoAdjVec 0 p 1 + 4 * twoAdjVec 0 p 2 + twoAdjVec 0 p 3) / 16,
          (twoAdjVec 0 p 0 + twoAdjVec 0 p 2 + 4 * twoAdjVec 0 p 3) / 16,
          (4 * twoAdjVec 0 p 0 + twoAdjVec 0 p 1 + twoAdjVec 0 p 3) / 16,
          (twoAdjVec 0 p 0 + 4 * twoAdjVec 0 p 1 + twoAdjVec 0 p 2) / 16] =
        ![(1 - p) / 16, p / 16, (3 * p + 1) / 16, (4 - 3 * p) / 16] := by
      ext k; fin_cases k <;> simp [twoAdjVec] <;> ring
    rw [hv]
    refine le_antisymm ?_ ?_
    · rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 16)]
      exact le_min (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 1)
        (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 0)
    · refine le_ciInf fun k ↦ ?_
      have hL : min p (1 - p) ≤ p := min_le_left p (1 - p)
      have hR : min p (1 - p) ≤ 1 - p := min_le_right p (1 - p)
      fin_cases k <;> dsimp <;> linarith
  fin_cases i
  · exact h0
  · exact (frechetVariance_twoAdjacent_step 0 p).trans h0
  · exact (frechetVariance_twoAdjacent_step 1 p).trans
      ((frechetVariance_twoAdjacent_step 0 p).trans h0)
  · exact (frechetVariance_twoAdjacent_step 2 p).trans
      ((frechetVariance_twoAdjacent_step 1 p).trans
        ((frechetVariance_twoAdjacent_step 0 p).trans h0))

private lemma map_discretizeFour_arcUniformMeasure_boundary (t : ℝ) (j : Fin 4) {d : ℝ}
    (hd0 : 0 < d) (hd8 : d < 1 / 8)
    (hfract : Int.fract t = ((j : ℕ) + 1 : ℝ) / 4 - d) :
    (arcUniformMeasure t : Measure UnitAddCircle).map discretizeFour =
      ENNReal.ofReal (8 * d) • Measure.dirac (discreteCircleEquivFin 4 j) +
        ENNReal.ofReal (1 - 8 * d) • Measure.dirac (discreteCircleEquivFin 4 (j + 1)) := by
  have : IsProbabilityMeasure unitArcBaseMeasure := isProbabilityMeasure_unitArcBaseMeasure
  have : Countable (DiscreteCircleSet 4) := (discreteCircleEquivFin 4).symm.injective.countable
  set u := Int.fract t
  have hmap_eq : (arcUniformMeasure t : Measure UnitAddCircle).map discretizeFour =
      unitArcBaseMeasure.map (fun x : ℝ ↦ discretizeFour ((u + x : ℝ) : UnitAddCircle)) := by
    rw [← arcUniformMeasure_fract t, arcUniformMeasure_def,
      Measure.map_map measurable_discretizeFour (measurable_shiftCircleMap u)]
    rfl
  rw [hmap_eq]
  have hf_meas : Measurable (fun x : ℝ ↦ discretizeFour ((u + x : ℝ) : UnitAddCircle)) :=
    measurable_discretizeFour.comp (measurable_shiftCircleMap u)
  have hf1 : ∀ x ∈ Set.Ico (0 : ℝ) d,
      discretizeFour ((u + x : ℝ) : UnitAddCircle) = discreteCircleEquivFin 4 j := fun x hx ↦
    discretizeFour_coe_of_mem_Ico j (by linarith [hx.1, hd8]) (by linarith [hx.2])
  have hf2 : ∀ x ∈ Set.Ico d (1 / 8),
      discretizeFour ((u + x : ℝ) : UnitAddCircle) = discreteCircleEquivFin 4 (j + 1) := by
    intro x hx
    rcases Nat.lt_or_ge (j : ℕ) 3 with hj3 | hj3
    · have hj1 : ((j + 1 : Fin 4) : ℕ) = (j : ℕ) + 1 := by
        rw [Fin.val_add, Fin.val_one]; exact Nat.mod_eq_of_lt (by omega)
      apply discretizeFour_coe_of_mem_Ico (j + 1) <;>
        rw [hj1, Nat.cast_add, Nat.cast_one] <;> linarith [hx.1, hx.2, hd8]
    · have hj_eq3 : (j : ℕ) = 3 := by have := j.isLt; omega
      have hj_real : ((j : ℕ) : ℝ) = 3 := by exact_mod_cast hj_eq3
      have hj1 : j + 1 = 0 := Fin.ext (by rw [Fin.val_add, Fin.val_one, hj_eq3]; norm_num)
      rw [hj1, show u + x = (u + x - 1) + 1 by ring, coe_add_one_unitAddCircle_dyn]
      exact discretizeFour_coe_of_mem_Ico 0
        (by simp; linarith [hx.1, hj_real]) (by simp; linarith [hx.2, hj_real, hd0])
  have hne : discreteCircleEquivFin 4 j ≠ discreteCircleEquivFin 4 (j + 1) := by
    intro h
    have h1 : (j : Fin 4) = j + 1 := (discreteCircleEquivFin 4).injective h
    have h2 : (1 : Fin 4) = 0 := by simpa using sub_eq_zero.mpr h1.symm
    exact absurd h2 (by decide)
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply hf_meas (measurableSet_singleton y),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton y),
    Measure.dirac_apply' _ (measurableSet_singleton y),
    unitArcBaseMeasure, smul_apply,
    Measure.restrict_apply (hf_meas (measurableSet_singleton y)), smul_eq_mul]
  by_cases hyj : y = discreteCircleEquivFin 4 j
  · subst hyj
    have hset : (fun x : ℝ ↦ discretizeFour ((u + x : ℝ) : UnitAddCircle)) ⁻¹'
          {discreteCircleEquivFin 4 j} ∩ Set.Ico 0 (1 / 8) = Set.Ico 0 d := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      refine ⟨fun ⟨hx_eq, hx0, hx8⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hxd⟩ ↦
        ⟨hf1 x ⟨hx0, hxd⟩, hx0, hxd.trans hd8⟩⟩
      by_contra hx_ge; push Not at hx_ge
      exact hne (hx_eq.symm.trans (hf2 x ⟨hx_ge, hx8⟩))
    rw [hset, Real.volume_Ico, sub_zero,
      show (8 : ℝ≥0∞) * ENNReal.ofReal d = ENNReal.ofReal (8 * d) by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]]
    simp [hne.symm]
  · by_cases hyj1 : y = discreteCircleEquivFin 4 (j + 1)
    · subst hyj1
      have hset : (fun x : ℝ ↦ discretizeFour ((u + x : ℝ) : UnitAddCircle)) ⁻¹'
            {discreteCircleEquivFin 4 (j + 1)} ∩ Set.Ico 0 (1 / 8) = Set.Ico d (1 / 8) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
        refine ⟨fun ⟨hx_eq, hx0, hx8⟩ ↦ ⟨?_, hx8⟩, fun ⟨hxd, hx8⟩ ↦
          ⟨hf2 x ⟨hxd, hx8⟩, hd0.le.trans hxd, hx8⟩⟩
        by_contra hx_lt; push Not at hx_lt
        exact hne ((hf1 x ⟨hx0, hx_lt⟩).symm.trans hx_eq)
      rw [hset, Real.volume_Ico,
        show (8 : ℝ≥0∞) * ENNReal.ofReal (1 / 8 - d) = ENNReal.ofReal (1 - 8 * d) by
          rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring]
      simp
    · have hset : (fun x : ℝ ↦ discretizeFour ((u + x : ℝ) : UnitAddCircle)) ⁻¹' {y} ∩
          Set.Ico 0 (1 / 8) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hx_eq hx0 hx8
        rcases lt_or_ge x d with hxd | hxd
        · exact hyj (hx_eq.symm.trans (hf1 x ⟨hx0, hxd⟩))
        · exact hyj1 (hx_eq.symm.trans (hf2 x ⟨hxd, hx8⟩))
      rw [hset, measure_empty]
      simp [hyj, hyj1]

/-- **Section 6.2.3 (Interior constancy)**: whenever `[t, t + 1/8]` modulo `1` stays within
`[i / 4, (i + 1) / 4)`, the discretized pushforward is
`Measure.dirac (discreteCircleEquivFin 4 i)`. -/
theorem map_discretizeFour_arcUniformMeasure_interior (t : ℝ) (i : Fin 4)
    (h1 : (i : ℝ) / 4 ≤ Int.fract t) (h2 : Int.fract t + 1 / 8 ≤ (i : ℝ) / 4 + 1 / 4) :
    (arcUniformMeasure t : Measure UnitAddCircle).map discretizeFour =
      Measure.dirac (discreteCircleEquivFin 4 i) := by
  have : IsProbabilityMeasure unitArcBaseMeasure := isProbabilityMeasure_unitArcBaseMeasure
  rw [← arcUniformMeasure_fract t, arcUniformMeasure_def,
    Measure.map_map measurable_discretizeFour (measurable_shiftCircleMap (Int.fract t))]
  have hae : (discretizeFour ∘ fun x : ℝ ↦ ((Int.fract t + x : ℝ) : UnitAddCircle)) =ᵐ[
      unitArcBaseMeasure] fun _ ↦ discreteCircleEquivFin 4 i := by
    change unitArcBaseMeasure {x : ℝ |
      discretizeFour ((Int.fract t + x : ℝ) : UnitAddCircle) ≠ discreteCircleEquivFin 4 i} = 0
    rw [unitArcBaseMeasure, smul_apply,
      Measure.restrict_apply₀' measurableSet_Ico.nullMeasurableSet]
    have hsub : {x : ℝ | discretizeFour ((Int.fract t + x : ℝ) : UnitAddCircle) ≠
        discreteCircleEquivFin 4 i} ∩ Set.Ico 0 (1 / 8) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hne hx0 hx8
      exact hne (discretizeFour_coe_of_mem_Ico i (x := Int.fract t + x)
        (by linarith) (by linarith))
    rw [hsub, measure_empty, smul_zero]
  change Measure.map (discretizeFour ∘ fun x : ℝ ↦ ((Int.fract t + x : ℝ) : UnitAddCircle))
    unitArcBaseMeasure = Measure.dirac (discreteCircleEquivFin 4 i)
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- **Section 6.2.3 (Interior perfect apparent synchrony)**: whenever `[t, t + 1/8]` modulo `1`
stays within a single state arc `[i / 4, (i + 1) / 4)`, the discretized synchrony is `1`. -/
theorem populationSynchrony_map_discretizeFour_interior (t : ℝ) (i : Fin 4)
    (h1 : (i : ℝ) / 4 ≤ Int.fract t) (h2 : Int.fract t + 1 / 8 ≤ (i : ℝ) / 4 + 1 / 4) :
    populationSynchrony
        ((arcUniformMeasure t : Measure UnitAddCircle).map discretizeFour) = 1 := by
  rw [map_discretizeFour_arcUniformMeasure_interior t i h1 h2,
    populationSynchrony_eq_one_sub, frechetVariance_dirac]
  simp

/-- **Section 6.2.3 (Symmetric boundary crossing pushforward)**: at `t = (i : ℝ) / 4 - 1 / 16`,
the discretized pushforward is `(1 / 2) • δ_{i - 1} + (1 / 2) • δ_i`. -/
theorem map_discretizeFour_arcUniformMeasure_symmetric (i : Fin 4) :
    (arcUniformMeasure ((i : ℝ) / 4 - 1 / 16) : Measure UnitAddCircle).map discretizeFour =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (discreteCircleEquivFin 4 (i - 1)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (discreteCircleEquivFin 4 i) := by
  let j : Fin 4 := i - 1
  have hji : j + 1 = i := sub_add_cancel i 1
  have hfract : Int.fract ((i : ℝ) / 4 - 1 / 16) = ((j : ℕ) + 1 : ℝ) / 4 - 1 / 16 := by
    rw [Int.fract_eq_iff]
    fin_cases i <;> dsimp [j] <;> refine ⟨by norm_num, by norm_num, ?_⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have h := map_discretizeFour_arcUniformMeasure_boundary ((i : ℝ) / 4 - 1 / 16) j
    (by norm_num) (by norm_num) hfract
  rw [hji] at h
  have h12 : ENNReal.ofReal (8 * (1 / 16 : ℝ)) = (1 / 2 : ℝ≥0∞) := by
    rw [show (8 : ℝ) * (1 / 16) = 1 / 2 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h12' : ENNReal.ofReal (1 - 8 * (1 / 16 : ℝ)) = (1 / 2 : ℝ≥0∞) := by
    rw [show (1 : ℝ) - 8 * (1 / 16) = 1 / 2 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rwa [h12, h12'] at h

/-- **Section 6.2.3 (Symmetric boundary crossing Fréchet variance)**: at
`t = (i : ℝ) / 4 - 1 / 16`, the discretized measure has Fréchet variance `1 / 32`. -/
theorem frechetVariance_map_discretizeFour_symmetric (i : Fin 4) :
    frechetVariance
        ((arcUniformMeasure ((i : ℝ) / 4 - 1 / 16) : Measure UnitAddCircle).map discretizeFour) =
      1 / 32 := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [map_discretizeFour_arcUniformMeasure_symmetric i, h12]
  have h := frechetVariance_twoAdjacent_discreteCircleFour (i - 1) (p := 1 / 2)
    (by norm_num) (by norm_num)
  rw [sub_add_cancel] at h; norm_num at h; exact h

/-- **Section 6.2.3 (Symmetric boundary crossing minimum synchrony)**: at
`t = (i : ℝ) / 4 - 1 / 16`, the discretized measure has population synchrony
`1 - 1 / Real.sqrt 3`. -/
theorem populationSynchrony_map_discretizeFour_symmetric (i : Fin 4) :
    populationSynchrony
        ((arcUniformMeasure ((i : ℝ) / 4 - 1 / 16) : Measure UnitAddCircle).map discretizeFour) =
      1 - 1 / Real.sqrt 3 := by
  have hsqrt : Real.sqrt (1 / 32 : ℝ) / Real.sqrt (3 / 32) = 1 / Real.sqrt 3 := by
    rw [← Real.sqrt_div (by norm_num), show (1 / 32 : ℝ) / (3 / 32) = 1 / 3 by norm_num,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [populationSynchrony_eq_one_sub, frechetVariance_map_discretizeFour_symmetric i,
    syncNormConst_discreteCircleSet_four, hsqrt]

private lemma map_discretizeFour_arcUniformMeasure_split (t : ℝ) :
    ∃ i : Fin 4, ∃ p : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧
      (arcUniformMeasure t : Measure UnitAddCircle).map discretizeFour =
        ENNReal.ofReal p • Measure.dirac (discreteCircleEquivFin 4 i) +
          ENNReal.ofReal (1 - p) • Measure.dirac (discreteCircleEquivFin 4 (i + 1)) := by
  set u := Int.fract t
  have hu0 : 0 ≤ u := Int.fract_nonneg t
  have hu1 : u < 1 := Int.fract_lt_one t
  have h4u : 4 * u < ((4 : ℕ) : ℝ) := by norm_num; linarith
  let i : Fin 4 := ⟨Nat.floor (4 * u), (Nat.floor_lt (by linarith)).2 h4u⟩
  have hi_lo : (i : ℝ) / 4 ≤ u := by
    have : ((Nat.floor (4 * u) : ℕ) : ℝ) ≤ 4 * u := Nat.floor_le (by linarith)
    change ((Nat.floor (4 * u) : ℕ) : ℝ) / 4 ≤ u; linarith
  have hi_hi : u < ((i : ℕ) + 1 : ℝ) / 4 := by
    have : 4 * u < (Nat.floor (4 * u) : ℝ) + 1 := Nat.lt_floor_add_one (4 * u)
    change u < ((Nat.floor (4 * u) : ℕ) + 1 : ℝ) / 4; linarith
  let d : ℝ := ((i : ℕ) + 1 : ℝ) / 4 - u
  have hd_pos : 0 < d := by dsimp [d]; linarith
  by_cases hcase : 1 / 8 ≤ d
  · refine ⟨i, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [map_discretizeFour_arcUniformMeasure_interior t i hi_lo (by dsimp [d] at hcase; linarith)]
    simp
  · push Not at hcase
    refine ⟨i, 8 * d, ⟨by linarith, by linarith⟩,
      map_discretizeFour_arcUniformMeasure_boundary t i hd_pos hcase (by dsimp [d]; ring)⟩

/-- **Section 6.2.3 (Global lower bound across all times `t : ℝ`)**: the discretized population
synchrony is always at least `1 - 1 / Real.sqrt 3`. -/
theorem le_populationSynchrony_map_discretizeFour (t : ℝ) :
    1 - 1 / Real.sqrt 3 ≤
      populationSynchrony ((arcUniformMeasure t : Measure UnitAddCircle).map discretizeFour) := by
  obtain ⟨i, p, ⟨hp0, hp1⟩, hmap⟩ := map_discretizeFour_arcUniformMeasure_split t
  have hvar : frechetVariance ((arcUniformMeasure t : Measure UnitAddCircle).map discretizeFour) ≤
      1 / 32 := by
    rw [hmap, frechetVariance_twoAdjacent_discreteCircleFour i hp0 hp1]
    have hmin : min p (1 - p) ≤ 1 / 2 := by
      linarith [min_le_left p (1 - p), min_le_right p (1 - p)]
    linarith
  have hsqrt : Real.sqrt
        (frechetVariance ((arcUniformMeasure t : Measure UnitAddCircle).map discretizeFour)) /
      syncNormConst (DiscreteCircleSet 4) ≤ 1 / Real.sqrt 3 := by
    calc Real.sqrt
          (frechetVariance ((arcUniformMeasure t : Measure UnitAddCircle).map discretizeFour)) /
        syncNormConst (DiscreteCircleSet 4)
      _ ≤ Real.sqrt (1 / 32) / Real.sqrt (3 / 32) := by
          rw [syncNormConst_discreteCircleSet_four]
          exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hvar) (Real.sqrt_nonneg _)
      _ = 1 / Real.sqrt 3 := by
          rw [← Real.sqrt_div (by norm_num), show (1 / 32 : ℝ) / (3 / 32) = 1 / 3 by norm_num,
            Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [populationSynchrony_eq_one_sub]
  linarith

end BoundaryEffects

end Papers.arxiv_2406_15987

end
