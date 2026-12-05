module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewa Kim, Demetrio Labate, Kamrun Mily,
   Annalisa Quaini, "Data driven learning to enhance a kinetic model of distressed crowd
   dynamics", arXiv:2411.12974 (v1), https://arxiv.org/abs/2411.12974. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transition Operators and Stress Derivatives

This module formalizes the directional geometry, environment and peer-interaction transition
operators, stochastic partition-of-unity properties, and exact stress-parameter derivatives for the
kinetic crowd dynamics model of Kim, Labate, Mily, and Quaini (`arXiv:2411.12974v1`).

## Main declarations

* `dirAngle`, `unitCircleVec`, `norm_unitCircleVec`, `inner_unitCircleVec_eq_cos`,
  `exists_unitCircleVec_of_norm_eq_one`: discrete angular grid $\theta_i = \frac{i}{N_d} 2\pi$ and
  unit-circle parametrization $\mathbf{u}(\theta) = (\cos \theta, \sin \theta) \in \mathbb{R}^2$.
* `circularAngleDist`, `circularAngleDist_comm`, `circularAngleDist_self`,
  `circularAngleDist_nonneg`, `circularAngleDist_le_pi`, `circularAngleDist_eq_arccos_inner`:
  circular angular distance $d(\theta_1, \theta_2)$ on $[0, 2\pi)$ and its exact identity
  $d(\theta_1, \theta_2) = \arccos(\mathbf{u}(\theta_1) \cdot \mathbf{u}(\theta_2))$.
* `angularHatWeight`, `dirHatTransition`, `sum_dirHatTransition_eight_eq_one`: linear hat-function
  angular transition kernel and the eight-direction stochastic partition-of-unity theorem
  $\sum_{i=0}^{7} \mathcal{T}_8(\theta, i) = 1$.
* `naiveAbsHatTransition`, `sum_naiveAbsHatTransition_eight_at_wrap`,
  `dirHatTransition_eight_at_wrap_zero`, `sum_dirHatTransition_eight_at_wrap`: wrap-around
  counterexample at $\theta = 15\pi/8$ showing why circular angular distance $d(\theta, \theta_i)$
  is essential for stochastic row sums near the $0 / 2\pi$ seam.
* `geomPreferredVec`, `geomPreferredDir`, `norm_geomPreferredDir_eq_one`, `envTransition`,
  `envTransition_eq_dirHatTransition`, `sum_envTransition_eight_eq_one`: geometrical preferred
  direction $\mathbf{u}_G$ combining exit attraction and wall-collision avoidance, and environment
  transition probabilities $\mathcal{A}_h^i$.
* `congestionAvoidIdx`, `congestionAvoidIdx_mem`, `congestionAvoidIdx_le`, `congestionAvoidDir`,
  `interactionPreferredVec`, `interactionPreferredDir`, `interactionWeightNormSq`,
  `norm_sq_interactionPreferredVec_eq`, `interactionWeightNormSq_pos`,
  `inner_interactionPreferredDir_eq`, `interactionDot`, `interactionTransition`,
  `interactionTransitionTensor`, `sum_interactionTransition_eight_eq_one`: congestion-avoidance
  direction $\mathbf{u}_C$, stress-weighted interaction preferred direction
  $\mathbf{u}_P(\varepsilon)$, denominator norm polynomial, and peer transition weights
  $\mathcal{B}_{hk}^i(\varepsilon)$.
* `interactionDotDeriv`, `hasDerivAt_interactionDot`, `interactionTransitionDeriv`,
  `hasDerivAt_interactionTransition_active`, `hasDerivAt_interactionTransition_inactive`: exact
  analytical derivatives $\partial(\mathbf{u}_P \cdot \mathbf{u}_i)/\partial \varepsilon$ and
  piecewise derivatives $\partial \mathcal{B}_{hk}^i / \partial \varepsilon$ on active and
  inactive angular cones.

## Source correspondence

* Section 2.1:
  - Discrete angle set $I_\theta$ and unit direction vectors $\mathbf{u}_i$: `dirAngle`,
    `unitCircleVec`, `norm_unitCircleVec`, `inner_unitCircleVec_eq_cos`.
  - Geometrical preferred direction `\label{eq:uG}`: `geomPreferredVec`, `geomPreferredDir`,
    `norm_geomPreferredDir_eq_one`.
  - Environment transition matrix `\label{eq:A}` and circular angular distance
    `\label{eq:distance}`: `circularAngleDist`, `angularHatWeight`, `dirHatTransition`,
    `envTransition`, `envTransition_eq_dirHatTransition`, `sum_envTransition_eight_eq_one`.
  - Congestion-avoidance direction $\mathbf{u}_C$, interaction preferred direction
    $\mathbf{u}_P(\varepsilon)$, peer transition tensor `\label{eq:B}`, and
    stochastic row-sum constraint `\label{eq:const_B}`: `congestionAvoidIdx`,
    `interactionPreferredVec`, `interactionPreferredDir`, `interactionWeightNormSq`,
    `inner_interactionPreferredDir_eq`, `interactionDot`, `interactionTransition`,
    `interactionTransitionTensor`, `sum_interactionTransition_eight_eq_one`.
* Section 4.1:
  - Exact derivative of $\mathbf{u}_P \cdot \mathbf{u}_i$ and piecewise derivative of
    $\mathcal{B}_{hk}^i$ with respect to stress $\varepsilon$:
    `interactionDotDeriv`, `hasDerivAt_interactionDot`, `interactionTransitionDeriv`,
    `hasDerivAt_interactionTransition_active`, `hasDerivAt_interactionTransition_inactive`.

## Formalization Notes

In `arXiv:2411.12974v1` (Section 2.1), the piecewise formulas for the transition probabilities
write the linear difference $|\theta_G - \theta_i|$ and $|\theta_P - \theta_i|$ in place of the
circular angular distance $d(\theta_G, \theta_i)$ and $d(\theta_P, \theta_i)$ defined immediately
below them. Using $|\theta - \theta_i|$ without circular wrap-around causes the eight-direction
row sum to fail near the $0 / 2\pi$ seam (for instance at $\theta = 15\pi/8$, where the linear
difference yields row sum $1/2 \neq 1$, proved in `sum_naiveAbsHatTransition_eight_at_wrap`).
Defining the transition weights via `circularAngleDist` (equivalently via
$\arccos(\mathbf{u} \cdot \mathbf{u}_i)$) restores the exact stochastic partition of unity for all
angles in $[0, 2\pi)$.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2411_12974

/-! ### Unit Circle Parametrization and Circular Angular Distance -/

/-- Discrete walking direction angle `(i / N_d) * 2π` in radians for `i : Fin N_d`. -/
noncomputable def dirAngle (N_d : ℕ) (i : Fin N_d) : ℝ :=
  (i : ℝ) / (N_d : ℝ) * (2 * Real.pi)

/-- Unfolding lemma for `dirAngle`. -/
theorem dirAngle_def (N_d : ℕ) (i : Fin N_d) :
    dirAngle N_d i = (i : ℝ) / (N_d : ℝ) * (2 * Real.pi) := rfl

/-- Evaluation lemma for `dirAngle`. -/
@[simp, grind =]
theorem dirAngle_apply (N_d : ℕ) (i : Fin N_d) :
    dirAngle N_d i = (i : ℝ) / (N_d : ℝ) * (2 * Real.pi) := rfl

/-- Every discrete direction angle lies in `[0, 2π)` whenever `0 < N_d`. -/
theorem dirAngle_mem_Ico {N_d : ℕ} (hN : 0 < N_d) (i : Fin N_d) :
    dirAngle N_d i ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [dirAngle_def]
  have hN_pos : (0 : ℝ) < (N_d : ℝ) := Nat.cast_pos.mpr hN
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi_lt : (i : ℝ) < (N_d : ℝ) := Nat.cast_lt.mpr i.isLt
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨by positivity, ?_⟩
  have hdiv : (i : ℝ) / (N_d : ℝ) < 1 := (div_lt_one hN_pos).mpr hi_lt
  calc
    (i : ℝ) / (N_d : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right hdiv hpi
    _ = 2 * Real.pi := one_mul _

/-- For `N_d = 8`, the `i`-th discrete angle equals `i * (π / 4)`. -/
theorem dirAngle_eight_eq (i : Fin 8) :
    dirAngle 8 i = (i : ℝ) * (Real.pi / 4) := by
  rw [dirAngle_def]
  norm_num
  ring

/-- Unit direction vector `(cos θ, sin θ)` in `ℝ²` associated with angle `θ`. -/
noncomputable def unitCircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Unfolding lemma for `unitCircleVec`. -/
theorem unitCircleVec_def (θ : ℝ) :
    unitCircleVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl

/-- Coordinate evaluation for `unitCircleVec`. -/
@[simp, grind =]
theorem unitCircleVec_apply (θ : ℝ) (j : Fin 2) :
    unitCircleVec θ j = ![Real.cos θ, Real.sin θ] j := rfl

/-- Every unit-circle vector has Euclidean norm `1`. -/
@[simp]
theorem norm_unitCircleVec (θ : ℝ) : ‖unitCircleVec θ‖ = 1 := by
  have hsq : ‖unitCircleVec θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [unitCircleVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (unitCircleVec θ)]

/-- Every unit-circle vector is nonzero. -/
theorem unitCircleVec_ne_zero (θ : ℝ) : unitCircleVec θ ≠ 0 := by
  intro h
  have hn : ‖unitCircleVec θ‖ = 1 := norm_unitCircleVec θ
  rw [h, norm_zero] at hn
  norm_num at hn

/-- The Euclidean inner product of two unit-circle vectors equals `cos (θ₁ - θ₂)`. -/
theorem inner_unitCircleVec_eq_cos (θ₁ θ₂ : ℝ) :
    inner ℝ (unitCircleVec θ₁) (unitCircleVec θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [unitCircleVec_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sub]
  ring

/-- Every unit vector in `ℝ²` is represented as `unitCircleVec θ` for some `θ ∈ [0, 2π)`. -/
theorem exists_unitCircleVec_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), u = unitCircleVec θ := by
  set x : ℝ := u 0
  set y : ℝ := u 1
  have hsq : x ^ 2 + y ^ 2 = 1 := by
    have hnorm := congrArg (fun r : ℝ ↦ r ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm
    simpa [x, y, Real.norm_eq_abs, sq_abs] using hnorm
  have hx_le : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hx_ge : -1 ≤ x := by nlinarith [sq_nonneg y]
  set α : ℝ := Real.arccos x
  have hα0 : 0 ≤ α := Real.arccos_nonneg x
  have hαpi : α ≤ Real.pi := Real.arccos_le_pi x
  have hcos : Real.cos α = x := Real.cos_arccos hx_ge hx_le
  have hsin_abs : Real.sin α = |y| := by
    rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · refine ⟨α, ⟨hα0, by linarith [Real.pi_pos]⟩, ?_⟩
    ext j
    fin_cases j
    · simp [x, hcos]
    · simp [y, hsin_abs, abs_of_nonneg hy]
  · push Not at hy
    have hy_sq : 0 < y ^ 2 := sq_pos_of_neg hy
    have hx_lt : x < 1 := by nlinarith
    have hx_gt : -1 < x := by nlinarith
    have hα_pos : 0 < α := Real.arccos_pos.mpr hx_lt
    have hα_lt : α < Real.pi := Real.arccos_lt_pi.mpr hx_gt
    refine ⟨2 * Real.pi - α, ⟨by linarith, by linarith⟩, ?_⟩
    ext j
    fin_cases j
    · simp [x, Real.cos_two_pi_sub, hcos]
    · simp [y, Real.sin_two_pi_sub, hsin_abs, abs_of_neg hy]

/-- Circular angular distance on `[0, 2π)` given by `min(|θ₁ - θ₂|, 2π - |θ₁ - θ₂|)`. -/
noncomputable def circularAngleDist (θ₁ θ₂ : ℝ) : ℝ :=
  if |θ₁ - θ₂| ≤ Real.pi then |θ₁ - θ₂| else 2 * Real.pi - |θ₁ - θ₂|

/-- Unfolding lemma for `circularAngleDist`. -/
theorem circularAngleDist_def (θ₁ θ₂ : ℝ) :
    circularAngleDist θ₁ θ₂ =
      if |θ₁ - θ₂| ≤ Real.pi then |θ₁ - θ₂| else 2 * Real.pi - |θ₁ - θ₂| := rfl

/-- Circular angular distance is symmetric. -/
theorem circularAngleDist_comm (θ₁ θ₂ : ℝ) :
    circularAngleDist θ₁ θ₂ = circularAngleDist θ₂ θ₁ := by
  simp only [circularAngleDist_def, abs_sub_comm θ₁ θ₂]

/-- Circular angular distance from an angle to itself is zero. -/
@[simp]
theorem circularAngleDist_self (θ : ℝ) : circularAngleDist θ θ = 0 := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  simp [circularAngleDist_def, hpi]

/-- Circular angular distance is nonnegative for angles in `[0, 2π)`. -/
theorem circularAngleDist_nonneg {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ico 0 (2 * Real.pi)) (h₂ : θ₂ ∈ Set.Ico 0 (2 * Real.pi)) :
    0 ≤ circularAngleDist θ₁ θ₂ := by
  rw [circularAngleDist_def]
  split_ifs
  · exact abs_nonneg _
  · have habs : |θ₁ - θ₂| < 2 * Real.pi := abs_sub_lt_of_nonneg_of_lt h₁.1 h₁.2 h₂.1 h₂.2
    linarith

/-- Circular angular distance is at most `π`. -/
theorem circularAngleDist_le_pi (θ₁ θ₂ : ℝ) :
    circularAngleDist θ₁ θ₂ ≤ Real.pi := by
  rw [circularAngleDist_def]
  split_ifs with h
  · exact h
  · linarith

/-- For angles `θ₁, θ₂ ∈ [0, 2π)`, `circularAngleDist θ₁ θ₂` equals
`arccos (inner ℝ (unitCircleVec θ₁) (unitCircleVec θ₂))`. -/
theorem circularAngleDist_eq_arccos_inner {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ico 0 (2 * Real.pi)) (h₂ : θ₂ ∈ Set.Ico 0 (2 * Real.pi)) :
    circularAngleDist θ₁ θ₂ = Real.arccos (inner ℝ (unitCircleVec θ₁) (unitCircleVec θ₂)) := by
  rw [inner_unitCircleVec_eq_cos]
  have hd0 : 0 ≤ circularAngleDist θ₁ θ₂ := circularAngleDist_nonneg h₁ h₂
  have hdpi : circularAngleDist θ₁ θ₂ ≤ Real.pi := circularAngleDist_le_pi θ₁ θ₂
  have hcos : Real.cos (circularAngleDist θ₁ θ₂) = Real.cos (θ₁ - θ₂) := by
    rw [circularAngleDist_def]
    split_ifs
    · exact Real.cos_abs (θ₁ - θ₂)
    · rw [Real.cos_two_pi_sub, Real.cos_abs]
  rw [← hcos, Real.arccos_cos hd0 hdpi]

/-! ### Hat-Function Transition Kernel and 8-Direction Stochastic Partition of Unity -/

/-- Linear hat transition weight `max 0 (1 - (4 / π) * d)` supported on `d ≤ π / 4`. -/
noncomputable def angularHatWeight (d : ℝ) : ℝ :=
  max 0 (1 - 4 / Real.pi * d)

/-- Unfolding lemma for `angularHatWeight`. -/
theorem angularHatWeight_def (d : ℝ) :
    angularHatWeight d = max 0 (1 - 4 / Real.pi * d) := rfl

/-- The angular hat weight is always nonnegative. -/
theorem angularHatWeight_nonneg (d : ℝ) : 0 ≤ angularHatWeight d :=
  le_max_left 0 _

/-- The angular hat weight is at most `1` for nonnegative angular distances. -/
theorem angularHatWeight_le_one {d : ℝ} (hd : 0 ≤ d) : angularHatWeight d ≤ 1 := by
  rw [angularHatWeight_def]
  refine max_le (by norm_num) ?_
  have hmul : 0 ≤ 4 / Real.pi * d := by positivity
  linarith

/-- On `d ≤ π / 4`, the angular hat weight equals `1 - (4 / π) * d`. -/
theorem angularHatWeight_eq_of_le {d : ℝ} (hd : d ≤ Real.pi / 4) :
    angularHatWeight d = 1 - 4 / Real.pi * d := by
  rw [angularHatWeight_def, max_eq_right]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : 4 / Real.pi * d ≤ 4 / Real.pi * (Real.pi / 4) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have hone : 4 / Real.pi * (Real.pi / 4) = 1 := by field_simp
  linarith

/-- On `π / 4 ≤ d`, the angular hat weight vanishes. -/
theorem angularHatWeight_eq_zero_of_ge {d : ℝ} (hd : Real.pi / 4 ≤ d) :
    angularHatWeight d = 0 := by
  rw [angularHatWeight_def, max_eq_left]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : 4 / Real.pi * (Real.pi / 4) ≤ 4 / Real.pi * d :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have hone : 4 / Real.pi * (Real.pi / 4) = 1 := by field_simp
  linarith

/-- Piecewise `if-then-else` characterization of `angularHatWeight`. -/
theorem angularHatWeight_eq_ite (d : ℝ) :
    angularHatWeight d = if d ≤ Real.pi / 4 then 1 - 4 / Real.pi * d else 0 := by
  split_ifs with h
  · exact angularHatWeight_eq_of_le h
  · exact angularHatWeight_eq_zero_of_ge (le_of_not_ge h)

/-- Angular transition weight from continuous angle `θ` to discrete direction `i : Fin N_d`
using the circular angular distance. -/
noncomputable def dirHatTransition (N_d : ℕ) (θ : ℝ) (i : Fin N_d) : ℝ :=
  angularHatWeight (circularAngleDist θ ((i : ℝ) / (N_d : ℝ) * (2 * Real.pi)))

/-- Unfolding lemma for `dirHatTransition`. -/
theorem dirHatTransition_def (N_d : ℕ) (θ : ℝ) (i : Fin N_d) :
    dirHatTransition N_d θ i =
      angularHatWeight (circularAngleDist θ ((i : ℝ) / (N_d : ℝ) * (2 * Real.pi))) := rfl

/-- Evaluation lemma for `dirHatTransition`. -/
@[simp, grind =]
theorem dirHatTransition_apply (N_d : ℕ) (θ : ℝ) (i : Fin N_d) :
    dirHatTransition N_d θ i =
      angularHatWeight (circularAngleDist θ ((i : ℝ) / (N_d : ℝ) * (2 * Real.pi))) := rfl

/-- Every directional hat transition weight is nonnegative. -/
theorem dirHatTransition_nonneg (N_d : ℕ) (θ : ℝ) (i : Fin N_d) :
    0 ≤ dirHatTransition N_d θ i :=
  angularHatWeight_nonneg _

/-- For `θ ∈ [0, 2π)` and `0 < N_d`, every directional hat transition weight is at most `1`. -/
theorem dirHatTransition_le_one {N_d : ℕ} (hN : 0 < N_d)
    {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) (i : Fin N_d) :
    dirHatTransition N_d θ i ≤ 1 := by
  rw [dirHatTransition_def]
  exact angularHatWeight_le_one (circularAngleDist_nonneg hθ (dirAngle_mem_Ico hN i))

/-- For `θ ∈ [0, 2π)`, `dirHatTransition N_d θ i` equals the `arccos`-inner-product weight. -/
theorem dirHatTransition_eq_arccos_inner {N_d : ℕ}
    {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) (i : Fin N_d) :
    dirHatTransition N_d θ i =
      angularHatWeight
        (Real.arccos (inner ℝ (unitCircleVec θ)
          (unitCircleVec ((i : ℝ) / (N_d : ℝ) * (2 * Real.pi))))) := by
  rcases Nat.eq_zero_or_pos N_d with rfl | hN
  · exact Fin.elim0 i
  · have hi_mem : (i : ℝ) / (N_d : ℝ) * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi) :=
      dirAngle_mem_Ico hN i
    rw [dirHatTransition_def, circularAngleDist_eq_arccos_inner hθ hi_mem]

private lemma eight_angle_cast (i : Fin 8) :
    (i : ℝ) / ((8 : ℕ) : ℝ) * (2 * Real.pi) = (i : ℝ) * (Real.pi / 4) := by
  norm_num
  ring

private noncomputable def eightArcWeight (φ : ℝ) (i : Fin 8) : ℝ :=
  angularHatWeight
    (Real.arccos (inner ℝ (unitCircleVec φ) (unitCircleVec ((i : ℝ) * (Real.pi / 4)))))

private lemma eightArcWeight_shift (φ : ℝ) (i : Fin 8) :
    eightArcWeight (φ + Real.pi / 4) (i + 1) = eightArcWeight φ i := by
  simp only [eightArcWeight, inner_unitCircleVec_eq_cos]
  congr 2
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hi | hi
  · have hmod : ((i + 1 : Fin 8) : ℕ) = (i : ℕ) + 1 := by
      change (i.val + 1) % 8 = i.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    have hcast : ((i + 1 : Fin 8) : ℝ) = (i : ℝ) + 1 := by exact_mod_cast hmod
    rw [hcast]
    ring_nf
  · have hi7 : i = ⟨7, by decide⟩ := Fin.ext hi
    subst hi7
    have hangle : (φ + Real.pi / 4) - (((⟨7, by decide⟩ + 1 : Fin 8) : ℕ) : ℝ) * (Real.pi / 4) =
        (φ - (((⟨7, by decide⟩ : Fin 8) : ℕ) : ℝ) * (Real.pi / 4)) + 2 * Real.pi := by
      norm_num
      ring
    rw [hangle, Real.cos_add_two_pi]

private lemma sum_eightArcWeight_shift (φ : ℝ) :
    (∑ i : Fin 8, eightArcWeight (φ + Real.pi / 4) i) = ∑ i : Fin 8, eightArcWeight φ i := by
  have h0 : eightArcWeight (φ + Real.pi / 4) 1 = eightArcWeight φ 0 := eightArcWeight_shift φ 0
  have h1 : eightArcWeight (φ + Real.pi / 4) 2 = eightArcWeight φ 1 := eightArcWeight_shift φ 1
  have h2 : eightArcWeight (φ + Real.pi / 4) 3 = eightArcWeight φ 2 := eightArcWeight_shift φ 2
  have h3 : eightArcWeight (φ + Real.pi / 4) 4 = eightArcWeight φ 3 := eightArcWeight_shift φ 3
  have h4 : eightArcWeight (φ + Real.pi / 4) 5 = eightArcWeight φ 4 := eightArcWeight_shift φ 4
  have h5 : eightArcWeight (φ + Real.pi / 4) 6 = eightArcWeight φ 5 := eightArcWeight_shift φ 5
  have h6 : eightArcWeight (φ + Real.pi / 4) 7 = eightArcWeight φ 6 := eightArcWeight_shift φ 6
  have h7 : eightArcWeight (φ + Real.pi / 4) 0 = eightArcWeight φ 7 := eightArcWeight_shift φ 7
  rw [Fin.sum_univ_eight, Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6, h7]
  ring

private lemma sum_eightArcWeight_shift_nat (k : ℕ) (φ : ℝ) :
    (∑ i : Fin 8, eightArcWeight (φ + (k : ℝ) * (Real.pi / 4)) i) =
      ∑ i : Fin 8, eightArcWeight φ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, show φ + ((k : ℝ) + 1) * (Real.pi / 4) =
      (φ + (k : ℝ) * (Real.pi / 4)) + Real.pi / 4 by ring, sum_eightArcWeight_shift, ih]

private lemma dirHatTransition_eight_mid_zero {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 4)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ 4) (i : Fin 8) (hi : (i : ℕ) = k) :
    dirHatTransition 8 φ i = 0 := by
  rw [dirHatTransition_def, eight_angle_cast, hi, circularAngleDist_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_real1 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_real2 : (k : ℝ) ≤ 4 := by exact_mod_cast hk2
  have hsub_nonpos : φ - (k : ℝ) * (Real.pi / 4) ≤ 0 := by nlinarith
  rw [abs_of_nonpos hsub_nonpos, neg_sub]
  split_ifs
  · exact angularHatWeight_eq_zero_of_ge (by nlinarith)
  · exfalso
    nlinarith

private lemma dirHatTransition_eight_high_zero {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 4)
    {k : ℕ} (hk1 : 5 ≤ k) (hk2 : k ≤ 7) (i : Fin 8) (hi : (i : ℕ) = k) :
    dirHatTransition 8 φ i = 0 := by
  rw [dirHatTransition_def, eight_angle_cast, hi, circularAngleDist_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_real1 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_real2 : (k : ℝ) ≤ 7 := by exact_mod_cast hk2
  have hsub_neg : φ - (k : ℝ) * (Real.pi / 4) < 0 := by nlinarith
  rw [abs_of_neg hsub_neg, neg_sub]
  split_ifs
  · exfalso
    nlinarith
  · exact angularHatWeight_eq_zero_of_ge (by nlinarith)

private lemma sum_dirHatTransition_eight_sector {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < Real.pi / 4) :
    (∑ i : Fin 8, dirHatTransition 8 φ i) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Fin.sum_univ_eight]
  have h0 : dirHatTransition 8 φ 0 = 1 - 4 / Real.pi * φ := by
    rw [dirHatTransition_def, eight_angle_cast, circularAngleDist_def]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg hφ0]
    split_ifs
    · exact angularHatWeight_eq_of_le hφ1.le
    · exfalso
      linarith
  have h1 : dirHatTransition 8 φ 1 = 1 - 4 / Real.pi * (Real.pi / 4 - φ) := by
    rw [dirHatTransition_def, eight_angle_cast, circularAngleDist_def]
    simp only [Fin.val_one, Nat.cast_one, one_mul]
    rw [abs_of_nonpos (by linarith), neg_sub]
    split_ifs
    · exact angularHatWeight_eq_of_le (by linarith)
    · exfalso
      linarith
  have h2 : dirHatTransition 8 φ 2 = 0 :=
    dirHatTransition_eight_mid_zero hφ0 hφ1 (by omega) (by omega) 2 rfl
  have h3 : dirHatTransition 8 φ 3 = 0 :=
    dirHatTransition_eight_mid_zero hφ0 hφ1 (by omega) (by omega) 3 rfl
  have h4 : dirHatTransition 8 φ 4 = 0 :=
    dirHatTransition_eight_mid_zero hφ0 hφ1 (by omega) (by omega) 4 rfl
  have h5 : dirHatTransition 8 φ 5 = 0 :=
    dirHatTransition_eight_high_zero hφ0 hφ1 (by omega) (by omega) 5 rfl
  have h6 : dirHatTransition 8 φ 6 = 0 :=
    dirHatTransition_eight_high_zero hφ0 hφ1 (by omega) (by omega) 6 rfl
  have h7 : dirHatTransition 8 φ 7 = 0 :=
    dirHatTransition_eight_high_zero hφ0 hφ1 (by omega) (by omega) 7 rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  field_simp
  ring

/-- Eight-direction stochastic partition of unity: for every angle `θ ∈ [0, 2π)`, the eight
circular hat-function transition weights sum to `1`. -/
theorem sum_dirHatTransition_eight_eq_one {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    (∑ i : Fin 8, dirHatTransition 8 θ i) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hstep : 0 < Real.pi / 4 := by positivity
  set k : ℕ := Nat.floor (θ / (Real.pi / 4))
  set φ : ℝ := θ - (k : ℝ) * (Real.pi / 4)
  have hk_le : (k : ℝ) ≤ θ / (Real.pi / 4) := Nat.floor_le (div_nonneg hθ.1 hstep.le)
  have hk_lt : θ / (Real.pi / 4) < (k : ℝ) + 1 := Nat.lt_floor_add_one (θ / (Real.pi / 4))
  have hφ0 : 0 ≤ φ := sub_nonneg.mpr ((le_div_iff₀ hstep).mp hk_le)
  have hφ1 : φ < Real.pi / 4 := by
    have hk_mul : θ < ((k : ℝ) + 1) * (Real.pi / 4) := (div_lt_iff₀ hstep).mp hk_lt
    dsimp only [φ]
    linarith
  have hφ_mem : φ ∈ Set.Ico 0 (2 * Real.pi) := ⟨hφ0, by linarith⟩
  have hθ_eq : θ = φ + (k : ℝ) * (Real.pi / 4) := by dsimp only [φ]; ring
  have hlink : ∀ (ψ : ℝ), ψ ∈ Set.Ico 0 (2 * Real.pi) →
      (∑ i : Fin 8, dirHatTransition 8 ψ i) = ∑ i : Fin 8, eightArcWeight ψ i := by
    intro ψ hψ
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dirHatTransition_eq_arccos_inner hψ i, eightArcWeight, eight_angle_cast]
  rw [hlink θ hθ, hθ_eq, sum_eightArcWeight_shift_nat k φ, ← hlink φ hφ_mem]
  exact sum_dirHatTransition_eight_sector hφ0 hφ1

/-- Linear-difference hat transition weight using `|θ - θ_i|` without circular wrap-around. -/
noncomputable def naiveAbsHatTransition (N_d : ℕ) (θ : ℝ) (i : Fin N_d) : ℝ :=
  angularHatWeight |θ - (i : ℝ) / (N_d : ℝ) * (2 * Real.pi)|

/-- Unfolding lemma for `naiveAbsHatTransition`. -/
theorem naiveAbsHatTransition_def (N_d : ℕ) (θ : ℝ) (i : Fin N_d) :
    naiveAbsHatTransition N_d θ i =
      angularHatWeight |θ - (i : ℝ) / (N_d : ℝ) * (2 * Real.pi)| := rfl

/-- Evaluation lemma for `naiveAbsHatTransition`. -/
@[simp, grind =]
theorem naiveAbsHatTransition_apply (N_d : ℕ) (θ : ℝ) (i : Fin N_d) :
    naiveAbsHatTransition N_d θ i =
      angularHatWeight |θ - (i : ℝ) / (N_d : ℝ) * (2 * Real.pi)| := rfl

private lemma naiveAbsHatTransition_eight_wrap_zero {k : ℕ} (hk : k ≤ 6)
    (i : Fin 8) (hi : (i : ℕ) = k) :
    naiveAbsHatTransition 8 (15 * Real.pi / 8) i = 0 := by
  rw [naiveAbsHatTransition_def, eight_angle_cast, hi]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_real : (k : ℝ) ≤ 6 := by exact_mod_cast hk
  have hsub : 15 * Real.pi / 8 - (k : ℝ) * (Real.pi / 4) =
      (15 - 2 * (k : ℝ)) * Real.pi / 8 := by ring
  rw [hsub, abs_of_nonneg (by nlinarith)]
  exact angularHatWeight_eq_zero_of_ge (by nlinarith)

/-- Wrap-around counterexample: at `θ = 15π / 8`, the naive linear-difference hat weights sum
to `1 / 2` instead of `1` because the wrap-around neighbor `i = 0` (`θ_0 = 0`) is missed. -/
theorem sum_naiveAbsHatTransition_eight_at_wrap :
    (∑ i : Fin 8, naiveAbsHatTransition 8 (15 * Real.pi / 8) i) = 1 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Fin.sum_univ_eight]
  have h0 := naiveAbsHatTransition_eight_wrap_zero (by omega) 0 rfl
  have h1 := naiveAbsHatTransition_eight_wrap_zero (by omega) 1 rfl
  have h2 := naiveAbsHatTransition_eight_wrap_zero (by omega) 2 rfl
  have h3 := naiveAbsHatTransition_eight_wrap_zero (by omega) 3 rfl
  have h4 := naiveAbsHatTransition_eight_wrap_zero (by omega) 4 rfl
  have h5 := naiveAbsHatTransition_eight_wrap_zero (by omega) 5 rfl
  have h6 := naiveAbsHatTransition_eight_wrap_zero (by omega) 6 rfl
  have h7 : naiveAbsHatTransition 8 (15 * Real.pi / 8) 7 = 1 / 2 := by
    rw [naiveAbsHatTransition_def, eight_angle_cast]
    have hval : ((7 : Fin 8) : ℝ) = 7 := by simp
    rw [hval, show 15 * Real.pi / 8 - 7 * (Real.pi / 4) = Real.pi / 8 by ring,
      abs_of_pos (by positivity), angularHatWeight_eq_of_le (by linarith)]
    field_simp
    norm_num
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  norm_num

/-- At `θ = 15π / 8`, the naive linear-difference hat transition weights fail to sum to `1`. -/
theorem sum_naiveAbsHatTransition_eight_at_wrap_ne_one :
    (∑ i : Fin 8, naiveAbsHatTransition 8 (15 * Real.pi / 8) i) ≠ 1 := by
  rw [sum_naiveAbsHatTransition_eight_at_wrap]
  norm_num

/-- With circular angular distance, the weight at `θ = 15π / 8` and `i = 0` is `1 / 2`. -/
theorem dirHatTransition_eight_at_wrap_zero :
    dirHatTransition 8 (15 * Real.pi / 8) 0 = 1 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [dirHatTransition_def, eight_angle_cast, circularAngleDist_def]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero,
    abs_of_pos (by positivity : 0 < 15 * Real.pi / 8)]
  split_ifs
  · exfalso
    linarith
  · rw [show 2 * Real.pi - 15 * Real.pi / 8 = Real.pi / 8 by ring,
      angularHatWeight_eq_of_le (by linarith)]
    field_simp
    norm_num

/-- With circular angular distance, the eight-direction row sum at `θ = 15π / 8` equals `1`. -/
theorem sum_dirHatTransition_eight_at_wrap :
    (∑ i : Fin 8, dirHatTransition 8 (15 * Real.pi / 8) i) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  exact sum_dirHatTransition_eight_eq_one ⟨by positivity, by linarith⟩

/-! ### Geometrical Preferred Direction and Environment Transition Matrix -/

/-- Unnormalized geometrical preferred direction `(1 - d_E) u_E + (1 - d_W) u_W` combining
exit attraction and wall-collision avoidance. -/
noncomputable def geomPreferredVec (dE dW : ℝ) (uE uW : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 - dE) • uE + (1 - dW) • uW

/-- Unfolding lemma for `geomPreferredVec`. -/
theorem geomPreferredVec_def (dE dW : ℝ) (uE uW : EuclideanSpace ℝ (Fin 2)) :
    geomPreferredVec dE dW uE uW = (1 - dE) • uE + (1 - dW) • uW := rfl

/-- Coordinate evaluation for `geomPreferredVec`. -/
@[simp, grind =]
theorem geomPreferredVec_apply (dE dW : ℝ) (uE uW : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    geomPreferredVec dE dW uE uW j = (1 - dE) * uE j + (1 - dW) * uW j := by
  simp [geomPreferredVec]

/-- Normalized geometrical preferred unit direction vector `u_G`. -/
noncomputable def geomPreferredDir (dE dW : ℝ) (uE uW : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (‖geomPreferredVec dE dW uE uW‖)⁻¹ • geomPreferredVec dE dW uE uW

/-- Unfolding lemma for `geomPreferredDir`. -/
theorem geomPreferredDir_def (dE dW : ℝ) (uE uW : EuclideanSpace ℝ (Fin 2)) :
    geomPreferredDir dE dW uE uW =
      (‖geomPreferredVec dE dW uE uW‖)⁻¹ • geomPreferredVec dE dW uE uW := rfl

/-- Coordinate evaluation for `geomPreferredDir`. -/
@[simp, grind =]
theorem geomPreferredDir_apply (dE dW : ℝ) (uE uW : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    geomPreferredDir dE dW uE uW j =
      (‖geomPreferredVec dE dW uE uW‖)⁻¹ * geomPreferredVec dE dW uE uW j := by
  simp [geomPreferredDir]

/-- Whenever `geomPreferredVec dE dW uE uW ≠ 0`, `geomPreferredDir dE dW uE uW` has norm `1`. -/
theorem norm_geomPreferredDir_eq_one {dE dW : ℝ} {uE uW : EuclideanSpace ℝ (Fin 2)}
    (hne : geomPreferredVec dE dW uE uW ≠ 0) :
    ‖geomPreferredDir dE dW uE uW‖ = 1 := by
  rw [geomPreferredDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- Environment transition probability from preferred unit direction `u_G` to discrete
direction `i : Fin N_d`. -/
noncomputable def envTransition (N_d : ℕ) (uG : EuclideanSpace ℝ (Fin 2)) (i : Fin N_d) : ℝ :=
  angularHatWeight
    (Real.arccos (inner ℝ uG (unitCircleVec ((i : ℝ) / (N_d : ℝ) * (2 * Real.pi)))))

/-- Unfolding lemma for `envTransition`. -/
theorem envTransition_def (N_d : ℕ) (uG : EuclideanSpace ℝ (Fin 2)) (i : Fin N_d) :
    envTransition N_d uG i =
      angularHatWeight
        (Real.arccos (inner ℝ uG (unitCircleVec ((i : ℝ) / (N_d : ℝ) * (2 * Real.pi))))) := rfl

/-- Evaluation lemma for `envTransition`. -/
@[simp, grind =]
theorem envTransition_apply (N_d : ℕ) (uG : EuclideanSpace ℝ (Fin 2)) (i : Fin N_d) :
    envTransition N_d uG i =
      angularHatWeight
        (Real.arccos (inner ℝ uG (unitCircleVec ((i : ℝ) / (N_d : ℝ) * (2 * Real.pi))))) := rfl

/-- Every environment transition probability is nonnegative. -/
theorem envTransition_nonneg (N_d : ℕ) (uG : EuclideanSpace ℝ (Fin 2)) (i : Fin N_d) :
    0 ≤ envTransition N_d uG i :=
  angularHatWeight_nonneg _

/-- Every environment transition probability is at most `1`. -/
theorem envTransition_le_one (N_d : ℕ) (uG : EuclideanSpace ℝ (Fin 2)) (i : Fin N_d) :
    envTransition N_d uG i ≤ 1 :=
  angularHatWeight_le_one (Real.arccos_nonneg _)

/-- When `u_G = unitCircleVec θ_G` with `θ_G ∈ [0, 2π)`, `envTransition N_d u_G i` agrees with
`dirHatTransition N_d θ_G i`. -/
theorem envTransition_eq_dirHatTransition (N_d : ℕ) {θG : ℝ}
    (hθG : θG ∈ Set.Ico 0 (2 * Real.pi)) (i : Fin N_d) :
    envTransition N_d (unitCircleVec θG) i = dirHatTransition N_d θG i :=
  (dirHatTransition_eq_arccos_inner hθG i).symm

/-- For `N_d = 8` and any unit vector `u_G` in `ℝ²`, the environment transition probabilities sum
to `1`. -/
theorem sum_envTransition_eight_eq_one {uG : EuclideanSpace ℝ (Fin 2)} (huG : ‖uG‖ = 1) :
    (∑ i : Fin 8, envTransition 8 uG i) = 1 := by
  rcases exists_unitCircleVec_of_norm_eq_one huG with ⟨θG, hθG, rfl⟩
  simp_rw [envTransition_eq_dirHatTransition 8 hθG]
  exact sum_dirHatTransition_eight_eq_one hθG

/-- For `N_d = 8` and any nonzero geometrical preferred vector, the environment transition
probabilities along `geomPreferredDir` sum to `1`. -/
theorem sum_envTransition_eight_geomPreferredDir_eq_one {dE dW : ℝ}
    {uE uW : EuclideanSpace ℝ (Fin 2)} (hne : geomPreferredVec dE dW uE uW ≠ 0) :
    (∑ i : Fin 8, envTransition 8 (geomPreferredDir dE dW uE uW) i) = 1 :=
  sum_envTransition_eight_eq_one (norm_geomPreferredDir_eq_one hne)

/-! ### Interaction-Based Preferred Direction, Transition Tensor, and Exact Derivatives -/

/-- Discrete direction index `C ∈ {h - 1, h, h + 1}` minimizing the directional density
derivative `gradRhoDir` for candidate direction `h : Fin N_d`. -/
noncomputable def congestionAvoidIdx (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ) (h : Fin N_d) :
    Fin N_d :=
  let step : Fin N_d := ⟨1 % N_d, Nat.mod_lt 1 h.pos⟩
  if gradRhoDir h ≤ gradRhoDir (h - step) then
    if gradRhoDir h ≤ gradRhoDir (h + step) then h else h + step
  else
    if gradRhoDir (h - step) ≤ gradRhoDir (h + step) then h - step else h + step

/-- Unfolding lemma for `congestionAvoidIdx`. -/
theorem congestionAvoidIdx_def (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ) (h : Fin N_d) :
    congestionAvoidIdx N_d gradRhoDir h =
      let step : Fin N_d := ⟨1 % N_d, Nat.mod_lt 1 h.pos⟩
      if gradRhoDir h ≤ gradRhoDir (h - step) then
        if gradRhoDir h ≤ gradRhoDir (h + step) then h else h + step
      else
        if gradRhoDir (h - step) ≤ gradRhoDir (h + step) then h - step else h + step := rfl

/-- The congestion-avoidance index `congestionAvoidIdx N_d gradRhoDir h` belongs to
`{h - 1, h, h + 1}`. -/
theorem congestionAvoidIdx_mem (N_d : ℕ) [NeZero N_d] (gradRhoDir : Fin N_d → ℝ) (h : Fin N_d) :
    congestionAvoidIdx N_d gradRhoDir h ∈ ({h - 1, h, h + 1} : Finset (Fin N_d)) := by
  have hstep : (⟨1 % N_d, Nat.mod_lt 1 h.pos⟩ : Fin N_d) = 1 :=
    Fin.ext (Fin.val_one' N_d).symm
  rw [congestionAvoidIdx_def]
  dsimp only
  rw [hstep]
  split_ifs <;> simp

/-- The congestion-avoidance index minimizes `gradRhoDir` over `{h - 1, h, h + 1}`. -/
theorem congestionAvoidIdx_le (N_d : ℕ) [NeZero N_d] (gradRhoDir : Fin N_d → ℝ) (h : Fin N_d)
    {j : Fin N_d} (hj : j ∈ ({h - 1, h, h + 1} : Finset (Fin N_d))) :
    gradRhoDir (congestionAvoidIdx N_d gradRhoDir h) ≤ gradRhoDir j := by
  have hstep : (⟨1 % N_d, Nat.mod_lt 1 h.pos⟩ : Fin N_d) = 1 :=
    Fin.ext (Fin.val_one' N_d).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rw [congestionAvoidIdx_def]
  dsimp only
  rw [hstep]
  split_ifs <;> rcases hj with rfl | rfl | rfl <;> linarith

/-- Unit congestion-avoidance direction vector `u_C(θ_h, ρ)` in `ℝ²`. -/
noncomputable def congestionAvoidDir (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ) (h : Fin N_d) :
    EuclideanSpace ℝ (Fin 2) :=
  unitCircleVec (dirAngle N_d (congestionAvoidIdx N_d gradRhoDir h))

/-- Unfolding lemma for `congestionAvoidDir`. -/
theorem congestionAvoidDir_def (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ) (h : Fin N_d) :
    congestionAvoidDir N_d gradRhoDir h =
      unitCircleVec (dirAngle N_d (congestionAvoidIdx N_d gradRhoDir h)) := rfl

/-- Coordinate evaluation for `congestionAvoidDir`. -/
@[simp, grind =]
theorem congestionAvoidDir_apply (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ) (h : Fin N_d) (j : Fin 2) :
    congestionAvoidDir N_d gradRhoDir h j =
      unitCircleVec (dirAngle N_d (congestionAvoidIdx N_d gradRhoDir h)) j := rfl

/-- The congestion-avoidance direction vector has unit norm. -/
@[simp]
theorem norm_congestionAvoidDir (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ) (h : Fin N_d) :
    ‖congestionAvoidDir N_d gradRhoDir h‖ = 1 :=
  norm_unitCircleVec _

/-- Unnormalized interaction-based preferred direction `ε u_F + (1 - ε) u_C` weighting
stream-following (`u_F`) against congestion avoidance (`u_C`) by stress level `ε`. -/
noncomputable def interactionPreferredVec (ε : ℝ) (uF uC : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ε • uF + (1 - ε) • uC

/-- Unfolding lemma for `interactionPreferredVec`. -/
theorem interactionPreferredVec_def (ε : ℝ) (uF uC : EuclideanSpace ℝ (Fin 2)) :
    interactionPreferredVec ε uF uC = ε • uF + (1 - ε) • uC := rfl

/-- Coordinate evaluation for `interactionPreferredVec`. -/
@[simp, grind =]
theorem interactionPreferredVec_apply (ε : ℝ) (uF uC : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    interactionPreferredVec ε uF uC j = ε * uF j + (1 - ε) * uC j := by
  simp [interactionPreferredVec]

/-- Normalized interaction-based preferred unit direction `u_P(ε)`. -/
noncomputable def interactionPreferredDir (ε : ℝ) (uF uC : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (‖interactionPreferredVec ε uF uC‖)⁻¹ • interactionPreferredVec ε uF uC

/-- Unfolding lemma for `interactionPreferredDir`. -/
theorem interactionPreferredDir_def (ε : ℝ) (uF uC : EuclideanSpace ℝ (Fin 2)) :
    interactionPreferredDir ε uF uC =
      (‖interactionPreferredVec ε uF uC‖)⁻¹ • interactionPreferredVec ε uF uC := rfl

/-- Coordinate evaluation for `interactionPreferredDir`. -/
@[simp, grind =]
theorem interactionPreferredDir_apply (ε : ℝ) (uF uC : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    interactionPreferredDir ε uF uC j =
      (‖interactionPreferredVec ε uF uC‖)⁻¹ * interactionPreferredVec ε uF uC j := by
  simp [interactionPreferredDir]

/-- Squared norm polynomial `ε² + (1 - ε)² + 2 ε (1 - ε) c` for unit vectors with inner
product `c`. -/
noncomputable def interactionWeightNormSq (ε c : ℝ) : ℝ :=
  ε ^ 2 + (1 - ε) ^ 2 + 2 * ε * (1 - ε) * c

/-- Unfolding lemma for `interactionWeightNormSq`. -/
theorem interactionWeightNormSq_def (ε c : ℝ) :
    interactionWeightNormSq ε c = ε ^ 2 + (1 - ε) ^ 2 + 2 * ε * (1 - ε) * c := rfl

/-- Expanded polynomial form `-2 ε² c + 2 ε c + 2 ε² - 2 ε + 1` of
`interactionWeightNormSq ε c`. -/
theorem interactionWeightNormSq_eq_expanded (ε c : ℝ) :
    interactionWeightNormSq ε c = -2 * ε ^ 2 * c + 2 * ε * c + 2 * ε ^ 2 - 2 * ε + 1 := by
  rw [interactionWeightNormSq_def]
  ring

/-- For unit vectors `u_F` and `u_C`,
`‖ε u_F + (1 - ε) u_C‖² = interactionWeightNormSq ε (u_F · u_C)`. -/
theorem norm_sq_interactionPreferredVec_eq {ε : ℝ} {uF uC : EuclideanSpace ℝ (Fin 2)}
    (huF : ‖uF‖ = 1) (huC : ‖uC‖ = 1) :
    ‖interactionPreferredVec ε uF uC‖ ^ 2 = interactionWeightNormSq ε (inner ℝ uF uC) := by
  rw [interactionPreferredVec_def, interactionWeightNormSq_def, norm_add_sq_real,
    norm_smul, norm_smul, inner_smul_left, inner_smul_right, huF, huC]
  simp only [Real.norm_eq_abs, sq_abs, starRingEnd_apply, star_trivial, mul_one]
  ring

/-- For `ε ∈ [0, 1]` and `c ∈ [-1, 1]`, `interactionWeightNormSq ε c` is nonnegative. -/
theorem interactionWeightNormSq_nonneg {ε c : ℝ}
    (hε : ε ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc (-1) 1) :
    0 ≤ interactionWeightNormSq ε c := by
  have hdecomp : interactionWeightNormSq ε c = (2 * ε - 1) ^ 2 + 2 * ε * (1 - ε) * (1 + c) := by
    rw [interactionWeightNormSq_def]
    ring
  rw [hdecomp]
  have h1 : 0 ≤ (2 * ε - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * ε * (1 - ε) * (1 + c) := by
    have hε0 : 0 ≤ ε := hε.1
    have hε1 : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
    have hc1 : 0 ≤ 1 + c := by linarith [hc.1]
    positivity
  linarith

/-- For `ε ∈ [0, 1]` and `c ∈ [-1, 1]`, `interactionWeightNormSq ε c` is strictly positive
unless `ε = 1 / 2` and `c = -1` simultaneously. -/
theorem interactionWeightNormSq_pos {ε c : ℝ}
    (hε : ε ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc (-1) 1) (hne : ¬ (ε = 1 / 2 ∧ c = -1)) :
    0 < interactionWeightNormSq ε c := by
  have hdecomp : interactionWeightNormSq ε c = (2 * ε - 1) ^ 2 + 2 * ε * (1 - ε) * (1 + c) := by
    rw [interactionWeightNormSq_def]
    ring
  rw [hdecomp]
  have h1 : 0 ≤ (2 * ε - 1) ^ 2 := sq_nonneg _
  have hε0 : 0 ≤ ε := hε.1
  have hε1 : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  have hc1 : 0 ≤ 1 + c := by linarith [hc.1]
  have h2 : 0 ≤ 2 * ε * (1 - ε) * (1 + c) := by positivity
  by_cases hhalf : ε = 1 / 2
  · have hc_ne : c ≠ -1 := fun hc_eq ↦ hne ⟨hhalf, hc_eq⟩
    have hc_pos : 0 < 1 + c := lt_of_le_of_ne hc1 (fun h ↦ hc_ne (by linarith))
    have h2_pos : 0 < 2 * ε * (1 - ε) * (1 + c) := by rw [hhalf]; positivity
    linarith
  · have h1_pos : 0 < (2 * ε - 1) ^ 2 := sq_pos_of_ne_zero (fun h ↦ hhalf (by linarith))
    linarith

/-- Unit vectors `u_F` and `u_C` produce a nonzero `interactionPreferredVec ε u_F u_C` whenever
`ε ∈ [0, 1]` and `¬ (ε = 1 / 2 ∧ inner ℝ uF uC = -1)`. -/
theorem interactionPreferredVec_ne_zero {ε : ℝ} {uF uC : EuclideanSpace ℝ (Fin 2)}
    (huF : ‖uF‖ = 1) (huC : ‖uC‖ = 1) (hε : ε ∈ Set.Icc 0 1)
    (hne : ¬ (ε = 1 / 2 ∧ inner ℝ uF uC = -1)) :
    interactionPreferredVec ε uF uC ≠ 0 := by
  have hc : inner ℝ uF uC ∈ Set.Icc (-1) 1 := by
    have habs : |inner ℝ uF uC| ≤ 1 := by
      simpa [huF, huC] using abs_real_inner_le_norm uF uC
    exact abs_le.mp habs
  have hpos : 0 < interactionWeightNormSq ε (inner ℝ uF uC) :=
    interactionWeightNormSq_pos hε hc hne
  intro hzero
  have hsq := norm_sq_interactionPreferredVec_eq (ε := ε) huF huC
  rw [hzero, norm_zero, zero_pow (by norm_num)] at hsq
  linarith

/-- Whenever `interactionPreferredVec ε u_F u_C ≠ 0`, `interactionPreferredDir ε u_F u_C` has norm
`1`. -/
theorem norm_interactionPreferredDir_eq_one {ε : ℝ} {uF uC : EuclideanSpace ℝ (Fin 2)}
    (hne : interactionPreferredVec ε uF uC ≠ 0) :
    ‖interactionPreferredDir ε uF uC‖ = 1 := by
  rw [interactionPreferredDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- Explicit inner product formula `u_P(ε) · u_i` for unit vectors `u_F` and `u_C`. -/
theorem inner_interactionPreferredDir_eq {ε : ℝ} {uF uC ui : EuclideanSpace ℝ (Fin 2)}
    (huF : ‖uF‖ = 1) (huC : ‖uC‖ = 1) (hne : interactionPreferredVec ε uF uC ≠ 0) :
    inner ℝ ((‖interactionPreferredVec ε uF uC‖)⁻¹ • interactionPreferredVec ε uF uC) ui =
      (ε * inner ℝ uF ui + (1 - ε) * inner ℝ uC ui) /
        Real.sqrt (interactionWeightNormSq ε (inner ℝ uF uC)) := by
  have hnorm_pos : 0 < ‖interactionPreferredVec ε uF uC‖ := norm_pos_iff.mpr hne
  have hsqrt : Real.sqrt (interactionWeightNormSq ε (inner ℝ uF uC)) =
      ‖interactionPreferredVec ε uF uC‖ := by
    rw [← norm_sq_interactionPreferredVec_eq huF huC, Real.sqrt_sq hnorm_pos.le]
  rw [hsqrt, inner_smul_left, interactionPreferredVec_def, inner_add_left, inner_smul_left,
    inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  rw [inv_mul_eq_div]

/-- Inner product `u_P(ε) · u_i` between the interaction preferred unit direction and `u_i`,
expressed explicitly as a function of the stress parameter `ε`. -/
noncomputable def interactionDot (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : ℝ :=
  (ε * inner ℝ uF ui + (1 - ε) * inner ℝ uC ui) /
    Real.sqrt (interactionWeightNormSq ε (inner ℝ uF uC))

/-- Unfolding lemma for `interactionDot`. -/
theorem interactionDot_def (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    interactionDot uF uC ui ε =
      (ε * inner ℝ uF ui + (1 - ε) * inner ℝ uC ui) /
        Real.sqrt (interactionWeightNormSq ε (inner ℝ uF uC)) := rfl

/-- Evaluation lemma for `interactionDot`. -/
@[simp, grind =]
theorem interactionDot_apply (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    interactionDot uF uC ui ε =
      (ε * inner ℝ uF ui + (1 - ε) * inner ℝ uC ui) /
        Real.sqrt (interactionWeightNormSq ε (inner ℝ uF uC)) := rfl

/-- `interactionDot u_F u_C u_i ε` equals `inner ℝ (interactionPreferredDir ε u_F u_C) u_i` for
unit vectors `u_F, u_C`. -/
theorem interactionDot_eq_inner {ε : ℝ} {uF uC ui : EuclideanSpace ℝ (Fin 2)}
    (huF : ‖uF‖ = 1) (huC : ‖uC‖ = 1) (hne : interactionPreferredVec ε uF uC ≠ 0) :
    interactionDot uF uC ui ε = inner ℝ (interactionPreferredDir ε uF uC) ui := by
  rw [interactionDot_def, interactionPreferredDir_def,
    ← inner_interactionPreferredDir_eq huF huC hne]

/-- For unit vectors `u_F, u_C, u_i` with `interactionPreferredVec ε u_F u_C ≠ 0`,
`|interactionDot u_F u_C u_i ε| ≤ 1`. -/
theorem abs_interactionDot_le_one {ε : ℝ} {uF uC ui : EuclideanSpace ℝ (Fin 2)}
    (huF : ‖uF‖ = 1) (huC : ‖uC‖ = 1) (hui : ‖ui‖ = 1)
    (hne : interactionPreferredVec ε uF uC ≠ 0) :
    |interactionDot uF uC ui ε| ≤ 1 := by
  rw [interactionDot_eq_inner huF huC hne]
  simpa [norm_interactionPreferredDir_eq_one hne, hui] using
    abs_real_inner_le_norm (interactionPreferredDir ε uF uC) ui

/-- Stress-dependent peer interaction transition weight `B_{hk}^i(ε)` between stream
direction `u_F`, congestion-avoidance direction `u_C`, and test direction `u_i`. -/
noncomputable def interactionTransition (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : ℝ :=
  if Real.arccos (interactionDot uF uC ui ε) ≤ Real.pi / 4 then
    1 - 4 / Real.pi * Real.arccos (interactionDot uF uC ui ε)
  else 0

/-- Unfolding lemma for `interactionTransition`. -/
theorem interactionTransition_def (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    interactionTransition uF uC ui ε =
      if Real.arccos (interactionDot uF uC ui ε) ≤ Real.pi / 4 then
        1 - 4 / Real.pi * Real.arccos (interactionDot uF uC ui ε)
      else 0 := rfl

/-- Evaluation lemma for `interactionTransition`. -/
@[simp, grind =]
theorem interactionTransition_apply (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    interactionTransition uF uC ui ε =
      if Real.arccos (interactionDot uF uC ui ε) ≤ Real.pi / 4 then
        1 - 4 / Real.pi * Real.arccos (interactionDot uF uC ui ε)
      else 0 := rfl

/-- Equivalence between `interactionTransition` and `angularHatWeight ∘ arccos ∘ interactionDot`. -/
theorem interactionTransition_eq_angularHatWeight
    (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    interactionTransition uF uC ui ε =
      angularHatWeight (Real.arccos (interactionDot uF uC ui ε)) := by
  rw [interactionTransition_def, angularHatWeight_eq_ite]

/-- Every peer interaction transition weight is nonnegative. -/
theorem interactionTransition_nonneg (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    0 ≤ interactionTransition uF uC ui ε := by
  rw [interactionTransition_eq_angularHatWeight]
  exact angularHatWeight_nonneg _

/-- Every peer interaction transition weight is at most `1`. -/
theorem interactionTransition_le_one (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    interactionTransition uF uC ui ε ≤ 1 := by
  rw [interactionTransition_eq_angularHatWeight]
  exact angularHatWeight_le_one (Real.arccos_nonneg _)

/-- Eight-direction stochastic partition of unity for peer interactions: for unit vectors
`u_F, u_C` with `interactionPreferredVec ε u_F u_C ≠ 0`, the eight transition weights sum to
`1`. -/
theorem sum_interactionTransition_eight_eq_one {ε : ℝ} {uF uC : EuclideanSpace ℝ (Fin 2)}
    (huF : ‖uF‖ = 1) (huC : ‖uC‖ = 1) (hne : interactionPreferredVec ε uF uC ≠ 0) :
    (∑ i : Fin 8,
      interactionTransition uF uC (unitCircleVec ((i : ℝ) / 8 * (2 * Real.pi))) ε) = 1 := by
  have hterm : ∀ i : Fin 8,
      interactionTransition uF uC (unitCircleVec ((i : ℝ) / 8 * (2 * Real.pi))) ε =
        envTransition 8 (interactionPreferredDir ε uF uC) i := by
    intro i
    rw [interactionTransition_eq_angularHatWeight, interactionDot_eq_inner huF huC hne,
      envTransition_def]
    norm_num
  simp_rw [hterm]
  exact sum_envTransition_eight_eq_one (norm_interactionPreferredDir_eq_one hne)

/-- Full peer interaction transition tensor `B_{hk}^i(ε)` for candidate direction `h`,
field direction `k`, and test direction `i`. -/
noncomputable def interactionTransitionTensor (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ)
    (ε : ℝ) (h k i : Fin N_d) : ℝ :=
  interactionTransition
    (unitCircleVec (dirAngle N_d k))
    (congestionAvoidDir N_d gradRhoDir h)
    (unitCircleVec (dirAngle N_d i))
    ε

/-- Unfolding lemma for `interactionTransitionTensor`. -/
theorem interactionTransitionTensor_def (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ)
    (ε : ℝ) (h k i : Fin N_d) :
    interactionTransitionTensor N_d gradRhoDir ε h k i =
      interactionTransition
        (unitCircleVec (dirAngle N_d k))
        (congestionAvoidDir N_d gradRhoDir h)
        (unitCircleVec (dirAngle N_d i))
        ε := rfl

/-- Evaluation lemma for `interactionTransitionTensor`. -/
@[simp, grind =]
theorem interactionTransitionTensor_apply (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ)
    (ε : ℝ) (h k i : Fin N_d) :
    interactionTransitionTensor N_d gradRhoDir ε h k i =
      interactionTransition
        (unitCircleVec (dirAngle N_d k))
        (congestionAvoidDir N_d gradRhoDir h)
        (unitCircleVec (dirAngle N_d i))
        ε := rfl

/-- Every entry of the peer interaction transition tensor lies in `[0, 1]`. -/
theorem interactionTransitionTensor_nonneg (N_d : ℕ) (gradRhoDir : Fin N_d → ℝ)
    (ε : ℝ) (h k i : Fin N_d) :
    0 ≤ interactionTransitionTensor N_d gradRhoDir ε h k i :=
  interactionTransition_nonneg _ _ _ _

/-- Eight-direction stochastic row sum `∑ i, B_{hk}^i(ε) = 1` for the peer interaction
transition tensor. -/
theorem sum_interactionTransitionTensor_eight_eq_one (gradRhoDir : Fin 8 → ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) (h k : Fin 8)
    (hne : ¬ (ε = 1 / 2 ∧
      inner ℝ (unitCircleVec (dirAngle 8 k)) (congestionAvoidDir 8 gradRhoDir h) = -1)) :
    (∑ i : Fin 8, interactionTransitionTensor 8 gradRhoDir ε h k i) = 1 := by
  have huF : ‖unitCircleVec (dirAngle 8 k)‖ = 1 := norm_unitCircleVec _
  have huC : ‖congestionAvoidDir 8 gradRhoDir h‖ = 1 := norm_congestionAvoidDir 8 gradRhoDir h
  have hvec : interactionPreferredVec ε
      (unitCircleVec (dirAngle 8 k)) (congestionAvoidDir 8 gradRhoDir h) ≠ 0 :=
    interactionPreferredVec_ne_zero huF huC hε hne
  simpa [interactionTransitionTensor_def, dirAngle_def] using
    sum_interactionTransition_eight_eq_one huF huC hvec

/-- Derivative of `interactionDot u_F u_C u_i` with respect to the stress parameter `ε`. -/
noncomputable def interactionDotDeriv (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : ℝ :=
  (ε * (inner ℝ uF uC - 1) * (inner ℝ uF ui + inner ℝ uC ui) +
    inner ℝ uF ui - inner ℝ uC ui * inner ℝ uF uC) /
    (interactionWeightNormSq ε (inner ℝ uF uC)) ^ ((3 : ℝ) / 2)

/-- Unfolding lemma for `interactionDotDeriv`. -/
theorem interactionDotDeriv_def (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    interactionDotDeriv uF uC ui ε =
      (ε * (inner ℝ uF uC - 1) * (inner ℝ uF ui + inner ℝ uC ui) +
        inner ℝ uF ui - inner ℝ uC ui * inner ℝ uF uC) /
        (interactionWeightNormSq ε (inner ℝ uF uC)) ^ ((3 : ℝ) / 2) := rfl

/-- Evaluation lemma for `interactionDotDeriv`. -/
@[simp, grind =]
theorem interactionDotDeriv_apply (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    interactionDotDeriv uF uC ui ε =
      (ε * (inner ℝ uF uC - 1) * (inner ℝ uF ui + inner ℝ uC ui) +
        inner ℝ uF ui - inner ℝ uC ui * inner ℝ uF uC) /
        (interactionWeightNormSq ε (inner ℝ uF uC)) ^ ((3 : ℝ) / 2) := rfl

/-- Exact derivative of `interactionDot u_F u_C u_i` with respect to `ε` wherever
`0 < interactionWeightNormSq ε (inner ℝ u_F u_C)`. -/
theorem hasDerivAt_interactionDot {uF uC ui : EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (hpos : 0 < interactionWeightNormSq ε (inner ℝ uF uC)) :
    HasDerivAt (interactionDot uF uC ui) (interactionDotDeriv uF uC ui ε) ε := by
  set a : ℝ := inner ℝ uF ui
  set b : ℝ := inner ℝ uC ui
  set c : ℝ := inner ℝ uF uC
  set D : ℝ := interactionWeightNormSq ε c
  have hfun : interactionDot uF uC ui =
      fun t : ℝ ↦ (t * a + (1 - t) * b) / Real.sqrt (interactionWeightNormSq t c) := by
    ext t
    rfl
  rw [hfun]
  have hN : HasDerivAt (fun t : ℝ ↦ t * a + (1 - t) * b) (a - b) ε := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * a) (1 * a) ε := (hasDerivAt_id ε).mul_const a
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * b) ((0 - 1) * b) ε :=
      ((hasDerivAt_const ε 1).sub (hasDerivAt_id ε)).mul_const b
    exact (h1.add h2).congr_deriv (by ring)
  have hD : HasDerivAt (fun t : ℝ ↦ interactionWeightNormSq t c)
      (2 * (2 * ε - 1) * (1 - c)) ε := by
    have hDfun : (fun t : ℝ ↦ interactionWeightNormSq t c) =
        fun t : ℝ ↦ t ^ 2 + (1 - t) ^ 2 + 2 * t * (1 - t) * c := by
      ext t
      rfl
    rw [hDfun]
    have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ε ^ 1) ε := hasDerivAt_pow 2 ε
    have hp2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - ε) ^ 1 * (0 - 1)) ε :=
      (hasDerivAt_pow 2 (1 - ε)).comp ε ((hasDerivAt_const ε 1).sub (hasDerivAt_id ε))
    have hp3 : HasDerivAt (fun t : ℝ ↦ 2 * t * (1 - t) * c)
        ((2 * 1 * (1 - ε) + 2 * ε * (0 - 1)) * c) ε := by
      have hp3' : HasDerivAt (fun t : ℝ ↦ (2 * t) * (1 - t) * c)
          ((2 * 1 * (1 - ε) + (2 * ε) * (0 - 1)) * c) ε :=
        (((hasDerivAt_id ε).const_mul 2).mul
          ((hasDerivAt_const ε 1).sub (hasDerivAt_id ε))).mul_const c
      simpa [mul_assoc] using hp3'
    exact ((hp1.add hp2).add hp3).congr_deriv (by ring)
  have hSqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (interactionWeightNormSq t c))
      ((2 * (2 * ε - 1) * (1 - c)) / (2 * Real.sqrt D)) ε :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp ε hD).congr_deriv (by ring)
  have hs_ne : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hDiv := hN.div hSqrt hs_ne
  refine hDiv.congr_deriv ?_
  rw [interactionDotDeriv_def]
  change ((a - b) * Real.sqrt D - (ε * a + (1 - ε) * b) *
      ((2 * (2 * ε - 1) * (1 - c)) / (2 * Real.sqrt D))) / (Real.sqrt D) ^ 2 =
    (ε * (c - 1) * (a + b) + a - b * c) / D ^ ((3 : ℝ) / 2)
  have hs_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hpos.le
  have hrpow : D ^ ((3 : ℝ) / 2) = D * Real.sqrt D := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hrpow, hs_sq]
  have hD_def : D = ε ^ 2 + (1 - ε) ^ 2 + 2 * ε * (1 - ε) * c := rfl
  field_simp [hs_ne, hpos.ne']
  rw [hs_sq, hD_def]
  ring

/-- Piecewise derivative of `interactionTransition u_F u_C u_i` with respect to `ε`. -/
noncomputable def interactionTransitionDeriv
    (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : ℝ :=
  if Real.arccos (interactionDot uF uC ui ε) ≤ Real.pi / 4 then
    4 / Real.pi * (1 / Real.sqrt (1 - (interactionDot uF uC ui ε) ^ 2)) *
      interactionDotDeriv uF uC ui ε
  else 0

/-- Unfolding lemma for `interactionTransitionDeriv`. -/
theorem interactionTransitionDeriv_def
    (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    interactionTransitionDeriv uF uC ui ε =
      if Real.arccos (interactionDot uF uC ui ε) ≤ Real.pi / 4 then
        4 / Real.pi * (1 / Real.sqrt (1 - (interactionDot uF uC ui ε) ^ 2)) *
          interactionDotDeriv uF uC ui ε
      else 0 := rfl

/-- Evaluation lemma for `interactionTransitionDeriv`. -/
@[simp, grind =]
theorem interactionTransitionDeriv_apply
    (uF uC ui : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    interactionTransitionDeriv uF uC ui ε =
      if Real.arccos (interactionDot uF uC ui ε) ≤ Real.pi / 4 then
        4 / Real.pi * (1 / Real.sqrt (1 - (interactionDot uF uC ui ε) ^ 2)) *
          interactionDotDeriv uF uC ui ε
      else 0 := rfl

private lemma arccos_sqrt_two_div_two : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.cos_pi_div_four]
  exact Real.arccos_cos (by positivity) (by linarith)

private lemma pi_div_four_lt_arccos_of_lt {y : ℝ} (hy : y < Real.sqrt 2 / 2) :
    Real.pi / 4 < Real.arccos y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hy1 : y ≤ -1
  · rw [Real.arccos_of_le_neg_one hy1]
    linarith
  · push Not at hy1
    have hle1 : Real.sqrt 2 / 2 ≤ 1 := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_one _
    rw [← arccos_sqrt_two_div_two]
    exact Real.strictAntiOn_arccos ⟨hy1.le, (hy.trans_le hle1).le⟩
      ⟨by linarith [Real.sqrt_nonneg 2], hle1⟩ hy

/-- On the inactive cone where `interactionDot u_F u_C u_i ε < √2 / 2`, the transition
derivative vanishes. -/
theorem interactionTransitionDeriv_eq_zero_of_lt
    {uF uC ui : EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (hlt : interactionDot uF uC ui ε < Real.sqrt 2 / 2) :
    interactionTransitionDeriv uF uC ui ε = 0 := by
  rw [interactionTransitionDeriv_def]
  split_ifs with h
  · exfalso
    exact not_le.mpr (pi_div_four_lt_arccos_of_lt hlt) h
  · rfl

/-- Exact derivative of `interactionTransition u_F u_C u_i` on the active angular cone
`√2 / 2 < interactionDot u_F u_C u_i ε < 1` (corresponding to `0 < arccos (u_P · u_i) < π / 4`). -/
theorem hasDerivAt_interactionTransition_active
    {uF uC ui : EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (hpos : 0 < interactionWeightNormSq ε (inner ℝ uF uC))
    (hgt : Real.sqrt 2 / 2 < interactionDot uF uC ui ε)
    (hlt : interactionDot uF uC ui ε < 1) :
    HasDerivAt (interactionTransition uF uC ui)
      (interactionTransitionDeriv uF uC ui ε) ε := by
  set f : ℝ → ℝ := interactionDot uF uC ui
  set f' : ℝ := interactionDotDeriv uF uC ui ε
  set x : ℝ := f ε
  have hf : HasDerivAt f f' ε := hasDerivAt_interactionDot hpos
  have hx_pos : 0 < x := lt_trans (by positivity) hgt
  have harccos : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - x ^ 2))) x :=
    Real.hasDerivAt_arccos (by linarith) (by linarith)
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.arccos (f t))
      (-(1 / Real.sqrt (1 - x ^ 2)) * f') ε :=
    HasDerivAt.comp (h₂ := Real.arccos) (h := f) ε harccos hf
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 4 / Real.pi * Real.arccos (f t))
      (4 / Real.pi * (1 / Real.sqrt (1 - x ^ 2)) * f') ε :=
    ((hasDerivAt_const ε (1 : ℝ)).sub
      ((hasDerivAt_const ε (4 / Real.pi)).mul hcomp)).congr_deriv (by ring)
  have harc_x : Real.arccos x ≤ Real.pi / 4 := by
    calc
      Real.arccos x ≤ Real.arccos (Real.sqrt 2 / 2) := Real.arccos_le_arccos hgt.le
      _ = Real.pi / 4 := arccos_sqrt_two_div_two
  have hderiv_eq : interactionTransitionDeriv uF uC ui ε =
      4 / Real.pi * (1 / Real.sqrt (1 - x ^ 2)) * f' := by
    rw [interactionTransitionDeriv_def]
    split_ifs
    · rfl
    · contradiction
  rw [hderiv_eq]
  have hev_gt : ∀ᶠ t in nhds ε, Real.sqrt 2 / 2 < f t :=
    hf.continuousAt.eventually (lt_mem_nhds hgt)
  have hev_eq : interactionTransition uF uC ui =ᶠ[nhds ε]
      fun t : ℝ ↦ 1 - 4 / Real.pi * Real.arccos (f t) := by
    refine hev_gt.mono fun t ht ↦ ?_
    have harc_t : Real.arccos (f t) ≤ Real.pi / 4 := by
      calc
        Real.arccos (f t) ≤ Real.arccos (Real.sqrt 2 / 2) := Real.arccos_le_arccos ht.le
        _ = Real.pi / 4 := arccos_sqrt_two_div_two
    rw [interactionTransition_def]
    split_ifs
    · rfl
    · contradiction
  exact hlin.congr_of_eventuallyEq hev_eq

/-- Exact zero derivative of `interactionTransition u_F u_C u_i` on the inactive angular cone
`interactionDot u_F u_C u_i ε < √2 / 2` (corresponding to `π / 4 < arccos (u_P · u_i)`). -/
theorem hasDerivAt_interactionTransition_inactive
    {uF uC ui : EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (hpos : 0 < interactionWeightNormSq ε (inner ℝ uF uC))
    (hlt : interactionDot uF uC ui ε < Real.sqrt 2 / 2) :
    HasDerivAt (interactionTransition uF uC ui) 0 ε := by
  have hcont : ContinuousAt (interactionDot uF uC ui) ε :=
    (hasDerivAt_interactionDot hpos).continuousAt
  have hev_lt : ∀ᶠ t in nhds ε, interactionDot uF uC ui t < Real.sqrt 2 / 2 :=
    hcont.eventually (gt_mem_nhds hlt)
  have hev_zero : interactionTransition uF uC ui =ᶠ[nhds ε] fun _ : ℝ ↦ 0 := by
    refine hev_lt.mono fun t ht ↦ ?_
    rw [interactionTransition_def]
    split_ifs with h
    · exfalso
      exact not_le.mpr (pi_div_four_lt_arccos_of_lt ht) h
    · rfl
  exact (hasDerivAt_const ε (0 : ℝ)).congr_of_eventuallyEq hev_zero

end Papers.arxiv_2411_12974
