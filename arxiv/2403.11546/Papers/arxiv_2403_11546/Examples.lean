module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Göß, Alexander Martin, Sebastian
   Pokutta, Kartikey Sharma, "Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint
   Functions", arXiv:2403.11546, https://arxiv.org/abs/2403.11546, DOI:
   https://doi.org/10.1007/s10898-025-01563-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_11546.Convergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Computational Examples, Suboptimality Under Local Oracles, and Cut-Radius Comparisons

This module formalizes Section 5 (`examples.tex:1-282`) of
*Norm-induced Cuts: Outer Approximation for Lipschitzian Constraint Functions* (`arXiv:2403.11546`),
covering the two-dimensional trigonometric problem `(P_sin)` (together with the joint Section 3
non-vacuity witness `sinProblem_joint_nic_convergence`), the one-dimensional local-vs-global oracle
problem `(P_bad)`, and Berthold's two-dimensional problem `(P_comp)` comparing separate component
cuts against combined Euclidean vector cuts in both regimes.

## Main declarations

- **Problem `(P_sin)`**: `sinDomain`, `isCompact_sinDomain`, `interior_sinDomain_nonempty`,
  `sinObj`, `continuousOn_sinObj`, `sinConstraint`, `lipschitz_sinConstraint`,
  `zero_mem_feasibleSet_sin`, `isMinOn_zero_sinProblem`,
  `eq_zero_of_mem_feasibleSet_sin_of_sinObj_le_zero`, `sinInitPoint`,
  `isMinOn_sinInitPoint_sinDomain`, `eq_sinInitPoint_of_mem_sinDomain_of_sinObj_le`,
  `sinConstraint_sinInitPoint`, `sinConstraint_sinInitPoint_pos`, `cutRadius_sinInitPoint`,
  `cutRadius_sinInitPoint_pos`, `sinProblem_joint_nic_convergence`.
- **Problem `(P_bad)`**: `badDomain`, `isCompact_badDomain`, `badObj`, `continuousOn_badObj`,
  `badConstraint`, `lipschitz_badConstraint`, `badNu`, `badLocalIter`, `feasibleSet_badProblem`,
  `one_unique_globalMin_badProblem`, `zero_unique_globalMax_badProblem`, `badLocalIter_mem_Ico`,
  `badLocalIter_succ_eq_add_badConstraint`, `relaxedSet_badLocalIter`,
  `isLocalMinOn_badLocalIter`, `badNu_fixedPt_iff`, `lipschitzOnWith_one_badNu`,
  `not_exists_contracting_badNu`, `tendsto_badLocalIter_zero`, `tendsto_badLocalIter_neg_one`,
  `badProblem_globalOracle_returns_one`, `badProblem_globalMinOracle_returns_one`.
- **Problem `(P_comp)`**: `bertholdDomain`, `isCompact_bertholdDomain`, `bertholdObj`,
  `continuousOn_bertholdObj`, `bertholdR1`, `lipschitz_bertholdR1`, `bertholdR2`,
  `sqrt_pos_of_mem_bertholdDomain`, `lipschitz_bertholdR2`, `bertholdOrigVec`,
  `lipschitz_bertholdOrigVec`, `nonempty_feasibleSet_bertholdOrigVec`, `bertholdOrigComp`,
  `bertholdManipVec`, `lipschitz_bertholdManipVec`, `sqrt_twenty_le_of_lipschitz_bertholdManipVec`,
  `bertholdInitPoint`, `isMinOn_bertholdInitPoint_bertholdDomain`,
  `bertholdR1_bertholdInitPoint_pos`, `bertholdR2_bertholdInitPoint_neg`,
  `berthold_separate_gt_combined_at_init`, `berthold_separate_gt_combined_at_init_verified`,
  `berthold_combined_gt_separate_at_init`.

## Source correspondence

- Example 5.1, Problem `(P_sin)`, Table 3 (`examples.tex:14-127`):
  `sinDomain`, `isCompact_sinDomain`, `interior_sinDomain_nonempty`, `sinObj`,
  `continuousOn_sinObj`, `sinConstraint`, `lipschitz_sinConstraint`, `zero_mem_feasibleSet_sin`,
  `isMinOn_zero_sinProblem`, `eq_zero_of_mem_feasibleSet_sin_of_sinObj_le_zero`, `sinInitPoint`,
  `isMinOn_sinInitPoint_sinDomain`, `eq_sinInitPoint_of_mem_sinDomain_of_sinObj_le`,
  `sinConstraint_sinInitPoint`, `sinConstraint_sinInitPoint_pos`, `cutRadius_sinInitPoint`,
  `cutRadius_sinInitPoint_pos`, `sinProblem_joint_nic_convergence`.
- Example 5.2, Problem `(P_bad)`, Eq. (7) (`examples.tex:132-174`):
  `badDomain`, `isCompact_badDomain`, `badObj`, `continuousOn_badObj`,
  `badConstraint`, `lipschitz_badConstraint`, `badNu`, `badLocalIter`, `feasibleSet_badProblem`,
  `one_unique_globalMin_badProblem`, `zero_unique_globalMax_badProblem`, `badLocalIter_mem_Ico`,
  `badLocalIter_succ_eq_add_badConstraint`, `relaxedSet_badLocalIter`,
  `isLocalMinOn_badLocalIter`, `badNu_fixedPt_iff`, `lipschitzOnWith_one_badNu`,
  `not_exists_contracting_badNu`, `tendsto_badLocalIter_zero`, `tendsto_badLocalIter_neg_one`,
  `badProblem_globalOracle_returns_one`, `badProblem_globalMinOracle_returns_one`.
- Example 5.3, Problem `(P_comp)` (`examples.tex:184-281`):
  `bertholdDomain`, `isCompact_bertholdDomain`, `bertholdObj`, `continuousOn_bertholdObj`,
  `bertholdR1`, `lipschitz_bertholdR1`, `bertholdR2`, `sqrt_pos_of_mem_bertholdDomain`,
  `lipschitz_bertholdR2`, `bertholdOrigVec`, `lipschitz_bertholdOrigVec`,
  `nonempty_feasibleSet_bertholdOrigVec`, `bertholdOrigComp`, `bertholdManipVec`,
  `lipschitz_bertholdManipVec`, `sqrt_twenty_le_of_lipschitz_bertholdManipVec`,
  `bertholdInitPoint`, `isMinOn_bertholdInitPoint_bertholdDomain`,
  `eq_bertholdInitPoint_of_mem_bertholdDomain_of_bertholdObj_le`,
  `bertholdR1_bertholdInitPoint_pos`, `bertholdR2_bertholdInitPoint_neg`,
  `bertholdR2_bertholdInitPoint_nonpos`, `berthold_separate_gt_combined_at_init`,
  `berthold_separate_gt_combined_at_init_verified`, `berthold_combined_gt_separate_at_init`.

## Formalization notes

- **Example 5.2 contraction proof step (`examples.tex`, lines
  164–169)**: The text states that $\nu(x) = x - \frac{1}{3} x^3$ (`badNu`) is a contraction on
  $[-1, 0]$ and invokes Banach's fixed-point theorem to deduce $\lim_{k \to \infty} x^k = 0$.
  Because $\nu'(0) = 1$, $\nu$ is $1$-Lipschitz (`lipschitzOnWith_one_badNu`) rather than a uniform
  Banach $K$-contraction for any $K < 1$ (`not_exists_contracting_badNu`); the conclusion
  $\lim_{k \to \infty} x^k = 0$ from every $x^0 \in [-1, 0]$ nevertheless holds unconditionally via
  monotone bounded convergence to the unique fixed point $0$ (`tendsto_badLocalIter_zero`,
  `tendsto_badLocalIter_neg_one`).
-/

public section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2403_11546

/-! ### Shared Two-Dimensional Euclidean Box and Cauchy-Schwarz Helpers -/

private lemma isCompact_finTwo_rect (a₀ b₀ a₁ b₁ : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁} := by
  let B : Set (Fin 2 → ℝ) :=
    Set.pi Set.univ fun i : Fin 2 ↦ if i = 0 then Set.Icc a₀ b₀ else Set.Icc a₁ b₁
  have hB : IsCompact B := isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have heq : (EuclideanSpace.equiv (Fin 2) ℝ).symm '' B =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc a₀ b₀ ∧ x 1 ∈ Set.Icc a₁ b₁} := by
    ext x
    refine ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨by simpa [B] using hy 0 (Set.mem_univ 0),
      by simpa [B] using hy 1 (Set.mem_univ 1)⟩, fun ⟨hx₀, hx₁⟩ ↦
      ⟨EuclideanSpace.equiv (Fin 2) ℝ x, fun i _ ↦ by fin_cases i <;> simp [hx₀, hx₁],
        (EuclideanSpace.equiv (Fin 2) ℝ).symm_apply_apply x⟩⟩
  exact heq ▸ hB.image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

private lemma linear_comb_le_sqrt_mul_norm {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (u : EuclideanSpace ℝ (Fin 2)) :
    c₀ * |u 0| + c₁ * |u 1| ≤ Real.sqrt (c₀ ^ 2 + c₁ ^ 2) * ‖u‖ := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [sq_abs (u 0), sq_abs (u 1), sq_nonneg (c₀ * |u 1| - c₁ * |u 0|)]

private lemma norm_sup_zero_sq_finTwo (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z ⊔ 0‖ ^ 2 = max (z 0) 0 ^ 2 + max (z 1) 0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    show (z ⊔ 0) 0 = max (z 0) 0 from piLp_ofLp_sup_zero_apply z 0,
    show (z ⊔ 0) 1 = max (z 1) 0 from piLp_ofLp_sup_zero_apply z 1]

/-! ### 1. Two-Dimensional Trigonometric Problem `(P_sin)` -/

section SinProblem

/-- The closed box domain `[-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)` for problem `(P_sin)`. -/
def sinDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Explicit equational unfolding of `sinDomain`. -/
theorem sinDomain_def :
    sinDomain = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_sinDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sinDomain ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Compactness of `sinDomain = [-1, 1]^2` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_sinDomain : IsCompact sinDomain := isCompact_finTwo_rect (-1) 1 (-1) 1

/-- The Euclidean interior of `sinDomain` is nonempty (witnessed by `0`). -/
theorem interior_sinDomain_nonempty : (interior sinDomain).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, fun x hx ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_one⟩⟩
  have hnorm : ‖x‖ < 1 := by simpa using hx
  have heq := EuclideanSpace.real_norm_sq_eq x; rw [Fin.sum_univ_two] at heq
  have hsq : x 0 ^ 2 + x 1 ^ 2 < 1 := by nlinarith [norm_nonneg x]
  exact ⟨⟨by nlinarith [sq_nonneg (x 1)], by nlinarith [sq_nonneg (x 1)]⟩,
    ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 0)]⟩⟩

/-- The piecewise-linear objective `f(x) = |x 0 - x 1| + x 0` of problem `(P_sin)`. -/
def sinObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := |x 0 - x 1| + x 0

/-- Explicit function-level unfolding of `sinObj`. -/
theorem sinObj_def : sinObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - x 1| + x 0 := by rfl

@[simp, grind =] theorem sinObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sinObj x = |x 0 - x 1| + x 0 := by rfl

/-- Global continuity of `sinObj` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_sinObj : Continuous sinObj :=
  ((PiLp.continuous_apply 2 _ 0).sub (PiLp.continuous_apply 2 _ 1)).abs.add
    (PiLp.continuous_apply 2 _ 0)

/-- Continuity of `sinObj` on `sinDomain`. -/
theorem continuousOn_sinObj : ContinuousOn sinObj sinDomain := continuous_sinObj.continuousOn

/-- The nonlinear trigonometric constraint `r(x) = -sin(x 0) - x 1` of problem `(P_sin)`. -/
noncomputable def sinConstraint (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -Real.sin (x 0) - x 1

/-- Explicit function-level unfolding of `sinConstraint`. -/
theorem sinConstraint_def :
    sinConstraint = fun x : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (x 0) - x 1 := by rfl

@[simp, grind =] theorem sinConstraint_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sinConstraint x = -Real.sin (x 0) - x 1 := by rfl

/-- Global Euclidean Lipschitz bound `‖sinConstraint x - sinConstraint y‖ ≤ √2 * ‖x - y‖` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitz_sinConstraint (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖sinConstraint x - sinConstraint y‖ ≤ Real.sqrt 2 * ‖x - y‖ := by
  have hdiff : sinConstraint x - sinConstraint y =
      (Real.sin (y 0) - Real.sin (x 0)) + (y 1 - x 1) := by simp; ring
  have h1 : ‖sinConstraint x - sinConstraint y‖ ≤ |x 0 - y 0| + |x 1 - y 1| := by
    rw [Real.norm_eq_abs, hdiff]
    exact (abs_add_le _ _).trans ((add_le_add_left (Real.abs_sin_sub_sin_le _ _) _).trans_eq
      (by rw [abs_sub_comm (y 0), abs_sub_comm (y 1)]))
  have h2 := linear_comb_le_sqrt_mul_norm zero_le_one zero_le_one (x - y)
  rw [one_mul, one_mul, show (1 : ℝ) ^ 2 + 1 ^ 2 = 2 by norm_num, PiLp.sub_apply,
    PiLp.sub_apply] at h2
  exact h1.trans h2

/-- The origin `0 = (0, 0)` belongs to `feasibleSet sinDomain sinConstraint`. -/
theorem zero_mem_feasibleSet_sin :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet sinDomain sinConstraint := by
  rw [mem_feasibleSet_iff, mem_sinDomain_iff]; simp

/-- Every feasible point `x ∈ feasibleSet sinDomain sinConstraint` with `sinObj x ≤ 0` equals `0`.
-/
theorem eq_zero_of_mem_feasibleSet_sin_of_sinObj_le_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ feasibleSet sinDomain sinConstraint) (hle : sinObj x ≤ 0) : x = 0 := by
  rw [mem_feasibleSet_iff, mem_sinDomain_iff, sinConstraint_apply] at hx; rw [sinObj_apply] at hle
  rcases hx with ⟨⟨⟨hx0_lo, _⟩, -⟩, hr⟩
  rcases lt_or_ge (x 0) 0 with hx0_neg | hx0_nonneg
  · have hsin : 0 < Real.sin (-x 0) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hx1 : Real.sin (-x 0) ≤ x 1 := by linarith [Real.sin_neg (x 0)]
    rw [abs_of_neg (by linarith : x 0 - x 1 < 0)] at hle; linarith
  · have hx0 : x 0 = 0 := by linarith [abs_nonneg (x 0 - x 1)]
    have hx1 : x 1 = 0 := by linarith [abs_nonpos_iff.mp (by linarith : |x 0 - x 1| ≤ 0)]
    ext i; fin_cases i <;> simp [hx0, hx1]

/-- Global optimality of `0` for `sinObj` on `feasibleSet sinDomain sinConstraint`. -/
theorem isMinOn_zero_sinProblem : IsMinOn sinObj (feasibleSet sinDomain sinConstraint) 0 := by
  refine isMinOn_iff.mpr fun x hx ↦ ?_
  simp only [sinObj_apply, PiLp.zero_apply, sub_zero, abs_zero, add_zero]
  by_contra hlt; push Not at hlt
  have hx0 : x = 0 := eq_zero_of_mem_feasibleSet_sin_of_sinObj_le_zero hx (by simpa using hlt.le)
  subst hx0; simp at hlt

/-- The initial subproblem minimizer `(-1, -1)` of `sinObj` over `sinDomain`. -/
def sinInitPoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ))

/-- Explicit equational unfolding of `sinInitPoint`. -/
theorem sinInitPoint_def : sinInitPoint = WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ)) := by rfl

@[simp, grind =] theorem sinInitPoint_apply (i : Fin 2) : sinInitPoint i = -1 := by rfl

/-- Membership `sinInitPoint ∈ sinDomain`. -/
theorem sinInitPoint_mem_sinDomain : sinInitPoint ∈ sinDomain := by rw [mem_sinDomain_iff]; simp

/-- Objective value `sinObj sinInitPoint = -1`. -/
@[grind =] theorem sinObj_sinInitPoint : sinObj sinInitPoint = -1 := by simp

/-- Global optimality of `sinInitPoint` for `sinObj` on `sinDomain`. -/
theorem isMinOn_sinInitPoint_sinDomain : IsMinOn sinObj sinDomain sinInitPoint := by
  refine isMinOn_iff.mpr fun x hx ↦ ?_
  rw [mem_sinDomain_iff] at hx
  simp only [sinObj_apply, sinInitPoint_apply, sub_self, abs_zero, zero_add]
  linarith [hx.1.1, abs_nonneg (x 0 - x 1)]

/-- Uniqueness of `sinInitPoint` as the global minimizer of `sinObj` on `sinDomain`. -/
theorem eq_sinInitPoint_of_mem_sinDomain_of_sinObj_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sinDomain) (hle : sinObj x ≤ sinObj sinInitPoint) : x = sinInitPoint := by
  rw [mem_sinDomain_iff] at hx
  simp only [sinObj_apply, sinInitPoint_apply, sub_self, abs_zero, zero_add] at hle
  have hx0 : x 0 = -1 := by linarith [hx.1.1, abs_nonneg (x 0 - x 1)]
  have hx1 : x 1 = -1 := by linarith [abs_nonpos_iff.mp (by linarith : |x 0 - x 1| ≤ 0)]
  ext i; fin_cases i <;> simp [hx0, hx1]

/-- Exact constraint violation `sinConstraint sinInitPoint = Real.sin 1 + 1` at `(-1, -1)`. -/
theorem sinConstraint_sinInitPoint : sinConstraint sinInitPoint = Real.sin 1 + 1 := by
  simp [Real.sin_neg]

/-- Strict infeasibility `0 < sinConstraint sinInitPoint` at the initial iterate `(-1, -1)`. -/
theorem sinConstraint_sinInitPoint_pos : 0 < sinConstraint sinInitPoint := by
  rw [sinConstraint_sinInitPoint]
  linarith [Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])]

/-- Exact first-iteration Euclidean cut radius
`cutRadius (Real.sqrt 2) sinConstraint sinInitPoint = (Real.sin 1 + 1) / Real.sqrt 2`. -/
theorem cutRadius_sinInitPoint :
    cutRadius (Real.sqrt 2) sinConstraint sinInitPoint = (Real.sin 1 + 1) / Real.sqrt 2 := by
  have hpos := sinConstraint_sinInitPoint_pos
  rw [cutRadius_def, sup_eq_left.mpr hpos.le, Real.norm_of_nonneg hpos.le,
    sinConstraint_sinInitPoint]

/-- Strict positivity of the initial Euclidean cut radius at `sinInitPoint`. -/
theorem cutRadius_sinInitPoint_pos : 0 < cutRadius (Real.sqrt 2) sinConstraint sinInitPoint :=
  (cutRadius_pos_iff (Real.sqrt_pos.mpr zero_lt_two)).mpr
    (not_le.mpr sinConstraint_sinInitPoint_pos)

/-- Joint intended-domain non-vacuity witness for the feasibility, global optimality, and local
optimality convergence theorems of Method NIC on the two-dimensional trigonometric problem
`(P_sin)`: `sinDomain` has nonempty interior, `feasibleSet sinDomain sinConstraint` is nonempty,
step `0` of `globalMinOracle sinObj` selects the strictly infeasible iterate `sinInitPoint` (so NIC
does not halt trivially at `k = 0`), and `nic_feasibility`, `nic_global_optimality_globalMinOracle`,
and `nic_local_optimality` apply simultaneously, with `0` uniquely characterizing every optimal
return or cluster point. -/
theorem sinProblem_joint_nic_convergence :
    let L := Real.sqrt 2
    let solve := globalMinOracle sinObj
    (interior sinDomain).Nonempty ∧ (feasibleSet sinDomain sinConstraint).Nonempty ∧
      nicSeq sinDomain L sinConstraint solve 0 = sinInitPoint ∧
      (∀ xStar, nicRun sinDomain L sinConstraint solve ≠ .returned 0 xStar) ∧
      (∀ k, nicRun sinDomain L sinConstraint solve ≠ .infeasible k) ∧
      ((∃ k xStar, nicRun sinDomain L sinConstraint solve = .returned k xStar ∧ xStar = 0 ∧
          xStar ∈ feasibleSet sinDomain sinConstraint ∧
          IsMinOn sinObj (feasibleSet sinDomain sinConstraint) xStar ∧
          IsLocalMinOn sinObj (feasibleSet sinDomain sinConstraint) xStar) ∨
        (∃ x, nicRun sinDomain L sinConstraint solve = .infinite x ∧
          (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
          (∀ φ : ℕ → ℕ, StrictMono φ → ∀ xStar, Tendsto (x ∘ φ) atTop (𝓝 xStar) →
            xStar = 0 ∧ xStar ∈ feasibleSet sinDomain sinConstraint ∧
              IsMinOn sinObj (feasibleSet sinDomain sinConstraint) xStar) ∧
          (∃ xStar, MapClusterPt xStar atTop x) ∧
          (∀ xStar, MapClusterPt xStar atTop x →
            xStar = 0 ∧ xStar ∈ feasibleSet sinDomain sinConstraint ∧
              IsMinOn sinObj (feasibleSet sinDomain sinConstraint) xStar))) := by
  intro L solve
  have hL : 0 < L := Real.sqrt_pos.mpr zero_lt_two
  have hr : ∀ u ∈ sinDomain, ∀ v ∈ sinDomain,
      ‖sinConstraint u - sinConstraint v‖ ≤ L * ‖u - v‖ := fun u _ v _ ↦ lipschitz_sinConstraint u v
  have hQ : (feasibleSet sinDomain sinConstraint).Nonempty := ⟨0, zero_mem_feasibleSet_sin⟩
  have hsolve_min : ∀ S ⊆ sinDomain, IsCompact S → S.Nonempty →
      solve S ∈ S ∧ IsMinOn sinObj S (solve S) :=
    fun _ hS hSc hSne ↦ globalMinOracle_mem_and_isMinOn hSc hSne (continuousOn_sinObj.mono hS)
  have hfeas_thm := nic_feasibility isCompact_sinDomain hL hr hQ
    fun S hS hSc hSne ↦ (hsolve_min S hS hSc hSne).1
  have hglob_thm := nic_global_optimality_globalMinOracle
    isCompact_sinDomain hL hr continuousOn_sinObj hQ
  have hloc_thm := nic_local_optimality (f := sinObj) hL hr hQ fun k hne ↦ by
    rw [nicSeq_apply]
    have hm := hsolve_min _ (relaxedSet_subset sinDomain L sinConstraint _ k)
      (isCompact_relaxedSet L sinConstraint _ k isCompact_sinDomain) hne
    exact ⟨hm.1, hm.2.isLocalMinOn⟩
  have hx0 : nicSeq sinDomain L sinConstraint solve 0 = sinInitPoint := by
    rw [nicSeq_zero]
    obtain ⟨hmem, hmin⟩ := hsolve_min sinDomain Subset.rfl isCompact_sinDomain
      ⟨sinInitPoint, sinInitPoint_mem_sinDomain⟩
    exact eq_sinInitPoint_of_mem_sinDomain_of_sinObj_le hmem
      (isMinOn_iff.mp hmin _ sinInitPoint_mem_sinDomain)
  have hnot_ret0 : ∀ xStar, nicRun sinDomain L sinConstraint solve ≠ .returned 0 xStar := by
    intro _ hret; obtain ⟨-, hr0, -, -⟩ := nicRun_eq_returned_iff.mp hret
    rw [hx0] at hr0; exact (not_le.mpr sinConstraint_sinInitPoint_pos) hr0
  refine ⟨interior_sinDomain_nonempty, hQ, hx0, hnot_ret0, hfeas_thm.1, ?_⟩
  rcases hglob_thm.2 with ⟨k, xStar, hret, hmemQ, hminQ⟩ | ⟨x, hinf, hex_sub, hsub, hex_cl, hcl⟩
  · exact Or.inl ⟨k, xStar, hret, eq_zero_of_mem_feasibleSet_sin_of_sinObj_le_zero hmemQ
      (by simpa using isMinOn_iff.mp hminQ _ zero_mem_feasibleSet_sin),
      hmemQ, hminQ, (hloc_thm.2 k xStar hret).2.1⟩
  · refine Or.inr ⟨x, hinf, hex_sub, fun φ hφ xStar htend ↦ ?_, hex_cl, fun xStar hclPt ↦ ?_⟩
    · obtain ⟨hmemQ, hminQ⟩ := hsub φ hφ xStar htend
      exact ⟨eq_zero_of_mem_feasibleSet_sin_of_sinObj_le_zero hmemQ
        (by simpa using isMinOn_iff.mp hminQ _ zero_mem_feasibleSet_sin), hmemQ, hminQ⟩
    · obtain ⟨hmemQ, hminQ⟩ := hcl xStar hclPt
      exact ⟨eq_zero_of_mem_feasibleSet_sin_of_sinObj_le_zero hmemQ
        (by simpa using isMinOn_iff.mp hminQ _ zero_mem_feasibleSet_sin), hmemQ, hminQ⟩

end SinProblem

/-! ### 2. One-Dimensional Necessity-of-Global-Optimality Problem `(P_bad)` -/

section BadProblem

/-- The compact interval domain `[-1, 1]` of problem `(P_bad)`. -/
def badDomain : Set ℝ := Set.Icc (-1) 1

/-- Explicit equational unfolding of `badDomain`. -/
theorem badDomain_def : badDomain = Set.Icc (-1) 1 := by rfl

@[simp, grind =] theorem mem_badDomain_iff {x : ℝ} : x ∈ badDomain ↔ -1 ≤ x ∧ x ≤ 1 := Set.mem_Icc

/-- Compactness of `badDomain = [-1, 1]`. -/
theorem isCompact_badDomain : IsCompact badDomain := isCompact_Icc

/-- The concave non-smooth objective `f(x) = -|x|` of problem `(P_bad)`. -/
def badObj (x : ℝ) : ℝ := -|x|

/-- Explicit function-level unfolding of `badObj`. -/
theorem badObj_def : badObj = fun x : ℝ ↦ -|x| := by rfl

@[simp, grind =] theorem badObj_apply (x : ℝ) : badObj x = -|x| := by rfl

/-- Continuity of `badObj` on `badDomain`. -/
theorem continuousOn_badObj : ContinuousOn badObj badDomain := continuous_abs.neg.continuousOn

/-- The cubic inequality constraint `r(x) = -(1 / 3) * x ^ 3` of problem `(P_bad)`. -/
noncomputable def badConstraint (x : ℝ) : ℝ := -(1 / 3 : ℝ) * x ^ 3

/-- Explicit function-level unfolding of `badConstraint`. -/
theorem badConstraint_def : badConstraint = fun x : ℝ ↦ -(1 / 3 : ℝ) * x ^ 3 := by rfl

@[simp, grind =] theorem badConstraint_apply (x : ℝ) : badConstraint x = -(1 / 3 : ℝ) * x ^ 3 := by
  rfl

/-- `1`-Lipschitz bound `‖badConstraint x - badConstraint y‖ ≤ 1 * ‖x - y‖` on `badDomain`. -/
theorem lipschitz_badConstraint {x y : ℝ} (hx : x ∈ badDomain) (hy : y ∈ badDomain) :
    ‖badConstraint x - badConstraint y‖ ≤ 1 * ‖x - y‖ := by
  rw [mem_badDomain_iff] at hx hy
  have hfac : badConstraint x - badConstraint y =
      ((1 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2)) * (y - x) := by simp; ring
  have hnn : 0 ≤ (1 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2) := by
    nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
  have hle1 : (1 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2) ≤ 1 := by
    nlinarith [show x * y ≤ 1 by nlinarith, show x ^ 2 ≤ 1 by nlinarith,
      show y ^ 2 ≤ 1 by nlinarith]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hfac, abs_mul, abs_of_nonneg hnn, abs_sub_comm y x]
  exact mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)

/-- The iteration map `ν(x) = x - (1 / 3) * x ^ 3` governing local-oracle subproblems of `(P_bad)`.
-/
noncomputable def badNu (x : ℝ) : ℝ := x - (1 / 3 : ℝ) * x ^ 3

/-- Explicit function-level unfolding of `badNu`. -/
theorem badNu_def : badNu = fun x : ℝ ↦ x - (1 / 3 : ℝ) * x ^ 3 := by rfl

@[simp, grind =] theorem badNu_apply (x : ℝ) : badNu x = x - (1 / 3 : ℝ) * x ^ 3 := by rfl

/-- Sequence of local-oracle iterates `badLocalIter x₀ k = badNu^[k] x₀` starting at `x₀`. -/
noncomputable def badLocalIter (x₀ : ℝ) (k : ℕ) : ℝ := badNu^[k] x₀

/-- Explicit equational unfolding of `badLocalIter`. -/
theorem badLocalIter_def (x₀ : ℝ) (k : ℕ) : badLocalIter x₀ k = badNu^[k] x₀ := by rfl

@[simp, grind =] theorem badLocalIter_zero (x₀ : ℝ) : badLocalIter x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem badLocalIter_succ (x₀ : ℝ) (k : ℕ) :
    badLocalIter x₀ (k + 1) = badNu (badLocalIter x₀ k) := Function.iterate_succ_apply' badNu k x₀

/-- Exact feasible set `feasibleSet badDomain badConstraint = [0, 1]` of problem `(P_bad)`. -/
theorem feasibleSet_badProblem : feasibleSet badDomain badConstraint = Set.Icc 0 1 := by
  ext x; rw [mem_feasibleSet_iff, mem_badDomain_iff, Set.mem_Icc, badConstraint_apply]
  refine ⟨fun ⟨⟨_, hx1⟩, hr⟩ ↦ ⟨?_, hx1⟩, fun ⟨hx0, hx1⟩ ↦ ⟨⟨by linarith, hx1⟩, ?_⟩⟩
  · by_contra hneg; push Not at hneg; nlinarith [sq_pos_of_neg hneg]
  · nlinarith [pow_nonneg hx0 3]

/-- The point `1` is feasible and is the unique global minimizer of `badObj` on
`feasibleSet badDomain badConstraint`. -/
theorem one_unique_globalMin_badProblem :
    (1 : ℝ) ∈ feasibleSet badDomain badConstraint ∧
      IsMinOn badObj (feasibleSet badDomain badConstraint) 1 ∧
      ∀ x ∈ feasibleSet badDomain badConstraint, badObj x ≤ badObj 1 → x = 1 := by
  rw [feasibleSet_badProblem]
  refine ⟨⟨zero_le_one, le_rfl⟩, isMinOn_iff.mpr fun x hx ↦ ?_, fun x hx hle ↦ ?_⟩
  · simp only [badObj_apply, abs_one, abs_of_nonneg hx.1]; linarith [hx.2]
  · simp only [badObj_apply, abs_one, abs_of_nonneg hx.1] at hle; linarith [hx.2]

/-- The point `0` is feasible and is the unique global maximizer ("worst possible" feasible point)
of `badObj` on `feasibleSet badDomain badConstraint`. -/
theorem zero_unique_globalMax_badProblem :
    (0 : ℝ) ∈ feasibleSet badDomain badConstraint ∧
      IsMaxOn badObj (feasibleSet badDomain badConstraint) 0 ∧
      ∀ x ∈ feasibleSet badDomain badConstraint, badObj 0 ≤ badObj x → x = 0 := by
  rw [feasibleSet_badProblem]
  refine ⟨⟨le_rfl, zero_le_one⟩, isMaxOn_iff.mpr fun x hx ↦ ?_, fun x hx hge ↦ ?_⟩
  · simp only [badObj_apply, abs_zero, neg_zero, abs_of_nonneg hx.1]; linarith [hx.1]
  · simp only [badObj_apply, abs_zero, neg_zero, abs_of_nonneg hx.1] at hge; linarith [hx.1]

private lemma badNu_mem_Ico_and_gt {x : ℝ} (hx : x ∈ Set.Ico (-1 : ℝ) 0) :
    badNu x ∈ Set.Ico (-1 : ℝ) 0 ∧ x < badNu x := by
  rcases hx with ⟨hx_lo, hx_lt⟩
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith
  have hx3_neg : x ^ 3 < 0 := by nlinarith [sq_pos_of_neg hx_lt]
  have hfac : badNu x = x * (1 - (1 / 3 : ℝ) * x ^ 2) := by rw [badNu_apply]; ring
  exact ⟨⟨by rw [badNu_apply]; linarith,
    by rw [hfac]; exact mul_neg_of_neg_of_pos hx_lt (by linarith)⟩, by rw [badNu_apply]; linarith⟩

private lemma badNu_mem_Icc_and_ge {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) :
    badNu x ∈ Set.Icc (-1 : ℝ) 0 ∧ x ≤ badNu x := by
  rcases hx with ⟨hx_lo, hx_le⟩
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith
  have hx3_nonpos : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
  have hfac : badNu x = x * (1 - (1 / 3 : ℝ) * x ^ 2) := by rw [badNu_apply]; ring
  exact ⟨⟨by rw [badNu_apply]; linarith,
    by rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg hx_le (by linarith)⟩,
    by rw [badNu_apply]; linarith⟩

/-- Starting from `-1`, every local-oracle iterate `badLocalIter (-1) k` lies in `[-1, 0)`. -/
theorem badLocalIter_mem_Ico (k : ℕ) : badLocalIter (-1) k ∈ Set.Ico (-1 : ℝ) 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [badLocalIter_succ]; exact (badNu_mem_Ico_and_gt ih).1

/-- Constraint-violation step recurrence
`badLocalIter (-1) (k + 1) = badLocalIter (-1) k + badConstraint (badLocalIter (-1) k)`. -/
theorem badLocalIter_succ_eq_add_badConstraint (k : ℕ) :
    badLocalIter (-1) (k + 1) = badLocalIter (-1) k + badConstraint (badLocalIter (-1) k) := by
  rw [badLocalIter_succ, badNu_apply, badConstraint_apply]; ring

/-- Exact interval representation
`relaxedSet badDomain 1 badConstraint (badLocalIter (-1)) k = [badLocalIter (-1) k, 1]` of every
relaxed subproblem along `badLocalIter (-1)`. -/
theorem relaxedSet_badLocalIter (k : ℕ) :
    relaxedSet badDomain 1 badConstraint (badLocalIter (-1)) k =
      Set.Icc (badLocalIter (-1) k) 1 := by
  induction k with
  | zero => rw [relaxedSet_zero, badDomain_def, badLocalIter_zero]
  | succ k ih =>
    rw [relaxedSet_succ_eq_sep, ih, badLocalIter_succ]
    have hxk := badLocalIter_mem_Ico k
    have hr_pos : 0 < badConstraint (badLocalIter (-1) k) := by
      rw [badConstraint_apply]; nlinarith [sq_pos_of_neg hxk.2, hxk.2]
    have hrad : cutRadius 1 badConstraint (badLocalIter (-1) k) =
        badConstraint (badLocalIter (-1) k) := by
      rw [cutRadius_def, sup_eq_left.mpr hr_pos.le, Real.norm_of_nonneg hr_pos.le, div_one]
    ext z
    simp only [Set.mem_Icc, isNormInducedCut_iff_cutRadius_le, hrad, Real.norm_eq_abs,
      badNu_apply, badConstraint_apply]
    refine ⟨fun ⟨⟨hzk, hz1⟩, hcut⟩ ↦ ?_, fun ⟨hznu, hz1⟩ ↦ ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hzk)] at hcut; exact ⟨by linarith, hz1⟩
    · have hzk : badLocalIter (-1) k ≤ z := by
        have hlt := (badNu_mem_Ico_and_gt hxk).2; rw [badNu_apply] at hlt; linarith
      exact ⟨⟨hzk, hz1⟩, by rw [abs_of_nonneg (sub_nonneg.mpr hzk)]; linarith⟩

/-- At every iteration `k`, `badLocalIter (-1) k` belongs to
`relaxedSet badDomain 1 badConstraint (badLocalIter (-1)) k` and is a local minimizer of `badObj` on
that relaxed set. -/
theorem isLocalMinOn_badLocalIter (k : ℕ) :
    badLocalIter (-1) k ∈ relaxedSet badDomain 1 badConstraint (badLocalIter (-1)) k ∧
      IsLocalMinOn badObj (relaxedSet badDomain 1 badConstraint (badLocalIter (-1)) k)
        (badLocalIter (-1) k) := by
  rw [relaxedSet_badLocalIter]; have hxk := badLocalIter_mem_Ico k
  refine ⟨⟨le_rfl, by linarith [hxk.2]⟩, Metric.mem_nhdsWithin_iff.mpr
    ⟨-badLocalIter (-1) k, by linarith [hxk.2], fun z ⟨hball, hzIcc⟩ ↦ ?_⟩⟩
  have hdist : |z - badLocalIter (-1) k| < -badLocalIter (-1) k := by
    simpa [Metric.mem_ball, Real.dist_eq] using hball
  rw [abs_of_nonneg (sub_nonneg.mpr hzIcc.1)] at hdist
  change badObj (badLocalIter (-1) k) ≤ badObj z
  simp only [badObj_apply, abs_of_neg hxk.2, abs_of_neg (by linarith : z < 0), neg_neg]
  exact hzIcc.1

/-- Fixed-point characterization `badNu x = x ↔ x = 0` on `ℝ`. -/
theorem badNu_fixedPt_iff {x : ℝ} : badNu x = x ↔ x = 0 := by
  rw [badNu_apply]; refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · nlinarith [sq_pos_of_neg hlt]
  · rfl
  · nlinarith [sq_pos_of_pos hgt]

/-- `badNu` is `1`-Lipschitz (`LipschitzOnWith 1`) on `[-1, 0]`. -/
theorem lipschitzOnWith_one_badNu : LipschitzOnWith 1 badNu (Set.Icc (-1) 0) := by
  refine lipschitzOnWith_iff_norm_sub_le.mpr fun x hx y hy ↦ ?_
  have hfac : badNu x - badNu y =
      (1 - (1 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2)) * (x - y) := by simp; ring
  have hnn : 0 ≤ 1 - (1 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2) := by
    nlinarith [show x ^ 2 ≤ 1 by nlinarith [hx.1, hx.2], show y ^ 2 ≤ 1 by nlinarith [hy.1, hy.2],
      show x * y ≤ 1 by nlinarith [hx.1, hx.2, hy.1, hy.2]]
  have hle1 : 1 - (1 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2) ≤ 1 := by
    nlinarith [sq_nonneg (x + y / 2), sq_nonneg y]
  rw [NNReal.coe_one, Real.norm_eq_abs, Real.norm_eq_abs, hfac, abs_mul, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)

/-- Sharpness of `lipschitzOnWith_one_badNu`: because `badNu'(0) = 1`, `badNu` is not a uniform
Banach `K`-contraction on `[-1, 0]` for any `K < 1`. -/
theorem not_exists_contracting_badNu :
    ¬ ∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K badNu (Set.Icc (-1) 0) := by
  rintro ⟨K, hK, hlip⟩
  have hK_lt : (K : ℝ) < 1 := mod_cast hK
  let δ : ℝ := min 1 (1 - (K : ℝ))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leK : δ ≤ 1 - (K : ℝ) := min_le_right _ _
  have hbound := (lipschitzOnWith_iff_norm_sub_le.mp hlip)
    (x := -δ) ⟨by linarith, by linarith⟩ (y := 0) ⟨by norm_num, le_rfl⟩
  have hval : badNu (-δ) - badNu 0 = -(δ * (1 - (1 / 3 : ℝ) * δ ^ 2)) := by simp; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hval, abs_neg, abs_mul, abs_of_pos hδ_pos,
    abs_of_pos (by nlinarith : 0 < 1 - (1 / 3 : ℝ) * δ ^ 2), sub_zero, abs_neg,
    abs_of_pos hδ_pos] at hbound
  nlinarith [show δ ^ 2 ≤ δ by nlinarith]

/-- From any starting point `x₀ ∈ [-1, 0]`, the sequence `badLocalIter x₀` converges to the unique
fixed point `0` of `badNu`. -/
theorem tendsto_badLocalIter_zero {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 0) :
    Tendsto (badLocalIter x₀) atTop (𝓝 0) := by
  have hmem_step : ∀ k, badLocalIter x₀ k ∈ Set.Icc (-1 : ℝ) 0 ∧
      badLocalIter x₀ k ≤ badLocalIter x₀ (k + 1) := fun k ↦ by
    induction k with
    | zero =>
      rw [badLocalIter_zero, badLocalIter_succ, badLocalIter_zero]
      exact ⟨hx₀, (badNu_mem_Icc_and_ge hx₀).2⟩
    | succ k ih =>
      have hk1 : badLocalIter x₀ (k + 1) ∈ Set.Icc (-1 : ℝ) 0 := by
        rw [badLocalIter_succ]; exact (badNu_mem_Icc_and_ge ih.1).1
      exact ⟨hk1, by rw [badLocalIter_succ x₀ (k + 1)]; exact (badNu_mem_Icc_and_ge hk1).2⟩
  obtain ⟨L, hL_lub⟩ := Real.exists_isLUB (Set.range_nonempty _)
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hmem_step k).1.2⟩
  have htend : Tendsto (badLocalIter x₀) atTop (𝓝 L) :=
    tendsto_atTop_isLUB (monotone_nat_of_le_succ fun k ↦ (hmem_step k).2) hL_lub
  have hcont : Continuous badNu := by
    rw [badNu_def]; exact continuous_id.sub (continuous_const.mul (continuous_pow 3))
  have htend_nu : Tendsto (fun k ↦ badLocalIter x₀ (k + 1)) atTop (𝓝 (badNu L)) := by
    simpa only [badLocalIter_succ] using
      (show Tendsto (fun k ↦ badNu (badLocalIter x₀ k)) atTop (𝓝 (badNu L)) from
        (hcont.tendsto L).comp htend)
  have hfix : badNu L = L :=
    tendsto_nhds_unique htend_nu ((tendsto_add_atTop_iff_nat 1).mpr htend)
  rwa [badNu_fixedPt_iff.mp hfix] at htend

/-- Starting at `x₀ = -1`, the local-oracle sequence `badLocalIter (-1)` converges to the global
maximizer `0` of `(P_bad)`. -/
theorem tendsto_badLocalIter_neg_one : Tendsto (badLocalIter (-1)) atTop (𝓝 0) :=
  tendsto_badLocalIter_zero ⟨le_rfl, by norm_num⟩

/-- Under any global-minimizer oracle `solve` on `badDomain`, Method NIC on `(P_bad)` returns the
unique global minimizer `1` in at most the second iteration (`k = 0` or `k = 1`). -/
theorem badProblem_globalOracle_returns_one {solve : Set ℝ → ℝ}
    (hsolve : ∀ S ⊆ badDomain, IsCompact S → S.Nonempty →
      solve S ∈ S ∧ IsMinOn badObj S (solve S)) :
    nicRun badDomain 1 badConstraint solve = .returned 0 1 ∨
      nicRun badDomain 1 badConstraint solve = .returned 1 1 := by
  let x := nicSeq badDomain 1 badConstraint solve
  have hQ0_ne : (badDomain : Set ℝ).Nonempty := ⟨1, by simp [badDomain_def]⟩
  obtain ⟨hx0_mem, hx0_min⟩ := hsolve badDomain Subset.rfl isCompact_badDomain hQ0_ne
  have hx0_eq : x 0 = solve badDomain := nicSeq_zero badDomain 1 badConstraint solve
  rw [← hx0_eq, mem_badDomain_iff] at hx0_mem
  have habs0 : 1 ≤ |x 0| := by
    have hle := isMinOn_iff.mp hx0_min 1 (by simp [badDomain_def])
    rw [← hx0_eq, badObj_apply, badObj_apply, abs_one] at hle; linarith
  have hx0_cases : x 0 = 1 ∨ x 0 = -1 := by
    rcases le_or_gt 0 (x 0) with h0 | h0
    · rw [abs_of_nonneg h0] at habs0; exact Or.inl (le_antisymm hx0_mem.2 habs0)
    · rw [abs_of_neg h0] at habs0; exact Or.inr (le_antisymm (by linarith) hx0_mem.1)
  rcases hx0_cases with hx0_one | hx0_neg_one
  · refine Or.inl (nicRun_eq_returned_iff.mpr ⟨by simpa using hQ0_ne, ?_, hx0_one.symm,
      fun _ hi ↦ by omega⟩)
    change badConstraint (x 0) ≤ 0; rw [hx0_one, badConstraint_apply]; norm_num
  · have hr0_pos : 0 < badConstraint (x 0) := by rw [hx0_neg_one, badConstraint_apply]; norm_num
    have hQ1_eq : relaxedSet badDomain 1 badConstraint x 1 = Set.Icc (-2 / 3 : ℝ) 1 := by
      have hcongr : relaxedSet badDomain 1 badConstraint x 1 =
          relaxedSet badDomain 1 badConstraint (badLocalIter (-1)) 1 :=
        relaxedSet_congr fun i hi ↦ by
          obtain rfl : i = 0 := by omega
          simpa using hx0_neg_one
      rw [hcongr, relaxedSet_badLocalIter 1]; norm_num [badLocalIter]
    have hQ1_ne : (Set.Icc (-2 / 3 : ℝ) 1).Nonempty := ⟨1, by norm_num⟩
    have hx1_eq : x 1 = solve (Set.Icc (-2 / 3 : ℝ) 1) := by
      change nicSeq badDomain 1 badConstraint solve 1 = _; rw [nicSeq_apply, hQ1_eq]
    obtain ⟨hx1_mem, hx1_min⟩ := hsolve (Set.Icc (-2 / 3 : ℝ) 1)
      (fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩) isCompact_Icc hQ1_ne
    rw [← hx1_eq] at hx1_mem hx1_min
    have habs1 : 1 ≤ |x 1| := by
      have hle := isMinOn_iff.mp hx1_min 1 (by norm_num)
      rw [badObj_apply, badObj_apply, abs_one] at hle; linarith
    have hx1_one : x 1 = 1 := by
      rcases le_or_gt 0 (x 1) with h0 | h0
      · rw [abs_of_nonneg h0] at habs1; exact le_antisymm hx1_mem.2 habs1
      · rw [abs_of_neg h0] at habs1; linarith [hx1_mem.1]
    refine Or.inr (nicRun_eq_returned_iff.mpr ⟨by rw [hQ1_eq]; exact hQ1_ne, ?_, hx1_one.symm,
      fun i hi ↦ ?_⟩)
    · change badConstraint (x 1) ≤ 0; rw [hx1_one, badConstraint_apply]; norm_num
    · obtain rfl : i = 0 := by omega
      exact ⟨by simpa using hQ0_ne, not_le.mpr hr0_pos⟩

/-- Specialization of `badProblem_globalOracle_returns_one` to `globalMinOracle badObj`. -/
theorem badProblem_globalMinOracle_returns_one :
    nicRun badDomain 1 badConstraint (globalMinOracle badObj) = .returned 0 1 ∨
      nicRun badDomain 1 badConstraint (globalMinOracle badObj) = .returned 1 1 :=
  badProblem_globalOracle_returns_one fun _ hS hSc hSne ↦
    globalMinOracle_mem_and_isMinOn hSc hSne (continuousOn_badObj.mono hS)

end BadProblem

/-! ### 3. Vector-Valued vs Componentwise Constraints `(P_comp)` -/

section BertholdProblem

/-- The box domain `[1, 10] × [0, 4]` in `EuclideanSpace ℝ (Fin 2)` of Berthold's problem
`(P_comp)`. -/
def bertholdDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (1 : ℝ) 10 ∧ x 1 ∈ Set.Icc (0 : ℝ) 4}

/-- Explicit equational unfolding of `bertholdDomain`. -/
theorem bertholdDomain_def :
    bertholdDomain = {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Set.Icc (1 : ℝ) 10 ∧ x 1 ∈ Set.Icc (0 : ℝ) 4} := by rfl

@[simp, grind =] theorem mem_bertholdDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ bertholdDomain ↔ x 0 ∈ Set.Icc (1 : ℝ) 10 ∧ x 1 ∈ Set.Icc (0 : ℝ) 4 := by rfl

/-- Compactness of `bertholdDomain = [1, 10] × [0, 4]`. -/
theorem isCompact_bertholdDomain : IsCompact bertholdDomain := isCompact_finTwo_rect 1 10 0 4

/-- The linear objective `f(x) = x 0 + 4 * x 1` of problem `(P_comp)`. -/
def bertholdObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 + 4 * x 1

/-- Explicit function-level unfolding of `bertholdObj`. -/
theorem bertholdObj_def : bertholdObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + 4 * x 1 := by rfl
@[simp, grind =] theorem bertholdObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    bertholdObj x = x 0 + 4 * x 1 := by rfl

/-- Continuity of `bertholdObj` on `bertholdDomain`. -/
theorem continuousOn_bertholdObj : ContinuousOn bertholdObj bertholdDomain :=
  ((PiLp.continuous_apply 2 _ 0).add
    (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).continuousOn

/-- First nonlinear scalar constraint `r₁(x) = cos(6 * x 0) / 2 - x 1 + 9 / 5` of `(P_comp)`. -/
noncomputable def bertholdR1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (6 * x 0) / 2 - x 1 + 9 / 5

/-- Explicit function-level unfolding of `bertholdR1`. -/
theorem bertholdR1_def :
    bertholdR1 = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (6 * x 0) / 2 - x 1 + 9 / 5 := by rfl
@[simp, grind =] theorem bertholdR1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    bertholdR1 x = Real.cos (6 * x 0) / 2 - x 1 + 9 / 5 := by rfl

/-- Global Euclidean Lipschitz bound `‖bertholdR1 x - bertholdR1 y‖ ≤ √10 * ‖x - y‖` (`L₁² = 10`).
-/
theorem lipschitz_bertholdR1 (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖bertholdR1 x - bertholdR1 y‖ ≤ Real.sqrt 10 * ‖x - y‖ := by
  have hdiff : bertholdR1 x - bertholdR1 y =
      (Real.cos (6 * x 0) - Real.cos (6 * y 0)) / 2 - (x 1 - y 1) := by simp; ring
  have hcos : |(Real.cos (6 * x 0) - Real.cos (6 * y 0)) / 2| ≤ 3 * |x 0 - y 0| := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    have h6 : |6 * x 0 - 6 * y 0| = 6 * |x 0 - y 0| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [Real.abs_cos_sub_cos_le (6 * x 0) (6 * y 0)]
  have h1 : ‖bertholdR1 x - bertholdR1 y‖ ≤ 3 * |x 0 - y 0| + |x 1 - y 1| := by
    rw [Real.norm_eq_abs, hdiff]; exact (abs_sub _ _).trans (by linarith)
  have h2 := linear_comb_le_sqrt_mul_norm (by norm_num : (0 : ℝ) ≤ 3) zero_le_one (x - y)
  rw [one_mul, show (3 : ℝ) ^ 2 + 1 ^ 2 = 10 by norm_num, PiLp.sub_apply, PiLp.sub_apply] at h2
  exact h1.trans h2

/-- Second nonlinear scalar constraint `r₂(x) = -2 * sin(4 * x 0) / √(x 0) + x 1 - 2` of
`(P_comp)`. -/
noncomputable def bertholdR2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * Real.sin (4 * x 0) / Real.sqrt (x 0) + x 1 - 2

/-- Explicit function-level unfolding of `bertholdR2`. -/
theorem bertholdR2_def :
    bertholdR2 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      -2 * Real.sin (4 * x 0) / Real.sqrt (x 0) + x 1 - 2 := by rfl
@[simp, grind =] theorem bertholdR2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    bertholdR2 x = -2 * Real.sin (4 * x 0) / Real.sqrt (x 0) + x 1 - 2 := by rfl

/-- Strict positivity `0 < Real.sqrt (x 0)` of the denominator of `bertholdR2` on `bertholdDomain`.
-/
theorem sqrt_pos_of_mem_bertholdDomain {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ bertholdDomain) :
    0 < Real.sqrt (x 0) :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (mem_bertholdDomain_iff.mp hx).1.1)

private lemma cos_le_one_sub_sq_add_fourth {u : ℝ} (hu : 0 ≤ u) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  let φ : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x
  have hderiv : ∀ x : ℝ, HasDerivAt φ (-x + x ^ 3 / 6 + Real.sin x) x := fun x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2) (0 - 2 * x ^ (2 - 1) / 2) x :=
      (hasDerivAt_const x 1).sub ((hasDerivAt_pow 2 x).div_const 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (4 * x ^ (4 - 1) / 24) x :=
      (hasDerivAt_pow 4 x).div_const 24
    exact ((h1.add h2).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hderiv x).deriv]
    linarith [Real.sin_gt_sub_cube hx]
  have h0 : φ 0 ≤ φ u := hmono (le_rfl : (0 : ℝ) ≤ 0) hu hu
  dsimp [φ] at h0
  rw [Real.cos_zero] at h0
  linarith

private noncomputable def bertholdG2 (t : ℝ) : ℝ := -2 * Real.sin (4 * t) / Real.sqrt t

private noncomputable def bertholdG2Deriv (t : ℝ) : ℝ :=
  -8 * Real.cos (4 * t) / Real.sqrt t + Real.sin (4 * t) / (t * Real.sqrt t)

private lemma hasDerivAt_bertholdG2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt bertholdG2 (bertholdG2Deriv t) t := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h4 : HasDerivAt (fun s : ℝ ↦ 4 * s) (4 * 1) t := (hasDerivAt_id t).const_mul 4
  have hsin : HasDerivAt (fun s : ℝ ↦ -2 * Real.sin (4 * s))
      (-2 * (Real.cos (4 * t) * (4 * 1))) t :=
    (h4.sin).const_mul (-2)
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have hdiv := hsin.div hsq hsqrt_pos.ne'
  refine hdiv.congr_deriv ?_
  dsimp [bertholdG2Deriv]
  have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  rw [hsq_t]
  field_simp [ht.ne', hsqrt_pos.ne']
  rw [hsq_t]
  ring

private lemma bertholdG2Deriv_sq_eq {t : ℝ} (ht : 0 < t) :
    bertholdG2Deriv t ^ 2 =
      (64 * t ^ 2 + 1 - (Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) ^ 2) / t ^ 3 := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq_t : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have htrig : Real.cos (4 * t) ^ 2 + Real.sin (4 * t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (4 * t)
  have hid : (-(8 * t * Real.cos (4 * t)) + Real.sin (4 * t)) ^ 2 =
      64 * t ^ 2 + 1 - (Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) ^ 2 := by
    calc (-(8 * t * Real.cos (4 * t)) + Real.sin (4 * t)) ^ 2
        = (64 * t ^ 2 + 1) * (Real.cos (4 * t) ^ 2 + Real.sin (4 * t) ^ 2) -
            (Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) ^ 2 := by ring
      _ = 64 * t ^ 2 + 1 - (Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) ^ 2 := by
          rw [htrig, mul_one]
  dsimp [bertholdG2Deriv]
  field_simp [ht.ne', hsqrt_pos.ne']
  rw [hsq_t, hid]
  ring

private lemma g2_sq_bound_of_u_subinterval {t lo hi a b M : ℝ}
    (hlo1 : 1 ≤ lo) (hlo_hi : lo < hi) (ht_lo : lo ≤ t) (ht_hi : t ≤ hi)
    (h4hi : 4 * hi ≤ 6283185307 / 10 ^ 9)
    (ha0 : 0 ≤ a) (ha : a ≤ 2 * (314159265358979323846 / 10 ^ 20) - 4 * hi)
    (hb : 2 * (314159265358979323847 / 10 ^ 20) - 4 * lo ≤ b)
    (hc1 : 0 ≤ 1 - (a ^ 2 + a * b + b ^ 2) / 6)
    (hd2 : 0 ≤ 1 / 2 - b ^ 2 / 24)
    (hL : let c1 := 1 - (a ^ 2 + a * b + b ^ 2) / 6
      let c0 := a * b * (a + b) / 6
      let d2 := 1 / 2 - b ^ 2 / 24
      let L := fun x : ℝ ↦
        8 * x * (c1 * (6283185307 / 10 ^ 9 - 4 * x) + c0) -
          (1 - d2 * (6283185307 / 10 ^ 9 - 4 * x) ^ 2)
      let P := fun x : ℝ ↦ M * x ^ 3 - 64 * x ^ 2 - 1 + L x ^ 2
      let P0 := P lo
      let P1 := P ((3 * lo + hi) / 4)
      let P2 := P ((lo + hi) / 2)
      let P3 := P ((lo + 3 * hi) / 4)
      let P4 := P hi
      0 ≤ L lo ∧ 0 ≤ 2 * L ((lo + hi) / 2) - (L lo + L hi) / 2 ∧ 0 ≤ L hi ∧
        0 ≤ P0 ∧ 0 ≤ -13 / 12 * P0 + 4 * P1 - 3 * P2 + 4 / 3 * P3 - 1 / 4 * P4 ∧
        0 ≤ 13 / 18 * P0 - 32 / 9 * P1 + 20 / 3 * P2 - 32 / 9 * P3 + 13 / 18 * P4 ∧
        0 ≤ -1 / 4 * P0 + 4 / 3 * P1 - 3 * P2 + 4 * P3 - 13 / 12 * P4 ∧ 0 ≤ P4) :
    64 * t ^ 2 + 1 - (Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) ^ 2 ≤ M * t ^ 3 := by
  have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
    linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
    linarith [Real.pi_lt_d20]
  let u : ℝ := 2 * Real.pi - 4 * t
  let ul : ℝ := 6283185307 / 10 ^ 9 - 4 * t
  have hul_nn : 0 ≤ ul := by dsimp [ul]; linarith
  have hul_lt_u : ul < u := by dsimp [ul, u]; linarith
  have hu_pos : 0 < u := hul_nn.trans_lt hul_lt_u
  have ha_u : a ≤ u := by dsimp [u]; linarith
  have hu_b : u ≤ b := by dsimp [u]; linarith
  have h4t_eq : 4 * t = -u + 2 * Real.pi := by dsimp [u]; ring
  have hsin4 : Real.sin (4 * t) = -Real.sin u := by
    rw [h4t_eq, Real.sin_add_two_pi, Real.sin_neg]
  have hcos4 : Real.cos (4 * t) = Real.cos u := by
    rw [h4t_eq, Real.cos_add_two_pi, Real.cos_neg]
  let c1 : ℝ := 1 - (a ^ 2 + a * b + b ^ 2) / 6
  let c0 : ℝ := a * b * (a + b) / 6
  let d2 : ℝ := 1 / 2 - b ^ 2 / 24
  have hsec : u ^ 3 ≤ (a ^ 2 + a * b + b ^ 2) * u - a * b * (a + b) := by
    have hprod : 0 ≤ (b - u) * (u - a) * (u + a + b) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith [show (a ^ 2 + a * b + b ^ 2) * u - a * b * (a + b) - u ^ 3 =
      (b - u) * (u - a) * (u + a + b) by ring]
  have hsin_lb : c1 * ul + c0 ≤ Real.sin u := by
    have h1 : c1 * u + c0 ≤ u - u ^ 3 / 6 := by dsimp [c1, c0]; linarith
    have h2 : c1 * ul ≤ c1 * u := mul_le_mul_of_nonneg_left hul_lt_u.le hc1
    linarith [Real.sin_gt_sub_cube hu_pos]
  have hcos_ub : Real.cos u ≤ 1 - d2 * ul ^ 2 := by
    have hu4 : u ^ 4 ≤ b ^ 2 * u ^ 2 := by
      have hsq : u ^ 2 ≤ b ^ 2 := sq_le_sq₀ hu_pos.le (hu_pos.le.trans hu_b) |>.mpr hu_b
      nlinarith [sq_nonneg u]
    have h1 : 1 - u ^ 2 / 2 + u ^ 4 / 24 ≤ 1 - d2 * u ^ 2 := by dsimp [d2]; linarith
    have h2 : d2 * ul ^ 2 ≤ d2 * u ^ 2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ hul_nn hu_pos.le).mpr hul_lt_u.le) hd2
    linarith [cos_le_one_sub_sq_add_fourth hu_pos.le]
  let L : ℝ → ℝ := fun x ↦
    8 * x * (c1 * (6283185307 / 10 ^ 9 - 4 * x) + c0) -
      (1 - d2 * (6283185307 / 10 ^ 9 - 4 * x) ^ 2)
  let P : ℝ → ℝ := fun x ↦ M * x ^ 3 - 64 * x ^ 2 - 1 + L x ^ 2
  rcases hL with ⟨hbL0, hbL1, hbL2, hB0, hB1, hB2, hB3, hB4⟩
  have hLt_nn : 0 ≤ L t := by
    have hid : (hi - lo) ^ 2 * L t =
        L lo * (hi - t) ^ 2 +
          2 * (2 * L ((lo + hi) / 2) - (L lo + L hi) / 2) * (t - lo) * (hi - t) +
          L hi * (t - lo) ^ 2 := by dsimp [L]; ring
    have hrhs : 0 ≤ (hi - lo) ^ 2 * L t := by
      rw [hid]
      have hs1 : 0 ≤ t - lo := sub_nonneg.mpr ht_lo
      have hs2 : 0 ≤ hi - t := sub_nonneg.mpr ht_hi
      positivity
    exact nonneg_of_mul_nonneg_right hrhs (sq_pos_of_pos (sub_pos.mpr hlo_hi))
  have hW_ge : L t ≤ -(Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) := by
    rw [hcos4, hsin4]
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hlo1.trans ht_lo)
    have hmul : 8 * t * (c1 * ul + c0) ≤ 8 * t * Real.sin u :=
      mul_le_mul_of_nonneg_left hsin_lb (by positivity)
    dsimp [L, ul] at hmul hcos_ub ⊢
    linarith
  have hW_sq : L t ^ 2 ≤ (Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) ^ 2 := by
    have hsq := (sq_le_sq₀ hLt_nn (hLt_nn.trans hW_ge)).mpr hW_ge
    simpa only [neg_sq] using hsq
  have hPt_nn : 0 ≤ P t := by
    let P0 := P lo
    let P1 := P ((3 * lo + hi) / 4)
    let P2 := P ((lo + hi) / 2)
    let P3 := P ((lo + 3 * hi) / 4)
    let P4 := P hi
    have hid : (hi - lo) ^ 4 * P t =
        P0 * (hi - t) ^ 4 +
          4 * (-13 / 12 * P0 + 4 * P1 - 3 * P2 + 4 / 3 * P3 - 1 / 4 * P4) *
            (t - lo) * (hi - t) ^ 3 +
          6 * (13 / 18 * P0 - 32 / 9 * P1 + 20 / 3 * P2 - 32 / 9 * P3 + 13 / 18 * P4) *
            (t - lo) ^ 2 * (hi - t) ^ 2 +
          4 * (-1 / 4 * P0 + 4 / 3 * P1 - 3 * P2 + 4 * P3 - 13 / 12 * P4) *
            (t - lo) ^ 3 * (hi - t) +
          P4 * (t - lo) ^ 4 := by dsimp [P0, P1, P2, P3, P4, P, L]; ring
    have hrhs : 0 ≤ (hi - lo) ^ 4 * P t := by
      rw [hid]
      have hs1 : 0 ≤ t - lo := sub_nonneg.mpr ht_lo
      have hs2 : 0 ≤ hi - t := sub_nonneg.mpr ht_hi
      positivity
    exact nonneg_of_mul_nonneg_right hrhs (pow_pos (sub_pos.mpr hlo_hi) 4)
  dsimp [P] at hPt_nn
  linarith

private lemma bertholdG2Deriv_sq_le_3983_of_le {t : ℝ} (ht1 : 1 ≤ t) (ht_hi : t ≤ 29 / 20) :
    bertholdG2Deriv t ^ 2 ≤ 3983 / 100 := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [bertholdG2Deriv_sq_eq ht_pos, div_le_iff₀ (pow_pos ht_pos 3)]
  rcases le_total t (5 / 4) with ht54 | ht54
  · have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by
      linarith [Real.pi_gt_d20]
    have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by
      linarith [Real.pi_lt_d20]
    let v : ℝ := 4 * t - Real.pi
    have hv_lo : 858 / 1000 ≤ v := by dsimp [v]; linarith
    have hv_hi : v ≤ 1859 / 1000 := by dsimp [v]; linarith
    have hv_pos : 0 < v := by linarith
    have h4t : 4 * t = v + Real.pi := by dsimp [v]; ring
    have hsin4 : Real.sin (4 * t) = -Real.sin v := by rw [h4t, Real.sin_add_pi]
    have hcos4 : Real.cos (4 * t) = -Real.cos v := by rw [h4t, Real.cos_add_pi]
    have hsin_v : 3 / 4 ≤ Real.sin v := by
      have hsec : 0 ≤ (1859 / 1000 - v) * (v - 858 / 1000) * (v + 2717 / 1000) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hcub := Real.sin_gt_sub_cube hv_pos
      have hid : v - v ^ 3 / 6 =
          ((1859 / 1000 - v) * (v - 858 / 1000) * (v + 2717 / 1000)) / 6 +
            (1 - ((858 / 1000) ^ 2 + (858 / 1000) * (1859 / 1000) + (1859 / 1000) ^ 2) / 6) *
              (v - 858 / 1000) +
            (858 / 1000 - (858 / 1000) ^ 3 / 6) := by ring
      linarith
    have hW_lb : 143 / 25 ≤ -(Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) := by
      rw [hcos4, hsin4]
      rcases le_total t (28 / 25) with ht112 | ht112
      · have hv_112 : v ≤ 67 / 50 := by dsimp [v]; linarith
        have hcos_v : 0 ≤ Real.cos v := by
          have hsq : v ^ 2 ≤ (67 / 50) ^ 2 :=
            (sq_le_sq₀ hv_pos.le (by norm_num)).mpr hv_112
          linarith [@Real.one_sub_sq_div_two_le_cos v]
        have h8t : 6 ≤ 8 * t * Real.sin v := by nlinarith
        linarith
      · have hcos_v : -1 ≤ Real.cos v := Real.neg_one_le_cos v
        have h8t : 168 / 25 ≤ 8 * t * Real.sin v := by nlinarith
        linarith
    have hW_sq : (143 / 25 : ℝ) ^ 2 ≤ (Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) ^ 2 := by
      have hsq := (sq_le_sq₀ (by norm_num) (by linarith)).mpr hW_lb
      simpa only [neg_sq] using hsq
    have hcub : 0 ≤ (t - 107 / 100) ^ 2 * (t + 107 / 200) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  · exact g2_sq_bound_of_u_subinterval (lo := 5 / 4) (hi := 29 / 20) (a := 483 / 1000)
      (b := 321 / 250) (by norm_num) (by norm_num) ht54 ht_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma bertholdG2Deriv_sq_le_4183 {t : ℝ} (ht1 : 1 ≤ t) :
    bertholdG2Deriv t ^ 2 ≤ 4183 / 100 := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rcases le_total t (29 / 20) with h145 | h145
  · exact (bertholdG2Deriv_sq_le_3983_of_le ht1 h145).trans (by norm_num)
  rcases le_total (15401 / 10000) t with htail | hmid
  · rw [bertholdG2Deriv_sq_eq ht_pos, div_le_iff₀ (pow_pos ht_pos 3)]
    have hsq0 : 0 ≤ (Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) ^ 2 := sq_nonneg _
    have hc : 0 ≤ (t - 15401 / 10000) *
        (4183 / 100 * t ^ 2 + (4183 / 100 * (15401 / 10000) - 64) * t +
          (4183 / 100 * (15401 / 10000) ^ 2 - 64 * (15401 / 10000))) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  rw [bertholdG2Deriv_sq_eq ht_pos, div_le_iff₀ (pow_pos ht_pos 3)]
  rcases le_total t (3 / 2) with h150 | h150
  · exact g2_sq_bound_of_u_subinterval (lo := 29 / 20) (hi := 3 / 2) (a := 283 / 1000)
      (b := 121 / 250) (by norm_num) (by norm_num) h145 h150 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total t (38 / 25) with h152 | h152
  · exact g2_sq_bound_of_u_subinterval (lo := 3 / 2) (hi := 38 / 25) (a := 203 / 1000)
      (b := 71 / 250) (by norm_num) (by norm_num) h150 h152 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total t (61 / 40) with h1525 | h1525
  · exact g2_sq_bound_of_u_subinterval (lo := 38 / 25) (hi := 61 / 40) (a := 183 / 1000)
      (b := 51 / 250) (by norm_num) (by norm_num) h152 h1525 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_total t (153 / 100) with h153 | h153
  · exact g2_sq_bound_of_u_subinterval (lo := 61 / 40) (hi := 153 / 100) (a := 163 / 1000)
      (b := 23 / 125) (by norm_num) (by norm_num) h1525 h153 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact g2_sq_bound_of_u_subinterval (lo := 153 / 100) (hi := 15401 / 10000) (a := 61 / 500)
      (b := 41 / 250) (by norm_num) (by norm_num) h153 hmid (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma bertholdJointDeriv_sq_le_4883 {t : ℝ} (ht1 : 1 ≤ t) :
    (-3 * Real.sin (6 * t)) ^ 2 + bertholdG2Deriv t ^ 2 ≤ 4883 / 100 := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hsin_sq1 : (-3 * Real.sin (6 * t)) ^ 2 ≤ 9 := by nlinarith [Real.sin_sq_le_one (6 * t)]
  rcases le_total t (29 / 20) with h145 | h145
  · linarith [bertholdG2Deriv_sq_le_3983_of_le ht1 h145]
  rcases le_total (81 / 50) t with h162 | h162
  · have hg2 : bertholdG2Deriv t ^ 2 ≤ 3983 / 100 := by
      rw [bertholdG2Deriv_sq_eq ht_pos, div_le_iff₀ (pow_pos ht_pos 3)]
      have hsq0 : 0 ≤ (Real.cos (4 * t) + 8 * t * Real.sin (4 * t)) ^ 2 := sq_nonneg _
      have hc : 0 ≤ (t - 81 / 50) *
          (3983 / 100 * t ^ 2 + (3983 / 100 * (81 / 50) - 64) * t +
            (3983 / 100 * (81 / 50) ^ 2 - 64 * (81 / 50))) :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    linarith
  · have hpi_lo : (314159265358979323846 : ℝ) / 10 ^ 20 < Real.pi := by linarith [Real.pi_gt_d20]
    have hpi_hi : Real.pi < (314159265358979323847 : ℝ) / 10 ^ 20 := by linarith [Real.pi_lt_d20]
    have habs_w : |6 * t - 3 * Real.pi| ≤ 3 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h6t : 6 * t = (6 * t - 3 * Real.pi) + Real.pi + 2 * Real.pi := by ring
    have habs_sin : |Real.sin (6 * t)| ≤ 3 / 4 := by
      rw [h6t, Real.sin_add_two_pi, Real.sin_add_pi, abs_neg]
      exact Real.abs_sin_le_abs.trans habs_w
    have hsin_sq : (-3 * Real.sin (6 * t)) ^ 2 ≤ 81 / 16 := by
      have hsq := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr habs_sin
      rw [sq_abs] at hsq; nlinarith
    linarith [bertholdG2Deriv_sq_le_4183 ht1]

/-- Euclidean Lipschitz bound `‖bertholdR2 x - bertholdR2 y‖ ≤ √(4283 / 100) * ‖x - y‖`
(`L₂² = 42.83`) on `bertholdDomain = [1, 10] × [0, 4]`. -/
theorem lipschitz_bertholdR2 {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ bertholdDomain) (hy : y ∈ bertholdDomain) :
    ‖bertholdR2 x - bertholdR2 y‖ ≤ Real.sqrt (4283 / 100) * ‖x - y‖ := by
  have hx0 := (mem_bertholdDomain_iff.mp hx).1
  have hy0 := (mem_bertholdDomain_iff.mp hy).1
  have hg2_lip : |bertholdG2 (x 0) - bertholdG2 (y 0)| ≤
      Real.sqrt (4183 / 100) * |x 0 - y 0| := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := bertholdG2) (f' := bertholdG2Deriv) (s := Set.Icc 1 10) (C := Real.sqrt (4183 / 100))
      (fun t ht ↦ (hasDerivAt_bertholdG2 (lt_of_lt_of_le zero_lt_one ht.1)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (bertholdG2Deriv_sq_le_4183 ht.1))
      (convex_Icc 1 10) hy0 hx0
    simpa only [Real.norm_eq_abs] using hmv
  have hdiff : bertholdR2 x - bertholdR2 y =
      (bertholdG2 (x 0) - bertholdG2 (y 0)) + (x 1 - y 1) := by simp [bertholdG2]; ring
  have h1 : ‖bertholdR2 x - bertholdR2 y‖ ≤
      Real.sqrt (4183 / 100) * |x 0 - y 0| + 1 * |x 1 - y 1| := by
    rw [Real.norm_eq_abs, hdiff, one_mul]
    exact (abs_add_le _ _).trans (add_le_add_left hg2_lip _)
  have h2 := linear_comb_le_sqrt_mul_norm (Real.sqrt_nonneg (4183 / 100)) zero_le_one (x - y)
  rw [Real.sq_sqrt (by norm_num), show (4183 : ℝ) / 100 + 1 ^ 2 = 4283 / 100 by norm_num,
    PiLp.sub_apply, PiLp.sub_apply] at h2
  exact h1.trans h2

/-- Original two-component vector constraint `(bertholdR1 x, bertholdR2 x)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def bertholdOrigVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then bertholdR1 x else bertholdR2 x)

/-- Explicit function-level unfolding of `bertholdOrigVec`. -/
theorem bertholdOrigVec_def :
    bertholdOrigVec = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then bertholdR1 x else bertholdR2 x) := by rfl
@[simp, grind =] theorem bertholdOrigVec_zero (x : EuclideanSpace ℝ (Fin 2)) :
    bertholdOrigVec x 0 = bertholdR1 x := by rfl
@[simp, grind =] theorem bertholdOrigVec_one (x : EuclideanSpace ℝ (Fin 2)) :
    bertholdOrigVec x 1 = bertholdR2 x := by rfl

private lemma cauchy_joint_jac_sq (u1 u2 a b d0 d1 : ℝ) :
    (u1 * (a * d0 - d1) + u2 * (b * d0 + d1)) ^ 2 ≤
      (u1 ^ 2 + u2 ^ 2) * ((a ^ 2 + b ^ 2 + 2) * (d0 ^ 2 + d1 ^ 2)) := by
  have h1 : (u1 * (a * d0 - d1) + u2 * (b * d0 + d1)) ^ 2 ≤
      (u1 ^ 2 + u2 ^ 2) * ((a * d0 - d1) ^ 2 + (b * d0 + d1) ^ 2) := sub_nonneg.mp <| by
    rw [show (u1 ^ 2 + u2 ^ 2) * ((a * d0 - d1) ^ 2 + (b * d0 + d1) ^ 2) -
        (u1 * (a * d0 - d1) + u2 * (b * d0 + d1)) ^ 2 =
        (u1 * (b * d0 + d1) - u2 * (a * d0 - d1)) ^ 2 by ring]
    exact sq_nonneg _
  have h2 : (a * d0 - d1) ^ 2 + (b * d0 + d1) ^ 2 ≤
      (a ^ 2 + b ^ 2 + 2) * (d0 ^ 2 + d1 ^ 2) := sub_nonneg.mp <| by
    rw [show (a ^ 2 + b ^ 2 + 2) * (d0 ^ 2 + d1 ^ 2) -
        ((a * d0 - d1) ^ 2 + (b * d0 + d1) ^ 2) =
        (d0 + a * d1) ^ 2 + (d0 - b * d1) ^ 2 by ring]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Euclidean Lipschitz bound `‖bertholdOrigVec x - bertholdOrigVec y‖ ≤ √(5083 / 100) * ‖x - y‖`
(`L² = 50.83`) on `bertholdDomain = [1, 10] × [0, 4]`. -/
theorem lipschitz_bertholdOrigVec {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ bertholdDomain) (hy : y ∈ bertholdDomain) :
    ‖bertholdOrigVec x - bertholdOrigVec y‖ ≤ Real.sqrt (5083 / 100) * ‖x - y‖ := by
  have hx0 := (mem_bertholdDomain_iff.mp hx).1
  have hy0 := (mem_bertholdDomain_iff.mp hy).1
  let u1 : ℝ := bertholdR1 x - bertholdR1 y
  let u2 : ℝ := bertholdR2 x - bertholdR2 y
  let d0 : ℝ := x 0 - y 0
  let d1 : ℝ := x 1 - y 1
  have hnorm_diff : ‖bertholdOrigVec x - bertholdOrigVec y‖ ^ 2 = u1 ^ 2 + u2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [u1, u2]
  have hnorm_xy : ‖x - y‖ ^ 2 = d0 ^ 2 + d1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [d0, d1]
  have hz_ge1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 ≤ y 0 + s * d0 := fun s hs ↦ by
    have hconv : (1 - s) * y 0 + s * x 0 = y 0 + s * d0 := by dsimp [d0]; ring
    have h1 : 1 - s ≤ (1 - s) * y 0 := le_mul_of_one_le_right (sub_nonneg.mpr hs.2) hy0.1
    have h2 : s ≤ s * x 0 := le_mul_of_one_le_right hs.1 hx0.1
    linarith
  let ψ : ℝ → ℝ := fun s ↦
    u1 * (Real.cos (6 * (y 0 + s * d0)) / 2 - (y 1 + s * d1) + 9 / 5) +
      u2 * (bertholdG2 (y 0 + s * d0) + (y 1 + s * d1) - 2)
  let ψ' : ℝ → ℝ := fun s ↦
    u1 * (-3 * Real.sin (6 * (y 0 + s * d0)) * d0 - d1) +
      u2 * (bertholdG2Deriv (y 0 + s * d0) * d0 + d1)
  have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' s) (Set.Icc 0 1) s := by
    intro s hs
    have hlin0 : HasDerivAt (fun τ : ℝ ↦ y 0 + τ * d0) (0 + 1 * d0) s :=
      (hasDerivAt_const s (y 0)).add ((hasDerivAt_id s).mul_const d0)
    have hlin1 : HasDerivAt (fun τ : ℝ ↦ y 1 + τ * d1) (0 + 1 * d1) s :=
      (hasDerivAt_const s (y 1)).add ((hasDerivAt_id s).mul_const d1)
    have h6 : HasDerivAt (fun τ : ℝ ↦ 6 * (y 0 + τ * d0)) (6 * (0 + 1 * d0)) s := hlin0.const_mul 6
    have hr1 : HasDerivAt (fun τ : ℝ ↦ Real.cos (6 * (y 0 + τ * d0)) / 2 - (y 1 + τ * d1) + 9 / 5)
        (-Real.sin (6 * (y 0 + s * d0)) * (6 * (0 + 1 * d0)) / 2 - (0 + 1 * d1) + 0) s :=
      ((h6.cos.div_const 2).sub hlin1).add (hasDerivAt_const s (9 / 5))
    have hg2_comp : HasDerivAt (fun τ : ℝ ↦ bertholdG2 (y 0 + τ * d0))
        (bertholdG2Deriv (y 0 + s * d0) * (0 + 1 * d0)) s :=
      HasDerivAt.comp_of_eq s
        (hasDerivAt_bertholdG2 (lt_of_lt_of_le zero_lt_one (hz_ge1 s hs))) hlin0 rfl
    have hr2 : HasDerivAt (fun τ : ℝ ↦ bertholdG2 (y 0 + τ * d0) + (y 1 + τ * d1) - 2)
        (bertholdG2Deriv (y 0 + s * d0) * (0 + 1 * d0) + (0 + 1 * d1) - 0) s :=
      (hg2_comp.add hlin1).sub (hasDerivAt_const s 2)
    exact (((hr1.const_mul u1).add (hr2.const_mul u2)).congr_deriv
      (by dsimp [ψ']; ring)).hasDerivWithinAt
  let C : ℝ := ‖bertholdOrigVec x - bertholdOrigVec y‖ * Real.sqrt (5083 / 100) * ‖x - y‖
  have hψ'_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ψ' s‖ ≤ C := by
    intro s hs
    have hab : (-3 * Real.sin (6 * (y 0 + s * d0))) ^ 2 +
        bertholdG2Deriv (y 0 + s * d0) ^ 2 + 2 ≤ 5083 / 100 := by
      linarith [bertholdJointDeriv_sq_le_4883 (hz_ge1 s hs)]
    have hsq_le : ψ' s ^ 2 ≤ C ^ 2 := by
      have hC_sq : C ^ 2 = (u1 ^ 2 + u2 ^ 2) * ((5083 / 100) * (d0 ^ 2 + d1 ^ 2)) := by
        dsimp [C]
        rw [mul_pow, mul_pow, hnorm_diff, hnorm_xy, Real.sq_sqrt (by norm_num), mul_assoc]
      rw [hC_sq]
      exact (cauchy_joint_jac_sq u1 u2 (-3 * Real.sin (6 * (y 0 + s * d0)))
        (bertholdG2Deriv (y 0 + s * d0)) d0 d1).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hab (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by dsimp [C]; positivity))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hψ_deriv hψ'_bound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hψ_diff : ψ 1 - ψ 0 = ‖bertholdOrigVec x - bertholdOrigVec y‖ ^ 2 := by
    rw [hnorm_diff]; dsimp [ψ, bertholdG2, u1, u2, d0, d1, bertholdR1, bertholdR2]; ring
  rw [hψ_diff, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sub_zero, abs_one, mul_one]
    at hmv
  by_cases h0 : ‖bertholdOrigVec x - bertholdOrigVec y‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖bertholdOrigVec x - bertholdOrigVec y‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_left (by simpa only [C, sq, mul_assoc] using hmv) hpos

/-- Nonemptiness of the feasible set `(feasibleSet bertholdDomain bertholdOrigVec).Nonempty` of
problem `(P_comp)` (witnessed explicitly by `(5 * π / 8, 23 / 10)`). -/
theorem nonempty_feasibleSet_bertholdOrigVec :
    (feasibleSet bertholdDomain bertholdOrigVec).Nonempty := by
  let xFeas : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 5 * Real.pi / 8 else 23 / 10)
  refine ⟨xFeas, mem_feasibleSet_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
  · rw [mem_bertholdDomain_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp [xFeas]; linarith [Real.pi_gt_three]
    · dsimp [xFeas]; linarith [Real.pi_lt_four]
    · dsimp [xFeas]; norm_num
  · fin_cases i
    · change bertholdR1 xFeas ≤ 0
      dsimp [bertholdR1, xFeas]
      linarith [Real.cos_le_one (6 * (5 * Real.pi / 8))]
    · change bertholdR2 xFeas ≤ 0
      dsimp [bertholdR2, xFeas]
      have hsin : Real.sin (4 * (5 * Real.pi / 8)) = 1 := by
        rw [show 4 * (5 * Real.pi / 8) = Real.pi / 2 + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_pi_div_two]
      have hsqrt_pos : 0 < Real.sqrt (5 * Real.pi / 8) :=
        Real.sqrt_pos.mpr (by linarith [Real.pi_gt_three])
      have hsqrt_lt : Real.sqrt (5 * Real.pi / 8) < 2 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq zero_le_two).symm]
        exact Real.sqrt_lt_sqrt (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_lt_four])
      rw [hsin, mul_one, neg_div]
      have hdiv : 1 < 2 / Real.sqrt (5 * Real.pi / 8) := (lt_div_iff₀ hsqrt_pos).mpr (by linarith)
      linarith

/-- Indexed family of separate scalar constraints `0 ↦ bertholdR1`, `1 ↦ bertholdR2` for
`maxComponentCutRadius`. -/
noncomputable def bertholdOrigComp (i : Fin 2) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  if i = 0 then bertholdR1 else bertholdR2

/-- Explicit unfolding of `bertholdOrigComp`. -/
theorem bertholdOrigComp_def (i : Fin 2) :
    bertholdOrigComp i = if i = 0 then bertholdR1 else bertholdR2 := by rfl
@[simp, grind =] theorem bertholdOrigComp_zero : bertholdOrigComp 0 = bertholdR1 := by rfl
@[simp, grind =] theorem bertholdOrigComp_one : bertholdOrigComp 1 = bertholdR2 := by rfl

/-- Manipulated vector constraint `(bertholdR1 x, bertholdR1 x)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def bertholdManipVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ bertholdR1 x)

/-- Explicit function-level unfolding of `bertholdManipVec`. -/
theorem bertholdManipVec_def :
    bertholdManipVec = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 (fun _ : Fin 2 ↦ bertholdR1 x) := by rfl
@[simp, grind =] theorem bertholdManipVec_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    bertholdManipVec x i = bertholdR1 x := by rfl

/-- Global Euclidean Lipschitz bound `‖bertholdManipVec x - bertholdManipVec y‖ ≤ √20 * ‖x - y‖`
(`L² = 20`). -/
theorem lipschitz_bertholdManipVec (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖bertholdManipVec x - bertholdManipVec y‖ ≤ Real.sqrt 20 * ‖x - y‖ := by
  have hsq1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (lipschitz_bertholdR1 x y)
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at hsq1
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, bertholdManipVec_apply]; linarith

/-- Minimality of `L = √20` (`L² = 20`) among all Euclidean Lipschitz constants of
`bertholdManipVec = (bertholdR1, bertholdR1)` on `bertholdDomain = [1, 10] × [0, 4]`: every
`0 ≤ L` satisfying `∀ x ∈ bertholdDomain, ∀ y ∈ bertholdDomain,
‖bertholdManipVec x - bertholdManipVec y‖ ≤ L * ‖x - y‖` satisfies `Real.sqrt 20 ≤ L`. -/
theorem sqrt_twenty_le_of_lipschitz_bertholdManipVec {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ bertholdDomain, ∀ y ∈ bertholdDomain,
      ‖bertholdManipVec x - bertholdManipVec y‖ ≤ L * ‖x - y‖) :
    Real.sqrt 20 ≤ L := by
  by_contra hlt
  push Not at hlt
  have hL_sq : L ^ 2 < 20 := by
    have hsq := (sq_lt_sq₀ hL (Real.sqrt_nonneg 20)).mpr hlt
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  let h : ℝ := min (1 / 10) (Real.sqrt ((20 - L ^ 2) / 2000))
  have hh_pos : 0 < h :=
    lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) (by norm_num)))
  have hh_le : h ≤ 1 / 10 := min_le_left _ _
  have hh_sq : h ^ 2 ≤ (20 - L ^ 2) / 2000 := by
    have hle := min_le_right (1 / 10) (Real.sqrt ((20 - L ^ 2) / 2000))
    have hsq := (sq_le_sq₀ hh_pos.le (Real.sqrt_nonneg _)).mpr hle
    rwa [Real.sq_sqrt (div_nonneg (by linarith) (by norm_num))] at hsq
  let xStar : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 5 * Real.pi / 12 else 1)
  let xPert : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 5 * Real.pi / 12 + 3 * h else 1 + h)
  have hxStar_mem : xStar ∈ bertholdDomain := by
    rw [mem_bertholdDomain_iff]
    exact ⟨⟨by dsimp [xStar]; linarith [Real.pi_gt_three],
      by dsimp [xStar]; linarith [Real.pi_lt_four]⟩, by dsimp [xStar]; norm_num⟩
  have hxPert_mem : xPert ∈ bertholdDomain := by
    rw [mem_bertholdDomain_iff]
    exact ⟨⟨by dsimp [xPert]; linarith [Real.pi_gt_three],
      by dsimp [xPert]; linarith [Real.pi_lt_four]⟩,
      ⟨by dsimp [xPert]; linarith, by dsimp [xPert]; linarith⟩⟩
  have hcos_star : Real.cos (6 * xStar 0) = 0 := by
    dsimp [xStar]
    rw [show 6 * (5 * Real.pi / 12) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_div_two]
  have hcos_pert : Real.cos (6 * xPert 0) = -Real.sin (18 * h) := by
    dsimp [xPert]
    rw [show 6 * (5 * Real.pi / 12 + 3 * h) = (18 * h + Real.pi / 2) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_pi_div_two]
  have hr1_diff : bertholdR1 xStar - bertholdR1 xPert = Real.sin (18 * h) / 2 + h := by
    simp only [bertholdR1_apply, hcos_star, hcos_pert]
    dsimp [xStar, xPert]; ring
  have hsin_gt : 18 * h - 972 * h ^ 3 < Real.sin (18 * h) := by
    have hcub := Real.sin_gt_sub_cube (by positivity : 0 < 18 * h)
    linarith [show 18 * h - (18 * h) ^ 3 / 6 = 18 * h - 972 * h ^ 3 by ring]
  have hr1_lb : 10 * h - 486 * h ^ 3 < bertholdR1 xStar - bertholdR1 xPert := by linarith
  have hlb_pos : 0 < 10 * h - 486 * h ^ 3 := by
    have hh2 : h ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith
  have hmanip_sq :
      2 * (10 * h - 486 * h ^ 3) ^ 2 < ‖bertholdManipVec xPert - bertholdManipVec xStar‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, bertholdManipVec_apply]
    nlinarith
  have hxy_sq : ‖xPert - xStar‖ ^ 2 = 10 * h ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    dsimp [xPert, xStar]; ring
  have hub_sq : ‖bertholdManipVec xPert - bertholdManipVec xStar‖ ^ 2 ≤ L ^ 2 * (10 * h ^ 2) := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (hlip xPert hxPert_mem xStar hxStar_mem)
    rwa [mul_pow, hxy_sq] at hsq
  have hdiv : 2 * (10 - 486 * h ^ 2) ^ 2 < 10 * L ^ 2 := by
    have h1 : 2 * (10 * h - 486 * h ^ 3) ^ 2 = h ^ 2 * (2 * (10 - 486 * h ^ 2) ^ 2) := by ring
    have h2 : L ^ 2 * (10 * h ^ 2) = h ^ 2 * (10 * L ^ 2) := by ring
    have hlt' : h ^ 2 * (2 * (10 - 486 * h ^ 2) ^ 2) < h ^ 2 * (10 * L ^ 2) := by linarith
    exact lt_of_mul_lt_mul_left hlt' (sq_nonneg h)
  nlinarith [sq_nonneg (h ^ 2)]

/-- The initial global minimizer `(1, 0)` of `bertholdObj` over `bertholdDomain`. -/
def bertholdInitPoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)

/-- Explicit equational unfolding of `bertholdInitPoint`. -/
theorem bertholdInitPoint_def :
    bertholdInitPoint = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by rfl
@[simp, grind =] theorem bertholdInitPoint_zero : bertholdInitPoint 0 = 1 := by rfl
@[simp, grind =] theorem bertholdInitPoint_one : bertholdInitPoint 1 = 0 := by rfl

/-- Membership `bertholdInitPoint ∈ bertholdDomain`. -/
theorem bertholdInitPoint_mem_bertholdDomain : bertholdInitPoint ∈ bertholdDomain := by
  rw [mem_bertholdDomain_iff]; simp

/-- Global optimality of `bertholdInitPoint = (1, 0)` for `bertholdObj` on `bertholdDomain`. -/
theorem isMinOn_bertholdInitPoint_bertholdDomain :
    IsMinOn bertholdObj bertholdDomain bertholdInitPoint := by
  refine isMinOn_iff.mpr fun x hx ↦ ?_
  rw [mem_bertholdDomain_iff] at hx
  simp only [bertholdObj_apply, bertholdInitPoint_zero, bertholdInitPoint_one, mul_zero, add_zero]
  linarith [hx.1.1, hx.2.1]

/-- Uniqueness of `bertholdInitPoint` as the global minimizer of `bertholdObj` on `bertholdDomain`.
-/
theorem eq_bertholdInitPoint_of_mem_bertholdDomain_of_bertholdObj_le
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ bertholdDomain)
    (hle : bertholdObj x ≤ bertholdObj bertholdInitPoint) : x = bertholdInitPoint := by
  rw [mem_bertholdDomain_iff] at hx
  simp only [bertholdObj_apply, bertholdInitPoint_zero, bertholdInitPoint_one, mul_zero,
    add_zero] at hle
  ext i; fin_cases i <;> simp [show x 0 = 1 by linarith [hx.1.1, hx.2.1],
    show x 1 = 0 by linarith [hx.1.1, hx.2.1]]

/-- Strict constraint violation `0 < bertholdR1 bertholdInitPoint` of the first component at
`(1, 0)`. -/
theorem bertholdR1_bertholdInitPoint_pos : 0 < bertholdR1 bertholdInitPoint := by
  simp only [bertholdR1_apply, bertholdInitPoint_zero, bertholdInitPoint_one, mul_one, sub_zero]
  linarith [Real.neg_one_le_cos 6]

/-- Strict satisfaction `bertholdR2 bertholdInitPoint < 0` of the second component at `(1, 0)`. -/
theorem bertholdR2_bertholdInitPoint_neg : bertholdR2 bertholdInitPoint < 0 := by
  simp only [bertholdR2_apply, bertholdInitPoint_zero, bertholdInitPoint_one, mul_one,
    Real.sqrt_one, div_one, add_zero]
  linarith [Real.sin_sub_pi 4, Real.sin_lt (by linarith [Real.pi_lt_four] : 0 < 4 - Real.pi),
    Real.pi_gt_three]

/-- Nonpositivity `bertholdR2 bertholdInitPoint ≤ 0` of the second component at `(1, 0)`. -/
theorem bertholdR2_bertholdInitPoint_nonpos : bertholdR2 bertholdInitPoint ≤ 0 :=
  bertholdR2_bertholdInitPoint_neg.le

/-- Original `(P_comp)` regime at `bertholdInitPoint = (1, 0)`: because `bertholdR1 > 0` while
`bertholdR2 < 0`, for `L₁ = √10` and any `0 < L₂`, the separate-component `maxComponentCutRadius`
equals `bertholdR1 bertholdInitPoint / √10`, strictly exceeding the combined Euclidean cut radius
`bertholdR1 bertholdInitPoint / √(5083 / 100)` at `L = √(5083 / 100)`. -/
theorem berthold_separate_gt_combined_at_init {L₂ : ℝ} (hL₂ : 0 < L₂) :
    let Lp : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.sqrt 10 else L₂
    maxComponentCutRadius Lp bertholdOrigComp bertholdInitPoint =
        bertholdR1 bertholdInitPoint / Real.sqrt 10 ∧
      cutRadius (Real.sqrt (5083 / 100)) bertholdOrigVec bertholdInitPoint =
        bertholdR1 bertholdInitPoint / Real.sqrt (5083 / 100) ∧
      cutRadius (Real.sqrt (5083 / 100)) bertholdOrigVec bertholdInitPoint <
        maxComponentCutRadius Lp bertholdOrigComp bertholdInitPoint := by
  intro Lp
  have hr1_pos := bertholdR1_bertholdInitPoint_pos
  have hr2_le := bertholdR2_bertholdInitPoint_nonpos
  have hLp : ∀ i : Fin 2, 0 ≤ Lp i := Fin.forall_fin_two.mpr ⟨Real.sqrt_nonneg 10, hL₂.le⟩
  have hcut0 : cutRadius (Lp 0) (bertholdOrigComp 0) bertholdInitPoint =
      bertholdR1 bertholdInitPoint / Real.sqrt 10 := by
    change cutRadius (Real.sqrt 10) bertholdR1 bertholdInitPoint = _
    rw [cutRadius_def, sup_eq_left.mpr hr1_pos.le, Real.norm_of_nonneg hr1_pos.le]
  have hcut1 : cutRadius (Lp 1) (bertholdOrigComp 1) bertholdInitPoint = 0 :=
    cutRadius_eq_zero_of_le_zero hr2_le
  have hmax : maxComponentCutRadius Lp bertholdOrigComp bertholdInitPoint =
      bertholdR1 bertholdInitPoint / Real.sqrt 10 :=
    le_antisymm ((maxComponentCutRadius_le_iff hLp (by positivity)).mpr
      (Fin.forall_fin_two.mpr ⟨hcut0.le, hcut1.le.trans (by positivity)⟩))
      (hcut0 ▸ le_maxComponentCutRadius bertholdOrigComp bertholdInitPoint (hLp 0))
  have hsq := norm_sup_zero_sq_finTwo (bertholdOrigVec bertholdInitPoint)
  rw [bertholdOrigVec_zero, bertholdOrigVec_one, max_eq_left hr1_pos.le,
    max_eq_right hr2_le] at hsq
  have hcomb : cutRadius (Real.sqrt (5083 / 100)) bertholdOrigVec bertholdInitPoint =
      bertholdR1 bertholdInitPoint / Real.sqrt (5083 / 100) := by
    rw [cutRadius_def, (sq_eq_sq₀ (norm_nonneg _) hr1_pos.le).mp (by linarith)]
  refine ⟨hmax, hcomb, ?_⟩
  rw [hmax, hcomb]
  exact div_lt_div_of_pos_left hr1_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

/-- End-to-end verified original `(P_comp)` cut comparison at `bertholdInitPoint = (1, 0)` with
proven Lipschitz constants `L₁ = √10`, `L₂ = √(4283 / 100)`, and `L = √(5083 / 100)` on
`bertholdDomain`, nonempty feasible set, proven outer-approximation cut validity for both cuts on
every feasible point, and strict cut-radius dominance `C < C₀`. -/
theorem berthold_separate_gt_combined_at_init_verified :
    let Lp : Fin 2 → ℝ :=
      fun i ↦ if i = 0 then Real.sqrt 10 else Real.sqrt (4283 / 100)
    let L : ℝ := Real.sqrt (5083 / 100)
    (feasibleSet bertholdDomain bertholdOrigVec).Nonempty ∧
      (∀ i, ∀ x ∈ bertholdDomain, ∀ y ∈ bertholdDomain,
        ‖bertholdOrigComp i x - bertholdOrigComp i y‖ ≤ Lp i * ‖x - y‖) ∧
      (∀ x ∈ bertholdDomain, ∀ y ∈ bertholdDomain,
        ‖bertholdOrigVec x - bertholdOrigVec y‖ ≤ L * ‖x - y‖) ∧
      (∀ z ∈ feasibleSet bertholdDomain bertholdOrigVec,
        maxComponentCutRadius Lp bertholdOrigComp bertholdInitPoint ≤
          ‖z - bertholdInitPoint‖ ∧
        cutRadius L bertholdOrigVec bertholdInitPoint ≤ ‖z - bertholdInitPoint‖) ∧
      cutRadius L bertholdOrigVec bertholdInitPoint <
        maxComponentCutRadius Lp bertholdOrigComp bertholdInitPoint := by
  intro Lp L
  have hL₂ : 0 < Real.sqrt (4283 / 100) := Real.sqrt_pos.mpr (by norm_num)
  have hL : 0 < L := Real.sqrt_pos.mpr (by norm_num)
  have hcomp_lip : ∀ i, ∀ x ∈ bertholdDomain, ∀ y ∈ bertholdDomain,
      ‖bertholdOrigComp i x - bertholdOrigComp i y‖ ≤ Lp i * ‖x - y‖ := by
    intro i x hx y hy
    fin_cases i
    · simpa [Lp] using lipschitz_bertholdR1 x y
    · simpa [Lp] using lipschitz_bertholdR2 hx hy
  obtain ⟨hmax, -, hlt⟩ := berthold_separate_gt_combined_at_init hL₂
  refine ⟨nonempty_feasibleSet_bertholdOrigVec, hcomp_lip,
    fun x hx y hy ↦ lipschitz_bertholdOrigVec hx hy, fun z hz ↦ ?_, hlt⟩
  obtain ⟨hzΩ, hrz⟩ := mem_feasibleSet_iff.mp hz
  have hcomb_valid : cutRadius L bertholdOrigVec bertholdInitPoint ≤ ‖z - bertholdInitPoint‖ :=
    isNormInducedCut_iff_cutRadius_le.mp (isNormInducedCut_of_lipschitz hL hrz
      (lipschitz_bertholdOrigVec hzΩ bertholdInitPoint_mem_bertholdDomain))
  have hr1_z : bertholdR1 z ≤ 0 := hrz 0
  have hr1_valid : cutRadius (Real.sqrt 10) bertholdR1 bertholdInitPoint ≤
      ‖z - bertholdInitPoint‖ :=
    isNormInducedCut_iff_cutRadius_le.mp
      (isNormInducedCut_of_lipschitz (Real.sqrt_pos.mpr (by norm_num)) hr1_z
        (lipschitz_bertholdR1 z bertholdInitPoint))
  have hsep_valid : maxComponentCutRadius Lp bertholdOrigComp bertholdInitPoint ≤
      ‖z - bertholdInitPoint‖ := by
    rw [hmax]
    have hr1_pos := bertholdR1_bertholdInitPoint_pos
    rwa [cutRadius_def, sup_eq_left.mpr hr1_pos.le, Real.norm_of_nonneg hr1_pos.le] at hr1_valid
  exact ⟨hsep_valid, hcomb_valid⟩

/-- Manipulated `(P_comp)` regime at `bertholdInitPoint = (1, 0)`: on
`bertholdManipVec = (bertholdR1, bertholdR1)` with optimal Euclidean Lipschitz constant `L = √20`
and non-minimal componentwise Lipschitz constants `L₁ = L₂ = √15`, both `L = √20` and `Lᵢ = √15`
are valid global Lipschitz constants, and the combined Euclidean cut radius
`bertholdR1 bertholdInitPoint / √10` strictly exceeds the separate-component
`maxComponentCutRadius = bertholdR1 bertholdInitPoint / √15`. -/
theorem berthold_combined_gt_separate_at_init :
    let Lp : Fin 2 → ℝ := fun _ ↦ Real.sqrt 15
    let rp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ bertholdR1
    (∀ i x y, ‖rp i x - rp i y‖ ≤ Lp i * ‖x - y‖) ∧
      maxComponentCutRadius Lp rp bertholdInitPoint =
        bertholdR1 bertholdInitPoint / Real.sqrt 15 ∧
      cutRadius (Real.sqrt 20) bertholdManipVec bertholdInitPoint =
        bertholdR1 bertholdInitPoint / Real.sqrt 10 ∧
      maxComponentCutRadius Lp rp bertholdInitPoint <
        cutRadius (Real.sqrt 20) bertholdManipVec bertholdInitPoint := by
  intro Lp rp
  have hr1_pos := bertholdR1_bertholdInitPoint_pos
  have hlip_rp : ∀ i x y, ‖rp i x - rp i y‖ ≤ Lp i * ‖x - y‖ := fun _ x y ↦
    (lipschitz_bertholdR1 x y).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) (norm_nonneg _))
  have hcut : ∀ i : Fin 2, cutRadius (Lp i) (rp i) bertholdInitPoint =
      bertholdR1 bertholdInitPoint / Real.sqrt 15 := fun _ ↦ by
    change cutRadius (Real.sqrt 15) bertholdR1 bertholdInitPoint = _
    rw [cutRadius_def, sup_eq_left.mpr hr1_pos.le, Real.norm_of_nonneg hr1_pos.le]
  have hmax : maxComponentCutRadius Lp rp bertholdInitPoint =
      bertholdR1 bertholdInitPoint / Real.sqrt 15 :=
    le_antisymm ((maxComponentCutRadius_le_iff (fun _ ↦ Real.sqrt_nonneg 15) (by positivity)).mpr
      fun i ↦ (hcut i).le)
      (hcut 0 ▸ le_maxComponentCutRadius rp bertholdInitPoint (Real.sqrt_nonneg 15))
  have hsq := norm_sup_zero_sq_finTwo (bertholdManipVec bertholdInitPoint)
  rw [bertholdManipVec_apply, bertholdManipVec_apply, max_eq_left hr1_pos.le] at hsq
  have hnorm : ‖bertholdManipVec bertholdInitPoint ⊔ 0‖ =
      Real.sqrt 2 * bertholdR1 bertholdInitPoint :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith)
  have hcomb : cutRadius (Real.sqrt 20) bertholdManipVec bertholdInitPoint =
      bertholdR1 bertholdInitPoint / Real.sqrt 10 := by
    rw [cutRadius_def, hnorm, show (20 : ℝ) = 2 * 10 by norm_num, Real.sqrt_mul zero_le_two 10,
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  refine ⟨hlip_rp, hmax, hcomb, ?_⟩
  rw [hmax, hcomb]
  exact div_lt_div_of_pos_left hr1_pos (Real.sqrt_pos.mpr (by norm_num))
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

end BertholdProblem

end Papers.arxiv_2403_11546

end
