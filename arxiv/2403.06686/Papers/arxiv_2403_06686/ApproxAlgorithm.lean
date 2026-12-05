module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyoung Kim and Kyungsik Lee, "Non-convex relaxation and 1/2-approximation algorithm for the
chance-constrained binary knapsack problem", arXiv:2403.06686, https://arxiv.org/abs/2403.06686.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2403_06686.NonConvexAlgorithm

/-!
# Polynomial-Time 1/2-Approximation Algorithm for the CKP

This module formalizes Section 4 (`chap4:sec:approx`) of Kim and Lee (arXiv:2403.06686),
constructing the polynomial-time `1/2`-approximation algorithm for the chance-constrained binary
knapsack problem (CKP) from the optimal parametric solution returned by Algorithm 1.

Given `qStar = (P.algEnum γ).1` and `xStar = P.paramSol qStar` with critical split item
`t = P.tau qStar (P.critIdx (P.tau qStar))`, we define the rounded-down binary vector
`x^D = floorVec xStar`, the singleton vector `x^U = Pi.single t 1`, and the better-objective
candidate `x^A`, prove that both `x^D` and `x^U` (and hence `x^A`) are feasible for the integer
second-order cone program (ISP) and satisfy `(1 / 2) * P.zOPT ≤ P.obj x^A ≤ P.zOPT` (as well as
`(1 / 2) * P.zNC ≤ P.obj x^A`), formalize Algorithm 2 (`algApprox` and `algApproxCanonical`), and
establish its `O(n^3 log n)` total operation bound.

## Main declarations

* `Papers.«arxiv-2403.06686».CKPInstance.approxCritItem`: critical item index
  `t = P.tau (P.algEnum γ).1 (P.critIdx (P.tau (P.algEnum γ).1))`.
* `Papers.«arxiv-2403.06686».CKPInstance.approxLower`: floor vector `x^D = floorVec x*`.
* `Papers.«arxiv-2403.06686».CKPInstance.approxSingleton`: singleton vector `x^U = Pi.single t 1`.
* `Papers.«arxiv-2403.06686».CKPInstance.approxSol`,
  `Papers.«arxiv-2403.06686».CKPInstance.approxSolCanonical`: `1/2`-approximate binary solution
  `x^A` choosing the higher-profit vector among `x^D` and `x^U`.
* `Papers.«arxiv-2403.06686».CKPInstance.approxSol_mem_feasibleISP`,
  `Papers.«arxiv-2403.06686».CKPInstance.zNC_le_two_mul_obj_approxSol`,
  `Papers.«arxiv-2403.06686».CKPInstance.zOPT_le_two_mul_obj_approxSol`,
  `Papers.«arxiv-2403.06686».CKPInstance.half_mul_zOPT_le_obj_approxSol`,
  `Papers.«arxiv-2403.06686».CKPInstance.relGap_approxSol_le_half`: ISP feasibility and
  `1/2`-approximation guarantees for `x^A`.
* `Papers.«arxiv-2403.06686».CKPInstance.algApprox`,
  `Papers.«arxiv-2403.06686».CKPInstance.algApproxCanonical`,
  `Papers.«arxiv-2403.06686».CKPInstance.algApprox_spec`,
  `Papers.«arxiv-2403.06686».CKPInstance.algApproxCanonical_spec`: Algorithm 2 paired with exact
  step count `≤ algApproxCostBound n` (`O(n^3 log n)` via `isBigO_algApproxCostBound`).
* `Papers.«arxiv-2403.06686».witnessInstance_zero_le_two_zOPT_not_half_approx`,
  `Papers.«arxiv-2403.06686».witnessInstance_algApproxCanonical_spec`: counterexample witness for
  the reversed-inequality proof step in Section 4 and non-vacuity check on `witnessInstance`.

## Source correspondence

Formalizes Section 4 (`\label{chap4:sec:approx}`, lines 1066–1107) and the duality-gap guarantee
noted in Section 5.2 (lines 1228 and 1281) of Junyoung Kim and Kyungsik Lee, arXiv:2403.06686:

* Definitions of `t`, `x^D`, `x^U`, and `x^A`: `CKPInstance.approxCritItem`,
  `CKPInstance.approxLower`, `CKPInstance.approxSingleton`, `CKPInstance.approxSol`,
  `CKPInstance.approxSolCanonical`.
* `\label{thm:approx}`: `CKPInstance.approxSol_mem_feasibleISP`,
  `CKPInstance.zNC_le_two_mul_obj_approxSol`, `CKPInstance.zOPT_le_two_mul_obj_approxSol`,
  `CKPInstance.half_mul_zOPT_le_obj_approxSol`, `CKPInstance.relGap_approxSol_le_half`,
  `CKPInstance.algApprox_cost_le`, `isBigO_algApproxCostBound`.
* `\label{chap4:alg:approx}`: `CKPInstance.algApprox`, `CKPInstance.algApproxCanonical`,
  `CKPInstance.algApprox_spec`, `CKPInstance.algApproxCanonical_spec`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2403_06686

namespace CKPInstance

/-! ### Approximation solution construction and `1/2`-approximation guarantee -/

section ApproximationAlgorithm

variable {n : ℕ} (P : CKPInstance n)

/-- The critical item index `t = P.tau (P.algEnum γ).1 (P.critIdx (P.tau (P.algEnum γ).1))`
associated with the parametric optimal solution returned by `P.algEnum γ`. -/
noncomputable def approxCritItem (γ : ℝ) : Fin n :=
  P.tau (P.algEnum γ).1 (P.critIdx (P.tau (P.algEnum γ).1))

/-- Definitional formula for `CKPInstance.approxCritItem`. -/
theorem approxCritItem_def (γ : ℝ) :
    P.approxCritItem γ = P.tau (P.algEnum γ).1 (P.critIdx (P.tau (P.algEnum γ).1)) := by rfl

/-- The rounded-down candidate vector `x^D = floorVec x*` formed from `x* = P.paramSol qStar`
where `qStar = (P.algEnum γ).1`. -/
noncomputable def approxLower (γ : ℝ) : Fin n → ℝ :=
  floorVec (P.paramSol (P.algEnum γ).1)

/-- Definitional formula for `CKPInstance.approxLower`. -/
theorem approxLower_def (γ : ℝ) :
    P.approxLower γ = floorVec (P.paramSol (P.algEnum γ).1) := by rfl

/-- The singleton candidate vector `x^U = Pi.single (P.approxCritItem γ) 1`. -/
noncomputable def approxSingleton (γ : ℝ) : Fin n → ℝ :=
  Pi.single (P.approxCritItem γ) 1

/-- Definitional formula for `CKPInstance.approxSingleton`. -/
theorem approxSingleton_def (γ : ℝ) :
    P.approxSingleton γ = Pi.single (P.approxCritItem γ) 1 := by rfl

/-- The `1/2`-approximate binary solution `x^A` selecting `x^D` if `P.obj x^U ≤ P.obj x^D` and
`x^U` otherwise. -/
noncomputable def approxSol (γ : ℝ) : Fin n → ℝ :=
  if P.obj (P.approxSingleton γ) ≤ P.obj (P.approxLower γ) then P.approxLower γ
  else P.approxSingleton γ

/-- Definitional formula for `CKPInstance.approxSol`. -/
theorem approxSol_def (γ : ℝ) :
    P.approxSol γ =
      if P.obj (P.approxSingleton γ) ≤ P.obj (P.approxLower γ) then P.approxLower γ
      else P.approxSingleton γ := by rfl

/-- Parameter-free `1/2`-approximate binary solution using `P.defaultGamma`. -/
noncomputable def approxSolCanonical : Fin n → ℝ :=
  P.approxSol P.defaultGamma

/-- Definitional formula for `CKPInstance.approxSolCanonical`. -/
theorem approxSolCanonical_def : P.approxSolCanonical = P.approxSol P.defaultGamma := by rfl

/-- The profit objective of `P.approxSol γ` equals the maximum of `P.obj (P.approxLower γ)` and
`P.obj (P.approxSingleton γ)`. -/
@[simp, grind =] theorem obj_approxSol_eq_max (γ : ℝ) :
    P.obj (P.approxSol γ) = max (P.obj (P.approxLower γ)) (P.obj (P.approxSingleton γ)) := by
  rw [approxSol_def]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (not_le.mp h).le).symm

/-- `P.approxLower γ` (`x^D`) is feasible for ISP. -/
theorem approxLower_mem_feasibleISP (γ : ℝ) : P.approxLower γ ∈ P.feasibleISP := by
  rw [approxLower_def]
  exact P.floorVec_mem_feasibleISP_of_mem_feasibleNC (P.paramSol_mem_feasibleNC (P.algEnum γ).1)

/-- `P.approxSingleton γ` (`x^U`) is feasible for ISP. -/
theorem approxSingleton_mem_feasibleISP (γ : ℝ) : P.approxSingleton γ ∈ P.feasibleISP := by
  rw [approxSingleton_def]
  exact P.single_one_mem_feasibleISP (P.approxCritItem γ)

/-- `P.approxSol γ` (`x^A`) is feasible for ISP. -/
theorem approxSol_mem_feasibleISP (γ : ℝ) : P.approxSol γ ∈ P.feasibleISP := by
  rw [approxSol_def]
  split_ifs
  · exact P.approxLower_mem_feasibleISP γ
  · exact P.approxSingleton_mem_feasibleISP γ

/-- Every coordinate of `P.approxSol γ` is `0` or `1`. -/
theorem approxSol_mem_binarySet (γ : ℝ) : P.approxSol γ ∈ binarySet n :=
  (P.approxSol_mem_feasibleISP γ).1

/-- Feasibility implies `P.obj (P.approxSol γ) ≤ P.zOPT`. -/
theorem obj_approxSol_le_zOPT (γ : ℝ) : P.obj (P.approxSol γ) ≤ P.zOPT :=
  P.obj_le_zOPT (P.approxSol_mem_feasibleISP γ)

/-- Every parametric solution `P.paramSol q` is bounded coordinatewise by
`floorVec (P.paramSol q) + Pi.single t 1` where `t = P.tau q (P.critIdx (P.tau q))`, so its
profit is at most the sum of their profits. -/
theorem obj_paramSol_le_floorVec_add_singleton (q : ℝ) :
    P.obj (P.paramSol q) ≤
      P.obj (floorVec (P.paramSol q)) + P.obj (Pi.single (P.tau q (P.critIdx (P.tau q))) 1) := by
  set σ := P.tau q
  set t := σ (P.critIdx σ)
  set x := P.paramSol q
  have hx_box := mem_unitBox_iff.mp (P.paramSol_mem_unitBox q)
  have hcoord : ∀ j : Fin n,
      x j ≤ floorVec x j + (Pi.single t (1 : ℝ) : Fin n → ℝ) j := fun j ↦ by
    by_cases hjt : j = t
    · subst hjt
      have hfl_nonneg : (0 : ℝ) ≤ floorVec x t := by
        rw [floorVec_apply]
        exact_mod_cast Int.floor_nonneg.mpr (hx_box t).1
      have hxt_le : x t ≤ 1 := (hx_box t).2
      simp only [Pi.single_eq_same]
      linarith
    · simp only [Pi.single_eq_of_ne hjt, add_zero]
      have hbin : P.greedyPack σ j = 0 ∨ P.greedyPack σ j = 1 :=
        P.greedyPack_eq_zero_or_one_of_ne σ hjt
      have hbin_x : x j = 0 ∨ x j = 1 := by rwa [← P.paramSol_def] at hbin
      rcases hbin_x with h0 | h1
      · rw [floorVec_apply, h0, Int.floor_zero, Int.cast_zero]
      · rw [floorVec_apply, h1, Int.floor_one, Int.cast_one]
  calc
    P.obj x = ∑ j, P.c j * x j := P.obj_def x
    _ ≤ ∑ j, P.c j * (floorVec x j + (Pi.single t (1 : ℝ) : Fin n → ℝ) j) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoord j) (P.c_pos j).le
    _ = P.obj (floorVec x) + P.obj (Pi.single t 1) := by
        rw [P.obj_def, P.obj_def, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _

/-- For every valid `γ`, the non-convex relaxation optimum `P.zNC` is at most twice the objective
value of `P.approxSol γ`. -/
theorem zNC_le_two_mul_obj_approxSol {γ : ℝ} (hγ : P.IsValidGamma γ) :
    P.zNC ≤ 2 * P.obj (P.approxSol γ) := by
  have hz : P.obj (P.paramSol (P.algEnum γ).1) = P.zNC := by
    rw [← P.algEnum_sol_eq_paramSol, ← P.algEnum_obj_eq]
    exact (P.algEnum_eq_zNC hγ).1
  have hsum : P.obj (P.paramSol (P.algEnum γ).1) ≤
      P.obj (P.approxLower γ) + P.obj (P.approxSingleton γ) := by
    rw [approxLower_def, approxSingleton_def, approxCritItem_def]
    exact P.obj_paramSol_le_floorVec_add_singleton (P.algEnum γ).1
  have hD : P.obj (P.approxLower γ) ≤ P.obj (P.approxSol γ) := by
    rw [obj_approxSol_eq_max]; exact le_max_left _ _
  have hU : P.obj (P.approxSingleton γ) ≤ P.obj (P.approxSol γ) := by
    rw [obj_approxSol_eq_max]; exact le_max_right _ _
  linarith

/-- For every valid `γ`, the integer optimal objective `P.zOPT` is at most twice the objective
value of `P.approxSol γ`. -/
theorem zOPT_le_two_mul_obj_approxSol {γ : ℝ} (hγ : P.IsValidGamma γ) :
    P.zOPT ≤ 2 * P.obj (P.approxSol γ) :=
  P.zOPT_le_zNC.trans (P.zNC_le_two_mul_obj_approxSol hγ)

/-- `1/2`-approximation guarantee: for every valid `γ`, `(1 / 2) * P.zOPT ≤ P.obj (P.approxSol γ)`.
-/
theorem half_mul_zOPT_le_obj_approxSol {γ : ℝ} (hγ : P.IsValidGamma γ) :
    (1 / 2 : ℝ) * P.zOPT ≤ P.obj (P.approxSol γ) := by
  linarith [P.zOPT_le_two_mul_obj_approxSol hγ]

/-- Relative optimality gap guarantee: for every valid `γ`,
`(P.zOPT - P.obj (P.approxSol γ)) / P.zOPT ≤ 1 / 2`. -/
theorem relGap_approxSol_le_half {γ : ℝ} (hγ : P.IsValidGamma γ) :
    (P.zOPT - P.obj (P.approxSol γ)) / P.zOPT ≤ 1 / 2 := by
  rw [div_le_iff₀ P.zOPT_pos]
  linarith [P.half_mul_zOPT_le_obj_approxSol hγ]

/-! ### Complete `1/2`-approximation procedure and `O(n^3 log n)` step bound -/

/-- Rounding-and-singleton `1/2`-approximation solver returning `(P.approxSol γ, totalSteps)`,
accounting for the candidate-enumeration call plus `4 * n` post-processing operations. -/
noncomputable def algApprox (γ : ℝ) : (Fin n → ℝ) × ℕ :=
  (P.approxSol γ, (P.algEnum γ).2.2.2 + 4 * n)

/-- Definitional formula for `CKPInstance.algApprox`. -/
theorem algApprox_def (γ : ℝ) :
    P.algApprox γ = (P.approxSol γ, (P.algEnum γ).2.2.2 + 4 * n) := by rfl

/-- Parameter-free `1/2`-approximation solver using `P.defaultGamma`. -/
noncomputable def algApproxCanonical : (Fin n → ℝ) × ℕ :=
  P.algApprox P.defaultGamma

/-- Definitional formula for `CKPInstance.algApproxCanonical`. -/
theorem algApproxCanonical_def : P.algApproxCanonical = P.algApprox P.defaultGamma := by rfl

/-- Concrete step-count bound for `CKPInstance.algApprox`: for every `γ`, the total operation count
is at most `algApproxCostBound n`. -/
theorem algApprox_cost_le (γ : ℝ) : (P.algApprox γ).2 ≤ algApproxCostBound n := by
  rw [algApprox_def, algApproxCostBound_def]
  exact Nat.add_le_add_right (P.algEnum_cost_le γ) (4 * n)

/-- Combined feasibility, `1/2`-approximation, and polynomial step-count guarantee for
`CKPInstance.algApprox`. -/
theorem algApprox_spec {γ : ℝ} (hγ : P.IsValidGamma γ) :
    (P.algApprox γ).1 ∈ P.feasibleISP ∧
      (1 / 2 : ℝ) * P.zOPT ≤ P.obj (P.algApprox γ).1 ∧
      P.obj (P.algApprox γ).1 ≤ P.zOPT ∧
      (P.algApprox γ).2 ≤ algApproxCostBound n := by
  have hfst : (P.algApprox γ).1 = P.approxSol γ := by rw [algApprox_def]
  rw [hfst]
  exact ⟨P.approxSol_mem_feasibleISP γ, P.half_mul_zOPT_le_obj_approxSol hγ,
    P.obj_approxSol_le_zOPT γ, P.algApprox_cost_le γ⟩

/-- Combined feasibility, `1/2`-approximation, and polynomial step-count guarantee for
`CKPInstance.algApproxCanonical` across all CKP instances. -/
theorem algApproxCanonical_spec :
    P.algApproxCanonical.1 ∈ P.feasibleISP ∧
      (1 / 2 : ℝ) * P.zOPT ≤ P.obj P.algApproxCanonical.1 ∧
      P.obj P.algApproxCanonical.1 ≤ P.zOPT ∧
      P.algApproxCanonical.2 ≤ algApproxCostBound n := by
  rw [algApproxCanonical_def]
  exact P.algApprox_spec P.isValidGamma_defaultGamma

end ApproximationAlgorithm

end CKPInstance

/-! ### Intended-domain verification and reversed-inequality proof note on `witnessInstance` -/

/-- On `witnessInstance`, the zero vector is ISP-feasible and satisfies the upper bound
`obj 0 ≤ 2 * zOPT` derived in the displayed chain of Section 4, yet fails the `1/2`-approximation
lower bound `(1 / 2) * zOPT ≤ obj 0`. -/
theorem witnessInstance_zero_le_two_zOPT_not_half_approx :
    (0 : Fin 3 → ℝ) ∈ witnessInstance.feasibleISP ∧
      witnessInstance.obj 0 ≤ 2 * witnessInstance.zOPT ∧
      ¬ ((1 / 2 : ℝ) * witnessInstance.zOPT ≤ witnessInstance.obj 0) := by
  have hz : 0 < witnessInstance.zOPT := witnessInstance.zOPT_pos
  refine ⟨witnessInstance.zero_mem_feasibleISP, ?_, ?_⟩
  · rw [witnessInstance.obj_zero]; linarith
  · rw [witnessInstance.obj_zero]; linarith

/-- On the non-degenerate 3-item `witnessInstance`, `algApproxCanonical` returns an ISP-feasible
binary solution achieving at least `(1 / 2) * witnessInstance.zOPT` within `algApproxCostBound 3`
operations. -/
theorem witnessInstance_algApproxCanonical_spec :
    witnessInstance.algApproxCanonical.1 ∈ witnessInstance.feasibleISP ∧
      (1 / 2 : ℝ) * witnessInstance.zOPT ≤
        witnessInstance.obj witnessInstance.algApproxCanonical.1 ∧
      witnessInstance.obj witnessInstance.algApproxCanonical.1 ≤ witnessInstance.zOPT ∧
      witnessInstance.algApproxCanonical.2 ≤ algApproxCostBound 3 :=
  witnessInstance.algApproxCanonical_spec

end Papers.arxiv_2403_06686
