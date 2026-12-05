module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyoung Kim and Kyungsik Lee, "Non-convex relaxation and 1/2-approximation algorithm for the
chance-constrained binary knapsack problem", arXiv:2403.06686, https://arxiv.org/abs/2403.06686.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.Combinatorial.Greedy
public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Chance-Constrained Binary Knapsack Problem: Core Definitions and Relaxations

This module defines the chance-constrained binary knapsack problem (CKP) with independent normally
distributed item weights, proves the equivalence between the probabilistic chance constraint and
the deterministic second-order cone constraint, introduces the integer second-order cone program
(ISP) together with its non-convex, convex, and polyhedral continuous relaxations, establishes
polymatroid structure and compactness/attainment properties of all four feasible sets, and provides
a concrete non-degenerate intended-domain witness instance.

## Main declarations

* `Papers.«arxiv-2403.06686».CKPInstance`: problem instance with profits `c`, mean weights `a`,
  standard deviations `σ`, capacity `b`, probability threshold `ρ ∈ [1 / 2, 1)`, and standing
  non-triviality bounds.
* `Papers.«arxiv-2403.06686».CKPInstance.phi`, `Papers.«arxiv-2403.06686».CKPInstance.obj`,
  `Papers.«arxiv-2403.06686».CKPInstance.varSum`,
  `Papers.«arxiv-2403.06686».CKPInstance.varSumSq`,
  `Papers.«arxiv-2403.06686».CKPInstance.g`, `Papers.«arxiv-2403.06686».CKPInstance.gConvex`,
  `Papers.«arxiv-2403.06686».CKPInstance.F`, `Papers.«arxiv-2403.06686».indicatorVec`:
  standard normal quantile, linear objective, variance sums, non-convex and convex risk functions,
  submodular set function, and binary indicator vectors.
* `Papers.«arxiv-2403.06686».CKPInstance.isSubmodular_F`,
  `Papers.«arxiv-2403.06686».CKPInstance.isPolymatroidFn_F`,
  `Papers.«arxiv-2403.06686».CKPInstance.concaveOn_g`: submodularity, polymatroid rank property,
  and concavity of the non-convex constraint function `g`.
* `Papers.«arxiv-2403.06686».CKPInstance.weightMeasure`,
  `Papers.«arxiv-2403.06686».CKPInstance.map_sum_mul_weightMeasure`,
  `Papers.«arxiv-2403.06686».CKPInstance.chanceConstraint_iff_gConvex_le`: product Gaussian model of
  independent normal weights and exact equivalence between the chance constraint and the
  second-order cone inequality.
* `Papers.«arxiv-2403.06686».unitBox`, `Papers.«arxiv-2403.06686».binarySet`,
  `Papers.«arxiv-2403.06686».CKPInstance.feasibleISP`,
  `Papers.«arxiv-2403.06686».CKPInstance.feasibleNC`,
  `Papers.«arxiv-2403.06686».CKPInstance.feasibleC`,
  `Papers.«arxiv-2403.06686».CKPInstance.polymatroidPi`,
  `Papers.«arxiv-2403.06686».CKPInstance.feasibleP`,
  `Papers.«arxiv-2403.06686».CKPInstance.feasiblePAll`: feasible regions of ISP and its three
  continuous relaxations, with `greedyVec_mem_extremePoints_polymatroidPi`,
  `feasibleP_eq_feasiblePAll`, and `mem_feasibleP_iff_greedyVec`.
* `Papers.«arxiv-2403.06686».CKPInstance.zOPT`, `Papers.«arxiv-2403.06686».CKPInstance.zNC`,
  `Papers.«arxiv-2403.06686».CKPInstance.zC`, `Papers.«arxiv-2403.06686».CKPInstance.zP`,
  `Papers.«arxiv-2403.06686».integralityGap`: optimal objective values, attainment, basic
  inequalities `0 < zOPT ≤ zNC ≤ zC`, and the integrality gap.
* `Papers.«arxiv-2403.06686».witnessInstance`: concrete non-degenerate 3-item CKP instance with
  `ρ = Φ(1) ∈ (1 / 2, 1)` and strictly positive standard deviations.

## Source correspondence

Formalizes the definitions, probabilistic reformulation, and standing properties in Sections 1 and
2 of Junyoung Kim and Kyungsik Lee, arXiv:2403.06686:

* `\label{chap4:sec:intro}`, `\label{chap4:chancon}`, `\label{chancon_convex}`:
  `CKPInstance`, `CKPInstance.weightMeasure`, `CKPInstance.map_sum_mul_weightMeasure`,
  `CKPInstance.chanceConstraint_iff_gConvex_le`, `CKPInstance.feasibleISP`,
  `CKPInstance.feasibleNC`, `CKPInstance.zOPT`, `CKPInstance.zNC`.
* `\label{chap4:sec:compare}`, `\label{modconst}`:
  `CKPInstance.feasibleC`, `CKPInstance.F`, `CKPInstance.isSubmodular_F`,
  `CKPInstance.isPolymatroidFn_F`, `CKPInstance.polymatroidPi`, `CKPInstance.feasibleP`,
  `CKPInstance.feasiblePAll`, `CKPInstance.feasibleP_eq_feasiblePAll`,
  `CKPInstance.mem_feasibleP_iff_greedyVec`, `CKPInstance.zC`, `CKPInstance.zP`, `integralityGap`.
-/

@[expose] public section

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2403_06686

/-! ### Core CKP instance structure and quantile properties -/

/-- A chance-constrained binary knapsack problem (CKP) instance on `n` items with mutually
independent normally distributed weights `w_j ~ N(a_j, σ_j^2)`, positive profits `c_j`,
positive mean weights `a_j`, nonnegative standard deviations `σ_j`, positive knapsack capacity `b`,
and probability threshold `ρ ∈ [1 / 2, 1)`, satisfying the standing non-triviality assumptions that
packing all items violates the chance constraint while every individual item fits. -/
@[ext]
structure CKPInstance (n : ℕ) where
  /-- Profit vector `c : Fin n → ℝ`. -/
  c : Fin n → ℝ
  /-- Mean item weight vector `a : Fin n → ℝ`. -/
  a : Fin n → ℝ
  /-- Item weight standard deviation vector `σ : Fin n → ℝ`. -/
  σ : Fin n → ℝ
  /-- Knapsack capacity `b : ℝ`. -/
  b : ℝ
  /-- Probability threshold `ρ : ℝ` for the chance constraint. -/
  ρ : ℝ
  /-- Every item has strictly positive profit. -/
  c_pos : ∀ j, 0 < c j
  /-- Every item has strictly positive mean weight. -/
  a_pos : ∀ j, 0 < a j
  /-- Every item has nonnegative weight standard deviation. -/
  σ_nonneg : ∀ j, 0 ≤ σ j
  /-- The knapsack capacity is strictly positive. -/
  b_pos : 0 < b
  /-- The probability threshold is at least `1 / 2`. -/
  ρ_ge_half : (1 : ℝ) / 2 ≤ ρ
  /-- The probability threshold is strictly less than `1`. -/
  ρ_lt_one : ρ < 1
  /-- Packing all items strictly exceeds the knapsack capacity in the deterministic reformulation.
  -/
  sum_gt_b : ∑ j : Fin n, a j +
    ProbabilityTheory.stdNormalQuantile ρ * Real.sqrt (∑ j : Fin n, (σ j) ^ 2) > b
  /-- Every single item individually fits in the knapsack. -/
  single_le_b : ∀ j, a j + ProbabilityTheory.stdNormalQuantile ρ * σ j ≤ b

namespace CKPInstance

section BasicAPI

variable {n : ℕ} (P : CKPInstance n)

/-- The standard normal quantile `Φ⁻¹(ρ)` associated with a CKP instance. -/
noncomputable def phi : ℝ := ProbabilityTheory.stdNormalQuantile P.ρ

/-- Definitional formula for `CKPInstance.phi`. -/
theorem phi_def : P.phi = ProbabilityTheory.stdNormalQuantile P.ρ := rfl

/-- Since `ρ ≥ 1 / 2` and `ρ < 1`, the probability threshold `ρ` is strictly positive. -/
theorem ρ_pos : 0 < P.ρ := lt_of_lt_of_le (by norm_num) P.ρ_ge_half

/-- The standard normal quantile `P.phi` is nonnegative because `1 / 2 ≤ P.ρ < 1`. -/
theorem phi_nonneg : 0 ≤ P.phi := by
  rw [phi_def]
  rcases eq_or_lt_of_le P.ρ_ge_half with h | h
  · rw [← h, ProbabilityTheory.stdNormalQuantile_one_half]
  · rw [← ProbabilityTheory.stdNormalQuantile_one_half]
    exact (ProbabilityTheory.strictMonoOn_stdNormalQuantile
      ⟨by norm_num, by norm_num⟩ ⟨P.ρ_pos, P.ρ_lt_one⟩ h).le

/-- When `1 / 2 < P.ρ`, the standard normal quantile `P.phi` is strictly positive. -/
theorem phi_pos_of_half_lt (h : (1 : ℝ) / 2 < P.ρ) : 0 < P.phi := by
  rw [phi_def, ← ProbabilityTheory.stdNormalQuantile_one_half]
  exact ProbabilityTheory.strictMonoOn_stdNormalQuantile
    ⟨by norm_num, by norm_num⟩ ⟨P.ρ_pos, P.ρ_lt_one⟩ h

/-- Every CKP instance has at least one item (`0 < n`), because the empty sum gives `0 < b`. -/
theorem n_pos {n : ℕ} (P : CKPInstance n) : 0 < n := by
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  have hgt := P.sum_gt_b; subst hn
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero, mul_zero, add_zero] at hgt
  linarith [P.b_pos]

/-- The item index type `Fin n` of any CKP instance is nonempty. -/
theorem nonempty_fin {n : ℕ} (P : CKPInstance n) : Nonempty (Fin n) := ⟨⟨0, P.n_pos⟩⟩

/-! ### Objective, variance sums, risk functions, and set function -/

/-- The linear profit objective `∑ j, c_j * x_j` of a CKP instance. -/
def obj (x : Fin n → ℝ) : ℝ := ∑ j, P.c j * x j

/-- Definitional formula for `CKPInstance.obj`. -/
theorem obj_def (x : Fin n → ℝ) : P.obj x = ∑ j, P.c j * x j := rfl

/-- The linear variance sum `∑ j, σ_j^2 * x_j` appearing inside the square root of the non-convex
relaxation constraint `g(x) ≤ b`. -/
def varSum (x : Fin n → ℝ) : ℝ := ∑ j, (P.σ j) ^ 2 * x j

/-- Definitional formula for `CKPInstance.varSum`. -/
theorem varSum_def (x : Fin n → ℝ) : P.varSum x = ∑ j, (P.σ j) ^ 2 * x j := rfl

/-- The quadratic variance sum `∑ j, σ_j^2 * x_j^2` equal to the variance of `∑ j, w_j * x_j`. -/
def varSumSq (x : Fin n → ℝ) : ℝ := ∑ j, (P.σ j) ^ 2 * (x j) ^ 2

/-- Definitional formula for `CKPInstance.varSumSq`. -/
theorem varSumSq_def (x : Fin n → ℝ) : P.varSumSq x = ∑ j, (P.σ j) ^ 2 * (x j) ^ 2 := rfl

/-- The non-convex relaxation constraint function `g(x) = ∑ a_j x_j + Φ⁻¹(ρ) √(∑ σ_j^2 x_j)`. -/
noncomputable def g (x : Fin n → ℝ) : ℝ := ∑ j, P.a j * x j + P.phi * Real.sqrt (P.varSum x)

/-- Definitional formula for `CKPInstance.g`. -/
theorem g_def (x : Fin n → ℝ) :
    P.g x = ∑ j, P.a j * x j + P.phi * Real.sqrt (P.varSum x) := rfl

/-- The convex second-order cone constraint function
`gConvex(x) = ∑ a_j x_j + Φ⁻¹(ρ) √(∑ σ_j^2 x_j^2)`. -/
noncomputable def gConvex (x : Fin n → ℝ) : ℝ :=
  ∑ j, P.a j * x j + P.phi * Real.sqrt (P.varSumSq x)

/-- Definitional formula for `CKPInstance.gConvex`. -/
theorem gConvex_def (x : Fin n → ℝ) :
    P.gConvex x = ∑ j, P.a j * x j + P.phi * Real.sqrt (P.varSumSq x) := rfl

/-- The set function `F(S) = ∑_{j ∈ S} a_j + Φ⁻¹(ρ) √(∑_{j ∈ S} σ_j^2)` governing the
submodular polymatroid formulation of the CKP. -/
noncomputable def F (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ S, P.a j + P.phi * Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2)

/-- Definitional formula for `CKPInstance.F`. -/
theorem F_def (S : Finset (Fin n)) :
    P.F S = ∑ j ∈ S, P.a j + P.phi * Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2) := rfl

end BasicAPI

end CKPInstance

/-- The binary indicator vector `1_S : Fin n → ℝ` of a subset `S : Finset (Fin n)`. -/
def indicatorVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ := fun j ↦ if j ∈ S then 1 else 0

/-- Definitional formula for `indicatorVec`. -/
theorem indicatorVec_def {n : ℕ} (S : Finset (Fin n)) :
    indicatorVec S = fun j ↦ if j ∈ S then 1 else 0 := rfl

/-- Pointwise evaluation of `indicatorVec`. -/
@[simp, grind =] theorem indicatorVec_apply {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    indicatorVec S j = if j ∈ S then 1 else 0 := rfl

/-- The indicator vector of the empty set is `0`. -/
@[simp, grind =] theorem indicatorVec_empty {n : ℕ} :
    indicatorVec (∅ : Finset (Fin n)) = 0 := by ext j; simp

/-- The indicator vector of `Finset.univ` is `1`. -/
@[simp, grind =] theorem indicatorVec_univ {n : ℕ} :
    indicatorVec (Finset.univ : Finset (Fin n)) = 1 := by ext j; simp

/-- The indicator vector of a singleton `{j}` is `Pi.single j 1`. -/
@[simp, grind =] theorem indicatorVec_singleton {n : ℕ} (j : Fin n) :
    indicatorVec ({j} : Finset (Fin n)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [h]

namespace CKPInstance

section FunctionProperties

variable {n : ℕ} (P : CKPInstance n)

/-- `obj` vanishes at `0`. -/
@[simp, grind =] theorem obj_zero : P.obj 0 = 0 := by simp [obj_def]

/-- Evaluating `obj` at `indicatorVec S` sums profits over `S`. -/
@[simp, grind =] theorem obj_indicatorVec (S : Finset (Fin n)) :
    P.obj (indicatorVec S) = ∑ j ∈ S, P.c j := by simp [obj_def, indicatorVec_apply]

/-- Evaluating `obj` at `Pi.single j 1` yields `P.c j`. -/
@[simp, grind =] theorem obj_single_one (j : Fin n) : P.obj (Pi.single j 1) = P.c j := by
  rw [← indicatorVec_singleton, obj_indicatorVec, Finset.sum_singleton]

/-- `varSum` vanishes at `0`. -/
@[simp, grind =] theorem varSum_zero : P.varSum 0 = 0 := by simp [varSum_def]

/-- `varSumSq` vanishes at `0`. -/
@[simp, grind =] theorem varSumSq_zero : P.varSumSq 0 = 0 := by simp [varSumSq_def]

/-- `varSumSq` is everywhere nonnegative. -/
theorem varSumSq_nonneg (x : Fin n → ℝ) : 0 ≤ P.varSumSq x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `varSum` is nonnegative on coordinatewise nonnegative vectors. -/
theorem varSum_nonneg {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) : 0 ≤ P.varSum x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hx j)

/-- Evaluating `varSum` at `indicatorVec S` sums variances over `S`. -/
@[simp, grind =] theorem varSum_indicatorVec (S : Finset (Fin n)) :
    P.varSum (indicatorVec S) = ∑ j ∈ S, (P.σ j) ^ 2 := by simp [varSum_def, indicatorVec_apply]

/-- Evaluating `varSumSq` at `indicatorVec S` sums variances over `S`. -/
@[simp, grind =] theorem varSumSq_indicatorVec (S : Finset (Fin n)) :
    P.varSumSq (indicatorVec S) = ∑ j ∈ S, (P.σ j) ^ 2 := by simp [varSumSq_def, indicatorVec_apply]

/-- Evaluating the non-convex constraint function `g` at `indicatorVec S` recovers `F S`. -/
@[simp, grind =] theorem g_indicatorVec (S : Finset (Fin n)) : P.g (indicatorVec S) = P.F S := by
  rw [g_def, F_def, varSum_indicatorVec]; congr 1; simp [indicatorVec_apply]

/-- Evaluating the convex constraint function `gConvex` at `indicatorVec S` recovers `F S`. -/
@[simp, grind =] theorem gConvex_indicatorVec (S : Finset (Fin n)) :
    P.gConvex (indicatorVec S) = P.F S := by
  rw [gConvex_def, F_def, varSumSq_indicatorVec]; congr 1; simp [indicatorVec_apply]

/-- On binary vectors `x ∈ {0, 1}^n`, `gConvex x` coincides with `g x`. -/
theorem gConvex_eq_g_of_binary {x : Fin n → ℝ} (hx : ∀ j, x j = 0 ∨ x j = 1) :
    P.gConvex x = P.g x := by
  rw [gConvex_def, g_def, varSumSq_def, varSum_def]; congr 3
  exact Finset.sum_congr rfl fun j _ ↦ (hx j).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

/-- On the unit hypercube `[0, 1]^n`, `gConvex x ≤ g x` since `x_j^2 ≤ x_j`. -/
theorem gConvex_le_g_of_mem_box {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    P.gConvex x ≤ P.g x := by
  rw [gConvex_def, g_def]
  gcongr
  · exact P.phi_nonneg
  · rw [varSumSq_def, varSum_def]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by nlinarith [(hx j).1, (hx j).2]) (sq_nonneg _)

/-- The non-convex constraint function `g` vanishes at `0`. -/
@[simp, grind =] theorem g_zero : P.g 0 = 0 := by simp [g_def]

/-- The convex constraint function `gConvex` vanishes at `0`. -/
@[simp, grind =] theorem gConvex_zero : P.gConvex 0 = 0 := by simp [gConvex_def]

/-- At the all-ones vector `1`, `P.g 1` strictly exceeds the capacity `P.b`. -/
theorem g_one_gt_b : P.b < P.g 1 := by simpa [g_def, varSum_def, phi_def] using P.sum_gt_b

/-- At every standard basis vector `Pi.single j 1`, `P.g (Pi.single j 1) ≤ P.b`. -/
theorem g_single_one_le_b (j : Fin n) : P.g (Pi.single j 1) ≤ P.b := by
  rw [← indicatorVec_singleton, g_indicatorVec, F_def, Finset.sum_singleton, Finset.sum_singleton,
    Real.sqrt_sq (P.σ_nonneg j)]
  exact P.single_le_b j

/-- At every standard basis vector `Pi.single j 1`, `P.gConvex (Pi.single j 1) ≤ P.b`. -/
theorem gConvex_single_one_le_b (j : Fin n) : P.gConvex (Pi.single j 1) ≤ P.b := by
  rw [← indicatorVec_singleton, gConvex_indicatorVec, ← g_indicatorVec, indicatorVec_singleton]
  exact P.g_single_one_le_b j

/-- On nonnegative vectors, `g` is coordinatewise monotone. -/
theorem g_mono {x y : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (hxy : ∀ j, x j ≤ y j) :
    P.g x ≤ P.g y := by
  rw [g_def, g_def]
  have hlin : ∑ j, P.a j * x j ≤ ∑ j, P.a j * y j :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (P.a_pos j).le
  have hvar : P.varSum x ≤ P.varSum y := by
    rw [varSum_def, varSum_def]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (sq_nonneg _)
  have hsqrt : Real.sqrt (P.varSum x) ≤ Real.sqrt (P.varSum y) :=
    (Real.sqrt_le_sqrt_iff (P.varSum_nonneg fun j ↦ (hx j).trans (hxy j))).mpr hvar
  have hphi : P.phi * Real.sqrt (P.varSum x) ≤ P.phi * Real.sqrt (P.varSum y) :=
    mul_le_mul_of_nonneg_left hsqrt P.phi_nonneg
  linarith

/-- The set function `F` vanishes on the empty set. -/
@[simp, grind =] theorem F_empty : P.F ∅ = 0 := by simp [F_def]

/-- The set function `F` evaluates on a singleton `{j}` to `a_j + Φ⁻¹(ρ) σ_j`. -/
@[simp, grind =] theorem F_singleton (j : Fin n) : P.F {j} = P.a j + P.phi * P.σ j := by
  simp [F_def, Real.sqrt_sq (P.σ_nonneg j)]

/-- The set function `F` is monotone with respect to subset inclusion. -/
theorem F_mono : Monotone P.F := by
  intro S T hST
  rw [F_def, F_def]
  have h1 : ∑ j ∈ S, P.a j ≤ ∑ j ∈ T, P.a j :=
    Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ (P.a_pos j).le
  have h2 : ∑ j ∈ S, (P.σ j) ^ 2 ≤ ∑ j ∈ T, (P.σ j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ sq_nonneg _
  have h3 : P.phi * Real.sqrt (∑ j ∈ S, (P.σ j) ^ 2) ≤
      P.phi * Real.sqrt (∑ j ∈ T, (P.σ j) ^ 2) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) P.phi_nonneg
  linarith

private lemma sqrt_submodular_step {u v d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (huv : u ≤ v) :
    Real.sqrt (v + d) - Real.sqrt v ≤ Real.sqrt (u + d) - Real.sqrt u := by
  have hv : 0 ≤ v := hu.trans huv
  have h1 : Real.sqrt (v + d) + Real.sqrt u ≤ Real.sqrt (u + d) + Real.sqrt v := by
    have hsq : (Real.sqrt (v + d) + Real.sqrt u) ^ 2 ≤ (Real.sqrt (u + d) + Real.sqrt v) ^ 2 := by
      have hu' : 0 ≤ u + d := add_nonneg hu hd
      have hv' : 0 ≤ v + d := add_nonneg hv hd
      have hprod : Real.sqrt ((v + d) * u) ≤ Real.sqrt ((u + d) * v) := by
        apply Real.sqrt_le_sqrt
        nlinarith
      calc
        (Real.sqrt (v + d) + Real.sqrt u) ^ 2
            = (v + d) + u + 2 * Real.sqrt ((v + d) * u) := by
              rw [add_sq, Real.sq_sqrt hv', Real.sq_sqrt hu, Real.sqrt_mul hv']
              ring
        _ ≤ (u + d) + v + 2 * Real.sqrt ((u + d) * v) := by linarith
        _ = (Real.sqrt (u + d) + Real.sqrt v) ^ 2 := by
              rw [add_sq, Real.sq_sqrt hu', Real.sq_sqrt hv, Real.sqrt_mul hu']
              ring
    nlinarith [Real.sqrt_nonneg (u + d), Real.sqrt_nonneg v,
      Real.sqrt_nonneg (v + d), Real.sqrt_nonneg u]
  linarith

/-- The set function `F(S) = ∑_{j ∈ S} a_j + Φ⁻¹(ρ) √(∑_{j ∈ S} σ_j^2)` is submodular. -/
theorem isSubmodular_F : TauCeti.IsSubmodular P.F := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST e he
  have heS : e ∉ S := fun h ↦ he (hST h)
  simp only [marginalReturn_def, F_def, Finset.sum_insert he, Finset.sum_insert heS]
  have hstep : Real.sqrt (P.σ e ^ 2 + ∑ j ∈ T, P.σ j ^ 2) - Real.sqrt (∑ j ∈ T, P.σ j ^ 2) ≤
      Real.sqrt (P.σ e ^ 2 + ∑ j ∈ S, P.σ j ^ 2) - Real.sqrt (∑ j ∈ S, P.σ j ^ 2) := by
    simpa only [add_comm] using sqrt_submodular_step
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sq_nonneg (P.σ e))
      (Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hstep P.phi_nonneg
  linarith

/-- The set function `F` is a polymatroid rank function (`F ∅ = 0`, monotone, and submodular). -/
theorem isPolymatroidFn_F : IsPolymatroidFn P.F :=
  ⟨P.F_empty, P.F_mono, P.isSubmodular_F⟩

private lemma concaveOn_sqrt_Ici : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.sqrt := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤ a * x + b * y := by
    have hdiff : (a * x + b * y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
        a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
      have ha_eq : a - a ^ 2 = a * b := by nlinarith
      have hb_eq : b - b ^ 2 = a * b := by nlinarith
      calc
        (a * x + b * y) - (a * Real.sqrt x + b * Real.sqrt y) ^ 2
            = (a - a ^ 2) * x + (b - b ^ 2) * y - 2 * a * b * (Real.sqrt x * Real.sqrt y) := by
              rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
        _ = a * b * (x + y - 2 * (Real.sqrt x * Real.sqrt y)) := by rw [ha_eq, hb_eq]; ring
        _ = a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
              rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x - Real.sqrt y))]
  have hnonneg : 0 ≤ a * Real.sqrt x + b * Real.sqrt y :=
    add_nonneg (mul_nonneg ha (Real.sqrt_nonneg x)) (mul_nonneg hb (Real.sqrt_nonneg y))
  exact (Real.sqrt_sq hnonneg).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- The non-convex constraint function `g` is concave on the nonnegative orthant `ℝ_+^n`. -/
theorem concaveOn_g : ConcaveOn ℝ (Set.pi Set.univ fun _ : Fin n ↦ Set.Ici (0 : ℝ)) P.g := by
  refine ⟨convex_pi fun _ _ ↦ convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [g_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hlin : ∑ j, P.a j * (a * x j + b * y j) =
      a * ∑ j, P.a j * x j + b * ∑ j, P.a j * y j := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hvar : P.varSum (a • x + b • y) = a * P.varSum x + b * P.varSum y := by
    simp only [varSum_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsqrt := concaveOn_sqrt_Ici.2 (P.varSum_nonneg fun j ↦ hx j (Set.mem_univ j))
    (P.varSum_nonneg fun j ↦ hy j (Set.mem_univ j)) ha hb hab
  simp only [smul_eq_mul] at hsqrt
  have hphi := mul_le_mul_of_nonneg_left hsqrt P.phi_nonneg
  change a * (∑ j, P.a j * x j + P.phi * Real.sqrt (P.varSum x)) +
      b * (∑ j, P.a j * y j + P.phi * Real.sqrt (P.varSum y)) ≤
    ∑ j, P.a j * (a * x j + b * y j) + P.phi * Real.sqrt (P.varSum (a • x + b • y))
  rw [hlin, hvar]
  linarith

/-- The linear profit objective `P.obj` is continuous on `Fin n → ℝ`. -/
theorem continuous_obj : Continuous P.obj := by unfold obj; fun_prop

/-- The non-convex constraint function `P.g` is continuous on `Fin n → ℝ`. -/
theorem continuous_g : Continuous P.g := by unfold g varSum; fun_prop

/-- The convex second-order cone constraint function `P.gConvex` is continuous on `Fin n → ℝ`. -/
theorem continuous_gConvex : Continuous P.gConvex := by unfold gConvex varSumSq; fun_prop

/-! ### Probabilistic chance-constraint equivalence -/

/-- The joint law of mutually independent normally distributed item weights
`w_j ~ N(a_j, σ_j^2)` as a product measure on `Fin n → ℝ`. -/
noncomputable def weightMeasure : MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi fun j ↦
    ProbabilityTheory.gaussianReal (P.a j) ⟨(P.σ j) ^ 2, sq_nonneg _⟩

/-- Definitional formula for `CKPInstance.weightMeasure`. -/
theorem weightMeasure_def :
    P.weightMeasure = MeasureTheory.Measure.pi fun j ↦
      ProbabilityTheory.gaussianReal (P.a j) ⟨(P.σ j) ^ 2, sq_nonneg _⟩ := rfl

/-- `CKPInstance.weightMeasure` is a probability measure. -/
instance isProbabilityMeasure_weightMeasure :
    MeasureTheory.IsProbabilityMeasure P.weightMeasure := by
  rw [weightMeasure_def]
  let _ : ∀ j : Fin n, IsProbabilityMeasure
      (ProbabilityTheory.gaussianReal (P.a j) ⟨(P.σ j) ^ 2, sq_nonneg _⟩) := fun j ↦
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  infer_instance

/-- Under `P.weightMeasure`, the weighted sum `∑ j, w_j * x_j` is normally distributed with mean
`∑ j, a_j * x_j` and variance `P.varSumSq x = ∑ j, σ_j^2 * x_j^2`. -/
theorem map_sum_mul_weightMeasure (x : Fin n → ℝ) :
    P.weightMeasure.map (fun w ↦ ∑ j, w j * x j) =
      ProbabilityTheory.gaussianReal (∑ j, P.a j * x j)
        ⟨P.varSumSq x, P.varSumSq_nonneg x⟩ := by
  let v : Fin n → ℝ≥0 := fun j ↦ NNReal.mk ((P.σ j) ^ 2) (sq_nonneg _)
  let vTot : ℝ≥0 := NNReal.mk (P.varSumSq x) (P.varSumSq_nonneg x)
  change P.weightMeasure.map (fun w ↦ ∑ j, w j * x j) =
    ProbabilityTheory.gaussianReal (∑ j, P.a j * x j) vTot
  let _ : ∀ j : Fin n, IsProbabilityMeasure (ProbabilityTheory.gaussianReal (P.a j) (v j)) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal (∑ j, P.a j * x j) vTot) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have hmeas : Measurable (fun w : Fin n → ℝ ↦ ∑ j, w j * x j) := by fun_prop
  let _ : IsProbabilityMeasure (P.weightMeasure.map (fun w ↦ ∑ j, w j * x j)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr
      P.isProbabilityMeasure_weightMeasure
  apply Measure.ext_of_charFun; ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hexp (w : Fin n → ℝ) :
      Complex.exp (↑(inner ℝ (∑ j, w j * x j) t) * Complex.I) =
        ∏ j : Fin n, Complex.exp (↑(w j) * ↑(x j * t) * Complex.I) := by
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.sum_mul, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by ring_nf
  change (∫ w : Fin n → ℝ, Complex.exp (↑(inner ℝ (∑ j, w j * x j) t) * Complex.I)
      ∂P.weightMeasure) = _
  simp_rw [hexp]
  have hw : P.weightMeasure = Measure.pi fun j ↦ ProbabilityTheory.gaussianReal (P.a j) (v j) := rfl
  rw [hw, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (j : Fin n) (y : ℝ) ↦ Complex.exp (↑y * ↑(x j * t) * Complex.I))]
  have hfac (j : Fin n) :
      (∫ y : ℝ, Complex.exp (↑y * ↑(x j * t) * Complex.I)
          ∂ProbabilityTheory.gaussianReal (P.a j) (v j)) =
        charFun (ProbabilityTheory.gaussianReal (P.a j) (v j)) (x j * t) := by
    rw [charFun_apply]; congr 1; funext y; simp [RCLike.inner_apply, mul_comm]
  have hprod :
      ∏ j : Fin n,
          (∫ y : ℝ, Complex.exp (↑y * ↑(x j * t) * Complex.I)
            ∂ProbabilityTheory.gaussianReal (P.a j) (v j)) =
        ∏ j : Fin n, Complex.exp
          (↑(x j * t) * ↑(P.a j) * Complex.I - ↑(v j : ℝ) * (↑(x j * t)) ^ 2 / 2) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [hfac j, ProbabilityTheory.charFun_gaussianReal]
  rw [hprod, ← Complex.exp_sum, ProbabilityTheory.charFun_gaussianReal]
  congr 1
  simp only [v, vTot, varSumSq_def, NNReal.coe_mk, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Chance-constraint reformulation**: for any vector `x : Fin n → ℝ`, the probabilistic chance
constraint `ℙ(∑ j, w_j * x_j ≤ b) ≥ ρ` under independent normal weights `w_j ~ N(a_j, σ_j^2)` is
equivalent to the deterministic second-order cone inequality `P.gConvex x ≤ P.b`. -/
theorem chanceConstraint_iff_gConvex_le (x : Fin n → ℝ) :
    (P.weightMeasure.real {w | ∑ j, w j * x j ≤ P.b} ≥ P.ρ) ↔ P.gConvex x ≤ P.b := by
  have hmeas : Measurable (fun w : Fin n → ℝ ↦ ∑ j, w j * x j) := by fun_prop
  let v : ℝ≥0 := ⟨P.varSumSq x, P.varSumSq_nonneg x⟩
  have hreal : P.weightMeasure.real {w | ∑ j, w j * x j ≤ P.b} =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal (∑ j, P.a j * x j) v) P.b := by
    rw [ProbabilityTheory.cdf_eq_real, ← P.map_sum_mul_weightMeasure x, measureReal_def,
      measureReal_def, Measure.map_apply hmeas measurableSet_Iic]
    rfl
  rw [ge_iff_le, hreal, ← Measure.quantile_le_iff _ P.ρ_pos P.ρ_lt_one,
    TauCeti.Probability.quantile_gaussianReal_eq_add_mul _ v ⟨P.ρ_pos, P.ρ_lt_one⟩,
    ← ProbabilityTheory.stdNormalQuantile_eq_quantile, gConvex_def, phi_def, mul_comm]
  rfl

end FunctionProperties

end CKPInstance

/-! ### Feasible sets and polymatroid extreme-point characterization -/

/-- The unit hypercube `[0, 1]^n` in `Fin n → ℝ`. -/
def unitBox (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional formula for `unitBox`. -/
theorem unitBox_def (n : ℕ) : unitBox n = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := rfl

/-- Membership characterization for `unitBox n`. -/
@[simp, grind =] theorem mem_unitBox_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitBox n ↔ ∀ j : Fin n, x j ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unitBox_def, Set.mem_univ_pi]

/-- The unit hypercube `unitBox n` is compact. -/
theorem isCompact_unitBox (n : ℕ) : IsCompact (unitBox n) := isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The set of binary vectors `{0, 1}^n` in `Fin n → ℝ`. -/
def binarySet (n : ℕ) : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ j, x j = 0 ∨ x j = 1}

/-- Definitional formula for `binarySet`. -/
theorem binarySet_def (n : ℕ) : binarySet n = {x : Fin n → ℝ | ∀ j, x j = 0 ∨ x j = 1} := rfl

/-- Membership characterization for `binarySet n`. -/
@[simp, grind =] theorem mem_binarySet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ binarySet n ↔ ∀ j : Fin n, x j = 0 ∨ x j = 1 := Iff.rfl

/-- Every binary vector lies in the unit hypercube `[0, 1]^n`. -/
theorem binarySet_subset_unitBox (n : ℕ) : binarySet n ⊆ unitBox n := fun _ hx ↦
  mem_unitBox_iff.mpr fun j ↦ (hx j).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

/-- Every indicator vector belongs to `binarySet n`. -/
theorem indicatorVec_mem_binarySet {n : ℕ} (S : Finset (Fin n)) :
    indicatorVec S ∈ binarySet n := fun j ↦ by by_cases h : j ∈ S <;> simp [h]

/-- `binarySet n` is closed in `Fin n → ℝ`. -/
theorem isClosed_binarySet (n : ℕ) : IsClosed (binarySet n) := by
  have hEq : binarySet n = ⋂ j : Fin n, (fun x : Fin n → ℝ ↦ x j) ⁻¹' ({0, 1} : Set ℝ) := by
    ext x; simp [binarySet_def]
  rw [hEq]
  exact isClosed_iInter fun j ↦
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply j)

/-- `binarySet n` is compact in `Fin n → ℝ`. -/
theorem isCompact_binarySet (n : ℕ) : IsCompact (binarySet n) :=
  (isCompact_unitBox n).of_isClosed_subset (isClosed_binarySet n) (binarySet_subset_unitBox n)

namespace CKPInstance

section FeasibleSets

variable {n : ℕ} (P : CKPInstance n)

/-- The feasible set of the integer second-order cone program (ISP), i.e., binary solutions
satisfying the deterministic chance constraint `P.gConvex x ≤ P.b`. -/
def feasibleISP : Set (Fin n → ℝ) := {x ∈ binarySet n | P.gConvex x ≤ P.b}

/-- Definitional formula for `CKPInstance.feasibleISP`. -/
theorem feasibleISP_def : P.feasibleISP = {x ∈ binarySet n | P.gConvex x ≤ P.b} := rfl

/-- Membership characterization for `CKPInstance.feasibleISP`. -/
@[simp, grind =] theorem mem_feasibleISP_iff {x : Fin n → ℝ} :
    x ∈ P.feasibleISP ↔ x ∈ binarySet n ∧ P.gConvex x ≤ P.b := Iff.rfl

/-- The feasible set `P_NC = {x ∈ [0, 1]^n | g(x) ≤ b}` of the non-convex relaxation. -/
def feasibleNC : Set (Fin n → ℝ) := {x ∈ unitBox n | P.g x ≤ P.b}

/-- Definitional formula for `CKPInstance.feasibleNC`. -/
theorem feasibleNC_def : P.feasibleNC = {x ∈ unitBox n | P.g x ≤ P.b} := rfl

/-- Membership characterization for `CKPInstance.feasibleNC`. -/
@[simp, grind =] theorem mem_feasibleNC_iff {x : Fin n → ℝ} :
    x ∈ P.feasibleNC ↔ x ∈ unitBox n ∧ P.g x ≤ P.b := Iff.rfl

/-- The feasible set `P_C = {x ∈ [0, 1]^n | gConvex(x) ≤ b}` of the convex relaxation. -/
def feasibleC : Set (Fin n → ℝ) := {x ∈ unitBox n | P.gConvex x ≤ P.b}

/-- Definitional formula for `CKPInstance.feasibleC`. -/
theorem feasibleC_def : P.feasibleC = {x ∈ unitBox n | P.gConvex x ≤ P.b} := rfl

/-- Membership characterization for `CKPInstance.feasibleC`. -/
@[simp, grind =] theorem mem_feasibleC_iff {x : Fin n → ℝ} :
    x ∈ P.feasibleC ↔ x ∈ unitBox n ∧ P.gConvex x ≤ P.b := Iff.rfl

/-- The extended polymatroid `Π = {π ∈ ℝ^n | ∀ S, ∑_{j ∈ S} π_j ≤ F(S)}` associated with `P.F`. -/
noncomputable def polymatroidPi : Set (Fin n → ℝ) := extendedPolymatroid P.F

/-- Definitional formula for `CKPInstance.polymatroidPi`. -/
theorem polymatroidPi_def : P.polymatroidPi = extendedPolymatroid P.F := rfl

/-- Membership characterization for `CKPInstance.polymatroidPi`. -/
@[simp, grind =] theorem mem_polymatroidPi_iff {π : Fin n → ℝ} :
    π ∈ P.polymatroidPi ↔ ∀ S : Finset (Fin n), ∑ j ∈ S, π j ≤ P.F S := Iff.rfl

/-- The feasible set `P_P` of the polyhedral relaxation defined by the extreme points of `Π`. -/
noncomputable def feasibleP : Set (Fin n → ℝ) :=
  {x ∈ unitBox n | ∀ π ∈ Set.extremePoints ℝ P.polymatroidPi, ∑ j, π j * x j ≤ P.b}

/-- Definitional formula for `CKPInstance.feasibleP`. -/
theorem feasibleP_def :
    P.feasibleP =
      {x ∈ unitBox n | ∀ π ∈ Set.extremePoints ℝ P.polymatroidPi, ∑ j, π j * x j ≤ P.b} := rfl

/-- Membership characterization for `CKPInstance.feasibleP`. -/
@[simp, grind =] theorem mem_feasibleP_iff {x : Fin n → ℝ} :
    x ∈ P.feasibleP ↔
      x ∈ unitBox n ∧ ∀ π ∈ Set.extremePoints ℝ P.polymatroidPi, ∑ j, π j * x j ≤ P.b := Iff.rfl

/-- The polyhedral relaxation feasible set defined by imposing `∑ j, π_j x_j ≤ b` for all
`π ∈ P.polymatroidPi` (shown below to equal `P.feasibleP`). -/
noncomputable def feasiblePAll : Set (Fin n → ℝ) :=
  {x ∈ unitBox n | ∀ π ∈ P.polymatroidPi, ∑ j, π j * x j ≤ P.b}

/-- Definitional formula for `CKPInstance.feasiblePAll`. -/
theorem feasiblePAll_def :
    P.feasiblePAll = {x ∈ unitBox n | ∀ π ∈ P.polymatroidPi, ∑ j, π j * x j ≤ P.b} := rfl

/-- Membership characterization for `CKPInstance.feasiblePAll`. -/
@[simp, grind =] theorem mem_feasiblePAll_iff {x : Fin n → ℝ} :
    x ∈ P.feasiblePAll ↔ x ∈ unitBox n ∧ ∀ π ∈ P.polymatroidPi, ∑ j, π j * x j ≤ P.b := Iff.rfl

/-- Every Edmonds greedy vector `greedyVec P.F σ` is an extreme point of `P.polymatroidPi`. -/
theorem greedyVec_mem_extremePoints_polymatroidPi (σ : Fin n ≃ Fin n) :
    greedyVec P.F σ ∈ Set.extremePoints ℝ P.polymatroidPi := by
  refine ⟨greedyVec_mem_extendedPolymatroid P.F_empty P.isSubmodular_F σ, ?_⟩
  intro π₁ hπ₁ π₂ hπ₂ hseg
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have hpref : ∀ k : Fin (n + 1), ∑ j ∈ chainPrefix σ k, π₁ j = P.F (chainPrefix σ k) := by
    intro k
    have hsum_eq : a * (∑ j ∈ chainPrefix σ k, π₁ j) + b * (∑ j ∈ chainPrefix σ k, π₂ j) =
        P.F (chainPrefix σ k) := by
      have hc : ∑ j ∈ chainPrefix σ k, (a • π₁ + b • π₂) j =
          ∑ j ∈ chainPrefix σ k, greedyVec P.F σ j := by rw [hcomb]
      rw [sum_greedyVec_chainPrefix_of_map_empty P.F_empty σ k] at hc
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum] using hc
    have hle1 : a * (∑ j ∈ chainPrefix σ k, π₁ j) ≤ a * P.F (chainPrefix σ k) :=
      mul_le_mul_of_nonneg_left (hπ₁ (chainPrefix σ k)) ha.le
    have hle2 : b * (∑ j ∈ chainPrefix σ k, π₂ j) ≤ b * P.F (chainPrefix σ k) :=
      mul_le_mul_of_nonneg_left (hπ₂ (chainPrefix σ k)) hb.le
    have habF : a * P.F (chainPrefix σ k) + b * P.F (chainPrefix σ k) = P.F (chainPrefix σ k) := by
      rw [← add_mul, hab, one_mul]
    have heq1 : a * (∑ j ∈ chainPrefix σ k, π₁ j) = a * P.F (chainPrefix σ k) := by linarith
    exact mul_left_cancel₀ ha.ne' heq1
  ext j
  let i : Fin n := σ.symm j
  have hj : σ i = j := σ.apply_symm_apply j
  have h1' : π₁ (σ i) + P.F (chainPrefix σ i.castSucc) = P.F (chainPrefix σ i.succ) := by
    have h1 := hpref i.succ
    rw [chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc σ i), hpref i.castSucc]
      at h1
    rwa [← chainPrefix_succ] at h1
  rw [← hj, greedyVec_sigma]
  linarith

/-- The polyhedral relaxation `P.feasibleP` (indexed by extreme points of `Π`) coincides with
`P.feasiblePAll` (indexed by all points of `Π`). -/
theorem feasibleP_eq_feasiblePAll : P.feasibleP = P.feasiblePAll := by
  ext x
  simp only [mem_feasibleP_iff, mem_feasiblePAll_iff]
  refine and_congr_right fun hx ↦ ⟨fun hext π hπ ↦ ?_, fun hall π hπ ↦ hall π hπ.1⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_equiv_antitone x
  let σ : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans σ₀
  have hσ : Antitone (x ∘ σ) := fun i j hij ↦ hσ₀ (by simpa using hij)
  have hgreed := (edmonds_greedy_extendedPolymatroid P.F_empty P.isSubmodular_F
    (fun j ↦ (mem_unitBox_iff.mp hx j).1) hσ).2 π hπ
  have hcomm : ∑ j, π j * x j = ∑ j, x j * π j := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hcomm' : ∑ j, x j * greedyVec P.F σ j = ∑ j, greedyVec P.F σ j * x j :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact (hcomm.trans_le hgreed).trans (hcomm'.trans_le
    (hext _ (P.greedyVec_mem_extremePoints_polymatroidPi σ)))

/-- Edmonds greedy separation characterization for `P.feasibleP`: for `x ∈ [0, 1]^n` and any
permutation `σ` sorting `x` in nonincreasing order, `x ∈ P.feasibleP` iff
`∑ j, greedyVec P.F σ j * x j ≤ P.b`. -/
theorem mem_feasibleP_iff_greedyVec {x : Fin n → ℝ} (hx : x ∈ unitBox n) {σ : Fin n ≃ Fin n}
    (hσ : Antitone (x ∘ σ)) :
    x ∈ P.feasibleP ↔ ∑ j, greedyVec P.F σ j * x j ≤ P.b := by
  constructor
  · intro hxP
    exact (P.mem_feasibleP_iff.mp hxP).2 _ (P.greedyVec_mem_extremePoints_polymatroidPi σ)
  · intro hle
    rw [feasibleP_eq_feasiblePAll, mem_feasiblePAll_iff]
    refine ⟨hx, fun π hπ ↦ ?_⟩
    have hgreed := (edmonds_greedy_extendedPolymatroid P.F_empty P.isSubmodular_F
      (fun j ↦ (mem_unitBox_iff.mp hx j).1) hσ).2 π hπ
    have hcomm : ∑ j, π j * x j = ∑ j, x j * π j := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hcomm' : ∑ j, x j * greedyVec P.F σ j = ∑ j, greedyVec P.F σ j * x j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact (hcomm.trans_le hgreed).trans (hcomm'.trans_le hle)

/-! ### Inclusions, nonemptiness, and compactness of feasible sets -/

/-- Every ISP feasible solution belongs to `P.feasibleNC`. -/
theorem feasibleISP_subset_feasibleNC : P.feasibleISP ⊆ P.feasibleNC := fun _ hx ↦
  ⟨binarySet_subset_unitBox n hx.1, (P.gConvex_eq_g_of_binary hx.1) ▸ hx.2⟩

/-- Every non-convex relaxation feasible solution belongs to `P.feasibleC`. -/
theorem feasibleNC_subset_feasibleC : P.feasibleNC ⊆ P.feasibleC := fun _ hx ↦
  ⟨hx.1, (P.gConvex_le_g_of_mem_box (mem_unitBox_iff.mp hx.1)).trans hx.2⟩

/-- The zero vector is feasible for ISP. -/
theorem zero_mem_feasibleISP : 0 ∈ P.feasibleISP :=
  ⟨fun _ ↦ Or.inl rfl, by simpa using P.b_pos.le⟩

/-- The zero vector is feasible for the non-convex relaxation. -/
theorem zero_mem_feasibleNC : 0 ∈ P.feasibleNC :=
  P.feasibleISP_subset_feasibleNC P.zero_mem_feasibleISP

/-- The zero vector is feasible for the convex relaxation. -/
theorem zero_mem_feasibleC : 0 ∈ P.feasibleC :=
  P.feasibleNC_subset_feasibleC P.zero_mem_feasibleNC

/-- The zero vector is feasible for the polyhedral relaxation. -/
theorem zero_mem_feasibleP : 0 ∈ P.feasibleP :=
  ⟨binarySet_subset_unitBox n (fun _ ↦ Or.inl rfl), fun _ _ ↦ by simpa using P.b_pos.le⟩

/-- Every singleton vector `Pi.single j 1` is feasible for ISP. -/
theorem single_one_mem_feasibleISP (j : Fin n) : Pi.single j 1 ∈ P.feasibleISP :=
  ⟨by rw [← indicatorVec_singleton]; exact indicatorVec_mem_binarySet {j},
    P.gConvex_single_one_le_b j⟩

/-- Every singleton vector `Pi.single j 1` is feasible for the non-convex relaxation. -/
theorem single_one_mem_feasibleNC (j : Fin n) : Pi.single j 1 ∈ P.feasibleNC :=
  P.feasibleISP_subset_feasibleNC (P.single_one_mem_feasibleISP j)

/-- `P.feasibleISP` is nonempty. -/
theorem feasibleISP_nonempty : P.feasibleISP.Nonempty := ⟨0, P.zero_mem_feasibleISP⟩

/-- `P.feasibleNC` is nonempty. -/
theorem feasibleNC_nonempty : P.feasibleNC.Nonempty := ⟨0, P.zero_mem_feasibleNC⟩

/-- `P.feasibleC` is nonempty. -/
theorem feasibleC_nonempty : P.feasibleC.Nonempty := ⟨0, P.zero_mem_feasibleC⟩

/-- `P.feasibleP` is nonempty. -/
theorem feasibleP_nonempty : P.feasibleP.Nonempty := ⟨0, P.zero_mem_feasibleP⟩

/-- `P.feasibleISP` is compact. -/
theorem isCompact_feasibleISP : IsCompact P.feasibleISP :=
  (isCompact_binarySet n).of_isClosed_subset
    ((isClosed_binarySet n).inter (isClosed_Iic.preimage P.continuous_gConvex)) (fun _ hx ↦ hx.1)

/-- `P.feasibleNC` is compact. -/
theorem isCompact_feasibleNC : IsCompact P.feasibleNC :=
  (isCompact_unitBox n).of_isClosed_subset
    (((isCompact_unitBox n).isClosed).inter (isClosed_Iic.preimage P.continuous_g))
    (fun _ hx ↦ hx.1)

/-- `P.feasibleC` is compact. -/
theorem isCompact_feasibleC : IsCompact P.feasibleC :=
  (isCompact_unitBox n).of_isClosed_subset
    (((isCompact_unitBox n).isClosed).inter (isClosed_Iic.preimage P.continuous_gConvex))
    (fun _ hx ↦ hx.1)

/-- `P.feasibleP` is compact. -/
theorem isCompact_feasibleP : IsCompact P.feasibleP := by
  have hclosed : IsClosed P.feasibleP := by
    have hEq : P.feasibleP = unitBox n ∩
        ⋂ π ∈ Set.extremePoints ℝ P.polymatroidPi, {x : Fin n → ℝ | ∑ j, π j * x j ≤ P.b} := by
      ext x; simp [feasibleP_def]
    rw [hEq]
    refine (isCompact_unitBox n).isClosed.inter (isClosed_biInter fun π _ ↦ ?_)
    have hcont : Continuous (fun x : Fin n → ℝ ↦ ∑ j, π j * x j) := by fun_prop
    exact isClosed_Iic.preimage hcont
  exact (isCompact_unitBox n).of_isClosed_subset hclosed (fun _ hx ↦ hx.1)

/-! ### Optimal objective values, attainment, and basic comparisons -/

/-- The optimal objective value `z_OPT` of the chance-constrained binary knapsack problem (ISP). -/
noncomputable def zOPT : ℝ := sSup (P.obj '' P.feasibleISP)

/-- Definitional formula for `CKPInstance.zOPT`. -/
theorem zOPT_def : P.zOPT = sSup (P.obj '' P.feasibleISP) := rfl

/-- The optimal objective value `z_NC` of the non-convex relaxation. -/
noncomputable def zNC : ℝ := sSup (P.obj '' P.feasibleNC)

/-- Definitional formula for `CKPInstance.zNC`. -/
theorem zNC_def : P.zNC = sSup (P.obj '' P.feasibleNC) := rfl

/-- The optimal objective value `z_C` of the convex relaxation. -/
noncomputable def zC : ℝ := sSup (P.obj '' P.feasibleC)

/-- Definitional formula for `CKPInstance.zC`. -/
theorem zC_def : P.zC = sSup (P.obj '' P.feasibleC) := rfl

/-- The optimal objective value `z_P` of the polyhedral relaxation. -/
noncomputable def zP : ℝ := sSup (P.obj '' P.feasibleP)

/-- Definitional formula for `CKPInstance.zP`. -/
theorem zP_def : P.zP = sSup (P.obj '' P.feasibleP) := rfl

private lemma bddAbove_obj_image {S : Set (Fin n → ℝ)} (hS : IsCompact S) :
    BddAbove (P.obj '' S) := (hS.image P.continuous_obj).bddAbove

/-- ISP attains its maximum objective value on `P.feasibleISP`. -/
theorem exists_isMaxOn_feasibleISP : ∃ x ∈ P.feasibleISP, IsMaxOn P.obj P.feasibleISP x :=
  P.isCompact_feasibleISP.exists_isMaxOn P.feasibleISP_nonempty P.continuous_obj.continuousOn

/-- The non-convex relaxation attains its maximum objective value on `P.feasibleNC`. -/
theorem exists_isMaxOn_feasibleNC : ∃ x ∈ P.feasibleNC, IsMaxOn P.obj P.feasibleNC x :=
  P.isCompact_feasibleNC.exists_isMaxOn P.feasibleNC_nonempty P.continuous_obj.continuousOn

/-- The convex relaxation attains its maximum objective value on `P.feasibleC`. -/
theorem exists_isMaxOn_feasibleC : ∃ x ∈ P.feasibleC, IsMaxOn P.obj P.feasibleC x :=
  P.isCompact_feasibleC.exists_isMaxOn P.feasibleC_nonempty P.continuous_obj.continuousOn

/-- The polyhedral relaxation attains its maximum objective value on `P.feasibleP`. -/
theorem exists_isMaxOn_feasibleP : ∃ x ∈ P.feasibleP, IsMaxOn P.obj P.feasibleP x :=
  P.isCompact_feasibleP.exists_isMaxOn P.feasibleP_nonempty P.continuous_obj.continuousOn

private lemma isMaxOn_iff_obj_eq_sSup {S : Set (Fin n → ℝ)} (hS : IsCompact S)
    {x : Fin n → ℝ} (hx : x ∈ S) :
    IsMaxOn P.obj S x ↔ P.obj x = sSup (P.obj '' S) := by
  have hbdd : BddAbove (P.obj '' S) := P.bddAbove_obj_image hS
  refine ⟨fun hmax ↦ le_antisymm (le_csSup hbdd ⟨x, hx, rfl⟩)
    (csSup_le ⟨P.obj x, x, hx, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)),
    fun heq y hy ↦ heq ▸ le_csSup hbdd ⟨y, hy, rfl⟩⟩

/-- Every ISP feasible solution has objective value at most `P.zOPT`. -/
theorem obj_le_zOPT {x : Fin n → ℝ} (hx : x ∈ P.feasibleISP) : P.obj x ≤ P.zOPT :=
  le_csSup (P.bddAbove_obj_image P.isCompact_feasibleISP) ⟨x, hx, rfl⟩

/-- If every ISP feasible solution has objective at most `M`, then `P.zOPT ≤ M`. -/
theorem zOPT_le_of_forall {M : ℝ} (hM : ∀ x ∈ P.feasibleISP, P.obj x ≤ M) : P.zOPT ≤ M :=
  csSup_le (P.feasibleISP_nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- A feasible ISP solution is optimal iff its objective value equals `P.zOPT`. -/
theorem isMaxOn_feasibleISP_iff_obj_eq_zOPT {x : Fin n → ℝ} (hx : x ∈ P.feasibleISP) :
    IsMaxOn P.obj P.feasibleISP x ↔ P.obj x = P.zOPT :=
  P.isMaxOn_iff_obj_eq_sSup P.isCompact_feasibleISP hx

/-- Every non-convex relaxation feasible solution has objective value at most `P.zNC`. -/
theorem obj_le_zNC {x : Fin n → ℝ} (hx : x ∈ P.feasibleNC) : P.obj x ≤ P.zNC :=
  le_csSup (P.bddAbove_obj_image P.isCompact_feasibleNC) ⟨x, hx, rfl⟩

/-- If every non-convex relaxation feasible solution has objective at most `M`, then `P.zNC ≤ M`. -/
theorem zNC_le_of_forall {M : ℝ} (hM : ∀ x ∈ P.feasibleNC, P.obj x ≤ M) : P.zNC ≤ M :=
  csSup_le (P.feasibleNC_nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- A feasible non-convex relaxation solution is optimal iff its objective value equals `P.zNC`. -/
theorem isMaxOn_feasibleNC_iff_obj_eq_zNC {x : Fin n → ℝ} (hx : x ∈ P.feasibleNC) :
    IsMaxOn P.obj P.feasibleNC x ↔ P.obj x = P.zNC :=
  P.isMaxOn_iff_obj_eq_sSup P.isCompact_feasibleNC hx

/-- Every convex relaxation feasible solution has objective value at most `P.zC`. -/
theorem obj_le_zC {x : Fin n → ℝ} (hx : x ∈ P.feasibleC) : P.obj x ≤ P.zC :=
  le_csSup (P.bddAbove_obj_image P.isCompact_feasibleC) ⟨x, hx, rfl⟩

/-- If every convex relaxation feasible solution has objective at most `M`, then `P.zC ≤ M`. -/
theorem zC_le_of_forall {M : ℝ} (hM : ∀ x ∈ P.feasibleC, P.obj x ≤ M) : P.zC ≤ M :=
  csSup_le (P.feasibleC_nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- A feasible convex relaxation solution is optimal iff its objective value equals `P.zC`. -/
theorem isMaxOn_feasibleC_iff_obj_eq_zC {x : Fin n → ℝ} (hx : x ∈ P.feasibleC) :
    IsMaxOn P.obj P.feasibleC x ↔ P.obj x = P.zC :=
  P.isMaxOn_iff_obj_eq_sSup P.isCompact_feasibleC hx

/-- Every polyhedral relaxation feasible solution has objective value at most `P.zP`. -/
theorem obj_le_zP {x : Fin n → ℝ} (hx : x ∈ P.feasibleP) : P.obj x ≤ P.zP :=
  le_csSup (P.bddAbove_obj_image P.isCompact_feasibleP) ⟨x, hx, rfl⟩

/-- If every polyhedral relaxation feasible solution has objective at most `M`, then `P.zP ≤ M`. -/
theorem zP_le_of_forall {M : ℝ} (hM : ∀ x ∈ P.feasibleP, P.obj x ≤ M) : P.zP ≤ M :=
  csSup_le (P.feasibleP_nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- A feasible polyhedral relaxation solution is optimal iff its objective value equals `P.zP`. -/
theorem isMaxOn_feasibleP_iff_obj_eq_zP {x : Fin n → ℝ} (hx : x ∈ P.feasibleP) :
    IsMaxOn P.obj P.feasibleP x ↔ P.obj x = P.zP :=
  P.isMaxOn_iff_obj_eq_sSup P.isCompact_feasibleP hx

/-- The optimal objective value `P.zOPT` is strictly positive, since at least one item exists and
every singleton fits in the knapsack with positive profit. -/
theorem zOPT_pos : 0 < P.zOPT := by
  obtain ⟨j⟩ := P.nonempty_fin
  calc
    0 < P.c j := P.c_pos j
    _ = P.obj (Pi.single j 1) := (P.obj_single_one j).symm
    _ ≤ P.zOPT := P.obj_le_zOPT (P.single_one_mem_feasibleISP j)

/-- The non-convex relaxation is a valid upper bound on the CKP optimal value: `z_OPT ≤ z_NC`. -/
theorem zOPT_le_zNC : P.zOPT ≤ P.zNC :=
  P.zOPT_le_of_forall fun _ hx ↦ P.obj_le_zNC (P.feasibleISP_subset_feasibleNC hx)

/-- The convex relaxation upper-bounds the non-convex relaxation: `z_NC ≤ z_C`. -/
theorem zNC_le_zC : P.zNC ≤ P.zC :=
  P.zNC_le_of_forall fun _ hx ↦ P.obj_le_zC (P.feasibleNC_subset_feasibleC hx)

end FeasibleSets

end CKPInstance

/-- The integrality gap `(z - zOpt) / zOpt` of a continuous relaxation with optimal value `z`
relative to an integer optimum `zOpt`. -/
noncomputable def integralityGap (z zOpt : ℝ) : ℝ := (z - zOpt) / zOpt

/-- Definitional formula for `integralityGap`. -/
theorem integralityGap_def (z zOpt : ℝ) : integralityGap z zOpt = (z - zOpt) / zOpt := rfl

/-- `integralityGap z zOpt` is nonnegative whenever `0 < zOpt` and `zOpt ≤ z`. -/
theorem integralityGap_nonneg {z zOpt : ℝ} (hpos : 0 < zOpt) (hle : zOpt ≤ z) :
    0 ≤ integralityGap z zOpt := div_nonneg (sub_nonneg.mpr hle) hpos.le

/-! ### Non-degenerate intended-domain witness instance -/

/-- A concrete non-degenerate 3-item CKP instance with probability threshold
`ρ = Φ(1) ∈ (1 / 2, 1)` (so `Φ⁻¹(ρ) = 1`), profits `(2, 3, 4)`, mean weights `(1, 1, 1)`,
strictly positive standard deviations `(1, 1, 1)`, and capacity `b = 3`. -/
noncomputable def witnessInstance : CKPInstance 3 where
  c := ![2, 3, 4]
  a := ![1, 1, 1]
  σ := ![1, 1, 1]
  b := 3
  ρ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1
  c_pos := fun j ↦ by fin_cases j <;> norm_num
  a_pos := fun j ↦ by fin_cases j <;> norm_num
  σ_nonneg := fun j ↦ by fin_cases j <;> norm_num
  b_pos := by norm_num
  ρ_ge_half := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one).le
  ρ_lt_one := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1
  sum_gt_b := by
    rw [ProbabilityTheory.stdNormalQuantile_cdf_gaussianReal]
    have hsum_a : ∑ j : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) j = 3 := by
      simp [Fin.sum_univ_three]; norm_num
    have hsum_σ : ∑ j : Fin 3, ((![1, 1, 1] : Fin 3 → ℝ) j) ^ 2 = 3 := by
      simp [Fin.sum_univ_three]; norm_num
    rw [hsum_a, hsum_σ, one_mul]
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  single_le_b := fun j ↦ by
    rw [ProbabilityTheory.stdNormalQuantile_cdf_gaussianReal]; fin_cases j <;> norm_num

/-- The witness instance has standard normal quantile `Φ⁻¹(ρ) = 1`. -/
theorem witnessInstance_phi : witnessInstance.phi = 1 :=
  ProbabilityTheory.stdNormalQuantile_cdf_gaussianReal 1

/-- The witness instance has strictly positive standard normal quantile (`1 / 2 < ρ`). -/
theorem witnessInstance_ρ_gt_half : (1 : ℝ) / 2 < witnessInstance.ρ := by
  rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one

end Papers.arxiv_2403_06686
