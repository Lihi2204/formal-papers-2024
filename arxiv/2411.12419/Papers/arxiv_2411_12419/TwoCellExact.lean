module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina V. Yashina, Alexander G. Tatashev,
   "Synchronous Heterogeneous Exclusion Processes on Open Lattice", arXiv:2411.12419,
   https://arxiv.org/abs/2411.12419v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12419.Model

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Stationary Solution for the Two-Cell Heterogeneous Exclusion Process

This module formalizes the exact stationary analysis of the synchronous $K$-type exclusion process
$S$ on an open two-cell lattice ($N = 2$) under standard Lean axioms. We compute all one-step
transition probabilities and the exact stationary balance system for arbitrary type-dependent hop
and exit parameters, construct the unique closed-form rational stationary distribution of the
single-type two-cell process $S^*$, prove the exact product-harmonic lifting reduction from $S^*$
to $S$ for arbitrary $K$ whenever the right-boundary exit probability $\beta$ is type-independent,
deduce exact coarse-grained fiber aggregation and equality of stationary cell densities and
particle flow rates between $S$ and $S^*$, specialize all results verbatim to $K = 2$, and exhibit
an explicit interior-parameter counterexample to the misprinted balance equation in the source text.

## Main declarations

- `Papers.arxiv_2411_12419.twoCellState`, `transitionMatrix_twoCell_zero_zero`,
  `transitionMatrix_twoCell_zero_succ`, `transitionMatrix_twoCell_succ_zero`,
  `transitionMatrix_twoCell_succ_succ`, `vecMul_transitionMatrix_twoCell_iff`: two-cell state
  constructor, exact one-step transition entries, and four-family stationary balance system on
  `State 2 K` for arbitrary $\alpha, a, p, \beta$.
- `Papers.arxiv_2411_12419.singleTypeTwoCellDenom`, `singleTypeTwoCellDist`,
  `existsUnique_stationary_singleTypeMatrix_twoCell`, `auxStationaryDist_twoCell_equations`:
  closed-form stationary distribution of `singleTypeMatrix 2 α pStar β`, uniqueness for
  $\alpha \in [0, 1]$ and $p^*, \beta \in (0, 1]$, and five-equation stationary system for $S^*$.
- `Papers.arxiv_2411_12419.twoCellLiftedDist`, `existsUnique_stationary_twoCell_const_exit`,
  `stationaryDist_twoCell_const_exit_apply`, `sum_coarseGrainSet_twoCell_const_exit`,
  `cellDensity_twoCell_const_exit`, `entryFlowRate_twoCell_const_exit`,
  `sectionFlowRate_twoCell_const_exit`, `exitFlowRate_twoCell_const_exit`: general-$K$ lifted
  stationary distribution at constant exit rate $\beta$, uniqueness, fiber-sum projection onto
  $S^*$, and exact agreement of cell densities and entry, bond, and exit flow rates.
- `Papers.arxiv_2411_12419.stationaryDist_twoCell_equations_fin2`, `printed_eq23_false_example`,
  `theorem2_stationaryDist_twoCell`, `theorem3_sum_coarseGrainSet_twoCell`,
  `theorem4_cellDensity_twoCell`, `theorem5_flowRate_twoCell`, `intendedDomain_twoCell_witness`:
  verbatim $K = 2$ ten-equation balance system, interior counterexample to the misprinted $(2, 0)$
  equation, explicit nine-state reduction formulas, fiber, density, and flow equalities, and
  concrete non-degenerate intended-domain witness.

## Source correspondence

Source file: `sinch.tex` (`arXiv:2411.12419v1`), Section 6
(lines 156–272):

- Equations (3)–(11) and Theorem 2 (lines 162–235): `twoCellLiftedDist`,
  `existsUnique_stationary_twoCell_const_exit`, `stationaryDist_twoCell_const_exit_apply`,
  `theorem2_stationaryDist_twoCell`.
- Equations (12)–(16) (lines 173–179): `singleTypeTwoCellDist`,
  `existsUnique_stationary_singleTypeMatrix_twoCell`, `auxStationaryDist_twoCell_equations`.
- Equations (17)–(26) (lines 180–192): `vecMul_transitionMatrix_twoCell_iff`,
  `stationaryDist_twoCell_equations_fin2`.
- Theorems 3, 4, and 5 (lines 238–272): `sum_coarseGrainSet_twoCell_const_exit`,
  `theorem3_sum_coarseGrainSet_twoCell`, `cellDensity_twoCell_const_exit`,
  `theorem4_cellDensity_twoCell`, `entryFlowRate_twoCell_const_exit`,
  `sectionFlowRate_twoCell_const_exit`, `exitFlowRate_twoCell_const_exit`,
  `theorem5_flowRate_twoCell`.

## Formalization Notes

In `sinch.tex` (`arXiv:2411.12419v1`), Section 6, printed
Equation (23) (line 187) omits the exit factor $\beta$ in its third right-hand summand
$\alpha a_2 P(0, 2)$. The sharp repaired equation carries $\alpha a_2 \beta P(0, 2)$ in
`stationaryDist_twoCell_equations_fin2` (matching line 221 of the source proof), and
`printed_eq23_false_example` proves on concrete interior parameters that the printed equation fails.
See `README.md#formalization-notes` for details.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2411_12419

/-! ### 1. Explicit One-Step Transition Entries and Balance System at $N = 2$ -/

/-- Two-cell configuration `![v₀, v₁]` on `State 2 K` with cell values `v₀` and `v₁`. -/
def twoCellState {K : ℕ} (v₀ v₁ : Fin (K + 1)) : State 2 K := ![v₀, v₁]

/-- Unfolding formula for `twoCellState`. -/
theorem twoCellState_def {K : ℕ} (v₀ v₁ : Fin (K + 1)) : twoCellState v₀ v₁ = ![v₀, v₁] := rfl

/-- Evaluation of `twoCellState v₀ v₁` as the two-entry vector `![v₀, v₁]`. -/
@[simp, grind =] theorem twoCellState_eq_vec {K : ℕ} (v₀ v₁ : Fin (K + 1)) :
    twoCellState v₀ v₁ = ![v₀, v₁] := rfl

/-- Every two-cell configuration `x : State 2 K` equals `![x 0, x 1]`. -/
theorem state_two_eq_vec {K : ℕ} (x : State 2 K) : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl

private def twoCellEquiv (K : ℕ) : (Fin (K + 1) × Fin (K + 1)) ≃ State 2 K where
  toFun p := ![p.1, p.2]
  invFun x := (x 0, x 1)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv x := (state_two_eq_vec x).symm

private theorem sum_state_two_eq_double_sum {K : ℕ} {M : Type*} [AddCommMonoid M]
    (f : State 2 K → M) :
    (∑ x : State 2 K, f x) = ∑ u₀ : Fin (K + 1), ∑ u₁ : Fin (K + 1), f ![u₀, u₁] := by
  rw [← Equiv.sum_comp (twoCellEquiv K), Fintype.sum_prod_type]; rfl

private theorem sum_state_two {K : ℕ} {M : Type*} [AddCommMonoid M] (f : State 2 K → M) :
    (∑ x : State 2 K, f x) =
      f ![0, 0] + (∑ k₂ : Fin K, f ![0, k₂.succ]) + (∑ k₁ : Fin K, f ![k₁.succ, 0]) +
        ∑ k₁ : Fin K, ∑ k₂ : Fin K, f ![k₁.succ, k₂.succ] := by
  rw [sum_state_two_eq_double_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ]; rw [Finset.sum_add_distrib, ← add_assoc]

private theorem zero_eq_succ_iff {K : ℕ} (k : Fin K) :
    ((0 : Fin (K + 1)) = k.succ) ↔ False := iff_false_intro (Fin.succ_ne_zero k).symm

attribute [local simp] zero_eq_succ_iff

private theorem vec_two_eq_iff {K : ℕ} {u₀ u₁ v₀ v₁ : Fin (K + 1)} :
    (![u₀, u₁] : State 2 K) = ![v₀, v₁] ↔ u₀ = v₀ ∧ u₁ = v₁ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, ?_⟩; rintro ⟨rfl, rfl⟩; rfl

private def stepChoiceTwoEquiv (K : ℕ) : (Fin (K + 1) × Bool × Bool) ≃ StepChoice 2 K where
  toFun t := (t.1, fun _ ↦ t.2.1, t.2.2)
  invFun c := (c.1, c.2.1 0, c.2.2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ by ext i; exacts [rfl, by fin_cases i; rfl, rfl]

private theorem sum_stepChoice_two {K : ℕ} (g : StepChoice 2 K → ℝ) :
    ∑ c : StepChoice 2 K, g c =
      ∑ arr : Fin (K + 1), ∑ h : Bool, ∑ e : Bool, g (arr, fun _ ↦ h, e) := by
  rw [← Equiv.sum_comp (stepChoiceTwoEquiv K), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private theorem nextState_two_eq {K : ℕ} (u₀ u₁ arr : Fin (K + 1)) (h e : Bool) :
    nextState (![u₀, u₁] : State 2 K) (arr, fun _ ↦ h, e) =
      ![if u₀ = 0 then arr else if u₁ = 0 ∧ h = true then 0 else u₀,
        if u₁ = 0 then (if h = true then u₀ else 0) else if e = true then 0 else u₁] := by
  ext j; fin_cases j <;> simp [nextState_apply]

private theorem choiceWeight_two_eq {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (u₀ u₁ arr : Fin (K + 1)) (h e : Bool) :
    choiceWeight α a p β (![u₀, u₁] : State 2 K) (arr, fun _ ↦ h, e) =
      (if u₀ = 0 then Fin.cases (1 - α) (fun k ↦ α * a k) arr else if arr = 0 then 1 else 0) *
      (if u₁ = 0 then
        Fin.cases (if h then 0 else 1) (fun k ↦ if h then p k else 1 - p k) u₀
      else if h then 0 else 1) *
      (Fin.cases (if e then 0 else 1) (fun k ↦ if e then β k else 1 - β k) u₁) := by
  rw [choiceWeight_def, Fin.prod_univ_one, arrivalWeight_def, hopWeight_def, exitWeight_def]; rfl

/-- Exact one-step transition probabilities from the all-vacant two-cell configuration `![0, 0]` to
any target `![v₀, v₁]` on `State 2 K`: probability $1 - \alpha$ at `![0, 0]`, probability
$\alpha a_k$ at `![k.succ, 0]`, and $0$ whenever `v₁ ≠ 0`. -/
theorem transitionMatrix_twoCell_zero_zero {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (v₀ v₁ : Fin (K + 1)) :
    transitionMatrix 2 α a p β ![0, 0] ![v₀, v₁] =
      if v₁ = 0 then Fin.cases (1 - α) (fun k ↦ α * a k) v₀ else 0 := by
  rw [transitionMatrix_apply, sum_stepChoice_two]
  simp_rw [Fintype.sum_bool, nextState_two_eq, choiceWeight_two_eq, vec_two_eq_iff]
  by_cases hv₁ : v₁ = 0
  · subst hv₁; simp
  · simp [hv₁, Ne.symm hv₁]

/-- Exact one-step transition probabilities from `![0, k₂.succ]` to any target `![v₀, v₁]` on
`State 2 K`: factored product of the arrival weight at `v₀` ($1 - \alpha$ for $0$ and
$\alpha a_{k_1}$ for `k₁.succ`) and the exit outcome at `v₁` ($\beta_{k_2}$ for $0$,
$1 - \beta_{k_2}$ for `k₂.succ`, and $0$ otherwise). -/
theorem transitionMatrix_twoCell_zero_succ {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (k₂ : Fin K) (v₀ v₁ : Fin (K + 1)) :
    transitionMatrix 2 α a p β ![0, k₂.succ] ![v₀, v₁] =
      (Fin.cases (1 - α) (fun k₁ ↦ α * a k₁) v₀) *
        (if v₁ = 0 then β k₂ else if v₁ = k₂.succ then 1 - β k₂ else 0) := by
  rw [transitionMatrix_apply, sum_stepChoice_two]
  simp_rw [Fintype.sum_bool, nextState_two_eq, choiceWeight_two_eq, vec_two_eq_iff]
  by_cases hv0 : v₁ = 0
  · subst hv0; simp
  · by_cases hvk : v₁ = k₂.succ
    · subst hvk; simp
    · simp [hv0, Ne.symm hv0, hvk, Ne.symm hvk]

/-- Exact one-step transition probabilities from `![k₁.succ, 0]` to any target `![v₀, v₁]` on
`State 2 K`: probability $1 - p_{k_1}$ of staying at `![k₁.succ, 0]`, probability $p_{k_1}$ of
hopping to `![0, k₁.succ]`, and $0$ elsewhere. -/
theorem transitionMatrix_twoCell_succ_zero {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (k₁ : Fin K) (v₀ v₁ : Fin (K + 1)) :
    transitionMatrix 2 α a p β ![k₁.succ, 0] ![v₀, v₁] =
      if v₀ = k₁.succ ∧ v₁ = 0 then 1 - p k₁
      else if v₀ = 0 ∧ v₁ = k₁.succ then p k₁
      else 0 := by
  rw [transitionMatrix_apply, sum_stepChoice_two]
  simp_rw [Fintype.sum_bool, nextState_two_eq, choiceWeight_two_eq, vec_two_eq_iff]
  rw [Fin.sum_univ_succ]
  by_cases hstay : v₀ = k₁.succ ∧ v₁ = 0
  · rcases hstay with ⟨rfl, rfl⟩; simp
  · by_cases hhop : v₀ = 0 ∧ v₁ = k₁.succ
    · rcases hhop with ⟨rfl, rfl⟩; simp
    · have h1 : ¬ ((0 : Fin (K + 1)) = v₀ ∧ k₁.succ = v₁) := fun ⟨h0, hk⟩ ↦ hhop ⟨h0.symm, hk.symm⟩
      have h2 : ¬ (k₁.succ = v₀ ∧ (0 : Fin (K + 1)) = v₁) := fun ⟨hk, h0⟩ ↦ hstay ⟨hk.symm, h0.symm⟩
      simp [hstay, hhop, h1, h2]

/-- Exact one-step transition probabilities from `![k₁.succ, k₂.succ]` to any target `![v₀, v₁]` on
`State 2 K`: probability $\beta_{k_2}$ of right-cell exit to `![k₁.succ, 0]`, probability
$1 - \beta_{k_2}$ of remaining at `![k₁.succ, k₂.succ]`, and $0$ elsewhere. -/
theorem transitionMatrix_twoCell_succ_succ {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (k₁ k₂ : Fin K) (v₀ v₁ : Fin (K + 1)) :
    transitionMatrix 2 α a p β ![k₁.succ, k₂.succ] ![v₀, v₁] =
      if v₀ = k₁.succ then
        if v₁ = 0 then β k₂ else if v₁ = k₂.succ then 1 - β k₂ else 0
      else 0 := by
  rw [transitionMatrix_apply, sum_stepChoice_two]
  simp_rw [Fintype.sum_bool, nextState_two_eq, choiceWeight_two_eq, vec_two_eq_iff]
  rw [Fin.sum_univ_succ]
  by_cases hv₀ : v₀ = k₁.succ
  · subst hv₀; by_cases hv0 : v₁ = 0
    · subst hv0; simp
    · by_cases hvk : v₁ = k₂.succ
      · subst hvk; simp
      · simp [hv0, Ne.symm hv0, hvk, Ne.symm hvk]
  · simp [hv₀, Ne.symm hv₀]

private theorem vecMul_transitionMatrix_twoCell_zero_zero {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (π : State 2 K → ℝ) :
    (π ᵥ* transitionMatrix 2 α a p β) ![0, 0] =
      (1 - α) * π ![0, 0] + (1 - α) * ∑ k₂ : Fin K, β k₂ * π ![0, k₂.succ] := by
  simp only [Matrix.vecMul, dotProduct]; rw [sum_state_two]
  simp only [transitionMatrix_twoCell_zero_zero, transitionMatrix_twoCell_zero_succ,
    transitionMatrix_twoCell_succ_zero, transitionMatrix_twoCell_succ_succ]
  simp only [↓reduceIte, Fin.cases_zero, zero_eq_succ_iff, and_true, and_false, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]; congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem vecMul_transitionMatrix_twoCell_zero_succ {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (π : State 2 K → ℝ) (k : Fin K) :
    (π ᵥ* transitionMatrix 2 α a p β) ![0, k.succ] =
      (1 - α) * (1 - β k) * π ![0, k.succ] + p k * π ![k.succ, 0] := by
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_state_two]
  simp only [transitionMatrix_twoCell_zero_zero, transitionMatrix_twoCell_zero_succ,
    transitionMatrix_twoCell_succ_zero, transitionMatrix_twoCell_succ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.cases_zero, zero_eq_succ_iff, false_and, true_and,
    Fin.succ_inj, mul_zero, zero_add, add_zero, Finset.sum_const_zero]
  congr 1
  · rw [Finset.sum_eq_single k]; exacts [by simp; ring, fun _ _ h ↦ by simp [Ne.symm h],
      fun h ↦ absurd (Finset.mem_univ k) h]
  · rw [Finset.sum_eq_single k]; exacts [by simp; ring, fun _ _ h ↦ by simp [Ne.symm h],
      fun h ↦ absurd (Finset.mem_univ k) h]

private theorem vecMul_transitionMatrix_twoCell_succ_zero {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (π : State 2 K → ℝ) (k₁ : Fin K) :
    (π ᵥ* transitionMatrix 2 α a p β) ![k₁.succ, 0] =
      α * a k₁ * π ![0, 0] + α * a k₁ * (∑ k₂ : Fin K, β k₂ * π ![0, k₂.succ]) +
        (1 - p k₁) * π ![k₁.succ, 0] + ∑ k₂ : Fin K, β k₂ * π ![k₁.succ, k₂.succ] := by
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_state_two]
  simp only [transitionMatrix_twoCell_zero_zero, transitionMatrix_twoCell_zero_succ,
    transitionMatrix_twoCell_succ_zero, transitionMatrix_twoCell_succ_succ,
    ↓reduceIte, Fin.cases_succ, Fin.succ_inj, and_true, Fin.succ_ne_zero, false_and]
  have hs1 : (∑ k₂ : Fin K, π ![0, k₂.succ] * (α * a k₁ * β k₂)) =
      α * a k₁ * ∑ k₂ : Fin K, β k₂ * π ![0, k₂.succ] := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : (∑ k : Fin K, π ![k.succ, 0] * if k₁ = k then 1 - p k else 0) =
      (1 - p k₁) * π ![k₁.succ, 0] := by
    rw [Finset.sum_eq_single k₁]; exacts [by simp; ring, fun _ _ h ↦ by simp [Ne.symm h],
      fun h ↦ absurd (Finset.mem_univ k₁) h]
  have hs3 : (∑ k : Fin K, ∑ k₂ : Fin K, π ![k.succ, k₂.succ] * if k₁ = k then β k₂ else 0) =
      ∑ k₂ : Fin K, β k₂ * π ![k₁.succ, k₂.succ] := by
    rw [Finset.sum_eq_single k₁]
    exacts [Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm],
      fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm h],
      fun h ↦ absurd (Finset.mem_univ k₁) h]
  rw [hs1, hs2, hs3]; ring

private theorem vecMul_transitionMatrix_twoCell_succ_succ {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (π : State 2 K → ℝ) (k₁ k₂ : Fin K) :
    (π ᵥ* transitionMatrix 2 α a p β) ![k₁.succ, k₂.succ] =
      α * a k₁ * (1 - β k₂) * π ![0, k₂.succ] + (1 - β k₂) * π ![k₁.succ, k₂.succ] := by
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_state_two]
  simp only [transitionMatrix_twoCell_zero_zero, transitionMatrix_twoCell_zero_succ,
    transitionMatrix_twoCell_succ_zero, transitionMatrix_twoCell_succ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.cases_succ, Fin.succ_inj, and_false, false_and,
    mul_zero, zero_add, Finset.sum_const_zero]
  congr 1
  · rw [Finset.sum_eq_single k₂]; exacts [by simp; ring, fun _ _ h ↦ by simp [Ne.symm h],
      fun h ↦ absurd (Finset.mem_univ k₂) h]
  · rw [Finset.sum_eq_single k₁]
    · simp only [↓reduceIte]; rw [Finset.sum_eq_single k₂]
      exacts [by simp; ring, fun _ _ h ↦ by simp [Ne.symm h],
        fun h ↦ absurd (Finset.mem_univ k₂) h]
    · intro k _ hk; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ k₁) h

/-- Exact characterization of stationarity $\pi Q = \pi$ on `State 2 K` for arbitrary arrival rate
$\alpha$, arrival weights $a$, hop rates $p$, and type-dependent exit rates $\beta$. -/
theorem vecMul_transitionMatrix_twoCell_iff {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (π : State 2 K → ℝ) :
    π ᵥ* transitionMatrix 2 α a p β = π ↔
      (α * π ![0, 0] = (1 - α) * ∑ k₂ : Fin K, β k₂ * π ![0, k₂.succ]) ∧
      (∀ k : Fin K, (1 - (1 - α) * (1 - β k)) * π ![0, k.succ] = p k * π ![k.succ, 0]) ∧
      (∀ k₁ : Fin K,
        p k₁ * π ![k₁.succ, 0] =
          α * a k₁ * π ![0, 0] + α * a k₁ * (∑ k₂ : Fin K, β k₂ * π ![0, k₂.succ]) +
            ∑ k₂ : Fin K, β k₂ * π ![k₁.succ, k₂.succ]) ∧
      (∀ k₁ k₂ : Fin K,
        β k₂ * π ![k₁.succ, k₂.succ] = α * a k₁ * (1 - β k₂) * π ![0, k₂.succ]) := by
  constructor
  · intro h
    refine ⟨?_, fun k ↦ ?_, fun k₁ ↦ ?_, fun k₁ k₂ ↦ ?_⟩
    · have h00 := congrFun h ![0, 0]
      rw [vecMul_transitionMatrix_twoCell_zero_zero] at h00; linarith
    · have h0k := congrFun h ![0, k.succ]
      rw [vecMul_transitionMatrix_twoCell_zero_succ] at h0k; linarith
    · have hk0 := congrFun h ![k₁.succ, 0]
      rw [vecMul_transitionMatrix_twoCell_succ_zero] at hk0; linarith
    · have hkk := congrFun h ![k₁.succ, k₂.succ]
      rw [vecMul_transitionMatrix_twoCell_succ_succ] at hkk; linarith
  · rintro ⟨h1, h2, h3, h4⟩
    ext y; rw [state_two_eq_vec y]
    refine Fin.cases ?_ (fun k₁ ↦ ?_) (y 0)
    · refine Fin.cases ?_ (fun k₂ ↦ ?_) (y 1)
      · rw [vecMul_transitionMatrix_twoCell_zero_zero]; linarith
      · rw [vecMul_transitionMatrix_twoCell_zero_succ]; linarith [h2 k₂]
    · refine Fin.cases ?_ (fun k₂ ↦ ?_) (y 1)
      · rw [vecMul_transitionMatrix_twoCell_succ_zero]; linarith [h3 k₁]
      · rw [vecMul_transitionMatrix_twoCell_succ_succ]; linarith [h4 k₁ k₂]

/-! ### 2. Closed-Form Stationary Distribution for Homogeneous $N = 2$ -/

/-- Normalizing denominator
$(1 - \alpha) \beta^2 p^* + \alpha \beta p^* + \alpha \beta (\alpha + \beta - \alpha \beta)
+ \alpha^2 (1 - \beta) p^*$
of the single-type two-cell stationary distribution. -/
def singleTypeTwoCellDenom (α pStar β : ℝ) : ℝ :=
  (1 - α) * β ^ 2 * pStar + α * β * pStar +
    α * β * (α + β - α * β) + α ^ 2 * (1 - β) * pStar

/-- Unfolding formula for `singleTypeTwoCellDenom`. -/
theorem singleTypeTwoCellDenom_def (α pStar β : ℝ) :
    singleTypeTwoCellDenom α pStar β =
      (1 - α) * β ^ 2 * pStar + α * β * pStar +
        α * β * (α + β - α * β) + α ^ 2 * (1 - β) * pStar := rfl

/-- The normalizing denominator `singleTypeTwoCellDenom α pStar β` is strictly positive whenever
$\alpha \in [0, 1]$ and $p^*, \beta \in (0, 1]$. -/
theorem singleTypeTwoCellDenom_pos {α pStar β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hp : pStar ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    0 < singleTypeTwoCellDenom α pStar β := by
  have hc : 0 < α + β - α * β := by
    linarith [mul_nonneg hα.1 (sub_nonneg.mpr hβ.2), hβ.1]
  have hw01 : 0 < (1 - α) * β ^ 2 * pStar + α * β * pStar := by
    have hfac : (1 - α) * β ^ 2 * pStar + α * β * pStar = β * pStar * (α + β - α * β) := by ring
    rw [hfac]; exact mul_pos (mul_pos hβ.1 hp.1) hc
  have hw10 : 0 ≤ α * β * (α + β - α * β) := mul_nonneg (mul_nonneg hα.1 hβ.1.le) hc.le
  have hw11 : 0 ≤ α ^ 2 * (1 - β) * pStar :=
    mul_nonneg (mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hβ.2)) hp.1.le
  rw [singleTypeTwoCellDenom_def]; linarith

/-- Explicit closed-form rational stationary distribution of the single-type two-cell process on
`State 2 1` with parameters $\alpha, p^*, \beta$. -/
noncomputable def singleTypeTwoCellDist (α pStar β : ℝ) (x : State 2 1) : ℝ :=
  (if x 0 = 0 then
    if x 1 = 0 then (1 - α) * β ^ 2 * pStar else α * β * pStar
  else
    if x 1 = 0 then α * β * (α + β - α * β) else α ^ 2 * (1 - β) * pStar) /
    singleTypeTwoCellDenom α pStar β

/-- Unfolding formula for `singleTypeTwoCellDist`. -/
theorem singleTypeTwoCellDist_def (α pStar β : ℝ) (x : State 2 1) :
    singleTypeTwoCellDist α pStar β x =
      (if x 0 = 0 then
        if x 1 = 0 then (1 - α) * β ^ 2 * pStar else α * β * pStar
      else
        if x 1 = 0 then α * β * (α + β - α * β) else α ^ 2 * (1 - β) * pStar) /
        singleTypeTwoCellDenom α pStar β := rfl

/-- Evaluation of `singleTypeTwoCellDist` at `![0, 0]`. -/
@[simp, grind =] theorem singleTypeTwoCellDist_zero_zero (α pStar β : ℝ) :
    singleTypeTwoCellDist α pStar β ![0, 0] =
      ((1 - α) * β ^ 2 * pStar) / singleTypeTwoCellDenom α pStar β := rfl

/-- Evaluation of `singleTypeTwoCellDist` at `![0, 1]`. -/
@[simp, grind =] theorem singleTypeTwoCellDist_zero_one (α pStar β : ℝ) :
    singleTypeTwoCellDist α pStar β ![0, 1] =
      (α * β * pStar) / singleTypeTwoCellDenom α pStar β := rfl

/-- Evaluation of `singleTypeTwoCellDist` at `![1, 0]`. -/
@[simp, grind =] theorem singleTypeTwoCellDist_one_zero (α pStar β : ℝ) :
    singleTypeTwoCellDist α pStar β ![1, 0] =
      (α * β * (α + β - α * β)) / singleTypeTwoCellDenom α pStar β := rfl

/-- Evaluation of `singleTypeTwoCellDist` at `![1, 1]`. -/
@[simp, grind =] theorem singleTypeTwoCellDist_one_one (α pStar β : ℝ) :
    singleTypeTwoCellDist α pStar β ![1, 1] =
      (α ^ 2 * (1 - β) * pStar) / singleTypeTwoCellDenom α pStar β := rfl

private theorem sum_state_two_one {M : Type*} [AddCommMonoid M] (f : State 2 1 → M) :
    (∑ x : State 2 1, f x) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [sum_state_two]; simp only [Fin.sum_univ_one]; rfl

/-- `singleTypeTwoCellDist α pStar β` is a probability distribution whenever $\alpha \in [0, 1]$ and
$p^*, \beta \in (0, 1]$. -/
theorem isProbDist_singleTypeTwoCellDist {α pStar β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hp : pStar ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    ProbabilityTheory.IsProbDist (singleTypeTwoCellDist α pStar β) := by
  have hZ := singleTypeTwoCellDenom_pos hα hp hβ
  have hc : 0 ≤ α + β - α * β := by linarith [mul_nonneg hα.1 (sub_nonneg.mpr hβ.2), hβ.1]
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [singleTypeTwoCellDist_def]; refine div_nonneg ?_ hZ.le; split_ifs
    · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (sq_nonneg β)) hp.1.le
    · exact mul_nonneg (mul_nonneg hα.1 hβ.1.le) hp.1.le
    · exact mul_nonneg (mul_nonneg hα.1 hβ.1.le) hc
    · exact mul_nonneg (mul_nonneg (sq_nonneg α) (sub_nonneg.mpr hβ.2)) hp.1.le
  · rw [sum_state_two_one, singleTypeTwoCellDist_zero_zero, singleTypeTwoCellDist_zero_one,
      singleTypeTwoCellDist_one_zero, singleTypeTwoCellDist_one_one,
      ← add_div, ← add_div, ← add_div, ← singleTypeTwoCellDenom_def]
    exact div_self hZ.ne'

private theorem state_two_one_cases (P : State 2 1 → Prop)
    (h00 : P ![0, 0]) (h01 : P ![0, 1]) (h10 : P ![1, 0]) (h11 : P ![1, 1])
    (x : State 2 1) : P x := by
  rw [state_two_eq_vec x]
  generalize x 0 = u₀, x 1 = u₁
  fin_cases u₀ <;> fin_cases u₁
  exacts [h00, h01, h10, h11]

/-- `singleTypeTwoCellDist α pStar β` satisfies $\pi Q = \pi$ for `singleTypeMatrix 2 α pStar β`
for all real parameters $\alpha, p^*, \beta$. -/
theorem singleTypeTwoCellDist_vecMul (α pStar β : ℝ) :
    singleTypeTwoCellDist α pStar β ᵥ* singleTypeMatrix 2 α pStar β =
      singleTypeTwoCellDist α pStar β := by
  rw [singleTypeMatrix_def, vecMul_transitionMatrix_twoCell_iff]
  simp only [Fin.sum_univ_one]
  refine ⟨?_, fun k ↦ ?_, fun k₁ ↦ ?_, fun k₁ k₂ ↦ ?_⟩
  · change α * singleTypeTwoCellDist α pStar β ![0, 0] =
      (1 - α) * (β * singleTypeTwoCellDist α pStar β ![0, 1])
    simp only [singleTypeTwoCellDist_zero_zero, singleTypeTwoCellDist_zero_one]; ring
  · fin_cases k
    change (1 - (1 - α) * (1 - β)) * singleTypeTwoCellDist α pStar β ![0, 1] =
      pStar * singleTypeTwoCellDist α pStar β ![1, 0]
    simp only [singleTypeTwoCellDist_zero_one, singleTypeTwoCellDist_one_zero]; ring
  · fin_cases k₁
    change pStar * singleTypeTwoCellDist α pStar β ![1, 0] =
      α * 1 * singleTypeTwoCellDist α pStar β ![0, 0] +
        α * 1 * (β * singleTypeTwoCellDist α pStar β ![0, 1]) +
        β * singleTypeTwoCellDist α pStar β ![1, 1]
    simp only [singleTypeTwoCellDist_zero_zero, singleTypeTwoCellDist_zero_one,
      singleTypeTwoCellDist_one_zero, singleTypeTwoCellDist_one_one]; ring
  · fin_cases k₁; fin_cases k₂
    change β * singleTypeTwoCellDist α pStar β ![1, 1] =
      α * 1 * (1 - β) * singleTypeTwoCellDist α pStar β ![0, 1]
    simp only [singleTypeTwoCellDist_zero_one, singleTypeTwoCellDist_one_one]; ring

/-- For $\alpha \in [0, 1]$ and $p^*, \beta \in (0, 1]$, `singleTypeTwoCellDist α pStar β` is the
unique stationary probability distribution of `singleTypeMatrix 2 α pStar β`. -/
theorem existsUnique_stationary_singleTypeMatrix_twoCell {α pStar β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hp : pStar ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    ∃! π : State 2 1 → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* singleTypeMatrix 2 α pStar β = π := by
  refine ⟨singleTypeTwoCellDist α pStar β,
    ⟨isProbDist_singleTypeTwoCellDist hα hp hβ, singleTypeTwoCellDist_vecMul α pStar β⟩, ?_⟩
  rintro π ⟨hπ, hstat⟩
  have hZ := singleTypeTwoCellDenom_pos hα hp hβ
  rw [singleTypeMatrix_def, vecMul_transitionMatrix_twoCell_iff] at hstat
  rcases hstat with ⟨hb1, hb2, _, hb4⟩
  simp only [Fin.sum_univ_one] at hb1
  have eq1 : α * π ![0, 0] = (1 - α) * β * π ![0, 1] := by
    change α * π ![0, 0] = (1 - α) * (β * π ![0, 1]) at hb1; linarith
  have eq2 : (1 - (1 - α) * (1 - β)) * π ![0, 1] = pStar * π ![1, 0] := hb2 0
  have eq4 : β * π ![1, 1] = α * (1 - β) * π ![0, 1] := by
    have h40 := hb4 0 0
    change β * π ![1, 1] = α * 1 * (1 - β) * π ![0, 1] at h40; linarith
  have hsum : π ![0, 0] + π ![0, 1] + π ![1, 0] + π ![1, 1] = 1 := by
    have hs := hπ.sum_eq_one; rwa [sum_state_two_one] at hs
  let Z := singleTypeTwoCellDenom α pStar β
  have hZ01 : Z * π ![0, 1] = α * β * pStar := by
    have hid : Z * π ![0, 1] - α * β * pStar * (π ![0, 0] + π ![0, 1] + π ![1, 0] + π ![1, 1]) =
        -(β * pStar) * (α * π ![0, 0] - (1 - α) * β * π ![0, 1]) +
          α * β * ((1 - (1 - α) * (1 - β)) * π ![0, 1] - pStar * π ![1, 0]) -
          α * pStar * (β * π ![1, 1] - α * (1 - β) * π ![0, 1]) := by
      simp only [Z, singleTypeTwoCellDenom_def]; ring
    rw [hsum, sub_eq_zero.mpr eq1, sub_eq_zero.mpr eq2, sub_eq_zero.mpr eq4] at hid
    linarith
  have hZ10 : Z * π ![1, 0] = α * β * (α + β - α * β) :=
    mul_left_cancel₀ hp.1.ne' <| by
      calc pStar * (Z * π ![1, 0]) = Z * (pStar * π ![1, 0]) := by ring
        _ = (1 - (1 - α) * (1 - β)) * (Z * π ![0, 1]) := by rw [← eq2]; ring
        _ = pStar * (α * β * (α + β - α * β)) := by rw [hZ01]; ring
  have hZ11 : Z * π ![1, 1] = α ^ 2 * (1 - β) * pStar :=
    mul_left_cancel₀ hβ.1.ne' <| by
      calc β * (Z * π ![1, 1]) = Z * (β * π ![1, 1]) := by ring
        _ = α * (1 - β) * (Z * π ![0, 1]) := by rw [eq4]; ring
        _ = β * (α ^ 2 * (1 - β) * pStar) := by rw [hZ01]; ring
  have hZ00 : Z * π ![0, 0] = (1 - α) * β ^ 2 * pStar := by
    have hZsum : Z * (π ![0, 0] + π ![0, 1] + π ![1, 0] + π ![1, 1]) = Z := by rw [hsum, mul_one]
    have hZdef : Z = (1 - α) * β ^ 2 * pStar + α * β * pStar +
        α * β * (α + β - α * β) + α ^ 2 * (1 - β) * pStar := rfl
    linarith
  ext x
  refine state_two_one_cases (fun y ↦ π y = singleTypeTwoCellDist α pStar β y) ?_ ?_ ?_ ?_ x
  · exact (eq_div_iff hZ.ne').mpr (by simpa [mul_comm] using hZ00)
  · exact (eq_div_iff hZ.ne').mpr (by simpa [mul_comm] using hZ01)
  · exact (eq_div_iff hZ.ne').mpr (by simpa [mul_comm] using hZ10)
  · exact (eq_div_iff hZ.ne').mpr (by simpa [mul_comm] using hZ11)

/-- At $N = 2$ with constant exit rate `fun _ ↦ β`, the auxiliary stationary distribution
`auxStationaryDist 2 α a p (fun _ ↦ β)` equals `singleTypeTwoCellDist α (harmonicRate a p) β`. -/
theorem auxStationaryDist_twoCell_const_exit_eq {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    auxStationaryDist 2 α a p (fun _ ↦ β) = singleTypeTwoCellDist α (harmonicRate a p) β := by
  have hpStar := harmonicRate_mem_Ioc ha hp
  have huniq := existsUnique_stationary_singleTypeMatrix_twoCell hα hpStar hβ
  rw [auxStationaryDist_def, harmonicRate_const ha.sum_eq_one β]
  exact (eq_stationaryDist_of_stationary huniq (isProbDist_singleTypeTwoCellDist hα hpStar hβ)
    (singleTypeTwoCellDist_vecMul α (harmonicRate a p) β)).symm

/-- Five-equation stationary balance and normalization system satisfied by the auxiliary
single-type stationary distribution `auxStationaryDist 2 α a p (fun _ ↦ β)` at $N = 2$. -/
theorem auxStationaryDist_twoCell_equations {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    let PStar := auxStationaryDist 2 α a p (fun _ ↦ β)
    α * PStar ![0, 0] = (1 - α) * β * PStar ![0, 1] ∧
      (1 - (1 - α) * (1 - β)) * PStar ![0, 1] = harmonicRate a p * PStar ![1, 0] ∧
      harmonicRate a p * PStar ![1, 0] =
        α * PStar ![0, 0] + α * β * PStar ![0, 1] + β * PStar ![1, 1] ∧
      β * PStar ![1, 1] = α * (1 - β) * PStar ![0, 1] ∧
      PStar ![0, 0] + PStar ![0, 1] + PStar ![1, 0] + PStar ![1, 1] = 1 := by
  dsimp only; rw [auxStationaryDist_twoCell_const_exit_eq hα ha hp hβ]
  have hpStar := harmonicRate_mem_Ioc ha hp
  have hprob := isProbDist_singleTypeTwoCellDist hα hpStar hβ
  have hvec := singleTypeTwoCellDist_vecMul α (harmonicRate a p) β
  rw [singleTypeMatrix_def, vecMul_transitionMatrix_twoCell_iff] at hvec
  rcases hvec with ⟨h1, h2, h3, h4⟩; simp only [Fin.sum_univ_one] at h1 h3
  refine ⟨?_, h2 0, ?_, ?_, ?_⟩
  · change α * singleTypeTwoCellDist α (harmonicRate a p) β ![0, 0] =
      (1 - α) * (β * singleTypeTwoCellDist α (harmonicRate a p) β ![0, 1]) at h1; linarith
  · have h30 := h3 0
    change harmonicRate a p * singleTypeTwoCellDist α (harmonicRate a p) β ![1, 0] =
      α * 1 * singleTypeTwoCellDist α (harmonicRate a p) β ![0, 0] +
        α * 1 * (β * singleTypeTwoCellDist α (harmonicRate a p) β ![0, 1]) +
        β * singleTypeTwoCellDist α (harmonicRate a p) β ![1, 1] at h30; linarith
  · have h40 := h4 0 0
    change β * singleTypeTwoCellDist α (harmonicRate a p) β ![1, 1] =
      α * 1 * (1 - β) * singleTypeTwoCellDist α (harmonicRate a p) β ![0, 1] at h40; linarith
  · have hs := hprob.sum_eq_one; rwa [sum_state_two_one] at hs

/-! ### 3. General-$K$ Exact Reduction at $N = 2$ with Constant Exit Rate -/

/-- Lifted two-cell distribution on `State 2 K` constructed from arrival weights $a$, hop rates
$p$, and a single-type distribution `PStar : State 2 1 → ℝ`. -/
noncomputable def twoCellLiftedDist {K : ℕ} (a p : Fin K → ℝ) (PStar : State 2 1 → ℝ)
    (x : State 2 K) : ℝ :=
  Fin.cases (Fin.cases (PStar ![0, 0]) (fun k₂ ↦ a k₂ * PStar ![0, 1]) (x 1))
    (fun k₁ ↦ Fin.cases ((a k₁ * harmonicRate a p / p k₁) * PStar ![1, 0])
      (fun k₂ ↦ a k₁ * a k₂ * PStar ![1, 1]) (x 1)) (x 0)

/-- Unfolding formula for `twoCellLiftedDist`. -/
theorem twoCellLiftedDist_def {K : ℕ} (a p : Fin K → ℝ) (PStar : State 2 1 → ℝ) (x : State 2 K) :
    twoCellLiftedDist a p PStar x =
      Fin.cases (Fin.cases (PStar ![0, 0]) (fun k₂ ↦ a k₂ * PStar ![0, 1]) (x 1))
        (fun k₁ ↦ Fin.cases ((a k₁ * harmonicRate a p / p k₁) * PStar ![1, 0])
          (fun k₂ ↦ a k₁ * a k₂ * PStar ![1, 1]) (x 1)) (x 0) := rfl

/-- Evaluation of `twoCellLiftedDist` at `![0, 0]`. -/
@[simp, grind =] theorem twoCellLiftedDist_zero_zero {K : ℕ} (a p : Fin K → ℝ)
    (PStar : State 2 1 → ℝ) : twoCellLiftedDist a p PStar ![0, 0] = PStar ![0, 0] := rfl

/-- Evaluation of `twoCellLiftedDist` at `![0, k.succ]`. -/
@[simp, grind =] theorem twoCellLiftedDist_zero_succ {K : ℕ} (a p : Fin K → ℝ)
    (PStar : State 2 1 → ℝ) (k : Fin K) :
    twoCellLiftedDist a p PStar ![0, k.succ] = a k * PStar ![0, 1] := by simp [twoCellLiftedDist]

/-- Evaluation of `twoCellLiftedDist` at `![k.succ, 0]`. -/
@[simp, grind =] theorem twoCellLiftedDist_succ_zero {K : ℕ} (a p : Fin K → ℝ)
    (PStar : State 2 1 → ℝ) (k : Fin K) :
    twoCellLiftedDist a p PStar ![k.succ, 0] =
      (a k * harmonicRate a p / p k) * PStar ![1, 0] := by simp [twoCellLiftedDist]

/-- Evaluation of `twoCellLiftedDist` at `![k₁.succ, k₂.succ]`. -/
@[simp, grind =] theorem twoCellLiftedDist_succ_succ {K : ℕ} (a p : Fin K → ℝ)
    (PStar : State 2 1 → ℝ) (k₁ k₂ : Fin K) :
    twoCellLiftedDist a p PStar ![k₁.succ, k₂.succ] = a k₁ * a k₂ * PStar ![1, 1] := by
  simp [twoCellLiftedDist]

private theorem coarseGrain_two_vec {K : ℕ} (u₀ u₁ : Fin (K + 1)) :
    coarseGrain (![u₀, u₁] : State 2 K) = ![eta u₀, eta u₁] := by ext i; fin_cases i <;> rfl

private theorem sum_coarseGrainSet_two_zero_zero {K : ℕ} (f : State 2 K → ℝ) :
    (∑ x ∈ coarseGrainSet (K := K) ![0, 0], f x) = f ![0, 0] := by
  rw [coarseGrainSet_def, Finset.sum_filter, sum_state_two]; simp [coarseGrain_two_vec]

private theorem sum_coarseGrainSet_two_zero_one {K : ℕ} (f : State 2 K → ℝ) :
    (∑ x ∈ coarseGrainSet (K := K) ![0, 1], f x) = ∑ k₂ : Fin K, f ![0, k₂.succ] := by
  rw [coarseGrainSet_def, Finset.sum_filter, sum_state_two]; simp [coarseGrain_two_vec]

private theorem sum_coarseGrainSet_two_one_zero {K : ℕ} (f : State 2 K → ℝ) :
    (∑ x ∈ coarseGrainSet (K := K) ![1, 0], f x) = ∑ k₁ : Fin K, f ![k₁.succ, 0] := by
  rw [coarseGrainSet_def, Finset.sum_filter, sum_state_two]; simp [coarseGrain_two_vec]

private theorem sum_coarseGrainSet_two_one_one {K : ℕ} (f : State 2 K → ℝ) :
    (∑ x ∈ coarseGrainSet (K := K) ![1, 1], f x) =
      ∑ k₁ : Fin K, ∑ k₂ : Fin K, f ![k₁.succ, k₂.succ] := by
  rw [coarseGrainSet_def, Finset.sum_filter, sum_state_two]; simp [coarseGrain_two_vec]

/-- Summing `twoCellLiftedDist a p PStar` over any coarse-grained fiber `coarseGrainSet xStar`
recovers `PStar xStar` whenever $a$ is a probability distribution and all $p_k > 0$. -/
theorem sum_coarseGrainSet_twoCellLiftedDist {K : ℕ} {a p : Fin K → ℝ}
    (ha : ProbabilityTheory.IsProbDist a) (hp : ∀ k, 0 < p k)
    (PStar : State 2 1 → ℝ) (xStar : State 2 1) :
    (∑ x ∈ coarseGrainSet (K := K) xStar, twoCellLiftedDist a p PStar x) = PStar xStar := by
  refine state_two_one_cases
    (fun y ↦ (∑ x ∈ coarseGrainSet (K := K) y, twoCellLiftedDist a p PStar x) = PStar y)
    ?_ ?_ ?_ ?_ xStar
  · rw [sum_coarseGrainSet_two_zero_zero, twoCellLiftedDist_zero_zero]
  · rw [sum_coarseGrainSet_two_zero_one]; simp_rw [twoCellLiftedDist_zero_succ]
    rw [← Finset.sum_mul, ha.sum_eq_one, one_mul]
  · rw [sum_coarseGrainSet_two_one_zero]; simp_rw [twoCellLiftedDist_succ_zero]
    rw [← Finset.sum_mul, sum_mul_harmonicRate_div_eq_one ha hp, one_mul]
  · rw [sum_coarseGrainSet_two_one_one]; simp_rw [twoCellLiftedDist_succ_succ]
    calc (∑ k₁ : Fin K, ∑ k₂ : Fin K, a k₁ * a k₂ * PStar ![1, 1]) =
          ∑ k₁ : Fin K, a k₁ * ((∑ k₂ : Fin K, a k₂) * PStar ![1, 1]) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = PStar ![1, 1] := by rw [ha.sum_eq_one, one_mul, ← Finset.sum_mul, ha.sum_eq_one, one_mul]

private theorem isProbDist_twoCellLiftedDist {K : ℕ} {a p : Fin K → ℝ}
    (ha : ProbabilityTheory.IsProbDist a) (hp : ∀ k, 0 < p k)
    {PStar : State 2 1 → ℝ} (hP : ProbabilityTheory.IsProbDist PStar) :
    ProbabilityTheory.IsProbDist (twoCellLiftedDist a p PStar) := by
  have hpStar := harmonicRate_pos ha hp
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [state_two_eq_vec x]; refine Fin.cases ?_ (fun k₁ ↦ ?_) (x 0)
    · refine Fin.cases ?_ (fun k₂ ↦ ?_) (x 1)
      · rw [twoCellLiftedDist_zero_zero]; exact hP.nonneg ![0, 0]
      · rw [twoCellLiftedDist_zero_succ]; exact mul_nonneg (ha.nonneg k₂) (hP.nonneg ![0, 1])
    · refine Fin.cases ?_ (fun k₂ ↦ ?_) (x 1)
      · rw [twoCellLiftedDist_succ_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg (ha.nonneg k₁) hpStar.le) (hp k₁).le)
          (hP.nonneg ![1, 0])
      · rw [twoCellLiftedDist_succ_succ]
        exact mul_nonneg (mul_nonneg (ha.nonneg k₁) (ha.nonneg k₂)) (hP.nonneg ![1, 1])
  · rw [← sum_coarseGrainSet_eq_sum]
    simp_rw [sum_coarseGrainSet_twoCellLiftedDist ha hp PStar]; exact hP.sum_eq_one

private theorem sum_beta_mul_weight {K : ℕ} {a : Fin K → ℝ} (ha : ∑ k, a k = 1) (β c : ℝ) :
    (∑ k : Fin K, β * (a k * c)) = β * c := by
  calc (∑ k : Fin K, β * (a k * c)) = (∑ k : Fin K, a k) * (β * c) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = β * c := by rw [ha, one_mul]

private theorem twoCellLiftedDist_vecMul_const_exit {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    twoCellLiftedDist a p (auxStationaryDist 2 α a p (fun _ ↦ β)) ᵥ*
      transitionMatrix 2 α a p (fun _ ↦ β) =
        twoCellLiftedDist a p (auxStationaryDist 2 α a p (fun _ ↦ β)) := by
  obtain ⟨e12, e13, e14, e15, _⟩ := auxStationaryDist_twoCell_equations hα ha hp hβ
  let PStar := auxStationaryDist 2 α a p (fun _ ↦ β)
  rw [vecMul_transitionMatrix_twoCell_iff]
  refine ⟨?_, fun k ↦ ?_, fun k₁ ↦ ?_, fun k₁ k₂ ↦ ?_⟩
  · simp only [twoCellLiftedDist_zero_zero, twoCellLiftedDist_zero_succ,
      sum_beta_mul_weight ha.sum_eq_one]; linarith [e12]
  · simp only [twoCellLiftedDist_zero_succ, twoCellLiftedDist_succ_zero]
    have hp_ne : p k ≠ 0 := (hp k).1.ne'
    calc (1 - (1 - α) * (1 - β)) * (a k * PStar ![0, 1]) =
          a k * (harmonicRate a p * PStar ![1, 0]) := by rw [← e13]; ring
      _ = p k * (a k * harmonicRate a p / p k * PStar ![1, 0]) := by field_simp [hp_ne]
  · simp only [twoCellLiftedDist_zero_zero, twoCellLiftedDist_zero_succ,
      twoCellLiftedDist_succ_zero, twoCellLiftedDist_succ_succ,
      sum_beta_mul_weight ha.sum_eq_one]
    have hp_ne : p k₁ ≠ 0 := (hp k₁).1.ne'
    have hs11 : (∑ k₂ : Fin K, β * (a k₁ * a k₂ * PStar ![1, 1])) = a k₁ * (β * PStar ![1, 1]) := by
      have heq : (fun k₂ ↦ β * (a k₁ * a k₂ * PStar ![1, 1])) =
          fun k₂ ↦ β * (a k₂ * (a k₁ * PStar ![1, 1])) := funext fun _ ↦ by ring
      rw [heq, sum_beta_mul_weight ha.sum_eq_one]; ring
    rw [hs11]
    calc p k₁ * (a k₁ * harmonicRate a p / p k₁ * PStar ![1, 0]) =
          a k₁ * (harmonicRate a p * PStar ![1, 0]) := by field_simp [hp_ne]
      _ = α * a k₁ * PStar ![0, 0] + α * a k₁ * (β * PStar ![0, 1]) +
            a k₁ * (β * PStar ![1, 1]) := by rw [e14]; ring
  · simp only [twoCellLiftedDist_zero_succ, twoCellLiftedDist_succ_succ]
    calc β * (a k₁ * a k₂ * PStar ![1, 1]) = a k₁ * a k₂ * (β * PStar ![1, 1]) := by ring
      _ = α * a k₁ * (1 - β) * (a k₂ * PStar ![0, 1]) := by rw [e15]; ring

/-- At $N = 2$ with constant exit rate `fun _ ↦ β`, `transitionMatrix 2 α a p (fun _ ↦ β)` admits a
unique stationary probability distribution for any number of particle types $K$, and
`stationaryDist 2 α a p (fun _ ↦ β)` equals the lifted distribution
`twoCellLiftedDist a p (auxStationaryDist 2 α a p (fun _ ↦ β))`. -/
theorem existsUnique_stationary_twoCell_const_exit {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    (∃! π : State 2 K → ℝ,
      ProbabilityTheory.IsProbDist π ∧
        π ᵥ* transitionMatrix 2 α a p (fun _ ↦ β) = π) ∧
    stationaryDist 2 α a p (fun _ ↦ β) =
      twoCellLiftedDist a p (auxStationaryDist 2 α a p (fun _ ↦ β)) := by
  have hpStar := harmonicRate_mem_Ioc ha hp
  have hPStarProb : ProbabilityTheory.IsProbDist (auxStationaryDist 2 α a p (fun _ ↦ β)) := by
    rw [auxStationaryDist_twoCell_const_exit_eq hα ha hp hβ]
    exact isProbDist_singleTypeTwoCellDist hα hpStar hβ
  let π₀ := twoCellLiftedDist a p (auxStationaryDist 2 α a p (fun _ ↦ β))
  have hπ₀_prob : ProbabilityTheory.IsProbDist π₀ :=
    isProbDist_twoCellLiftedDist ha (fun k ↦ (hp k).1) hPStarProb
  have hπ₀_stat : π₀ ᵥ* transitionMatrix 2 α a p (fun _ ↦ β) = π₀ :=
    twoCellLiftedDist_vecMul_const_exit hα ha hp hβ
  have huniq : ∃! π : State 2 K → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* transitionMatrix 2 α a p (fun _ ↦ β) = π := by
    refine ⟨π₀, ⟨hπ₀_prob, hπ₀_stat⟩, ?_⟩
    rintro π ⟨hπ, hstat⟩
    rw [vecMul_transitionMatrix_twoCell_iff] at hstat
    rcases hstat with ⟨hb1, hb2, hb3, hb4⟩
    let s01 : ℝ := ∑ k₂ : Fin K, π ![0, k₂.succ]
    let c : ℝ := 1 - (1 - α) * (1 - β)
    have hc_pos : 0 < c := by
      have h2 : c = α * (1 - β) + β := by simp only [c]; ring
      linarith [mul_nonneg hα.1 (sub_nonneg.mpr hβ.2), hβ.1]
    have hbs01 : (∑ k₂ : Fin K, β * π ![0, k₂.succ]) = β * s01 := by simp only [s01, Finset.mul_sum]
    rw [hbs01] at hb1
    have hsum_b4 : ∀ k₁ : Fin K,
        (∑ k₂ : Fin K, β * π ![k₁.succ, k₂.succ]) = α * a k₁ * (1 - β) * s01 := fun k₁ ↦ by
      simp_rw [hb4 k₁]; simp only [s01, Finset.mul_sum]
    have hpk0 : ∀ k₁ : Fin K, p k₁ * π ![k₁.succ, 0] = a k₁ * c * s01 := fun k₁ ↦ by
      have h3k := hb3 k₁; rw [hbs01, hsum_b4 k₁] at h3k
      calc p k₁ * π ![k₁.succ, 0] =
            a k₁ * (α * π ![0, 0]) + α * a k₁ * (β * s01) + α * a k₁ * (1 - β) * s01 := by linarith
        _ = a k₁ * c * s01 := by rw [hb1]; simp only [c]; ring
    have h0k : ∀ k : Fin K, π ![0, k.succ] = a k * s01 := fun k ↦
      mul_left_cancel₀ hc_pos.ne' (by rw [hb2 k, hpk0 k]; ring)
    let πStar : State 2 1 → ℝ := fun xStar ↦ ∑ x ∈ coarseGrainSet (K := K) xStar, π x
    have hπStar_00 : πStar ![0, 0] = π ![0, 0] := sum_coarseGrainSet_two_zero_zero π
    have hπStar_01 : πStar ![0, 1] = s01 := sum_coarseGrainSet_two_zero_one π
    have hπStar_10 : πStar ![1, 0] = ∑ k₁ : Fin K, π ![k₁.succ, 0] :=
      sum_coarseGrainSet_two_one_zero π
    have hπStar_11 : πStar ![1, 1] = ∑ k₁ : Fin K, ∑ k₂ : Fin K, π ![k₁.succ, k₂.succ] :=
      sum_coarseGrainSet_two_one_one π
    have hk0_div : ∀ k : Fin K, π ![k.succ, 0] = (a k / p k) * (c * s01) := fun k ↦ by
      have h : π ![k.succ, 0] = a k * c * s01 / p k :=
        (eq_div_iff (hp k).1.ne').mpr (by linarith [hpk0 k])
      rw [h]; ring
    have hpStar_10 : harmonicRate a p * πStar ![1, 0] = c * s01 := by
      have hsum_ap_ne : (∑ k : Fin K, a k / p k) ≠ 0 := fun hzero ↦ by
        have hpos := harmonicRate_pos ha (fun k ↦ (hp k).1)
        rw [harmonicRate_def, hzero, inv_zero] at hpos; exact lt_irrefl 0 hpos
      calc harmonicRate a p * πStar ![1, 0] =
            harmonicRate a p * ∑ k : Fin K, (a k / p k) * (c * s01) := by
            rw [hπStar_10]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ hk0_div k
        _ = (harmonicRate a p * ∑ k : Fin K, a k / p k) * (c * s01) := by
            rw [← Finset.sum_mul, mul_assoc]
        _ = c * s01 := by rw [harmonicRate_def, inv_mul_cancel₀ hsum_ap_ne, one_mul]
    have hk0_lift : ∀ k : Fin K,
        π ![k.succ, 0] = (a k * harmonicRate a p / p k) * πStar ![1, 0] := fun k ↦ by
      rw [hk0_div k, ← hpStar_10]; ring
    have hβ_11 : β * πStar ![1, 1] = α * (1 - β) * s01 := by
      rw [hπStar_11, Finset.mul_sum]
      calc (∑ k₁ : Fin K, β * ∑ k₂ : Fin K, π ![k₁.succ, k₂.succ]) =
            ∑ k₁ : Fin K, α * a k₁ * (1 - β) * s01 :=
            Finset.sum_congr rfl fun k₁ _ ↦ by rw [Finset.mul_sum, hsum_b4 k₁]
        _ = (∑ k₁ : Fin K, a k₁) * (α * (1 - β) * s01) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = α * (1 - β) * s01 := by rw [ha.sum_eq_one, one_mul]
    have hkk_lift : ∀ k₁ k₂ : Fin K,
        π ![k₁.succ, k₂.succ] = a k₁ * a k₂ * πStar ![1, 1] := fun k₁ k₂ ↦
      mul_left_cancel₀ hβ.1.ne' <| by
        calc β * π ![k₁.succ, k₂.succ] = α * a k₁ * (1 - β) * (a k₂ * s01) := by
              rw [hb4 k₁ k₂, h0k k₂]
          _ = a k₁ * a k₂ * (β * πStar ![1, 1]) := by rw [hβ_11]; ring
          _ = β * (a k₁ * a k₂ * πStar ![1, 1]) := by ring
    have hπ_eq_lift : π = twoCellLiftedDist a p πStar := by
      ext x; rw [state_two_eq_vec x]; refine Fin.cases ?_ (fun k₁ ↦ ?_) (x 0)
      · refine Fin.cases ?_ (fun k₂ ↦ ?_) (x 1)
        · rw [twoCellLiftedDist_zero_zero, hπStar_00]
        · rw [twoCellLiftedDist_zero_succ, hπStar_01, h0k k₂]
      · refine Fin.cases ?_ (fun k₂ ↦ ?_) (x 1)
        · rw [twoCellLiftedDist_succ_zero, hk0_lift k₁]
        · rw [twoCellLiftedDist_succ_succ, hkk_lift k₁ k₂]
    have hπStar_prob : ProbabilityTheory.IsProbDist πStar := by
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun _ ↦ Finset.sum_nonneg fun x _ ↦ hπ.nonneg x, ?_⟩
      dsimp only [πStar]; rw [sum_coarseGrainSet_eq_sum]; exact hπ.sum_eq_one
    have hπStar_stat : πStar ᵥ* singleTypeMatrix 2 α (harmonicRate a p) β = πStar := by
      rw [singleTypeMatrix_def, vecMul_transitionMatrix_twoCell_iff]
      simp only [Fin.sum_univ_one]
      refine ⟨?_, fun k ↦ ?_, fun k₁ ↦ ?_, fun k₁ k₂ ↦ ?_⟩
      · change α * πStar ![0, 0] = (1 - α) * (β * πStar ![0, 1])
        rw [hπStar_00, hπStar_01, hb1]
      · fin_cases k; change c * πStar ![0, 1] = harmonicRate a p * πStar ![1, 0]
        rw [hπStar_01, hpStar_10]
      · fin_cases k₁
        change harmonicRate a p * πStar ![1, 0] =
          α * 1 * πStar ![0, 0] + α * 1 * (β * πStar ![0, 1]) + β * πStar ![1, 1]
        rw [hpStar_10, hπStar_00, hπStar_01, hβ_11]
        have : α * 1 * π ![0, 0] = (1 - α) * (β * s01) := by linarith [hb1]
        simp only [c]; linarith
      · fin_cases k₁; fin_cases k₂
        change β * πStar ![1, 1] = α * 1 * (1 - β) * πStar ![0, 1]
        rw [hπStar_01, hβ_11]; ring
    have hπStar_eq : πStar = auxStationaryDist 2 α a p (fun _ ↦ β) := by
      rw [auxStationaryDist_twoCell_const_exit_eq hα ha hp hβ]
      exact (existsUnique_stationary_singleTypeMatrix_twoCell hα hpStar hβ).unique
        ⟨hπStar_prob, hπStar_stat⟩
        ⟨isProbDist_singleTypeTwoCellDist hα hpStar hβ,
          singleTypeTwoCellDist_vecMul α (harmonicRate a p) β⟩
    rw [hπ_eq_lift, hπStar_eq]
  exact ⟨huniq, (eq_stationaryDist_of_stationary huniq hπ₀_prob hπ₀_stat).symm⟩

/-- Pointwise evaluation of `stationaryDist 2 α a p (fun _ ↦ β)` in terms of the auxiliary
single-type stationary distribution `auxStationaryDist 2 α a p (fun _ ↦ β)` for general $K$. -/
theorem stationaryDist_twoCell_const_exit_apply {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    let P := stationaryDist 2 α a p (fun _ ↦ β)
    let PStar := auxStationaryDist 2 α a p (fun _ ↦ β)
    P ![0, 0] = PStar ![0, 0] ∧
      (∀ k : Fin K, P ![0, k.succ] = a k * PStar ![0, 1]) ∧
      (∀ k : Fin K, P ![k.succ, 0] = (a k * harmonicRate a p / p k) * PStar ![1, 0]) ∧
      (∀ k₁ k₂ : Fin K, P ![k₁.succ, k₂.succ] = a k₁ * a k₂ * PStar ![1, 1]) := by
  dsimp only; rw [(existsUnique_stationary_twoCell_const_exit hα ha hp hβ).2]
  exact ⟨rfl, fun k ↦ twoCellLiftedDist_zero_succ a p _ k,
    fun k ↦ twoCellLiftedDist_succ_zero a p _ k,
    fun k₁ k₂ ↦ twoCellLiftedDist_succ_succ a p _ k₁ k₂⟩

/-- General-$K$ coarse-grained fiber aggregation at $N = 2$ with constant exit rate: for every
binary occupancy profile `xStar : State 2 1`, the stationary probabilities of $S$ in
`coarseGrainSet xStar` sum to `auxStationaryDist 2 α a p (fun _ ↦ β) xStar`. -/
theorem sum_coarseGrainSet_twoCell_const_exit {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (xStar : State 2 1) :
    (∑ x ∈ coarseGrainSet (K := K) xStar, stationaryDist 2 α a p (fun _ ↦ β) x) =
      auxStationaryDist 2 α a p (fun _ ↦ β) xStar := by
  rw [(existsUnique_stationary_twoCell_const_exit hα ha hp hβ).2]
  exact sum_coarseGrainSet_twoCellLiftedDist ha (fun k ↦ (hp k).1) _ xStar

/-- General-$K$ stationary cell density invariance at $N = 2$ with constant exit rate: every cell
$i \in \{0, 1\}$ has identical stationary particle density in $S$ and in $S^*$. -/
theorem cellDensity_twoCell_const_exit {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (i : Fin 2) :
    cellDensity 2 α a p (fun _ ↦ β) i = auxCellDensity 2 α a p (fun _ ↦ β) i :=
  cellDensity_eq_auxCellDensity_of_sum_coarseGrainSet
    (sum_coarseGrainSet_twoCell_const_exit hα ha hp hβ) i

/-- General-$K$ entry flow equality at $N = 2$ with constant exit rate: `entryFlowRate` of $S$
equals `auxFlowRate` of $S^*$. -/
theorem entryFlowRate_twoCell_const_exit {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    entryFlowRate 2 α a p (fun _ ↦ β) = auxFlowRate 2 α a p (fun _ ↦ β) := by
  have huniq := (existsUnique_stationary_twoCell_const_exit hα ha hp hβ).1
  have huniq_aux : ∃! π : State 2 1 → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* auxTransitionMatrix 2 α a p (fun _ ↦ β) = π := by
    rw [auxTransitionMatrix_def, harmonicRate_const ha.sum_eq_one β]
    exact existsUnique_stationary_singleTypeMatrix_twoCell hα (harmonicRate_mem_Ioc ha hp) hβ
  rw [entryFlowRate_eq_alpha_mul_one_sub_cellDensity (by omega) huniq,
    auxFlowRate_eq_alpha_mul_one_sub_auxCellDensity (by omega) huniq_aux,
    cellDensity_twoCell_const_exit hα ha hp hβ ⟨0, by omega⟩]

/-- General-$K$ internal section flow equality at $N = 2$ with constant exit rate:
`sectionFlowRate` across bond `b` equals `auxFlowRate`. -/
theorem sectionFlowRate_twoCell_const_exit {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (b : Fin (2 - 1)) :
    sectionFlowRate 2 α a p (fun _ ↦ β) b = auxFlowRate 2 α a p (fun _ ↦ β) :=
  (sectionFlowRate_eq_entryFlowRate ha
    (existsUnique_stationary_twoCell_const_exit hα ha hp hβ).1 b).trans
    (entryFlowRate_twoCell_const_exit hα ha hp hβ)

/-- General-$K$ exit flow equality at $N = 2$ with constant exit rate: `exitFlowRate` of $S$ equals
`auxFlowRate` of $S^*$. -/
theorem exitFlowRate_twoCell_const_exit {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    exitFlowRate 2 α a p (fun _ ↦ β) = auxFlowRate 2 α a p (fun _ ↦ β) :=
  (exitFlowRate_eq_entryFlowRate ha
    (existsUnique_stationary_twoCell_const_exit hα ha hp hβ).1).trans
    (entryFlowRate_twoCell_const_exit hα ha hp hβ)

/-! ### 4. Two-Type ($K = 2$) Exact Stationary System, Reduction Theorems, and Witnesses -/

/-- Complete ten-equation stationary balance and normalization system for the two-cell, two-type
exclusion process ($N = 2, K = 2$) with constant exit probability $\beta$. -/
theorem stationaryDist_twoCell_equations_fin2 {α : ℝ} {a p : Fin 2 → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    let P := stationaryDist 2 α a p (fun _ ↦ β)
    (α * P ![0, 0] = (1 - α) * β * P ![0, 1] + (1 - α) * β * P ![0, 2]) ∧
      ((1 - (1 - α) * (1 - β)) * P ![0, 1] = p 0 * P ![1, 0]) ∧
      ((1 - (1 - α) * (1 - β)) * P ![0, 2] = p 1 * P ![2, 0]) ∧
      (p 0 * P ![1, 0] =
        α * a 0 * P ![0, 0] + α * a 0 * β * P ![0, 1] + α * a 0 * β * P ![0, 2] +
          β * P ![1, 1] + β * P ![1, 2]) ∧
      (β * P ![1, 1] = α * a 0 * (1 - β) * P ![0, 1]) ∧
      (β * P ![1, 2] = α * a 0 * (1 - β) * P ![0, 2]) ∧
      (p 1 * P ![2, 0] =
        α * a 1 * P ![0, 0] + α * a 1 * β * P ![0, 1] + α * a 1 * β * P ![0, 2] +
          β * P ![2, 1] + β * P ![2, 2]) ∧
      (β * P ![2, 1] = α * a 1 * (1 - β) * P ![0, 1]) ∧
      (β * P ![2, 2] = α * a 1 * (1 - β) * P ![0, 2]) ∧
      (∑ x₁ : Fin 3, ∑ x₂ : Fin 3, P ![x₁, x₂] = 1) := by
  dsimp only
  have huniq := (existsUnique_stationary_twoCell_const_exit hα ha hp hβ).1
  have hstat := stationaryDist_vecMul_of_existsUnique huniq
  have hprob := isProbDist_stationaryDist_of_existsUnique huniq
  rw [vecMul_transitionMatrix_twoCell_iff] at hstat
  rcases hstat with ⟨hb1, hb2, hb3, hb4⟩
  simp only [Fin.sum_univ_two] at hb1 hb3
  let P := stationaryDist 2 α a p (fun _ ↦ β)
  refine ⟨?_, hb2 0, hb2 1, ?_, hb4 0 0, hb4 0 1, ?_, hb4 1 0, hb4 1 1, ?_⟩
  · change α * P ![0, 0] = (1 - α) * (β * P ![0, 1] + β * P ![0, 2]) at hb1; linarith
  · have h30 := hb3 0
    change p 0 * P ![1, 0] =
      α * a 0 * P ![0, 0] + α * a 0 * (β * P ![0, 1] + β * P ![0, 2]) +
        (β * P ![1, 1] + β * P ![1, 2]) at h30; linarith
  · have h31 := hb3 1
    change p 1 * P ![2, 0] =
      α * a 1 * P ![0, 0] + α * a 1 * (β * P ![0, 1] + β * P ![0, 2]) +
        (β * P ![2, 1] + β * P ![2, 2]) at h31; linarith
  · rw [← sum_state_two_eq_double_sum]; exact hprob.sum_eq_one

/-- Explicit nine-state expression of the stationary distribution of the two-cell, two-type
exclusion process ($N = 2, K = 2$) with constant exit probability $\beta$ in terms of the
stationary distribution of the auxiliary single-type system $S^*$. -/
theorem theorem2_stationaryDist_twoCell {α : ℝ} {a p : Fin 2 → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    let P := stationaryDist 2 α a p (fun _ ↦ β)
    let PStar := auxStationaryDist 2 α a p (fun _ ↦ β)
    P ![0, 0] = PStar ![0, 0] ∧
      P ![0, 1] = a 0 * PStar ![0, 1] ∧
      P ![0, 2] = a 1 * PStar ![0, 1] ∧
      P ![1, 0] = (a 0 * harmonicRate a p / p 0) * PStar ![1, 0] ∧
      P ![1, 1] = a 0 ^ 2 * PStar ![1, 1] ∧
      P ![1, 2] = a 0 * a 1 * PStar ![1, 1] ∧
      P ![2, 0] = (a 1 * harmonicRate a p / p 1) * PStar ![1, 0] ∧
      P ![2, 1] = a 0 * a 1 * PStar ![1, 1] ∧
      P ![2, 2] = a 1 ^ 2 * PStar ![1, 1] := by
  dsimp only
  obtain ⟨h00, h0k, hk0, hkk⟩ := stationaryDist_twoCell_const_exit_apply hα ha hp hβ
  refine ⟨h00, h0k 0, h0k 1, hk0 0, ?_, hkk 0 1, hk0 1, ?_, ?_⟩
  · have h := hkk 0 0; change stationaryDist 2 α a p (fun _ ↦ β) ![1, 1] = _ at h; rw [h]; ring
  · have h := hkk 1 0; change stationaryDist 2 α a p (fun _ ↦ β) ![2, 1] = _ at h; rw [h]; ring
  · have h := hkk 1 1; change stationaryDist 2 α a p (fun _ ↦ β) ![2, 2] = _ at h; rw [h]; ring

/-- Coarse-grained fiber aggregation for the two-cell, two-type exclusion process ($N = 2, K = 2$)
with constant exit probability $\beta$: the stationary probability mass in each fiber
`coarseGrainSet xStar` equals `auxStationaryDist 2 α a p (fun _ ↦ β) xStar`. -/
theorem theorem3_sum_coarseGrainSet_twoCell {α : ℝ} {a p : Fin 2 → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (xStar : State 2 1) :
    (∑ x ∈ coarseGrainSet (K := 2) xStar, stationaryDist 2 α a p (fun _ ↦ β) x) =
      auxStationaryDist 2 α a p (fun _ ↦ β) xStar :=
  sum_coarseGrainSet_twoCell_const_exit hα ha hp hβ xStar

/-- Stationary cell density equality for the two-cell, two-type exclusion process ($N = 2, K = 2$)
with constant exit probability $\beta$: both cells have identical stationary occupancy density in
$S$ and in $S^*$. -/
theorem theorem4_cellDensity_twoCell {α : ℝ} {a p : Fin 2 → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) (i : Fin 2) :
    cellDensity 2 α a p (fun _ ↦ β) i = auxCellDensity 2 α a p (fun _ ↦ β) i :=
  cellDensity_twoCell_const_exit hα ha hp hβ i

/-- Stationary particle flow equality for the two-cell, two-type exclusion process ($N = 2, K = 2$)
with constant exit probability $\beta$: the entry, internal bond, and exit flow rates of $S$ all
equal `auxFlowRate` of $S^*$. -/
theorem theorem5_flowRate_twoCell {α : ℝ} {a p : Fin 2 → ℝ} {β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    entryFlowRate 2 α a p (fun _ ↦ β) = auxFlowRate 2 α a p (fun _ ↦ β) ∧
      sectionFlowRate 2 α a p (fun _ ↦ β) 0 = auxFlowRate 2 α a p (fun _ ↦ β) ∧
      exitFlowRate 2 α a p (fun _ ↦ β) = auxFlowRate 2 α a p (fun _ ↦ β) :=
  ⟨entryFlowRate_twoCell_const_exit hα ha hp hβ,
    sectionFlowRate_twoCell_const_exit hα ha hp hβ 0,
    exitFlowRate_twoCell_const_exit hα ha hp hβ⟩

/-- Under strictly interior arrival and exit probabilities $\alpha, \beta \in (0, 1)$, strictly
positive arrival weights $a_k > 0$, and hop rates $p_k \in (0, 1]$, every two-cell configuration
has strictly positive stationary probability at constant exit rate $\beta$. -/
theorem stationaryDist_twoCell_const_exit_pos {K : ℕ} {α : ℝ} {a p : Fin K → ℝ} {β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (ha : ProbabilityTheory.IsProbDist a) (ha_pos : ∀ k, 0 < a k)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : β ∈ Set.Ioo 0 1) (x : State 2 K) :
    0 < stationaryDist 2 α a p (fun _ ↦ β) x := by
  have hα_cc := Set.Ioo_subset_Icc_self hα
  have hβ_oc := Set.Ioo_subset_Ioc_self hβ
  have hpStar := harmonicRate_mem_Ioc ha hp
  have hZ := singleTypeTwoCellDenom_pos hα_cc hpStar hβ_oc
  have hc : 0 < α + β - α * β := by linarith [mul_pos hα.1 (sub_pos.mpr hβ.2), hβ.1]
  have hPStar_pos : ∀ xStar : State 2 1,
      0 < auxStationaryDist 2 α a p (fun _ ↦ β) xStar := fun xStar ↦ by
    rw [auxStationaryDist_twoCell_const_exit_eq hα_cc ha hp hβ_oc, singleTypeTwoCellDist_def]
    refine div_pos ?_ hZ; split_ifs
    · exact mul_pos (mul_pos (sub_pos.mpr hα.2) (sq_pos_of_pos hβ.1)) hpStar.1
    · exact mul_pos (mul_pos hα.1 hβ.1) hpStar.1
    · exact mul_pos (mul_pos hα.1 hβ.1) hc
    · exact mul_pos (mul_pos (sq_pos_of_pos hα.1) (sub_pos.mpr hβ.2)) hpStar.1
  rw [(existsUnique_stationary_twoCell_const_exit hα_cc ha hp hβ_oc).2, state_two_eq_vec x]
  refine Fin.cases ?_ (fun k₁ ↦ ?_) (x 0)
  · refine Fin.cases ?_ (fun k₂ ↦ ?_) (x 1)
    · rw [twoCellLiftedDist_zero_zero]; exact hPStar_pos ![0, 0]
    · rw [twoCellLiftedDist_zero_succ]; exact mul_pos (ha_pos k₂) (hPStar_pos ![0, 1])
  · refine Fin.cases ?_ (fun k₂ ↦ ?_) (x 1)
    · rw [twoCellLiftedDist_succ_zero]
      exact mul_pos (div_pos (mul_pos (ha_pos k₁) hpStar.1) (hp k₁).1) (hPStar_pos ![1, 0])
    · rw [twoCellLiftedDist_succ_succ]
      exact mul_pos (mul_pos (ha_pos k₁) (ha_pos k₂)) (hPStar_pos ![1, 1])

private theorem witness_twoCell_params :
    (2 / 5 : ℝ) ∈ Set.Ioo 0 1 ∧
      ProbabilityTheory.IsProbDist (![3 / 7, 4 / 7] : Fin 2 → ℝ) ∧
      (∀ k : Fin 2, 0 < (![3 / 7, 4 / 7] : Fin 2 → ℝ) k) ∧
      (∀ k : Fin 2, (![3 / 5, 4 / 5] : Fin 2 → ℝ) k ∈ Set.Ioo 0 1) ∧
      (3 / 10 : ℝ) ∈ Set.Ioo 0 1 := by
  refine ⟨by constructor <;> norm_num, ?_, fun k ↦ by fin_cases k <;> norm_num,
    fun k ↦ by fin_cases k <;> constructor <;> norm_num, by constructor <;> norm_num⟩
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun k ↦ by fin_cases k <;> norm_num, by rw [Fin.sum_univ_two]; norm_num⟩

/-- Concrete interior-parameter counterexample on $\alpha = 2/5$, $a = (3/7, 4/7)$,
$p = (3/5, 4/5)$, and $\beta = 3/10$: all standing probability hypotheses hold strictly in the
interior, while omitting the factor $\beta$ from the $\alpha a_1 P(0, 2)$ term in the $(2, 0)$
stationary balance equation produces a false equality. -/
theorem printed_eq23_false_example :
    let α : ℝ := 2 / 5
    let a : Fin 2 → ℝ := ![3 / 7, 4 / 7]
    let p : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    let β : ℝ := 3 / 10
    let P := stationaryDist 2 α a p (fun _ ↦ β)
    α ∈ Set.Ioo 0 1 ∧
      ProbabilityTheory.IsProbDist a ∧
      (∀ k : Fin 2, 0 < a k) ∧
      (∀ k : Fin 2, p k ∈ Set.Ioo 0 1) ∧
      β ∈ Set.Ioo 0 1 ∧
      p 1 * P ![2, 0] ≠
        α * a 1 * P ![0, 0] + α * a 1 * β * P ![0, 1] + α * a 1 * P ![0, 2] +
          β * P ![2, 1] + β * P ![2, 2] := by
  dsimp only; obtain ⟨hα, ha, ha_pos, hp, hβ⟩ := witness_twoCell_params
  have hp_oc : ∀ k : Fin 2, (![3 / 5, 4 / 5] : Fin 2 → ℝ) k ∈ Set.Ioc 0 1 :=
    fun k ↦ Set.Ioo_subset_Ioc_self (hp k)
  refine ⟨hα, ha, ha_pos, hp, hβ, fun hfalse ↦ ?_⟩
  have heq23 := (stationaryDist_twoCell_equations_fin2
    (Set.Ioo_subset_Icc_self hα) ha hp_oc (Set.Ioo_subset_Ioc_self hβ)).2.2.2.2.2.2.1
  have hP02_pos := stationaryDist_twoCell_const_exit_pos hα ha ha_pos hp_oc hβ ![0, 2]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hfalse heq23; linarith

/-- Non-degenerate intended-domain witness for the two-cell, two-type exact reduction theorems with
distinct arrival weights $a = (3/7, 4/7)$ and distinct hop rates $p = (3/5, 4/5)$, verifying joint
hypothesis consistency and strict positivity of `stationaryDist`, `cellDensity`, and
`entryFlowRate`. -/
theorem intendedDomain_twoCell_witness :
    let α : ℝ := 2 / 5
    let a : Fin 2 → ℝ := ![3 / 7, 4 / 7]
    let p : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    let β : ℝ := 3 / 10
    α ∈ Set.Icc 0 1 ∧
      ProbabilityTheory.IsProbDist a ∧
      (∀ k : Fin 2, p k ∈ Set.Ioc 0 1) ∧
      β ∈ Set.Ioc 0 1 ∧
      a 0 ≠ a 1 ∧
      p 0 ≠ p 1 ∧
      (∀ x : State 2 2, 0 < stationaryDist 2 α a p (fun _ ↦ β) x) ∧
      (∀ i : Fin 2, 0 < cellDensity 2 α a p (fun _ ↦ β) i) ∧
      0 < entryFlowRate 2 α a p (fun _ ↦ β) := by
  dsimp only; obtain ⟨hα, ha, ha_pos, hp, hβ⟩ := witness_twoCell_params
  have hp_oc : ∀ k : Fin 2, (![3 / 5, 4 / 5] : Fin 2 → ℝ) k ∈ Set.Ioc 0 1 :=
    fun k ↦ Set.Ioo_subset_Ioc_self (hp k)
  have hP_pos := stationaryDist_twoCell_const_exit_pos hα ha ha_pos hp_oc hβ
  refine ⟨Set.Ioo_subset_Icc_self hα, ha, hp_oc, Set.Ioo_subset_Ioc_self hβ,
    by norm_num, by norm_num, hP_pos, fun i ↦ ?_, ?_⟩
  · rw [cellDensity_def]
    refine Finset.sum_pos' (fun x _ ↦ by split_ifs; exacts [le_rfl, (hP_pos x).le])
      ⟨![1, 1], Finset.mem_univ _, ?_⟩
    have hi : (![1, 1] : State 2 2) i ≠ 0 := by fin_cases i <;> decide
    simp [hi, hP_pos ![1, 1]]
  · have h2 : 0 < 2 := by omega
    simp only [entryFlowRate_def, h2, ↓reduceDIte]
    refine Finset.sum_pos'
      (fun x _ ↦ by split_ifs; exacts [mul_nonneg (by norm_num) (hP_pos x).le, le_rfl])
      ⟨![0, 0], Finset.mem_univ _, ?_⟩
    simp [mul_pos (by norm_num : (0 : ℝ) < 2 / 5) (hP_pos ![0, 0])]

end Papers.arxiv_2411_12419
