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

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.Probability.Kernel.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synchronous Heterogeneous Exclusion Processes on an Open Lattice: Model and Flow Conservation

This module formalizes the discrete-time synchronous heterogeneous exclusion process $S$ on a
finite open one-dimensional lattice of $N$ cells with $K$ particle types, its occupancy
coarse-graining map onto the single-type state space, its row-stochastic transition matrix and
measure-theoretic Markov kernel, the harmonic-mean auxiliary single-type process $S^*$, and the
stationary cell densities and particle flow rates together with stationary current conservation
across all lattice sections under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_12419.State`, `Papers.arxiv_2411_12419.card_state`: configuration space
  $\mathrm{Fin}\,N \to \mathrm{Fin}\,(K + 1)$ of cardinality $(K + 1)^N$.
- `Papers.arxiv_2411_12419.eta`, `Papers.arxiv_2411_12419.coarseGrain`,
  `Papers.arxiv_2411_12419.coarseGrainSet`,
  `Papers.arxiv_2411_12419.figure1_coarseGrain_example`: single-cell occupancy indicator,
  configuration-level coarse-graining map, coarse-grained fibers $G(x^*)$, and the ten-cell
  two-type fiber benchmark.
- `Papers.arxiv_2411_12419.StepChoice`, `Papers.arxiv_2411_12419.idleChoice`,
  `Papers.arxiv_2411_12419.nextState`, `Papers.arxiv_2411_12419.arrivalWeight`,
  `Papers.arxiv_2411_12419.hopWeight`, `Papers.arxiv_2411_12419.exitWeight`,
  `Papers.arxiv_2411_12419.choiceWeight`: synchronous boundary/bond step choices, deterministic
  next-state update map, and factored step-choice weights.
- `Papers.arxiv_2411_12419.transitionMatrix`,
  `Papers.arxiv_2411_12419.transitionMatrix_mem_rowStochastic`,
  `Papers.arxiv_2411_12419.transitionMatrixNNReal`,
  `Papers.arxiv_2411_12419.transitionKernel`, `Papers.arxiv_2411_12419.singleTypeMatrix`:
  transition matrix, row-stochasticity, Markov kernel on `State N K`, and single-type
  specialization.
- `Papers.arxiv_2411_12419.harmonicRate`, `Papers.arxiv_2411_12419.auxTransitionMatrix`,
  `Papers.arxiv_2411_12419.auxTransitionMatrix_mem_rowStochastic`: weighted harmonic-mean rate
  and auxiliary single-type transition matrix for $S^*$.
- `Papers.arxiv_2411_12419.stationaryDist`, `Papers.arxiv_2411_12419.auxStationaryDist`,
  `Papers.arxiv_2411_12419.cellDensity`, `Papers.arxiv_2411_12419.auxCellDensity`,
  `Papers.arxiv_2411_12419.entryFlowRate`, `Papers.arxiv_2411_12419.sectionFlowRate`,
  `Papers.arxiv_2411_12419.exitFlowRate`, `Papers.arxiv_2411_12419.auxFlowRate`: canonical
  stationary distributions, cell occupancy densities, and entry, section, and exit flow rates.
- `Papers.arxiv_2411_12419.entryFlowRate_eq_alpha_mul_one_sub_cellDensity`,
  `Papers.arxiv_2411_12419.sectionFlowRate_eq_entryFlowRate`,
  `Papers.arxiv_2411_12419.exitFlowRate_eq_entryFlowRate`: general-$N$, general-$K$ stationary
  flow identities equating entry, internal bond, and exit currents.

## Source correspondence

Source file: `sinch.tex` (`arXiv:2411.12419v1`):

- Section 2 (lines 80–89): homogeneous synchronous open-lattice exclusion process
  (`singleTypeMatrix`).
- Section 3 (lines 92–103): heterogeneous $K$-type synchronous open-lattice exclusion process $S$
  (`StepChoice`, `nextState`, `arrivalWeight`, `hopWeight`, `exitWeight`, `choiceWeight`,
  `transitionMatrix`, `transitionKernel`).
- Section 4 (lines 104–128, Figure 1): state space `State N K` of cardinality $(K + 1)^N$,
  Figure 1 configuration example (`figure1_coarseGrain_example`), and stationary probability vector
  (`stationaryDist`, `vecMul_transitionMatrix_eq_iff_offDiag`).
- Section 5 (lines 130–155, Eqs. (1)–(2)): weighted harmonic-mean rates $p^*, \beta^*$
  (`harmonicRate`), auxiliary single-type system $S^*$ (`auxTransitionMatrix`,
  `auxStationaryDist`), occupancy indicator $\eta$ (`eta`), and coarse-grained state fibers
  $G(x_1^*, \dots, x_N^*)$ (`coarseGrain`, `coarseGrainSet`).
- Section 6 & Section 7 (lines 259–280): stationary cell densities $\rho_i, \rho_i^*$
  (`cellDensity`, `auxCellDensity`), particle flow rates $J, J^*$ (`entryFlowRate`,
  `sectionFlowRate`, `exitFlowRate`, `auxFlowRate`), and equality of entry, section, and exit flow
  rates (`entryFlowRate_eq_alpha_mul_one_sub_cellDensity`, `sectionFlowRate_eq_entryFlowRate`,
  `exitFlowRate_eq_entryFlowRate`).

## Formalization Notes

None in the model definitions of Sections 2, 3, and 5; see `README.md#formalization-notes` for
boundary and display items in Sections 4, 6, and 7.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2411_12419

/-! ### 1. State Space and Occupancy Coarse-Graining -/

/-- Configuration space of an open one-dimensional lattice of $N$ cells with $K$ particle types:
value $0$ denotes a vacant cell and `Fin.succ k` (`k : Fin K`) denotes a particle of type
$k + 1$. -/
abbrev State (N K : ℕ) : Type := Fin N → Fin (K + 1)

/-- The configuration space `State N K` has cardinality $(K + 1)^N$. -/
theorem card_state (N K : ℕ) : Fintype.card (State N K) = (K + 1) ^ N := by simp

/-- Single-cell occupancy indicator mapping $0$ to $0$ and every occupied type $v \ne 0$ to $1$. -/
def eta {K : ℕ} (v : Fin (K + 1)) : Fin 2 := if v = 0 then 0 else 1

/-- Unfolding formula for `eta`. -/
theorem eta_def {K : ℕ} (v : Fin (K + 1)) : eta v = if v = 0 then 0 else 1 := rfl

/-- `eta` maps the vacant state $0$ to $0$. -/
@[simp, grind =] theorem eta_zero {K : ℕ} : eta (0 : Fin (K + 1)) = 0 := rfl

/-- `eta` maps every occupied particle type `k.succ` to $1$. -/
@[simp, grind =] theorem eta_succ {K : ℕ} (k : Fin K) : eta k.succ = 1 := by
  simp [eta, Fin.succ_ne_zero]

/-- `eta v` equals $1$ whenever $v \ne 0$. -/
theorem eta_of_ne_zero {K : ℕ} {v : Fin (K + 1)} (hv : v ≠ 0) : eta v = 1 := by simp [eta, hv]

/-- `eta v` equals $0$ if and only if $v = 0$. -/
@[simp, grind =] theorem eta_eq_zero_iff {K : ℕ} {v : Fin (K + 1)} : eta v = 0 ↔ v = 0 := by
  by_cases hv : v = 0 <;> simp [eta, hv]

/-- `eta v` equals $1$ if and only if $v \ne 0$. -/
@[simp, grind =] theorem eta_eq_one_iff {K : ℕ} {v : Fin (K + 1)} : eta v = 1 ↔ v ≠ 0 := by
  by_cases hv : v = 0 <;> simp [eta, hv]

/-- On `Fin 2`, the occupancy indicator `eta` is the identity. -/
theorem eta_id (v : Fin 2) : eta v = v := by fin_cases v <;> rfl

/-- Coordinatewise occupancy coarse-graining map projecting `State N K` onto `State N 1`. -/
def coarseGrain {N K : ℕ} (x : State N K) : State N 1 := fun i ↦ eta (x i)

/-- Unfolding formula for `coarseGrain`. -/
theorem coarseGrain_def {N K : ℕ} (x : State N K) : coarseGrain x = fun i ↦ eta (x i) := rfl

/-- Coordinate evaluation of `coarseGrain`. -/
@[simp, grind =] theorem coarseGrain_apply {N K : ℕ} (x : State N K) (i : Fin N) :
    coarseGrain x i = eta (x i) := rfl

/-- The all-vacant configuration maps to $0$ under `coarseGrain`. -/
@[simp] theorem coarseGrain_zero {N K : ℕ} : coarseGrain (0 : State N K) = 0 := by ext i; simp

/-- A configuration coarse-grains to $0$ if and only if it is $0$. -/
@[simp] theorem coarseGrain_eq_zero_iff {N K : ℕ} {x : State N K} : coarseGrain x = 0 ↔ x = 0 := by
  simp [funext_iff]

/-- On single-type configurations `State N 1`, `coarseGrain` is the identity map. -/
theorem coarseGrain_id {N : ℕ} (x : State N 1) : coarseGrain x = x :=
  funext fun i ↦ eta_id (x i)

/-- The finite fiber $G(x^*)$ of $K$-type states with binary occupancy profile $x^*$. -/
def coarseGrainSet {N K : ℕ} (xStar : State N 1) : Finset (State N K) :=
  Finset.univ.filter fun x ↦ coarseGrain x = xStar

/-- Unfolding formula for `coarseGrainSet`. -/
theorem coarseGrainSet_def {N K : ℕ} (xStar : State N 1) :
    coarseGrainSet (K := K) xStar = Finset.univ.filter fun x ↦ coarseGrain x = xStar := rfl

/-- Membership in `coarseGrainSet xStar` holds if and only if `coarseGrain x = xStar`. -/
@[simp, grind =] theorem mem_coarseGrainSet_iff {N K : ℕ} {xStar : State N 1} {x : State N K} :
    x ∈ coarseGrainSet xStar ↔ coarseGrain x = xStar := by simp [coarseGrainSet]

/-- For any state $x \in G(x^*)$, cell $i$ is vacant in $x$ if and only if it is vacant in $x^*$. -/
theorem apply_eq_zero_iff_of_mem_coarseGrainSet {N K : ℕ} {xStar : State N 1} {x : State N K}
    (hx : x ∈ coarseGrainSet xStar) (i : Fin N) : x i = 0 ↔ xStar i = 0 := by
  have h := congrFun (mem_coarseGrainSet_iff.mp hx) i
  rw [← h, coarseGrain_apply, eta_eq_zero_iff]

/-- The coarse-grained fiber above the all-vacant state $0$ is `{0}`. -/
@[simp] theorem coarseGrainSet_zero {N K : ℕ} :
    coarseGrainSet (0 : State N 1) = ({0} : Finset (State N K)) := by ext x; simp

/-- Partition of `State N K` into fibers `coarseGrainSet xStar` over `xStar : State N 1`. -/
theorem sum_coarseGrainSet_eq_sum {N K : ℕ} {M : Type*} [AddCommMonoid M] (f : State N K → M) :
    (∑ xStar : State N 1, ∑ x ∈ coarseGrainSet (K := K) xStar, f x) = ∑ x : State N K, f x :=
  Finset.sum_fiberwise Finset.univ coarseGrain f

/-- Ten-cell, two-type coarse-graining benchmark: both `(0, 0, 1, 1, 0, 2, 0, 0, 0, 1)` and
`(0, 0, 1, 1, 0, 2, 0, 0, 0, 2)` belong to the fiber above `(0, 0, 1, 1, 0, 1, 0, 0, 0, 1)`. -/
theorem figure1_coarseGrain_example :
    (![0, 0, 1, 1, 0, 2, 0, 0, 0, 1] : State 10 2) ∈
      coarseGrainSet (![0, 0, 1, 1, 0, 1, 0, 0, 0, 1] : State 10 1) ∧
    (![0, 0, 1, 1, 0, 2, 0, 0, 0, 2] : State 10 2) ∈
      coarseGrainSet (![0, 0, 1, 1, 0, 1, 0, 0, 0, 1] : State 10 1) := by
  refine ⟨?_, ?_⟩ <;> { rw [mem_coarseGrainSet_iff]; ext i; fin_cases i <;> rfl }

/-! ### 2. Synchronous Step Choices, Next-State Map, and Transition Matrix -/

/-- Elementary synchronous step choices `(arr, hop, ext)` consisting of an external arrival choice
at cell $0$, internal bond hop indicators, and a right-boundary exit indicator at cell $N - 1$. -/
abbrev StepChoice (N K : ℕ) : Type := Fin (K + 1) × (Fin (N - 1) → Bool) × Bool

/-- The idle step choice `(0, fun _ ↦ false, false)` under which no arrival, hop, or exit occurs. -/
def idleChoice (N K : ℕ) : StepChoice N K := (0, fun _ ↦ false, false)

/-- Unfolding formula for `idleChoice`. -/
theorem idleChoice_def (N K : ℕ) : idleChoice N K = (0, fun _ ↦ false, false) := rfl

/-- Arrival component of `idleChoice`. -/
@[simp, grind =] theorem idleChoice_fst (N K : ℕ) : (idleChoice N K).1 = 0 := rfl

/-- Internal hop component of `idleChoice`. -/
@[simp, grind =] theorem idleChoice_hop (N K : ℕ) (b : Fin (N - 1)) :
    (idleChoice N K).2.1 b = false := rfl

/-- Right-boundary exit component of `idleChoice`. -/
@[simp, grind =] theorem idleChoice_ext (N K : ℕ) : (idleChoice N K).2.2 = false := rfl

/-- Deterministic next-state map of the synchronous exclusion process given current state `x` and
step choice `c = (arr, hop, ext)`. -/
def nextState {N K : ℕ} (x : State N K) (c : StepChoice N K) : State N K :=
  fun j ↦
    if x j = 0 then
      if hprev : 0 < j.1 then
        if c.2.1 ⟨j.1 - 1, by omega⟩ = true then x ⟨j.1 - 1, by omega⟩ else 0
      else c.1
    else
      if hnext : j.1 + 1 < N then
        if x ⟨j.1 + 1, hnext⟩ = 0 ∧ c.2.1 ⟨j.1, by omega⟩ = true then 0 else x j
      else if c.2.2 = true then 0 else x j

/-- Unfolding formula for `nextState`. -/
theorem nextState_def {N K : ℕ} (x : State N K) (c : StepChoice N K) :
    nextState x c = fun j ↦
      if x j = 0 then
        if hprev : 0 < j.1 then
          if c.2.1 ⟨j.1 - 1, by omega⟩ = true then x ⟨j.1 - 1, by omega⟩ else 0
        else c.1
      else
        if hnext : j.1 + 1 < N then
          if x ⟨j.1 + 1, hnext⟩ = 0 ∧ c.2.1 ⟨j.1, by omega⟩ = true then 0 else x j
        else if c.2.2 = true then 0 else x j := rfl

/-- Pointwise evaluation of `nextState` at cell `j : Fin N`. -/
@[grind =] theorem nextState_apply {N K : ℕ} (x : State N K) (c : StepChoice N K) (j : Fin N) :
    nextState x c j =
      if x j = 0 then
        if hprev : 0 < j.1 then
          if c.2.1 ⟨j.1 - 1, by omega⟩ = true then x ⟨j.1 - 1, by omega⟩ else 0
        else c.1
      else
        if hnext : j.1 + 1 < N then
          if x ⟨j.1 + 1, hnext⟩ = 0 ∧ c.2.1 ⟨j.1, by omega⟩ = true then 0 else x j
        else if c.2.2 = true then 0 else x j := rfl

/-- Branch 1 of `nextState`: if cell $0$ is vacant, its next value is `c.1`. -/
theorem nextState_apply_of_vacant_zero {N K : ℕ} {x : State N K} (c : StepChoice N K)
    {j : Fin N} (hj : j.1 = 0) (hx : x j = 0) : nextState x c j = c.1 := by
  simp [nextState, hj, hx]

/-- Branch 2 of `nextState`: if cell $j > 0$ is vacant, its next value is `x (j - 1)` when
`hop (j - 1) = true` and $0$ otherwise. -/
theorem nextState_apply_of_vacant_pos {N K : ℕ} {x : State N K} (c : StepChoice N K)
    {j : Fin N} (hj : 0 < j.1) (hx : x j = 0) :
    nextState x c j =
      if c.2.1 ⟨j.1 - 1, by omega⟩ = true then x ⟨j.1 - 1, by omega⟩ else 0 := by
  simp [nextState, hj, hx]

/-- Branch 3 of `nextState`: if cell $j < N - 1$ is occupied, it becomes $0$ when cell $j + 1$ is
vacant and `hop j = true`, and stays `x j` otherwise. -/
theorem nextState_apply_of_occupied_lt {N K : ℕ} {x : State N K} (c : StepChoice N K)
    {j : Fin N} (hj : j.1 + 1 < N) (hx : x j ≠ 0) :
    nextState x c j =
      if x ⟨j.1 + 1, hj⟩ = 0 ∧ c.2.1 ⟨j.1, by omega⟩ = true then 0 else x j := by
  simp [nextState, hj, hx]

/-- Branch 4 of `nextState`: if the rightmost cell $N - 1$ is occupied, it becomes $0$ when
`ext = true` and stays `x j` otherwise. -/
theorem nextState_apply_of_occupied_last {N K : ℕ} {x : State N K} (c : StepChoice N K)
    {j : Fin N} (hj : j.1 + 1 = N) (hx : x j ≠ 0) :
    nextState x c j = if c.2.2 = true then 0 else x j := by
  have hnotlt : ¬ j.1 + 1 < N := by omega
  simp [nextState, hnotlt, hx]

/-- Under `idleChoice`, every state remains unchanged. -/
@[simp, grind =] theorem nextState_idleChoice {N K : ℕ} (x : State N K) :
    nextState x (idleChoice N K) = x := by
  ext j
  by_cases hxj : x j = 0
  · by_cases hj : 0 < j.1 <;> simp [nextState, idleChoice, hxj, hj]
  · by_cases hj : j.1 + 1 < N <;> simp [nextState, idleChoice, hxj, hj]

/-- Coarse-graining commutes with `nextState` after projecting the arrival type via `eta`. -/
@[simp] theorem coarseGrain_nextState {N K : ℕ} (x : State N K) (c : StepChoice N K) :
    coarseGrain (nextState x c) = nextState (coarseGrain x) (eta c.1, c.2) := by
  ext j
  by_cases hxj : x j = 0
  · by_cases hj : 0 < j.1
    · by_cases hh : c.2.1 ⟨j.1 - 1, by omega⟩ = true <;> simp [nextState, hxj, hj, hh]
    · simp [nextState, hxj, hj]
  · by_cases hj : j.1 + 1 < N
    · by_cases hnext : x ⟨j.1 + 1, hj⟩ = 0 <;>
        by_cases hh : c.2.1 ⟨j.1, by omega⟩ = true <;>
        simp [nextState, hxj, hj, hnext, hh, eta_of_ne_zero hxj]
    · by_cases he : c.2.2 = true <;> simp [nextState, hxj, hj, he, eta_of_ne_zero hxj]

/-- Factor weight for the left-boundary arrival choice `arr : Fin (K + 1)` from state `x`. -/
noncomputable def arrivalWeight {N K : ℕ} (α : ℝ) (a : Fin K → ℝ) (x : State N K)
    (arr : Fin (K + 1)) : ℝ :=
  if hN : 0 < N then
    if x ⟨0, hN⟩ = 0 then Fin.cases (1 - α) (fun k ↦ α * a k) arr
    else if arr = 0 then 1 else 0
  else if arr = 0 then 1 else 0

/-- Unfolding formula for `arrivalWeight`. -/
theorem arrivalWeight_def {N K : ℕ} (α : ℝ) (a : Fin K → ℝ) (x : State N K)
    (arr : Fin (K + 1)) :
    arrivalWeight α a x arr =
      if hN : 0 < N then
        if x ⟨0, hN⟩ = 0 then Fin.cases (1 - α) (fun k ↦ α * a k) arr
        else if arr = 0 then 1 else 0
      else if arr = 0 then 1 else 0 := rfl

/-- At a vacant leftmost cell, the weight of no arrival (`arr = 0`) is $1 - \alpha$. -/
@[simp, grind =] theorem arrivalWeight_zero_of_vacant {N K : ℕ} (α : ℝ) (a : Fin K → ℝ)
    {x : State N K} (hN : 0 < N) (hx : x ⟨0, hN⟩ = 0) : arrivalWeight α a x 0 = 1 - α := by
  simp [arrivalWeight, hN, hx]

/-- At a vacant leftmost cell, the weight of an arriving particle of type `k.succ` is
$\alpha a_k$. -/
@[simp, grind =] theorem arrivalWeight_succ_of_vacant {N K : ℕ} (α : ℝ) (a : Fin K → ℝ)
    {x : State N K} (hN : 0 < N) (hx : x ⟨0, hN⟩ = 0) (k : Fin K) :
    arrivalWeight α a x k.succ = α * a k := by simp [arrivalWeight, hN, hx]

/-- When the leftmost cell is occupied, `arrivalWeight` concentrates mass $1$ at `arr = 0`. -/
@[simp, grind =] theorem arrivalWeight_of_occupied {N K : ℕ} (α : ℝ) (a : Fin K → ℝ)
    {x : State N K} (hN : 0 < N) (hx : x ⟨0, hN⟩ ≠ 0) (arr : Fin (K + 1)) :
    arrivalWeight α a x arr = if arr = 0 then 1 else 0 := by simp [arrivalWeight, hN, hx]

/-- `arrivalWeight` is nonnegative when $\alpha \in [0, 1]$ and all type weights $a_k \ge 0$. -/
theorem arrivalWeight_nonneg {N K : ℕ} {α : ℝ} {a : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ∀ k, 0 ≤ a k) (x : State N K) (arr : Fin (K + 1)) :
    0 ≤ arrivalWeight α a x arr := by
  unfold arrivalWeight
  split_ifs with hN hx harr
  · refine Fin.cases ?_ ?_ arr
    · simp only [Fin.cases_zero]; linarith [hα.2]
    · intro k; simp only [Fin.cases_succ]; exact mul_nonneg hα.1 (ha k)
  · exact zero_le_one
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl

/-- When $N = 0$, the arrival weights sum to $1$ unconditionally. -/
theorem sum_arrivalWeight_eq_one_of_eq_zero {K : ℕ} (α : ℝ) (a : Fin K → ℝ) (x : State 0 K) :
    ∑ arr : Fin (K + 1), arrivalWeight α a x arr = 1 := by simp [arrivalWeight]

/-- When cell $0$ is occupied, the arrival weights sum to $1$ unconditionally. -/
theorem sum_arrivalWeight_eq_one_of_occupied {N K : ℕ} (α : ℝ) (a : Fin K → ℝ) {x : State N K}
    (hN : 0 < N) (hx : x ⟨0, hN⟩ ≠ 0) :
    ∑ arr : Fin (K + 1), arrivalWeight α a x arr = 1 := by simp [arrivalWeight, hN, hx]

/-- Whenever $\sum_k a_k = 1$, the arrival weights sum to $1$ at every state `x`. -/
theorem sum_arrivalWeight_eq_one {N K : ℕ} {α : ℝ} {a : Fin K → ℝ} (ha : ∑ k, a k = 1)
    (x : State N K) : ∑ arr : Fin (K + 1), arrivalWeight α a x arr = 1 := by
  by_cases hN : 0 < N
  · by_cases hx : x ⟨0, hN⟩ = 0
    · rw [Fin.sum_univ_succ]; simp [arrivalWeight, hN, hx, ← Finset.mul_sum, ha]
    · exact sum_arrivalWeight_eq_one_of_occupied α a hN hx
  · simp [arrivalWeight, hN]

/-- Factor weight for the internal hop choice `h : Bool` across bond `b : Fin (N - 1)`. -/
noncomputable def hopWeight {N K : ℕ} (p : Fin K → ℝ) (x : State N K) (b : Fin (N - 1))
    (h : Bool) : ℝ :=
  if x ⟨b.1 + 1, by omega⟩ = 0 then
    Fin.cases (if h then 0 else 1) (fun k ↦ if h then p k else 1 - p k) (x ⟨b.1, by omega⟩)
  else if h then 0 else 1

/-- Unfolding formula for `hopWeight`. -/
theorem hopWeight_def {N K : ℕ} (p : Fin K → ℝ) (x : State N K) (b : Fin (N - 1)) (h : Bool) :
    hopWeight p x b h =
      if x ⟨b.1 + 1, by omega⟩ = 0 then
        Fin.cases (if h then 0 else 1) (fun k ↦ if h then p k else 1 - p k) (x ⟨b.1, by omega⟩)
      else if h then 0 else 1 := rfl

/-- `hopWeight` is nonnegative when every hop probability $p_k$ lies in $[0, 1]$. -/
theorem hopWeight_nonneg {N K : ℕ} {p : Fin K → ℝ} (hp : ∀ k, p k ∈ Set.Icc 0 1)
    (x : State N K) (b : Fin (N - 1)) (h : Bool) : 0 ≤ hopWeight p x b h := by
  by_cases hnext : x ⟨b.1 + 1, by omega⟩ = 0
  · simp only [hopWeight, hnext, ↓reduceIte]
    cases h <;> refine Fin.cases (by norm_num) (fun k ↦ ?_) (x ⟨b.1, by omega⟩)
    · simp only [Fin.cases_succ, Bool.false_eq_true, ↓reduceIte]; linarith [(hp k).2]
    · simp only [Fin.cases_succ, ↓reduceIte]; exact (hp k).1
  · cases h <;> simp [hopWeight, hnext]

/-- For every state `x` and bond `b`, the hop weights over `Bool` sum to $1$. -/
theorem sum_hopWeight_eq_one {N K : ℕ} (p : Fin K → ℝ) (x : State N K) (b : Fin (N - 1)) :
    ∑ h : Bool, hopWeight p x b h = 1 := by
  rw [Fintype.sum_bool]
  by_cases hnext : x ⟨b.1 + 1, by omega⟩ = 0
  · simp only [hopWeight, hnext, ↓reduceIte]
    exact Fin.cases (by norm_num) (fun k ↦ by simp) (x ⟨b.1, by omega⟩)
  · simp [hopWeight, hnext]

/-- Factor weight for the right-boundary exit choice `e : Bool` from cell $N - 1$. -/
noncomputable def exitWeight {N K : ℕ} (β : Fin K → ℝ) (x : State N K) (e : Bool) : ℝ :=
  if hN : 0 < N then
    Fin.cases (if e then 0 else 1) (fun k ↦ if e then β k else 1 - β k) (x ⟨N - 1, by omega⟩)
  else if e then 0 else 1

/-- Unfolding formula for `exitWeight`. -/
theorem exitWeight_def {N K : ℕ} (β : Fin K → ℝ) (x : State N K) (e : Bool) :
    exitWeight β x e =
      if hN : 0 < N then
        Fin.cases (if e then 0 else 1) (fun k ↦ if e then β k else 1 - β k)
          (x ⟨N - 1, by omega⟩)
      else if e then 0 else 1 := rfl

/-- `exitWeight` is nonnegative when every exit probability $\beta_k$ lies in $[0, 1]$. -/
theorem exitWeight_nonneg {N K : ℕ} {β : Fin K → ℝ} (hβ : ∀ k, β k ∈ Set.Icc 0 1)
    (x : State N K) (e : Bool) : 0 ≤ exitWeight β x e := by
  by_cases hN : 0 < N
  · simp only [exitWeight, hN, ↓reduceDIte]
    cases e <;> refine Fin.cases (by norm_num) (fun k ↦ ?_) (x ⟨N - 1, by omega⟩)
    · simp only [Fin.cases_succ, Bool.false_eq_true, ↓reduceIte]; linarith [(hβ k).2]
    · simp only [Fin.cases_succ, ↓reduceIte]; exact (hβ k).1
  · cases e <;> simp [exitWeight, hN]

/-- For every state `x`, the exit weights over `Bool` sum to $1$. -/
theorem sum_exitWeight_eq_one {N K : ℕ} (β : Fin K → ℝ) (x : State N K) :
    ∑ e : Bool, exitWeight β x e = 1 := by
  rw [Fintype.sum_bool]
  by_cases hN : 0 < N
  · simp only [exitWeight, hN, ↓reduceDIte]
    exact Fin.cases (by norm_num) (fun k ↦ by simp) (x ⟨N - 1, by omega⟩)
  · simp [exitWeight, hN]

/-- Product weight of an elementary synchronous step choice `c = (arr, hop, ext)` from state `x`. -/
noncomputable def choiceWeight {N K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (x : State N K)
    (c : StepChoice N K) : ℝ :=
  arrivalWeight α a x c.1 * (∏ b : Fin (N - 1), hopWeight p x b (c.2.1 b)) * exitWeight β x c.2.2

/-- Unfolding formula for `choiceWeight`. -/
theorem choiceWeight_def {N K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (x : State N K)
    (c : StepChoice N K) :
    choiceWeight α a p β x c =
      arrivalWeight α a x c.1 * (∏ b : Fin (N - 1), hopWeight p x b (c.2.1 b)) *
        exitWeight β x c.2.2 := rfl

/-- `choiceWeight` is nonnegative when $\alpha \in [0, 1]$, $a_k \ge 0$, and $p_k, \beta_k \in
[0, 1]$. -/
theorem choiceWeight_nonneg {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ∀ k, 0 ≤ a k)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1)
    (x : State N K) (c : StepChoice N K) : 0 ≤ choiceWeight α a p β x c :=
  mul_nonneg
    (mul_nonneg (arrivalWeight_nonneg hα ha x c.1)
      (Finset.prod_nonneg fun b _ ↦ hopWeight_nonneg hp x b (c.2.1 b)))
    (exitWeight_nonneg hβ x c.2.2)

private theorem sum_prod_hopWeight_eq_one {N K : ℕ} (p : Fin K → ℝ) (x : State N K) :
    (∑ hop : Fin (N - 1) → Bool, ∏ b : Fin (N - 1), hopWeight p x b (hop b)) = 1 := by
  rw [← Fintype.prod_sum]; simp_rw [sum_hopWeight_eq_one, Finset.prod_const_one]

/-- Whenever $\sum_k a_k = 1$, the step-choice weights `choiceWeight` sum to $1$ at every state
`x`. -/
theorem sum_choiceWeight_eq_one {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ} (ha : ∑ k, a k = 1)
    (x : State N K) : ∑ c : StepChoice N K, choiceWeight α a p β x c = 1 := by
  change ∑ c : Fin (K + 1) × (Fin (N - 1) → Bool) × Bool, choiceWeight α a p β x c = 1
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, choiceWeight, ← Finset.mul_sum, sum_exitWeight_eq_one, mul_one,
    ← Finset.mul_sum, sum_prod_hopWeight_eq_one, mul_one]
  exact sum_arrivalWeight_eq_one ha x

/-- One-step transition matrix of the synchronous heterogeneous exclusion process $S$ on $N$ cells
with arrival probability $\alpha$, arrival type distribution $a$, hop probabilities $p$, and exit
probabilities $\beta$. -/
noncomputable def transitionMatrix (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) :
    Matrix (State N K) (State N K) ℝ :=
  Matrix.of fun x y ↦
    ∑ c : StepChoice N K, if nextState x c = y then choiceWeight α a p β x c else 0

/-- Unfolding formula for `transitionMatrix`. -/
theorem transitionMatrix_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) :
    transitionMatrix N α a p β =
      Matrix.of fun x y ↦
        ∑ c : StepChoice N K, if nextState x c = y then choiceWeight α a p β x c else 0 := rfl

/-- Entrywise evaluation of `transitionMatrix`. -/
@[simp, grind =] theorem transitionMatrix_apply (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (x y : State N K) :
    transitionMatrix N α a p β x y =
      ∑ c : StepChoice N K, if nextState x c = y then choiceWeight α a p β x c else 0 := rfl

/-- Any individual step choice realizing `nextState x c = y` lower-bounds
`transitionMatrix N α a p β x y`. -/
theorem choiceWeight_le_transitionMatrix {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ∀ k, 0 ≤ a k)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1)
    {x y : State N K} {c : StepChoice N K} (hc : nextState x c = y) :
    choiceWeight α a p β x c ≤ transitionMatrix N α a p β x y := by
  rw [transitionMatrix_apply]
  have hsingle := Finset.single_le_sum
    (f := fun c' : StepChoice N K ↦ if nextState x c' = y then choiceWeight α a p β x c' else 0)
    (fun c' _ ↦ by split_ifs; exacts [choiceWeight_nonneg hα ha hp hβ x c', le_rfl])
    (Finset.mem_univ c)
  simpa [hc] using hsingle

/-- Positive weight on a step choice `c` yields a strictly positive transition probability to
`nextState x c`. -/
theorem transitionMatrix_pos_of_choiceWeight_pos {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ∀ k, 0 ≤ a k)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1)
    {x : State N K} {c : StepChoice N K} (hc : 0 < choiceWeight α a p β x c) :
    0 < transitionMatrix N α a p β x (nextState x c) :=
  hc.trans_le (choiceWeight_le_transitionMatrix hα ha hp hβ rfl)

/-- Every entry of `transitionMatrix` is nonnegative under valid probability parameters. -/
theorem transitionMatrix_nonneg {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ∀ k, 0 ≤ a k)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) (x y : State N K) :
    0 ≤ transitionMatrix N α a p β x y := by
  rw [transitionMatrix_apply]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  split_ifs; exacts [choiceWeight_nonneg hα ha hp hβ x c, le_rfl]

/-- Pushing an observable `f` forward through one step of `transitionMatrix` equals summing
`f (nextState x c)` against `choiceWeight`. -/
theorem sum_transitionMatrix_mul {N K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (f : State N K → ℝ) (x : State N K) :
    ∑ y : State N K, transitionMatrix N α a p β x y * f y =
      ∑ c : StepChoice N K, choiceWeight α a p β x c * f (nextState x c) := by
  simp_rw [transitionMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [ite_mul]

/-- Each row of `transitionMatrix` sums to $1$ whenever $\sum_k a_k = 1$. -/
theorem sum_transitionMatrix_row {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ} (ha : ∑ k, a k = 1)
    (x : State N K) : ∑ y : State N K, transitionMatrix N α a p β x y = 1 := by
  have h := sum_transitionMatrix_mul α a p β (fun _ ↦ 1) x
  simp only [mul_one] at h
  exact h.trans (sum_choiceWeight_eq_one ha x)

/-- For $\alpha \in [0, 1]$, a probability distribution $a$ on `Fin K`, and hop/exit probabilities
in $[0, 1]$, `transitionMatrix` is row-stochastic. -/
theorem transitionMatrix_mem_rowStochastic {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) :
    transitionMatrix N α a p β ∈ Matrix.rowStochastic ℝ (State N K) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨transitionMatrix_nonneg hα ha.nonneg hp hβ, sum_transitionMatrix_row ha.sum_eq_one⟩

/-- Bundled `ℝ≥0` row-stochastic transition matrix associated to valid model parameters. -/
noncomputable def transitionMatrixNNReal (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) :
    Matrix.rowStochastic ℝ≥0 (State N K) :=
  ⟨Matrix.of fun x y ↦ Real.toNNReal (transitionMatrix N α a p β x y), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun x ↦ NNReal.coe_injective ?_⟩
    simp only [Matrix.of_apply, NNReal.coe_sum, NNReal.coe_one]
    refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans
      (sum_transitionMatrix_row (α := α) (p := p) (β := β) ha.sum_eq_one x)
    exact Real.coe_toNNReal _ (transitionMatrix_nonneg hα ha.nonneg hp hβ x y)⟩

/-- Unfolding formula for `transitionMatrixNNReal`. -/
theorem transitionMatrixNNReal_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) :
    (transitionMatrixNNReal N α a p β hα ha hp hβ).1 =
      Matrix.of fun x y ↦ Real.toNNReal (transitionMatrix N α a p β x y) := rfl

/-- Coercing an entry of `transitionMatrixNNReal` to `ℝ` recovers `transitionMatrix`. -/
@[simp, grind =] theorem coe_transitionMatrixNNReal_apply (N : ℕ) {K : ℕ} (α : ℝ)
    (a p β : Fin K → ℝ) (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) (x y : State N K) :
    ((transitionMatrixNNReal N α a p β hα ha hp hβ).1 x y : ℝ) =
      transitionMatrix N α a p β x y :=
  Real.coe_toNNReal _ (transitionMatrix_nonneg hα ha.nonneg hp hβ x y)

/-- Coercing an entry of the $t$-th power of `transitionMatrixNNReal` to `ℝ` recovers the $t$-th
matrix power of `transitionMatrix`. -/
theorem coe_transitionMatrixNNReal_pow_apply (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) (t : ℕ) (x y : State N K) :
    (((transitionMatrixNNReal N α a p β hα ha hp hβ ^ t).1 x y : ℝ≥0) : ℝ) =
      (transitionMatrix N α a p β ^ t) x y := by
  induction t generalizing x y with
  | zero =>
    change (((1 : Matrix (State N K) (State N K) ℝ≥0) x y : ℝ≥0) : ℝ) =
      (1 : Matrix (State N K) (State N K) ℝ) x y
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]
  | succ t ih =>
    rw [pow_succ, pow_succ]
    change ((((transitionMatrixNNReal N α a p β hα ha hp hβ ^ t).1 *
      (transitionMatrixNNReal N α a p β hα ha hp hβ).1) x y : ℝ≥0) : ℝ) = _
    rw [Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [NNReal.coe_mul, ih, coe_transitionMatrixNNReal_apply]

/-- Measure-theoretic Markov kernel on `State N K` associated to the synchronous heterogeneous
exclusion process via `Matrix.rowStochastic.toKernel`. -/
noncomputable def transitionKernel (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) :
    ProbabilityTheory.Kernel (State N K) (State N K) :=
  Matrix.rowStochastic.toKernel (transitionMatrixNNReal N α a p β hα ha hp hβ)

/-- Unfolding formula for `transitionKernel`. -/
theorem transitionKernel_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) :
    transitionKernel N α a p β hα ha hp hβ =
      Matrix.rowStochastic.toKernel (transitionMatrixNNReal N α a p β hα ha hp hβ) := rfl

instance instIsMarkovKernelTransitionKernel (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) :
    ProbabilityTheory.IsMarkovKernel (transitionKernel N α a p β hα ha hp hβ) :=
  inferInstanceAs (ProbabilityTheory.IsMarkovKernel (Matrix.rowStochastic.toKernel _))

/-- Transition matrix extracted from `transitionKernel`. -/
@[simp, grind =] theorem transitionKernel_toMatrix (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) :
    (transitionKernel N α a p β hα ha hp hβ).toMatrix =
      (transitionMatrixNNReal N α a p β hα ha hp hβ).1 :=
  Matrix.rowStochastic.toMatrix_toKernel _

/-- Real singleton mass of `transitionKernel` equals the corresponding entry of
`transitionMatrix`. -/
@[simp, grind =] theorem toReal_transitionKernel_apply_singleton (N : ℕ) {K : ℕ} (α : ℝ)
    (a p β : Fin K → ℝ) (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) (x y : State N K) :
    (transitionKernel N α a p β hα ha hp hβ x {y}).toReal =
      transitionMatrix N α a p β x y := by
  rw [transitionKernel, Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
    coe_transitionMatrixNNReal_apply]

/-- Real singleton mass of the $t$-step kernel iterate `(transitionKernel ...)^t` equals the
`(x, y)` entry of `transitionMatrix ^ t`. -/
@[simp, grind =] theorem toReal_transitionKernel_pow_apply_singleton (N : ℕ) {K : ℕ} (α : ℝ)
    (a p β : Fin K → ℝ) (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Icc 0 1) (hβ : ∀ k, β k ∈ Set.Icc 0 1) (t : ℕ) (x y : State N K) :
    (((transitionKernel N α a p β hα ha hp hβ) ^ t) x {y}).toReal =
      (transitionMatrix N α a p β ^ t) x y := by
  rw [transitionKernel, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.coe_toReal,
    coe_transitionMatrixNNReal_pow_apply]

/-- Homogeneous single-type transition matrix on `State N 1` with parameters $\alpha, p, \beta$. -/
noncomputable def singleTypeMatrix (N : ℕ) (α p β : ℝ) : Matrix (State N 1) (State N 1) ℝ :=
  transitionMatrix N α (fun _ : Fin 1 ↦ 1) (fun _ ↦ p) (fun _ ↦ β)

/-- Unfolding formula for `singleTypeMatrix`. -/
theorem singleTypeMatrix_def (N : ℕ) (α p β : ℝ) :
    singleTypeMatrix N α p β =
      transitionMatrix N α (fun _ : Fin 1 ↦ 1) (fun _ ↦ p) (fun _ ↦ β) := rfl

/-- `singleTypeMatrix` is row-stochastic when $\alpha, p, \beta \in [0, 1]$. -/
theorem singleTypeMatrix_mem_rowStochastic {N : ℕ} {α p β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hp : p ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) :
    singleTypeMatrix N α p β ∈ Matrix.rowStochastic ℝ (State N 1) :=
  transitionMatrix_mem_rowStochastic hα ProbabilityTheory.isProbDist_const_one
    (fun _ ↦ hp) (fun _ ↦ hβ)

/-! ### 3. Weighted Harmonic-Mean Rate and Auxiliary Single-Type System -/

/-- Weighted harmonic mean $\left(\sum_k a_k / r_k\right)^{-1}$ of type rates $r$ with respect to
arrival weights $a$. -/
noncomputable def harmonicRate {K : ℕ} (a r : Fin K → ℝ) : ℝ := (∑ k, a k / r k)⁻¹

/-- Unfolding formula for `harmonicRate`. -/
theorem harmonicRate_def {K : ℕ} (a r : Fin K → ℝ) : harmonicRate a r = (∑ k, a k / r k)⁻¹ := rfl

/-- `harmonicRate a r` is strictly positive for any probability distribution $a$ and strictly
positive rates $r_k > 0$. -/
theorem harmonicRate_pos {K : ℕ} {a r : Fin K → ℝ}
    (ha : ProbabilityTheory.IsProbDist a) (hr : ∀ k, 0 < r k) : 0 < harmonicRate a r := by
  obtain ⟨k₀, hk₀⟩ := ha.exists_pos
  rw [harmonicRate_def, inv_pos]
  exact Finset.sum_pos' (fun k _ ↦ div_nonneg (ha.nonneg k) (hr k).le)
    ⟨k₀, Finset.mem_univ k₀, div_pos hk₀ (hr k₀)⟩

/-- `harmonicRate a r` is at most $1$ when $a$ is a probability distribution and every
$r_k \in (0, 1]$. -/
theorem harmonicRate_le_one {K : ℕ} {a r : Fin K → ℝ}
    (ha : ProbabilityTheory.IsProbDist a) (hr : ∀ k, r k ∈ Set.Ioc 0 1) : harmonicRate a r ≤ 1 := by
  rw [harmonicRate_def]
  apply inv_le_one_of_one_le₀
  rw [← ha.sum_eq_one]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [le_div_iff₀ (hr k).1]; exact mul_le_of_le_one_right (ha.nonneg k) (hr k).2

/-- `harmonicRate a r` lies in $(0, 1]$ when $a$ is a probability distribution and every
$r_k \in (0, 1]$. -/
theorem harmonicRate_mem_Ioc {K : ℕ} {a r : Fin K → ℝ}
    (ha : ProbabilityTheory.IsProbDist a) (hr : ∀ k, r k ∈ Set.Ioc 0 1) :
    harmonicRate a r ∈ Set.Ioc 0 1 :=
  ⟨harmonicRate_pos ha fun k ↦ (hr k).1, harmonicRate_le_one ha hr⟩

/-- `harmonicRate a r` lies in $[0, 1]$ when $a$ is a probability distribution and every
$r_k \in (0, 1]$. -/
theorem harmonicRate_mem_Icc {K : ℕ} {a r : Fin K → ℝ}
    (ha : ProbabilityTheory.IsProbDist a) (hr : ∀ k, r k ∈ Set.Ioc 0 1) :
    harmonicRate a r ∈ Set.Icc 0 1 :=
  Set.Ioc_subset_Icc_self (harmonicRate_mem_Ioc ha hr)

/-- `harmonicRate a r` lies in $(0, 1)$ when $a$ is a probability distribution and every
$r_k \in (0, 1)$. -/
theorem harmonicRate_mem_Ioo {K : ℕ} {a r : Fin K → ℝ}
    (ha : ProbabilityTheory.IsProbDist a) (hr : ∀ k, r k ∈ Set.Ioo 0 1) :
    harmonicRate a r ∈ Set.Ioo 0 1 := by
  refine ⟨harmonicRate_pos ha fun k ↦ (hr k).1, ?_⟩
  obtain ⟨k₀, hk₀⟩ := ha.exists_pos
  rw [harmonicRate_def]
  apply inv_lt_one_of_one_lt₀
  rw [← ha.sum_eq_one]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · rw [le_div_iff₀ (hr k).1]; exact mul_le_of_le_one_right (ha.nonneg k) (hr k).2.le
  · rw [lt_div_iff₀ (hr k₀).1]; exact mul_lt_of_lt_one_right hk₀ (hr k₀).2

/-- On a constant rate vector `fun _ ↦ c`, `harmonicRate` evaluates to `c` whenever
$\sum_k a_k = 1$. -/
@[simp] theorem harmonicRate_const {K : ℕ} {a : Fin K → ℝ} (ha : ∑ k, a k = 1) (c : ℝ) :
    harmonicRate a (fun _ ↦ c) = c := by
  by_cases hc : c = 0
  · subst hc; simp [harmonicRate]
  · rw [harmonicRate_def, ← Finset.sum_div, ha, one_div, inv_inv]

/-- Normalization identity $\sum_k a_k \cdot \mathrm{harmonicRate}(a, r) / r_k = 1$ for any
probability distribution $a$ and strictly positive rates $r_k > 0$. -/
theorem sum_mul_harmonicRate_div_eq_one {K : ℕ} {a r : Fin K → ℝ}
    (ha : ProbabilityTheory.IsProbDist a) (hr : ∀ k, 0 < r k) :
    ∑ k, a k * harmonicRate a r / r k = 1 := by
  have hpos := harmonicRate_pos ha hr
  have hsum_ne : (∑ k, a k / r k) ≠ 0 := fun hzero ↦ by
    rw [harmonicRate_def, hzero, inv_zero] at hpos; exact lt_irrefl 0 hpos
  calc
    ∑ k, a k * harmonicRate a r / r k = (∑ k, a k / r k) * harmonicRate a r := by
      simp_rw [mul_div_right_comm]; rw [← Finset.sum_mul]
    _ = 1 := by rw [harmonicRate_def, mul_inv_cancel₀ hsum_ne]

/-- Transition matrix of the auxiliary single-type system $S^*$ on `State N 1` with hop rate
`harmonicRate a p` and exit rate `harmonicRate a β`. -/
noncomputable def auxTransitionMatrix (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) :
    Matrix (State N 1) (State N 1) ℝ :=
  singleTypeMatrix N α (harmonicRate a p) (harmonicRate a β)

/-- Unfolding formula for `auxTransitionMatrix`. -/
theorem auxTransitionMatrix_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) :
    auxTransitionMatrix N α a p β =
      singleTypeMatrix N α (harmonicRate a p) (harmonicRate a β) := rfl

/-- `auxTransitionMatrix` is row-stochastic when $\alpha \in [0, 1]$, $a$ is a probability
distribution, and $p_k, \beta_k \in (0, 1]$. -/
theorem auxTransitionMatrix_mem_rowStochastic {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : ProbabilityTheory.IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    auxTransitionMatrix N α a p β ∈ Matrix.rowStochastic ℝ (State N 1) :=
  singleTypeMatrix_mem_rowStochastic hα (harmonicRate_mem_Icc ha hp) (harmonicRate_mem_Icc ha hβ)

/-! ### 4. Stationary Distributions, Cell Densities, Flow Rates, and Current Conservation -/

/-- Canonical stationary distribution of system $S$, equal to the unique stationary probability
distribution when one exists and to $0$ otherwise. -/
noncomputable def stationaryDist (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) : State N K → ℝ := by
  classical
  exact if h : ∃! π : State N K → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* transitionMatrix N α a p β = π
    then h.choose else 0

/-- Unfolding characterization of `stationaryDist` when a unique stationary probability
distribution exists. -/
theorem stationaryDist_eq_choose_of_existsUnique {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (h : ∃! π : State N K → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* transitionMatrix N α a p β = π) :
    stationaryDist N α a p β = h.choose := by
  unfold stationaryDist
  classical
  split_ifs
  rfl

/-- When a unique stationary probability distribution exists, `stationaryDist` is a probability
distribution. -/
theorem isProbDist_stationaryDist_of_existsUnique {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (h : ∃! π : State N K → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* transitionMatrix N α a p β = π) :
    ProbabilityTheory.IsProbDist (stationaryDist N α a p β) := by
  rw [stationaryDist_eq_choose_of_existsUnique h]; exact h.choose_spec.1.1

/-- When a unique stationary probability distribution exists, `stationaryDist` satisfies
$\pi Q = \pi$. -/
theorem stationaryDist_vecMul_of_existsUnique {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (h : ∃! π : State N K → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* transitionMatrix N α a p β = π) :
    stationaryDist N α a p β ᵥ* transitionMatrix N α a p β = stationaryDist N α a p β := by
  rw [stationaryDist_eq_choose_of_existsUnique h]; exact h.choose_spec.1.2

/-- Any stationary probability distribution equals `stationaryDist` once uniqueness holds. -/
theorem eq_stationaryDist_of_stationary {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (h : ∃! π : State N K → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* transitionMatrix N α a p β = π)
    {π : State N K → ℝ} (hπ : ProbabilityTheory.IsProbDist π)
    (hstat : π ᵥ* transitionMatrix N α a p β = π) :
    π = stationaryDist N α a p β := by
  rw [stationaryDist_eq_choose_of_existsUnique h]; exact h.choose_spec.2 π ⟨hπ, hstat⟩

/-- Equivalence between $\pi Q = \pi$ and the off-diagonal balance system
$\pi(x) \sum_{y \ne x} Q(x, y) = \sum_{y \ne x} \pi(y) Q(y, x)$ whenever $\sum_k a_k = 1$. -/
theorem vecMul_transitionMatrix_eq_iff_offDiag {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (ha : ∑ k, a k = 1) (π : State N K → ℝ) :
    π ᵥ* transitionMatrix N α a p β = π ↔
      ∀ x : State N K,
        π x * (∑ y ∈ Finset.univ.erase x, transitionMatrix N α a p β x y) =
          ∑ y ∈ Finset.univ.erase x, π y * transitionMatrix N α a p β y x := by
  rw [funext_iff]
  refine forall_congr' fun x ↦ ?_
  have hrow := sum_transitionMatrix_row (N := N) (α := α) (p := p) (β := β) ha x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hrow
  have hoff : ∑ y ∈ Finset.univ.erase x, transitionMatrix N α a p β x y =
      1 - transitionMatrix N α a p β x x := by linarith
  simp only [Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hoff]
  constructor <;> intro h <;> linarith

/-- Canonical stationary distribution of the auxiliary single-type system $S^*$. -/
noncomputable def auxStationaryDist (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) : State N 1 → ℝ :=
  stationaryDist N α (fun _ : Fin 1 ↦ 1) (fun _ ↦ harmonicRate a p) (fun _ ↦ harmonicRate a β)

/-- Unfolding formula for `auxStationaryDist`. -/
theorem auxStationaryDist_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) :
    auxStationaryDist N α a p β =
      stationaryDist N α (fun _ : Fin 1 ↦ 1) (fun _ ↦ harmonicRate a p)
        (fun _ ↦ harmonicRate a β) := rfl

/-- Stationary occupancy probability (particle density) $\rho_i$ of cell $i$ in system $S$. -/
noncomputable def cellDensity (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (i : Fin N) : ℝ :=
  ∑ x : State N K, if x i = 0 then 0 else stationaryDist N α a p β x

/-- Unfolding formula for `cellDensity`. -/
theorem cellDensity_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (i : Fin N) :
    cellDensity N α a p β i =
      ∑ x : State N K, if x i = 0 then 0 else stationaryDist N α a p β x := rfl

/-- Stationary occupancy probability (particle density) $\rho_i^*$ of cell $i$ in system $S^*$. -/
noncomputable def auxCellDensity (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (i : Fin N) : ℝ :=
  cellDensity N α (fun _ : Fin 1 ↦ 1) (fun _ ↦ harmonicRate a p) (fun _ ↦ harmonicRate a β) i

/-- Unfolding formula for `auxCellDensity`. -/
theorem auxCellDensity_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (i : Fin N) :
    auxCellDensity N α a p β i =
      cellDensity N α (fun _ : Fin 1 ↦ 1) (fun _ ↦ harmonicRate a p)
        (fun _ ↦ harmonicRate a β) i := rfl

/-- Coarse-grained fiber decomposition of `cellDensity`. -/
theorem cellDensity_eq_sum_coarseGrainSet (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (i : Fin N) :
    cellDensity N α a p β i =
      ∑ xStar : State N 1,
        if xStar i = 0 then 0
        else ∑ x ∈ coarseGrainSet (K := K) xStar, stationaryDist N α a p β x := by
  rw [cellDensity_def, ← sum_coarseGrainSet_eq_sum]
  refine Finset.sum_congr rfl fun xStar _ ↦ ?_
  by_cases hxStar : xStar i = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxStar h]
    exact Finset.sum_eq_zero fun x hx ↦ by
      simp [(apply_eq_zero_iff_of_mem_coarseGrainSet hx i).mpr hxStar]
  · simp only [hxStar, ↓reduceIte]
    exact Finset.sum_congr rfl fun x hx ↦ by
      simp [mt (apply_eq_zero_iff_of_mem_coarseGrainSet hx i).mp hxStar]

/-- If the stationary probabilities of system $S$ sum over every coarse-grained fiber $G(x^*)$ to
`auxStationaryDist xStar`, then all cell densities of $S$ and $S^*$ coincide. -/
theorem cellDensity_eq_auxCellDensity_of_sum_coarseGrainSet {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hG : ∀ xStar : State N 1,
      (∑ x ∈ coarseGrainSet (K := K) xStar, stationaryDist N α a p β x) =
        auxStationaryDist N α a p β xStar)
    (i : Fin N) : cellDensity N α a p β i = auxCellDensity N α a p β i := by
  rw [cellDensity_eq_sum_coarseGrainSet, auxCellDensity_def, cellDensity_def]
  exact Finset.sum_congr rfl fun xStar _ ↦ by rw [hG xStar, auxStationaryDist_def]

/-- Stationary entry flow rate $J$ of particles entering cell $0$ of system $S$. -/
noncomputable def entryFlowRate (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) : ℝ :=
  if hN : 0 < N then
    ∑ x : State N K, if x ⟨0, hN⟩ = 0 then α * stationaryDist N α a p β x else 0
  else 0

/-- Unfolding formula for `entryFlowRate`. -/
theorem entryFlowRate_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) :
    entryFlowRate N α a p β =
      if hN : 0 < N then
        ∑ x : State N K, if x ⟨0, hN⟩ = 0 then α * stationaryDist N α a p β x else 0
      else 0 := rfl

/-- Stationary internal section flow rate across bond `b : Fin (N - 1)` in system $S$. -/
noncomputable def sectionFlowRate (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (b : Fin (N - 1)) : ℝ :=
  ∑ x : State N K,
    if x ⟨b.1 + 1, by omega⟩ = 0 then
      Fin.cases 0 (fun k ↦ p k * stationaryDist N α a p β x) (x ⟨b.1, by omega⟩)
    else 0

/-- Unfolding formula for `sectionFlowRate`. -/
theorem sectionFlowRate_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (b : Fin (N - 1)) :
    sectionFlowRate N α a p β b =
      ∑ x : State N K,
        if x ⟨b.1 + 1, by omega⟩ = 0 then
          Fin.cases 0 (fun k ↦ p k * stationaryDist N α a p β x) (x ⟨b.1, by omega⟩)
        else 0 := rfl

/-- Stationary exit flow rate of particles leaving cell $N - 1$ of system $S$. -/
noncomputable def exitFlowRate (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) : ℝ :=
  if hN : 0 < N then
    ∑ x : State N K, Fin.cases 0 (fun k ↦ β k * stationaryDist N α a p β x) (x ⟨N - 1, by omega⟩)
  else 0

/-- Unfolding formula for `exitFlowRate`. -/
theorem exitFlowRate_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) :
    exitFlowRate N α a p β =
      if hN : 0 < N then
        ∑ x : State N K,
          Fin.cases 0 (fun k ↦ β k * stationaryDist N α a p β x) (x ⟨N - 1, by omega⟩)
      else 0 := rfl

/-- Stationary particle flow rate $J^*$ of the auxiliary single-type system $S^*$. -/
noncomputable def auxFlowRate (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) : ℝ :=
  entryFlowRate N α (fun _ : Fin 1 ↦ 1) (fun _ ↦ harmonicRate a p) (fun _ ↦ harmonicRate a β)

/-- Unfolding formula for `auxFlowRate`. -/
theorem auxFlowRate_def (N : ℕ) {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) :
    auxFlowRate N α a p β =
      entryFlowRate N α (fun _ : Fin 1 ↦ 1) (fun _ ↦ harmonicRate a p)
        (fun _ ↦ harmonicRate a β) := rfl

/-! ### 5. General-$N$, General-$K$ Stationary Flow Identities -/

private noncomputable def occIndicator {K : ℕ} (v : Fin (K + 1)) : ℝ := if v = 0 then 0 else 1

private noncomputable def cellInflowWeight {N K : ℕ} (α : ℝ) (p : Fin K → ℝ)
    (x : State N K) (j : Fin N) : ℝ :=
  if x j = 0 then
    if hprev : 0 < j.1 then Fin.cases 0 p (x ⟨j.1 - 1, by omega⟩) else α
  else 0

private noncomputable def cellOutflowWeight {N K : ℕ} (p β : Fin K → ℝ)
    (x : State N K) (j : Fin N) : ℝ :=
  if hnext : j.1 + 1 < N then
    if x ⟨j.1 + 1, hnext⟩ = 0 then Fin.cases 0 p (x j) else 0
  else Fin.cases 0 β (x j)

private theorem sum_choiceWeight_mul_fst {N K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (x : State N K) (f : Fin (K + 1) → ℝ) :
    ∑ c : StepChoice N K, choiceWeight α a p β x c * f c.1 =
      ∑ arr : Fin (K + 1), arrivalWeight α a x arr * f arr := by
  change ∑ c : Fin (K + 1) × (Fin (N - 1) → Bool) × Bool, choiceWeight α a p β x c * f c.1 = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun arr _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hfactor : ∀ hop : Fin (N - 1) → Bool, ∀ ext : Bool,
      choiceWeight α a p β x (arr, hop, ext) * f arr =
        (arrivalWeight α a x arr * f arr) *
          (∏ b : Fin (N - 1), hopWeight p x b (hop b)) * exitWeight β x ext :=
    fun _ _ ↦ by simp only [choiceWeight]; ring
  simp_rw [hfactor, ← Finset.mul_sum, sum_exitWeight_eq_one, mul_one, ← Finset.mul_sum,
    sum_prod_hopWeight_eq_one, mul_one]

private theorem sum_prod_hopWeight_mul_apply {N K : ℕ} (p : Fin K → ℝ) (x : State N K)
    (b₀ : Fin (N - 1)) (f : Bool → ℝ) :
    (∑ hop : Fin (N - 1) → Bool, (∏ b : Fin (N - 1), hopWeight p x b (hop b)) * f (hop b₀)) =
      ∑ h : Bool, hopWeight p x b₀ h * f h := by
  let g : Fin (N - 1) → Bool → ℝ := fun b h ↦
    if b = b₀ then hopWeight p x b h * f h else hopWeight p x b h
  have hprod : ∀ hop : Fin (N - 1) → Bool,
      (∏ b : Fin (N - 1), hopWeight p x b (hop b)) * f (hop b₀) = ∏ b, g b (hop b) := fun hop ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun b ↦ g b (hop b)) (Finset.mem_univ b₀),
      ← Finset.mul_prod_erase Finset.univ (fun b ↦ hopWeight p x b (hop b)) (Finset.mem_univ b₀)]
    have herase : (∏ b ∈ Finset.univ.erase b₀, g b (hop b)) =
        ∏ b ∈ Finset.univ.erase b₀, hopWeight p x b (hop b) :=
      Finset.prod_congr rfl fun b hb ↦ by simp [g, (Finset.mem_erase.mp hb).1]
    rw [herase]; simp only [g, ↓reduceIte]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum, Finset.prod_eq_single b₀]
  · simp [g]
  · intro b _ hne
    have hgb : ∀ h, g b h = hopWeight p x b h := fun h ↦ by simp [g, hne]
    simp_rw [hgb]; exact sum_hopWeight_eq_one p x b
  · intro habs; exact absurd (Finset.mem_univ b₀) habs

private theorem sum_choiceWeight_mul_hop {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (ha : ∑ k, a k = 1) (x : State N K) (b₀ : Fin (N - 1)) (f : Bool → ℝ) :
    ∑ c : StepChoice N K, choiceWeight α a p β x c * f (c.2.1 b₀) =
      ∑ h : Bool, hopWeight p x b₀ h * f h := by
  change ∑ c : Fin (K + 1) × (Fin (N - 1) → Bool) × Bool,
    choiceWeight α a p β x c * f (c.2.1 b₀) = _
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have hfactor : ∀ arr : Fin (K + 1), ∀ hop : Fin (N - 1) → Bool, ∀ ext : Bool,
      choiceWeight α a p β x (arr, hop, ext) * f (hop b₀) =
        arrivalWeight α a x arr *
          ((∏ b : Fin (N - 1), hopWeight p x b (hop b)) * f (hop b₀)) * exitWeight β x ext :=
    fun _ _ _ ↦ by simp only [choiceWeight]; ring
  simp_rw [hfactor, ← Finset.mul_sum, sum_exitWeight_eq_one, mul_one, ← Finset.mul_sum,
    sum_prod_hopWeight_mul_apply]
  rw [← Finset.sum_mul, sum_arrivalWeight_eq_one ha, one_mul]

private theorem sum_choiceWeight_mul_ext {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (ha : ∑ k, a k = 1) (x : State N K) (f : Bool → ℝ) :
    ∑ c : StepChoice N K, choiceWeight α a p β x c * f c.2.2 =
      ∑ e : Bool, exitWeight β x e * f e := by
  change ∑ c : Fin (K + 1) × (Fin (N - 1) → Bool) × Bool, choiceWeight α a p β x c * f c.2.2 = _
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have hfactor : ∀ arr : Fin (K + 1), ∀ hop : Fin (N - 1) → Bool, ∀ ext : Bool,
      choiceWeight α a p β x (arr, hop, ext) * f ext =
        arrivalWeight α a x arr * (∏ b : Fin (N - 1), hopWeight p x b (hop b)) *
          (exitWeight β x ext * f ext) :=
    fun _ _ _ ↦ by simp only [choiceWeight]; ring
  simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_prod_hopWeight_eq_one, mul_one]
  rw [sum_arrivalWeight_eq_one ha, one_mul]

private theorem sum_choiceWeight_occIndicator_nextState {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (ha : ∑ k, a k = 1) (x : State N K) (j : Fin N) :
    ∑ c : StepChoice N K, choiceWeight α a p β x c * occIndicator (nextState x c j) =
      occIndicator (x j) + cellInflowWeight α p x j - cellOutflowWeight p β x j := by
  have hj_lt : j.1 < N := j.isLt
  by_cases hxj : x j = 0
  · have hout : cellOutflowWeight p β x j = 0 := by
      unfold cellOutflowWeight; split_ifs <;> simp [hxj]
    by_cases hprev : 0 < j.1
    · let b₀ : Fin (N - 1) := ⟨j.1 - 1, by omega⟩
      let iPrev : Fin N := ⟨j.1 - 1, by omega⟩
      have hstep : ∀ c : StepChoice N K,
          occIndicator (nextState x c j) =
            occIndicator (if c.2.1 b₀ = true then x iPrev else 0) :=
        fun c ↦ by simp [nextState, hxj, hprev, b₀, iPrev]
      simp_rw [hstep]
      rw [sum_choiceWeight_mul_hop ha x b₀
        (fun h ↦ occIndicator (if h = true then x iPrev else 0)), Fintype.sum_bool, hout]
      have hb1 : (⟨b₀.1 + 1, by omega⟩ : Fin N) = j := by ext; simp [b₀]; omega
      have hb0 : (⟨b₀.1, by omega⟩ : Fin N) = iPrev := rfl
      have hiPrev : (⟨j.1 - 1, by omega⟩ : Fin N) = iPrev := rfl
      simp only [occIndicator, hxj, ↓reduceIte, cellInflowWeight, hprev, ↓reduceDIte,
        hopWeight, hb1, hb0, hiPrev]
      rcases Fin.eq_zero_or_eq_succ (x iPrev) with h0 | ⟨k, hk⟩
      · simp [h0]
      · simp [hk, Fin.succ_ne_zero]
    · have hj0 : j.1 = 0 := by omega
      have hN : 0 < N := by omega
      have hj_eq : (⟨0, hN⟩ : Fin N) = j := by ext; exact hj0.symm
      have hx0 : x ⟨0, hN⟩ = 0 := by rw [hj_eq]; exact hxj
      have hstep : ∀ c : StepChoice N K, occIndicator (nextState x c j) = occIndicator c.1 :=
        fun c ↦ by simp [nextState, hxj, hprev]
      simp_rw [hstep]
      rw [sum_choiceWeight_mul_fst, Fin.sum_univ_succ, hout]
      simp [arrivalWeight, hN, hx0, occIndicator, cellInflowWeight, hxj, hprev,
        Fin.succ_ne_zero, ← Finset.mul_sum, ha]
  · obtain ⟨k, hxk⟩ := Fin.eq_succ_of_ne_zero hxj
    have hin : cellInflowWeight α p x j = 0 := by simp [cellInflowWeight, hxj]
    by_cases hnext : j.1 + 1 < N
    · let b₁ : Fin (N - 1) := ⟨j.1, by omega⟩
      have hstep : ∀ c : StepChoice N K,
          occIndicator (nextState x c j) =
            occIndicator (if x ⟨j.1 + 1, hnext⟩ = 0 ∧ c.2.1 b₁ = true then 0 else k.succ) :=
        fun c ↦ by simp [nextState, hnext, hxk, b₁]
      simp_rw [hstep]
      rw [sum_choiceWeight_mul_hop ha x b₁
        (fun h ↦ occIndicator (if x ⟨j.1 + 1, hnext⟩ = 0 ∧ h = true then 0 else k.succ)),
        Fintype.sum_bool, hin]
      have hb1_curr : (⟨b₁.1, by omega⟩ : Fin N) = j := rfl
      have hb1_next : (⟨b₁.1 + 1, by omega⟩ : Fin N) = ⟨j.1 + 1, hnext⟩ := rfl
      by_cases hxnext : x ⟨j.1 + 1, hnext⟩ = 0 <;>
        simp [hopWeight, hb1_curr, hb1_next, hxk, hxnext, occIndicator, cellOutflowWeight, hnext,
          Fin.succ_ne_zero]
    · have hN : 0 < N := by omega
      have hj_last : (⟨N - 1, by omega⟩ : Fin N) = j := by ext; simp; omega
      have hstep : ∀ c : StepChoice N K,
          occIndicator (nextState x c j) = occIndicator (if c.2.2 = true then 0 else k.succ) :=
        fun c ↦ by simp [nextState, hnext, hxk]
      simp_rw [hstep]
      rw [sum_choiceWeight_mul_ext ha x
        (fun e ↦ occIndicator (if e = true then 0 else k.succ)), Fintype.sum_bool, hin]
      simp [exitWeight, hN, hj_last, hxk, occIndicator, cellOutflowWeight, hnext,
        Fin.succ_ne_zero]

private theorem sum_cellOutflowWeight_eq_sum_cellInflowWeight {N K : ℕ} {α : ℝ}
    {a p β : Fin K → ℝ} (ha : ∑ k, a k = 1) {π : State N K → ℝ}
    (hstat : π ᵥ* transitionMatrix N α a p β = π) (j : Fin N) :
    ∑ x : State N K, cellOutflowWeight p β x j * π x =
      ∑ x : State N K, cellInflowWeight α p x j * π x := by
  have hlhs : ∑ x : State N K, π x *
        (∑ c : StepChoice N K, choiceWeight α a p β x c * occIndicator (nextState x c j)) =
      ∑ y : State N K, π y * occIndicator (y j) := by
    simp_rw [← sum_transitionMatrix_mul α a p β (fun y ↦ occIndicator (y j)), Finset.mul_sum,
      ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul]
    have hvy := congrFun hstat y
    simp only [Matrix.vecMul, dotProduct] at hvy
    rw [hvy]
  have hrhs : ∑ x : State N K, π x *
        (∑ c : StepChoice N K, choiceWeight α a p β x c * occIndicator (nextState x c j)) =
      (∑ x : State N K, π x * occIndicator (x j)) +
        (∑ x : State N K, cellInflowWeight α p x j * π x) -
        (∑ x : State N K, cellOutflowWeight p β x j * π x) := by
    simp_rw [sum_choiceWeight_occIndicator_nextState ha _ j]
    have hlin : ∀ x : State N K,
        π x * (occIndicator (x j) + cellInflowWeight α p x j - cellOutflowWeight p β x j) =
          (π x * occIndicator (x j) + cellInflowWeight α p x j * π x) -
            cellOutflowWeight p β x j * π x := fun _ ↦ by ring
    simp_rw [hlin, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

private theorem sum_cellInflowWeight_eq_entry {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (ha : ∑ k, a k = 1) {π : State N K → ℝ}
    (hstat : π ᵥ* transitionMatrix N α a p β = π) (m : ℕ) (hm : m < N) :
    ∑ x : State N K, cellInflowWeight α p x ⟨m, hm⟩ * π x =
      ∑ x : State N K, cellInflowWeight α p x ⟨0, by omega⟩ * π x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm_lt : m < N := by omega
    have hlink : ∀ x : State N K,
        cellInflowWeight α p x ⟨m + 1, hm⟩ = cellOutflowWeight p β x ⟨m, hm_lt⟩ := fun x ↦ by
      have hpos : 0 < m + 1 := by omega
      simp [cellInflowWeight, cellOutflowWeight, hpos, hm]
    simp_rw [hlink]
    rw [sum_cellOutflowWeight_eq_sum_cellInflowWeight ha hstat ⟨m, hm_lt⟩, ih hm_lt]

private theorem entryFlowRate_eq_sum_cellInflowWeight {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hN : 0 < N) :
    entryFlowRate N α a p β =
      ∑ x : State N K, cellInflowWeight α p x ⟨0, hN⟩ * stationaryDist N α a p β x := by
  rw [entryFlowRate_def]
  split_ifs
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [cellInflowWeight, lt_irrefl, ↓reduceDIte]
  split_ifs <;> simp

/-- For $N > 0$ and a unique stationary probability distribution, the entry flow rate satisfies
$J = \alpha (1 - \rho_0)$. -/
theorem entryFlowRate_eq_alpha_mul_one_sub_cellDensity {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hN : 0 < N)
    (huniq : ∃! π : State N K → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* transitionMatrix N α a p β = π) :
    entryFlowRate N α a p β = α * (1 - cellDensity N α a p β ⟨0, hN⟩) := by
  have hsum := (isProbDist_stationaryDist_of_existsUnique huniq).sum_eq_one
  rw [entryFlowRate_def]
  split_ifs
  rw [cellDensity_def, ← hsum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ⟨0, hN⟩ = 0 <;> simp [hx]

/-- For $N > 0$ and a unique stationary probability distribution of the auxiliary system $S^*$, the
auxiliary flow rate satisfies $J^* = \alpha (1 - \rho_0^*)$. -/
theorem auxFlowRate_eq_alpha_mul_one_sub_auxCellDensity {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hN : 0 < N)
    (huniq : ∃! π : State N 1 → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* auxTransitionMatrix N α a p β = π) :
    auxFlowRate N α a p β = α * (1 - auxCellDensity N α a p β ⟨0, hN⟩) :=
  entryFlowRate_eq_alpha_mul_one_sub_cellDensity hN huniq

/-- General-$N$, general-$K$ stationary current conservation across internal bonds: for every bond
`b : Fin (N - 1)`, `sectionFlowRate` equals `entryFlowRate`. -/
theorem sectionFlowRate_eq_entryFlowRate {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (ha : ProbabilityTheory.IsProbDist a)
    (huniq : ∃! π : State N K → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* transitionMatrix N α a p β = π)
    (b : Fin (N - 1)) :
    sectionFlowRate N α a p β b = entryFlowRate N α a p β := by
  have hb_isLt : b.1 < N - 1 := b.isLt
  have hN : 0 < N := by omega
  have hb_lt : b.1 < N := by omega
  have hb_succ : b.1 + 1 < N := by omega
  have hstat := stationaryDist_vecMul_of_existsUnique huniq
  have hsec : sectionFlowRate N α a p β b =
      ∑ x : State N K, cellOutflowWeight p β x ⟨b.1, hb_lt⟩ * stationaryDist N α a p β x := by
    rw [sectionFlowRate_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [cellOutflowWeight, hb_succ, ↓reduceDIte]
    split_ifs with hxnext
    · refine Fin.cases ?_ ?_ (x ⟨b.1, hb_lt⟩) <;> simp
    · simp
  rw [hsec, entryFlowRate_eq_sum_cellInflowWeight hN,
    sum_cellOutflowWeight_eq_sum_cellInflowWeight ha.sum_eq_one hstat,
    sum_cellInflowWeight_eq_entry ha.sum_eq_one hstat b.1 hb_lt]

/-- General-$N$, general-$K$ stationary current conservation between entry and exit:
`exitFlowRate` equals `entryFlowRate`. -/
theorem exitFlowRate_eq_entryFlowRate {N K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (ha : ProbabilityTheory.IsProbDist a)
    (huniq : ∃! π : State N K → ℝ,
      ProbabilityTheory.IsProbDist π ∧ π ᵥ* transitionMatrix N α a p β = π) :
    exitFlowRate N α a p β = entryFlowRate N α a p β := by
  by_cases hN : 0 < N
  · have hlast : N - 1 < N := by omega
    have hnotlt : ¬ (N - 1) + 1 < N := by omega
    have hstat := stationaryDist_vecMul_of_existsUnique huniq
    have hexit : exitFlowRate N α a p β =
        ∑ x : State N K,
          cellOutflowWeight p β x ⟨N - 1, hlast⟩ * stationaryDist N α a p β x := by
      rw [exitFlowRate_def]
      split_ifs
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [cellOutflowWeight, hnotlt, ↓reduceDIte]
      refine Fin.cases ?_ ?_ (x ⟨N - 1, hlast⟩) <;> simp
    rw [hexit, entryFlowRate_eq_sum_cellInflowWeight hN,
      sum_cellOutflowWeight_eq_sum_cellInflowWeight ha.sum_eq_one hstat,
      sum_cellInflowWeight_eq_entry ha.sum_eq_one hstat (N - 1) hlast]
  · simp [exitFlowRate, entryFlowRate, hN]

end Papers.arxiv_2411_12419
