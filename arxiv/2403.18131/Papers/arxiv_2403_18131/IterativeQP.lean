module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Andre Luiz P. de Lima,
   Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, "Convergence of Iterative Quadratic
   Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems", arXiv:2403.18131 (v1),
   https://arxiv.org/abs/2403.18131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_18131.LinearizationDiscretization
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact

/-!
# Two-Stage Iterative Quadratic Programming for Bilinear Ensemble Transfer

This module formalizes the recursive state-transition rollout, the condensed terminal
sensitivity matrix $H$, the discrete box and slew-rate control constraints, and the two-stage
iterative quadratic programming (IQP) subproblems from Section IV (`\label{sec:sqp}`) of Luke S.
Baker, Andre Luiz P. de Lima, Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, *"Convergence of
Iterative Quadratic Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems"*
(`arXiv:2403.18131v1`), in Lean with standard Lean axioms.

## Main declarations

* **Recursive rollout and terminal sensitivity matrix (`\eqref{eq:evolution_recursion}`,
  `\eqref{eq:H}`)**:
  - `Papers.«arxiv-2403.18131».IterativeQP.stateTransitionProd`,
    `Papers.«arxiv-2403.18131».IterativeQP.stateTransitionProd_self`,
    `Papers.«arxiv-2403.18131».IterativeQP.stateTransitionProd_succ`.
  - `Papers.«arxiv-2403.18131».IterativeQP.discThenLinRolloutFrom`,
    `Papers.«arxiv-2403.18131».IterativeQP.discThenLinRolloutFrom_eq_sum`,
    `Papers.«arxiv-2403.18131».IterativeQP.discThenLinRollout_eq_sum`.
  - `Papers.«arxiv-2403.18131».IterativeQP.evolutionMatrixH`,
    `Papers.«arxiv-2403.18131».IterativeQP.discThenLinRollout_last_eq_evolutionMatrixH_mulVec`.
* **Discrete control constraints and time-step weighting
  (`\eqref{eq:control_inequalities_discrete}`)**:
  - `Papers.«arxiv-2403.18131».IterativeQP.IsDiscreteControlFeasible`,
    `Papers.«arxiv-2403.18131».IterativeQP.IsDiscretePerturbationFeasible`,
    `Papers.«arxiv-2403.18131».IterativeQP.zero_mem_discretePerturbationFeasible`,
    `Papers.«arxiv-2403.18131».IterativeQP.convex_discretePerturbationFeasible`,
    `Papers.«arxiv-2403.18131».IterativeQP.isCompact_discretePerturbationFeasible`.
  - `Papers.«arxiv-2403.18131».IterativeQP.stepWeightMatrix`,
    `Papers.«arxiv-2403.18131».IterativeQP.stepWeightMatrix_apply`,
    `Papers.«arxiv-2403.18131».IterativeQP.norm_toLp_stepWeightMatrix_mulVec_sq`,
    `Papers.«arxiv-2403.18131».IterativeQP.stepWeightMatrix_mulVec_eq_zero_iff`.
* **Stage 1 steering QP (`\eqref{eq:ocp_discrete_min_term}`)**:
  - `Papers.«arxiv-2403.18131».IterativeQP.stage1Objective`,
    `Papers.«arxiv-2403.18131».IterativeQP.stage1RegParam`,
    `Papers.«arxiv-2403.18131».IterativeQP.IsStage1Terminated`,
    `Papers.«arxiv-2403.18131».IterativeQP.strictConvexOn_stage1Objective`,
    `Papers.«arxiv-2403.18131».IterativeQP.existsUnique_stage1Minimizer`,
    `Papers.«arxiv-2403.18131».IterativeQP.stage1Minimizer_terminalResidual_le`,
    `Papers.«arxiv-2403.18131».IterativeQP.stage1Minimizer_terminalResidual_lt`.
* **Stage 2 minimum-energy QP (`\eqref{eq:ocp_discrete_min_energy}`)**:
  - `Papers.«arxiv-2403.18131».IterativeQP.stage2Objective`,
    `Papers.«arxiv-2403.18131».IterativeQP.IsStage2LinearizedTerminalInvariant`,
    `Papers.«arxiv-2403.18131».IterativeQP.IsStage2Feasible`,
    `Papers.«arxiv-2403.18131».IterativeQP.stage2RegUpdate`,
    `Papers.«arxiv-2403.18131».IterativeQP.IsStage2Terminated`,
    `Papers.«arxiv-2403.18131».IterativeQP.stage2LinearizedTerminalInvariant_iff_terminal_eq`,
    `Papers.«arxiv-2403.18131».IterativeQP.strictConvexOn_stage2Objective`,
    `Papers.«arxiv-2403.18131».IterativeQP.existsUnique_stage2Minimizer`,
    `Papers.«arxiv-2403.18131».IterativeQP.stage2Minimizer_weightedNorm_le`,
    `Papers.«arxiv-2403.18131».IterativeQP.stage2Minimizer_weightedNorm_lt`.

## Source correspondence

Coverage of Section IV of `main.tex`:
- `\label{sec:sqp}`, `\label{eq:evolution_recursion}` (recursive elimination of intermediate
  state perturbations): `stateTransitionProd`, `discThenLinRolloutFrom_eq_sum`,
  `discThenLinRollout_eq_sum`.
- `\label{eq:H}` (condensed terminal sensitivity matrix $H$): `evolutionMatrixH`,
  `discThenLinRollout_last_eq_evolutionMatrixH_mulVec`.
- `\label{eq:control_inequalities_discrete}` (discrete amplitude and slew-rate inequalities):
  `IsDiscreteControlFeasible`, `IsDiscretePerturbationFeasible`,
  `convex_discretePerturbationFeasible`, `isCompact_discretePerturbationFeasible`.
- `\label{eq:ocp_discrete_min_term}` (Stage 1 terminal-error minimization QP with step penalty
  $\lambda \|\Lambda \delta u\|^2$ and update $\lambda = \lambda_0 \|P(\overline x_K - x_T)\|^2$):
  `stepWeightMatrix`, `stage1Objective`, `stage1RegParam`, `IsStage1Terminated`,
  `strictConvexOn_stage1Objective`, `existsUnique_stage1Minimizer`,
  `stage1Minimizer_terminalResidual_lt`.
- `\label{eq:ocp_discrete_min_energy}` (Stage 2 minimum-energy QP subject to $P H \delta u = 0$
  and adaptive regularization $\mu \leftarrow 0.9\mu$): `stage2Objective`,
  `IsStage2LinearizedTerminalInvariant`, `IsStage2Feasible`, `stage2RegUpdate`,
  `IsStage2Terminated`, `strictConvexOn_stage2Objective`, `existsUnique_stage2Minimizer`,
  `stage2Minimizer_weightedNorm_lt`.

## Formalization notes

None.
-/

public section

open Set
open scoped Matrix Kronecker

namespace Papers.arxiv_2403_18131

namespace IterativeQP

open Discretization

/-! ### Recursive State-Transition Products and Condensed Sensitivity Matrix $H$ -/

section CondensedRollout

/-- Ordered left-product `∏ l ∈ [j, k), A_l = A_{k-1} * ⋯ * A_j` of discrete-time state-transition
matrices `discThenLinA`, defaulting to the identity matrix `1` when `k ≤ j` (matching the empty
product convention `∏_{j=K}^{K-1} A_j = I`). -/
noncomputable def stateTransitionProd {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (j : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 =>
    if _ : j ≤ k then
      if hk : k < K then
        discThenLinA A B (stepSize G ⟨k, hk⟩) (U_bar ⟨k, hk⟩) *
          stateTransitionProd A B G U_bar j k
      else 1
    else 1

/-- When `k ≤ j`, `stateTransitionProd A B G U_bar j k` reduces to the identity matrix `1`. -/
theorem stateTransitionProd_of_le {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    {j k : ℕ} (hjk : k ≤ j) : stateTransitionProd A B G U_bar j k = 1 := by
  cases k with
  | zero => rfl
  | succ k =>
    have hnot : ¬ j ≤ k := Nat.not_le.2 hjk
    simp [stateTransitionProd, hnot]

/-- Empty-product identity `stateTransitionProd A B G U_bar k k = 1`. -/
@[simp, grind =]
theorem stateTransitionProd_self {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (k : ℕ) : stateTransitionProd A B G U_bar k k = 1 :=
  stateTransitionProd_of_le A B G U_bar le_rfl

/-- Right-extension step of `stateTransitionProd` for `j ≤ k` and `hk : k < K`. -/
theorem stateTransitionProd_succ {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    {j k : ℕ} (hjk : j ≤ k) (hk : k < K) :
    stateTransitionProd A B G U_bar j (k + 1) =
      discThenLinA A B (stepSize G ⟨k, hk⟩) (U_bar ⟨k, hk⟩) *
        stateTransitionProd A B G U_bar j k := by
  simp [stateTransitionProd, hjk, hk]

/-- Linearized discrete rollout starting from an arbitrary initial perturbation `δx₀ : Fin n → ℝ`
under step-by-step dynamics `δx_{k+1} = discThenLinStep A B Δt_k U_bar_k x_bar_k δx_k δU_k`. -/
noncomputable def discThenLinRolloutFrom {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δx₀ : Fin n → ℝ) (δU : Fin K → Fin m → ℝ) :
    Fin (K + 1) → Fin n → ℝ :=
  Fin.induction δx₀ fun k acc ↦
    discThenLinStep A B (stepSize G k) (U_bar k) (x_bar k.castSucc) acc (δU k)

/-- At `i = 0`, `discThenLinRolloutFrom` evaluates to `δx₀`. -/
@[simp, grind =]
theorem discThenLinRolloutFrom_zero {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δx₀ : Fin n → ℝ) (δU : Fin K → Fin m → ℝ) :
    discThenLinRolloutFrom A B G U_bar x_bar δx₀ δU 0 = δx₀ := by
  simp [discThenLinRolloutFrom]

/-- One-step recurrence for `discThenLinRolloutFrom`. -/
@[simp]
theorem discThenLinRolloutFrom_succ {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δx₀ : Fin n → ℝ) (δU : Fin K → Fin m → ℝ) (k : Fin K) :
    discThenLinRolloutFrom A B G U_bar x_bar δx₀ δU k.succ =
      discThenLinStep A B (stepSize G k) (U_bar k) (x_bar k.castSucc)
        (discThenLinRolloutFrom A B G U_bar x_bar δx₀ δU k.castSucc) (δU k) := by
  simp [discThenLinRolloutFrom]

/-- With zero initial perturbation `δx₀ = 0`, `discThenLinRolloutFrom` coincides with
`Discretization.discThenLinRollout`. -/
theorem discThenLinRolloutFrom_zero_init {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) :
    discThenLinRolloutFrom A B G U_bar x_bar 0 δU =
      discThenLinRollout A B G U_bar x_bar δU := by
  funext i
  refine Fin.induction ?_ ?_ i
  · simp
  · intro k ih
    rw [discThenLinRolloutFrom_succ, discThenLinRollout_succ, ih]

/-- Closed-form recursive rollout (`\eqref{eq:evolution_recursion}`): at every step
`i : Fin (K + 1)`, `δx_i = Φ_{i,0} δx₀ + ∑ k : Fin i, Φ_{i, k+1} B_k δu_k`. -/
theorem discThenLinRolloutFrom_eq_sum {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δx₀ : Fin n → ℝ) (δU : Fin K → Fin m → ℝ)
    (i : Fin (K + 1)) :
    discThenLinRolloutFrom A B G U_bar x_bar δx₀ δU i =
      (stateTransitionProd A B G U_bar 0 i.1).mulVec δx₀ +
        ∑ k : Fin i.1,
          (stateTransitionProd A B G U_bar (k.1 + 1) i.1 *
            discThenLinB A B (stepSize G ⟨k.1, by omega⟩) (U_bar ⟨k.1, by omega⟩)
              (x_bar ⟨k.1, by omega⟩)).mulVec (δU ⟨k.1, by omega⟩) := by
  refine Fin.induction ?_ ?_ i
  · rw [discThenLinRolloutFrom_zero]
    have h0 : ∀ j : Fin (0 : Fin (K + 1)).1, False := fun j ↦ by
      have := j.2
      simp at this
    rw [Finset.sum_eq_zero fun j _ ↦ False.elim (h0 j)]
    simp
  · intro k ih
    rw [discThenLinRolloutFrom_succ, discThenLinStep_apply, ih, Matrix.mulVec_add,
      Matrix.mulVec_mulVec]
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [← stateTransitionProd_succ A B G U_bar (Nat.zero_le k.1) k.2, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, stateTransitionProd_self, Fin.eta]
    rw [Matrix.one_mul, show (⟨k.1, by omega⟩ : Fin (K + 1)) = k.castSucc from Fin.ext rfl,
      ← add_assoc]
    congr 2
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← stateTransitionProd_succ A B G U_bar (by omega : j.1 + 1 ≤ k.1) k.2]

/-- Zero-initial-perturbation rollout formula: when `δx₀ = 0`, `discThenLinRollout` at step `i`
equals `∑ k : Fin i, Φ_{i, k+1} B_k δu_k`. -/
theorem discThenLinRollout_eq_sum {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) (i : Fin (K + 1)) :
    discThenLinRollout A B G U_bar x_bar δU i =
      ∑ k : Fin i.1,
        (stateTransitionProd A B G U_bar (k.1 + 1) i.1 *
          discThenLinB A B (stepSize G ⟨k.1, by omega⟩) (U_bar ⟨k.1, by omega⟩)
            (x_bar ⟨k.1, by omega⟩)).mulVec (δU ⟨k.1, by omega⟩) := by
  rw [← discThenLinRolloutFrom_zero_init, discThenLinRolloutFrom_eq_sum, Matrix.mulVec_zero,
    zero_add]

/-- Condensed terminal sensitivity matrix `H` (`\eqref{eq:H}`) of dimension `n × (K * m)` whose
`k`-th `n × m` block column is `Φ_{K, k+1} B_k = A_{K-1} ⋯ A_{k+1} B_k`. -/
noncomputable def evolutionMatrixH {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) : Matrix (Fin n) (Fin K × Fin m) ℝ :=
  Matrix.of fun r km ↦
    ((stateTransitionProd A B G U_bar (km.1.1 + 1) K *
      discThenLinB A B (stepSize G km.1) (U_bar km.1) (x_bar km.1.castSucc)) r km.2)

/-- Entrywise evaluation of `evolutionMatrixH`. -/
@[simp, grind =]
theorem evolutionMatrixH_apply {n m K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (r : Fin n) (k : Fin K) (i : Fin m) :
    evolutionMatrixH A B G U_bar x_bar r (k, i) =
      ((stateTransitionProd A B G U_bar (k.1 + 1) K *
        discThenLinB A B (stepSize G k) (U_bar k) (x_bar k.castSucc)) r i) := by
  simp [evolutionMatrixH]

/-- Condensed terminal sensitivity identity (`\eqref{eq:H}`): the terminal perturbation `δx_K`
produced by `discThenLinRollout` equals `(evolutionMatrixH A B G U_bar x_bar).mulVec δu`. -/
theorem discThenLinRollout_last_eq_evolutionMatrixH_mulVec {n m K : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (G : TimeGrid K)
    (U_bar : Fin K → Fin m → ℝ) (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) :
    discThenLinRollout A B G U_bar x_bar δU (Fin.last K) =
      (evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU) := by
  rw [discThenLinRollout_eq_sum]
  ext r
  simp only [Fin.val_last, Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    evolutionMatrixH_apply, Function.uncurry_apply_pair]
  rfl

end CondensedRollout

/-! ### Discrete Box and Slew-Rate Constraints and Step-Size Weighting -/

section DiscreteConstraints

/-- Discrete amplitude and finite-difference slew-rate bounds
(`\eqref{eq:control_inequalities_discrete}`) on a piecewise-constant control sequence
`U_seq : Fin K → Fin m → ℝ` over grid `G`. -/
def IsDiscreteControlFeasible {K m : ℕ} (U_min U_max dU_min dU_max : ℝ) (G : TimeGrid K)
    (U_seq : Fin K → Fin m → ℝ) : Prop :=
  (∀ k : Fin K, ∀ i : Fin m, U_min ≤ U_seq k i ∧ U_seq k i ≤ U_max) ∧
  (∀ k : Fin (K - 1), ∀ i : Fin m,
    let k₀ : Fin K := ⟨k.1, by omega⟩
    let k₁ : Fin K := ⟨k.1 + 1, by omega⟩
    dU_min ≤ (U_seq k₁ i - U_seq k₀ i) / stepSize G k₀ ∧
      (U_seq k₁ i - U_seq k₀ i) / stepSize G k₀ ≤ dU_max)

/-- Feasibility predicate for a control perturbation `δU` relative to nominal control `U_bar`
(`\eqref{eq:control_inequalities_discrete}`): `U_bar + δU` satisfies `IsDiscreteControlFeasible`. -/
def IsDiscretePerturbationFeasible {K m : ℕ} (U_min U_max dU_min dU_max : ℝ) (G : TimeGrid K)
    (U_bar δU : Fin K → Fin m → ℝ) : Prop :=
  IsDiscreteControlFeasible U_min U_max dU_min dU_max G (U_bar + δU)

/-- If `U_bar` is discrete-control feasible, the zero perturbation `δU = 0` is feasible. -/
theorem zero_mem_discretePerturbationFeasible {K m : ℕ} {U_min U_max dU_min dU_max : ℝ}
    {G : TimeGrid K} {U_bar : Fin K → Fin m → ℝ}
    (hU : IsDiscreteControlFeasible U_min U_max dU_min dU_max G U_bar) :
    IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar 0 := by
  simpa [IsDiscretePerturbationFeasible] using hU

/-- The set of feasible discrete control perturbations
`{δU | IsDiscretePerturbationFeasible ... δU}` is convex over `ℝ`. -/
theorem convex_discretePerturbationFeasible {K m : ℕ} (U_min U_max dU_min dU_max : ℝ)
    (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ) :
    Convex ℝ {δU : Fin K → Fin m → ℝ |
      IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar δU} := by
  intro δU₁ h₁ δU₂ h₂ a b ha hb hab
  have hcomb : U_bar + (a • δU₁ + b • δU₂) = a • (U_bar + δU₁) + b • (U_bar + δU₂) := by
    ext k i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc U_bar k i + (a * δU₁ k i + b * δU₂ k i)
        = (a + b) * U_bar k i + (a * δU₁ k i + b * δU₂ k i) := by rw [hab, one_mul]
      _ = a * (U_bar k i + δU₁ k i) + b * (U_bar k i + δU₂ k i) := by ring
  change IsDiscreteControlFeasible U_min U_max dU_min dU_max G (U_bar + (a • δU₁ + b • δU₂))
  rw [hcomb]
  refine ⟨fun k i ↦ ?_, fun k i ↦ ?_⟩
  · obtain ⟨h₁l, h₁u⟩ := h₁.1 k i
    obtain ⟨h₂l, h₂u⟩ := h₂.1 k i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc U_min = (a + b) * U_min := by rw [hab, one_mul]
        _ = a * U_min + b * U_min := add_mul a b U_min
        _ ≤ a * (U_bar k i + δU₁ k i) + b * (U_bar k i + δU₂ k i) :=
            add_le_add (mul_le_mul_of_nonneg_left h₁l ha) (mul_le_mul_of_nonneg_left h₂l hb)
    · calc a * (U_bar k i + δU₁ k i) + b * (U_bar k i + δU₂ k i)
          ≤ a * U_max + b * U_max :=
            add_le_add (mul_le_mul_of_nonneg_left h₁u ha) (mul_le_mul_of_nonneg_left h₂u hb)
        _ = (a + b) * U_max := (add_mul a b U_max).symm
        _ = U_max := by rw [hab, one_mul]
  · obtain ⟨h₁l, h₁u⟩ := h₁.2 k i
    obtain ⟨h₂l, h₂u⟩ := h₂.2 k i
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set k₀ : Fin K := ⟨k.1, by omega⟩
    set k₁ : Fin K := ⟨k.1 + 1, by omega⟩
    have hlin : ((a * (U_bar k₁ i + δU₁ k₁ i) + b * (U_bar k₁ i + δU₂ k₁ i)) -
        (a * (U_bar k₀ i + δU₁ k₀ i) + b * (U_bar k₀ i + δU₂ k₀ i))) / stepSize G k₀ =
        a * ((U_bar k₁ i + δU₁ k₁ i - (U_bar k₀ i + δU₁ k₀ i)) / stepSize G k₀) +
        b * ((U_bar k₁ i + δU₂ k₁ i - (U_bar k₀ i + δU₂ k₀ i)) / stepSize G k₀) := by ring
    rw [hlin]
    refine ⟨?_, ?_⟩
    · calc dU_min = (a + b) * dU_min := by rw [hab, one_mul]
        _ = a * dU_min + b * dU_min := add_mul a b dU_min
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁l ha) (mul_le_mul_of_nonneg_left h₂l hb)
    · calc _ ≤ a * dU_max + b * dU_max :=
            add_le_add (mul_le_mul_of_nonneg_left h₁u ha) (mul_le_mul_of_nonneg_left h₂u hb)
        _ = (a + b) * dU_max := (add_mul a b dU_max).symm
        _ = dU_max := by rw [hab, one_mul]

/-- The feasible set `{δU | IsDiscretePerturbationFeasible ... δU}` is compact in
`Fin K → Fin m → ℝ`. -/
theorem isCompact_discretePerturbationFeasible {K m : ℕ} (U_min U_max dU_min dU_max : ℝ)
    (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ) :
    IsCompact {δU : Fin K → Fin m → ℝ |
      IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar δU} := by
  let box : Set (Fin K → Fin m → ℝ) :=
    Set.pi univ fun k ↦ Set.pi univ fun i ↦ Icc (U_min - U_bar k i) (U_max - U_bar k i)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset ?_ fun δU hδU k _ i _ ↦ ?_
  · have hamp : IsClosed
        (⋂ k : Fin K, ⋂ i : Fin m,
          {δU : Fin K → Fin m → ℝ | U_min ≤ U_bar k i + δU k i ∧ U_bar k i + δU k i ≤ U_max}) := by
      refine isClosed_iInter fun k ↦ isClosed_iInter fun i ↦ ?_
      rw [Set.ofPred_and]
      exact IsClosed.inter
        (isClosed_le continuous_const
          (continuous_const.add ((continuous_apply i).comp (continuous_apply k))))
        (isClosed_le
          (continuous_const.add ((continuous_apply i).comp (continuous_apply k))) continuous_const)
    have hslew : IsClosed
        (⋂ k : Fin (K - 1), ⋂ i : Fin m,
          {δU : Fin K → Fin m → ℝ |
            let k₀ : Fin K := ⟨k.1, by omega⟩
            let k₁ : Fin K := ⟨k.1 + 1, by omega⟩
            dU_min ≤ (U_bar k₁ i + δU k₁ i - (U_bar k₀ i + δU k₀ i)) / stepSize G k₀ ∧
              (U_bar k₁ i + δU k₁ i - (U_bar k₀ i + δU k₀ i)) / stepSize G k₀ ≤ dU_max}) := by
      refine isClosed_iInter fun k ↦ isClosed_iInter fun i ↦ ?_
      dsimp only
      let k₀ : Fin K := ⟨k.1, by omega⟩
      let k₁ : Fin K := ⟨k.1 + 1, by omega⟩
      have hcont : Continuous (fun δU : Fin K → Fin m → ℝ ↦
          ((U_bar k₁ i + δU k₁ i) - (U_bar k₀ i + δU k₀ i)) / stepSize G k₀) := by fun_prop
      rw [Set.ofPred_and]
      exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    have heq : {δU : Fin K → Fin m → ℝ |
        IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar δU} =
        (⋂ k : Fin K, ⋂ i : Fin m,
          {δU : Fin K → Fin m → ℝ | U_min ≤ U_bar k i + δU k i ∧ U_bar k i + δU k i ≤ U_max}) ∩
        (⋂ k : Fin (K - 1), ⋂ i : Fin m,
          {δU : Fin K → Fin m → ℝ |
            let k₀ : Fin K := ⟨k.1, by omega⟩
            let k₁ : Fin K := ⟨k.1 + 1, by omega⟩
            dU_min ≤ (U_bar k₁ i + δU k₁ i - (U_bar k₀ i + δU k₀ i)) / stepSize G k₀ ∧
              (U_bar k₁ i + δU k₁ i - (U_bar k₀ i + δU k₀ i)) / stepSize G k₀ ≤ dU_max}) := by
      ext δU
      simp [IsDiscretePerturbationFeasible, IsDiscreteControlFeasible]
    rw [heq]
    exact hamp.inter hslew
  · obtain ⟨hl, hu⟩ := hδU.1 k i
    simp only [Pi.add_apply] at hl hu
    exact ⟨by linarith, by linarith⟩

/-- Diagonal step-size weighting matrix `Λ = diag(Δt_0, ..., Δt_{K-1}) ⊗ I_m`
(`\label{sec:sqp}`). -/
noncomputable def stepWeightMatrix {K m : ℕ} (G : TimeGrid K) :
    Matrix (Fin K × Fin m) (Fin K × Fin m) ℝ :=
  Matrix.diagonal (stepSize G) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Entrywise formula for `stepWeightMatrix`: `Λ (k₁, i₁) (k₂, i₂) = Δt_{k₁}` on the diagonal and
`0` off the diagonal. -/
@[simp, grind =]
theorem stepWeightMatrix_apply {K m : ℕ} (G : TimeGrid K) (k₁ k₂ : Fin K) (i₁ i₂ : Fin m) :
    stepWeightMatrix G (k₁, i₁) (k₂, i₂) =
      if k₁ = k₂ ∧ i₁ = i₂ then stepSize G k₁ else 0 := by
  simp only [stepWeightMatrix, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp_all

/-- Matrix-vector action of `stepWeightMatrix G` scales slice `k` by `stepSize G k`. -/
theorem stepWeightMatrix_mulVec_apply {K m : ℕ} (G : TimeGrid K) (δU : Fin K → Fin m → ℝ)
    (k : Fin K) (i : Fin m) :
    (stepWeightMatrix G).mulVec (Function.uncurry δU) (k, i) = stepSize G k * δU k i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stepWeightMatrix_apply,
    Function.uncurry_apply_pair, ite_mul, zero_mul]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro l _ hlk
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hlk.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Squared Euclidean norm `‖Λ δu‖² = ∑ k, Δt_k² ‖δu_k‖²`. -/
theorem norm_toLp_stepWeightMatrix_mulVec_sq {K m : ℕ} (G : TimeGrid K) (δU : Fin K → Fin m → ℝ) :
    ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU))‖ ^ 2 =
      ∑ k : Fin K, stepSize G k ^ 2 * ‖WithLp.toLp 2 (δU k)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, stepWeightMatrix_mulVec_apply, WithLp.ofLp_toLp, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]

/-- Because every step size `stepSize G k` is strictly positive, `Λ δu = 0` holds if and only if
`δU = 0`. -/
theorem stepWeightMatrix_mulVec_eq_zero_iff {K m : ℕ} (G : TimeGrid K) (δU : Fin K → Fin m → ℝ) :
    (stepWeightMatrix G).mulVec (Function.uncurry δU) = 0 ↔ δU = 0 := by
  constructor
  · intro hzero
    ext k i
    have hki := congrFun hzero (k, i)
    rw [stepWeightMatrix_mulVec_apply, Pi.zero_apply, mul_eq_zero] at hki
    exact hki.resolve_left (stepSize_pos G k).ne'
  · rintro rfl
    ext ⟨k, i⟩
    simp [stepWeightMatrix_mulVec_apply]

end DiscreteConstraints

/-! ### Stage 1 Steering QP and Stage 2 Minimum-Energy QP -/

section TwoStageIQP

private theorem norm_sq_convex_combo_identity {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u v : F) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 + a * b * ‖u - v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (a • u + b • v), ← real_inner_self_eq_norm_sq (u - v),
    ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm v u]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

private theorem strictConvexOn_sq_norm_comp_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →ₗ[ℝ] F) (hL : Function.Injective L)
    (c : F) : StrictConvexOn ℝ univ (fun x : E ↦ ‖L x + c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hLx : L x + c ≠ L y + c := fun h ↦ hxy (hL (add_right_cancel h))
  have hcomb : L (a • x + b • y) + c = a • (L x + c) + b • (L y + c) := by
    calc L (a • x + b • y) + c
        = a • L x + b • L y + (a + b) • c := by rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • L x + b • L y + (a • c + b • c) := by rw [add_smul]
      _ = a • (L x + c) + b • (L y + c) := by rw [smul_add, smul_add]; abel
  dsimp only
  rw [hcomb]
  have hid := norm_sq_convex_combo_identity (L x + c) (L y + c) hab
  have hdiff : ‖(L x + c) - (L y + c)‖ ^ 2 > 0 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hLx))
  have hcross : a * b * ‖(L x + c) - (L y + c)‖ ^ 2 > 0 := mul_pos (mul_pos ha hb) hdiff
  simp only [smul_eq_mul]
  linarith

private theorem convexOn_sq_norm_comp_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →ₗ[ℝ] F) (c : F) :
    ConvexOn ℝ univ (fun x : E ↦ ‖L x + c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : L (a • x + b • y) + c = a • (L x + c) + b • (L y + c) := by
    calc L (a • x + b • y) + c
        = a • L x + b • L y + (a + b) • c := by rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • L x + b • L y + (a • c + b • c) := by rw [add_smul]
      _ = a • (L x + c) + b • (L y + c) := by rw [smul_add, smul_add]; abel
  dsimp only
  rw [hcomb]
  have hid := norm_sq_convex_combo_identity (L x + c) (L y + c) hab
  have hnonneg : 0 ≤ a * b * ‖(L x + c) - (L y + c)‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  simp only [smul_eq_mul]
  linarith

private theorem strictConvexOn_const_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : StrictConvexOn ℝ univ f) {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ univ (c • f) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  dsimp only [Pi.smul_apply]
  have h := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith

private theorem convexOn_const_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ univ (c • f) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only [Pi.smul_apply]
  have h := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith

private noncomputable def stepWeightLinearMap {K m : ℕ} (G : TimeGrid K) :
    (Fin K → Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin K × Fin m) where
  toFun δU := WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU))
  map_add' δU₁ δU₂ := by
    ext ⟨k, i⟩
    simp only [WithLp.ofLp_add, Pi.add_apply, stepWeightMatrix_mulVec_apply]
    ring
  map_smul' c δU := by
    ext ⟨k, i⟩
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      stepWeightMatrix_mulVec_apply]
    ring

private theorem injective_stepWeightLinearMap {K m : ℕ} (G : TimeGrid K) :
    Function.Injective (@stepWeightLinearMap K m G) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro δU hδU
  rw [LinearMap.mem_ker] at hδU
  have hvec : (stepWeightMatrix G).mulVec (Function.uncurry δU) = 0 :=
    (WithLp.toLp_injective 2) hδU
  exact (stepWeightMatrix_mulVec_eq_zero_iff G δU).1 hvec

/-- Stage 1 terminal-state steering quadratic objective (`\eqref{eq:ocp_discrete_min_term}`):
`‖P(H δu + x_bar_K - x_T)‖² + λ ‖Λ δu‖²`. -/
noncomputable def stage1Objective {n m p K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin p) (Fin n) ℝ) (G : TimeGrid K)
    (U_bar : Fin K → Fin m → ℝ) (x_bar : Fin (K + 1) → Fin n → ℝ) (x_T : Fin n → ℝ)
    (lam : ℝ) (δU : Fin K → Fin m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (P.mulVec ((evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU) +
    x_bar (Fin.last K) - x_T))‖ ^ 2 +
    lam * ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU))‖ ^ 2

/-- Adaptive Stage 1 regularization parameter `λ = λ₀ ‖P(x_bar_K - x_T)‖²`
(`\label{sec:sqp}` L358). -/
noncomputable def stage1RegParam {n p : ℕ} (lam₀ : ℝ) (P : Matrix (Fin p) (Fin n) ℝ)
    (x_bar_last x_T : Fin n → ℝ) : ℝ :=
  lam₀ * ‖WithLp.toLp 2 (P.mulVec (x_bar_last - x_T))‖ ^ 2

/-- Stage 1 termination condition (`\label{sec:sqp}` L356): `‖P(x_bar_K - x_T)‖ ≤ ε` or
`‖Λ δu‖ ≤ δ`. -/
def IsStage1Terminated {n p K m : ℕ} (P : Matrix (Fin p) (Fin n) ℝ)
    (x_bar_last x_T : Fin n → ℝ) (G : TimeGrid K) (eps delta : ℝ)
    (δU : Fin K → Fin m → ℝ) : Prop :=
  ‖WithLp.toLp 2 (P.mulVec (x_bar_last - x_T))‖ ≤ eps ∨
    ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU))‖ ≤ delta

/-- At `δU = 0`, `stage1Objective` evaluates to the squared terminal error
`‖P(x_bar_K - x_T)‖²`. -/
@[simp, grind =]
theorem stage1Objective_zero {n m p K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin p) (Fin n) ℝ) (G : TimeGrid K)
    (U_bar : Fin K → Fin m → ℝ) (x_bar : Fin (K + 1) → Fin n → ℝ) (x_T : Fin n → ℝ) (lam : ℝ) :
    stage1Objective A B P G U_bar x_bar x_T lam 0 =
      ‖WithLp.toLp 2 (P.mulVec (x_bar (Fin.last K) - x_T))‖ ^ 2 := by
  have huncurry : Function.uncurry (0 : Fin K → Fin m → ℝ) = 0 := by ext ⟨k, i⟩; rfl
  simp [stage1Objective, huncurry]

/-- For strictly positive regularization `0 < lam`, `stage1Objective` is strictly convex on
`Fin K → Fin m → ℝ`. -/
theorem strictConvexOn_stage1Objective {n m p K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin p) (Fin n) ℝ) (G : TimeGrid K)
    (U_bar : Fin K → Fin m → ℝ) (x_bar : Fin (K + 1) → Fin n → ℝ) (x_T : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ univ (stage1Objective A B P G U_bar x_bar x_T lam) := by
  let L₁ : (Fin K → Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    { toFun δU := WithLp.toLp 2
        (P.mulVec ((evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU)))
      map_add' δU₁ δU₂ := by
        have huncurry : Function.uncurry (δU₁ + δU₂) =
            Function.uncurry δU₁ + Function.uncurry δU₂ := by ext ⟨k, i⟩; rfl
        rw [huncurry, Matrix.mulVec_add, Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' c δU := by
        have huncurry : Function.uncurry (c • δU) = c • Function.uncurry δU := by ext ⟨k, i⟩; rfl
        rw [huncurry, RingHom.id_apply, Matrix.mulVec_smul, Matrix.mulVec_smul, WithLp.toLp_smul] }
  let c₁ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (P.mulVec (x_bar (Fin.last K) - x_T))
  have h1 : ConvexOn ℝ univ (fun δU : Fin K → Fin m → ℝ ↦ ‖L₁ δU + c₁‖ ^ 2) :=
    convexOn_sq_norm_comp_linear L₁ c₁
  have h2 : StrictConvexOn ℝ univ
      (fun δU : Fin K → Fin m → ℝ ↦ ‖stepWeightLinearMap G δU + 0‖ ^ 2) :=
    strictConvexOn_sq_norm_comp_linear (stepWeightLinearMap G) (injective_stepWeightLinearMap G) 0
  have heq : stage1Objective A B P G U_bar x_bar x_T lam =
      (fun δU ↦ ‖L₁ δU + c₁‖ ^ 2) +
        lam • (fun δU ↦ ‖stepWeightLinearMap G δU + 0‖ ^ 2) := by
    ext δU
    simp only [stage1Objective, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero, L₁, c₁,
      stepWeightLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ← WithLp.toLp_add]
    congr 3
    rw [← Matrix.mulVec_add, add_sub_assoc]
  rw [heq]
  exact h1.add_strictConvexOn (strictConvexOn_const_mul h2 hlam)

/-- Existence and uniqueness of the Stage 1 QP global minimizer
(`\eqref{eq:ocp_discrete_min_term}`) when `0 < lam` and `U_bar` is discrete-control feasible. -/
theorem existsUnique_stage1Minimizer {n m p K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin p) (Fin n) ℝ)
    {U_min U_max dU_min dU_max : ℝ} (G : TimeGrid K) {U_bar : Fin K → Fin m → ℝ}
    (hU : IsDiscreteControlFeasible U_min U_max dU_min dU_max G U_bar)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (x_T : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃! δU_opt : Fin K → Fin m → ℝ,
      IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar δU_opt ∧
      ∀ δU : Fin K → Fin m → ℝ,
        IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar δU →
          stage1Objective A B P G U_bar x_bar x_T lam δU_opt ≤
            stage1Objective A B P G U_bar x_bar x_T lam δU := by
  let S : Set (Fin K → Fin m → ℝ) :=
    {δU | IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar δU}
  have hcomp : IsCompact S :=
    isCompact_discretePerturbationFeasible U_min U_max dU_min dU_max G U_bar
  have hne : S.Nonempty := ⟨0, zero_mem_discretePerturbationFeasible hU⟩
  have hcont : ContinuousOn (stage1Objective A B P G U_bar x_bar x_T lam) S := by
    unfold stage1Objective
    fun_prop
  obtain ⟨δU_opt, hopt_mem, hopt_min⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨δU_opt, ⟨hopt_mem, fun δU hδU ↦ hopt_min hδU⟩, fun δU' ⟨hδU'_mem, hδU'_min⟩ ↦ ?_⟩
  by_contra hne_opt
  have hsc := strictConvexOn_stage1Objective A B P G U_bar x_bar x_T hlam
  have hmid_mem : (1 / 2 : ℝ) • δU' + (1 / 2 : ℝ) • δU_opt ∈ S :=
    convex_discretePerturbationFeasible U_min U_max dU_min dU_max G U_bar hδU'_mem hopt_mem
      (by norm_num) (by norm_num) (by norm_num)
  have hlt := hsc.2 (mem_univ δU') (mem_univ δU_opt) hne_opt
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hle1 : stage1Objective A B P G U_bar x_bar x_T lam δU' ≤
      stage1Objective A B P G U_bar x_bar x_T lam δU_opt := hδU'_min δU_opt hopt_mem
  have hle2 : stage1Objective A B P G U_bar x_bar x_T lam δU_opt ≤
      stage1Objective A B P G U_bar x_bar x_T lam
        ((1 / 2 : ℝ) • δU' + (1 / 2 : ℝ) • δU_opt) :=
    hopt_min hmid_mem
  linarith

/-- Any feasible Stage 1 minimizer reduces the predicted squared terminal error relative to
`δU = 0`: `‖P(H δU* + x_bar_K - x_T)‖² ≤ ‖P(x_bar_K - x_T)‖²`. -/
theorem stage1Minimizer_terminalResidual_le {n m p K : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin p) (Fin n) ℝ}
    {U_min U_max dU_min dU_max : ℝ} {G : TimeGrid K} {U_bar : Fin K → Fin m → ℝ}
    (hU : IsDiscreteControlFeasible U_min U_max dU_min dU_max G U_bar)
    {x_bar : Fin (K + 1) → Fin n → ℝ} {x_T : Fin n → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {δU_opt : Fin K → Fin m → ℝ}
    (hmin : ∀ δU, IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar δU →
      stage1Objective A B P G U_bar x_bar x_T lam δU_opt ≤
        stage1Objective A B P G U_bar x_bar x_T lam δU) :
    ‖WithLp.toLp 2
        (P.mulVec ((evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU_opt) +
          x_bar (Fin.last K) - x_T))‖ ^ 2 ≤
      ‖WithLp.toLp 2 (P.mulVec (x_bar (Fin.last K) - x_T))‖ ^ 2 := by
  have h0 := hmin 0 (zero_mem_discretePerturbationFeasible hU)
  rw [stage1Objective_zero] at h0
  have hpen : 0 ≤ lam *
      ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU_opt))‖ ^ 2 :=
    mul_nonneg hlam (sq_nonneg _)
  linarith [show stage1Objective A B P G U_bar x_bar x_T lam δU_opt =
    ‖WithLp.toLp 2
      (P.mulVec ((evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU_opt) +
        x_bar (Fin.last K) - x_T))‖ ^ 2 +
    lam * ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU_opt))‖ ^ 2 from rfl]

/-- When `0 < lam` and the Stage 1 minimizer `δU_opt` is nonzero, the predicted squared terminal
error decreases strictly: `‖P(H δU* + x_bar_K - x_T)‖² < ‖P(x_bar_K - x_T)‖²`. -/
theorem stage1Minimizer_terminalResidual_lt {n m p K : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin p) (Fin n) ℝ}
    {U_min U_max dU_min dU_max : ℝ} {G : TimeGrid K} {U_bar : Fin K → Fin m → ℝ}
    (hU : IsDiscreteControlFeasible U_min U_max dU_min dU_max G U_bar)
    {x_bar : Fin (K + 1) → Fin n → ℝ} {x_T : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {δU_opt : Fin K → Fin m → ℝ} (hne : δU_opt ≠ 0)
    (hmin : ∀ δU, IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar δU →
      stage1Objective A B P G U_bar x_bar x_T lam δU_opt ≤
        stage1Objective A B P G U_bar x_bar x_T lam δU) :
    ‖WithLp.toLp 2
        (P.mulVec ((evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU_opt) +
          x_bar (Fin.last K) - x_T))‖ ^ 2 <
      ‖WithLp.toLp 2 (P.mulVec (x_bar (Fin.last K) - x_T))‖ ^ 2 := by
  have h0 := hmin 0 (zero_mem_discretePerturbationFeasible hU)
  rw [stage1Objective_zero] at h0
  have hvec : (stepWeightMatrix G).mulVec (Function.uncurry δU_opt) ≠ 0 :=
    fun h ↦ hne ((stepWeightMatrix_mulVec_eq_zero_iff G δU_opt).1 h)
  have hlp_ne : WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU_opt)) ≠ 0 :=
    fun h ↦ hvec ((WithLp.toLp_injective 2) h)
  have hnorm_pos :
      0 < ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU_opt))‖ :=
    norm_pos_iff.2 hlp_ne
  have hpen : 0 < lam *
      ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU_opt))‖ ^ 2 :=
    mul_pos hlam (sq_pos_of_pos hnorm_pos)
  linarith [show stage1Objective A B P G U_bar x_bar x_T lam δU_opt =
    ‖WithLp.toLp 2
      (P.mulVec ((evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU_opt) +
        x_bar (Fin.last K) - x_T))‖ ^ 2 +
    lam * ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU_opt))‖ ^ 2 from rfl]

/-- Stage 2 minimum-energy quadratic objective (`\eqref{eq:ocp_discrete_min_energy}`):
`‖Λ(U_bar + δu)‖² + μ ‖Λ δu‖²`. -/
noncomputable def stage2Objective {K m : ℕ} (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (mu : ℝ) (δU : Fin K → Fin m → ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry (U_bar + δU)))‖ ^ 2 +
    mu * ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU))‖ ^ 2

/-- Stage 2 linearized terminal-state invariance constraint `P H δu = 0`
(`\eqref{eq:ocp_discrete_min_energy}`). -/
def IsStage2LinearizedTerminalInvariant {n m p K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin p) (Fin n) ℝ) (G : TimeGrid K)
    (U_bar : Fin K → Fin m → ℝ) (x_bar : Fin (K + 1) → Fin n → ℝ)
    (δU : Fin K → Fin m → ℝ) : Prop :=
  P.mulVec ((evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU)) = 0

/-- Combined Stage 2 feasible set (`\eqref{eq:ocp_discrete_min_energy}`): `P H δu = 0` together
with discrete amplitude and slew-rate bounds `\eqref{eq:control_inequalities_discrete}`. -/
def IsStage2Feasible {n m p K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin p) (Fin n) ℝ)
    (U_min U_max dU_min dU_max : ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (δU : Fin K → Fin m → ℝ) : Prop :=
  IsStage2LinearizedTerminalInvariant A B P G U_bar x_bar δU ∧
    IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar δU

/-- Stage 2 adaptive regularization update (`\label{sec:sqp}` L368): `μ := 0.9 μ` when
`‖Λ δu‖ ≤ 2 δ`, and `μ` unchanged otherwise. -/
noncomputable def stage2RegUpdate {K m : ℕ} (G : TimeGrid K) (delta mu : ℝ)
    (δU : Fin K → Fin m → ℝ) : ℝ :=
  if ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU))‖ ≤ 2 * delta then
    (9 / 10 : ℝ) * mu
  else mu

/-- Stage 2 termination predicate (`\label{sec:sqp}` L368): `‖Λ δu‖ ≤ δ`. -/
def IsStage2Terminated {K m : ℕ} (G : TimeGrid K) (delta : ℝ) (δU : Fin K → Fin m → ℝ) : Prop :=
  ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU))‖ ≤ delta

/-- At `δU = 0`, `stage2Objective` evaluates to `‖Λ U_bar‖²`. -/
@[simp, grind =]
theorem stage2Objective_zero {K m : ℕ} (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ) (mu : ℝ) :
    stage2Objective G U_bar mu 0 =
      ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry U_bar))‖ ^ 2 := by
  have huncurry : Function.uncurry (0 : Fin K → Fin m → ℝ) = 0 := by ext ⟨k, i⟩; rfl
  simp [stage2Objective, huncurry]

/-- Linearized terminal invariance characterization: `P H δu = 0` holds if and only if the
projected linearized terminal residual `P(x_bar_K + δx_K - x_T)` equals `P(x_bar_K - x_T)`. -/
theorem stage2LinearizedTerminalInvariant_iff_terminal_eq {n m p K : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin p) (Fin n) ℝ) (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    (x_bar : Fin (K + 1) → Fin n → ℝ) (x_T : Fin n → ℝ) (δU : Fin K → Fin m → ℝ) :
    IsStage2LinearizedTerminalInvariant A B P G U_bar x_bar δU ↔
      P.mulVec (x_bar (Fin.last K) +
        discThenLinRollout A B G U_bar x_bar δU (Fin.last K) - x_T) =
      P.mulVec (x_bar (Fin.last K) - x_T) := by
  rw [IsStage2LinearizedTerminalInvariant, discThenLinRollout_last_eq_evolutionMatrixH_mulVec]
  have hlin : P.mulVec (x_bar (Fin.last K) +
      (evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU) - x_T) =
      P.mulVec (x_bar (Fin.last K) - x_T) +
      P.mulVec ((evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU)) := by
    rw [← Matrix.mulVec_add]
    congr 1
    abel
  rw [hlin]
  constructor
  · intro h; rw [h, add_zero]
  · intro h; exact add_left_cancel (h.trans (add_zero _).symm)

/-- For every nonnegative regularization `0 ≤ mu`, `stage2Objective G U_bar mu` is strictly convex
on `Fin K → Fin m → ℝ`. -/
theorem strictConvexOn_stage2Objective {K m : ℕ} (G : TimeGrid K) (U_bar : Fin K → Fin m → ℝ)
    {mu : ℝ} (hmu : 0 ≤ mu) :
    StrictConvexOn ℝ univ (stage2Objective G U_bar mu) := by
  let c₀ : EuclideanSpace ℝ (Fin K × Fin m) :=
    WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry U_bar))
  have h1 : StrictConvexOn ℝ univ
      (fun δU : Fin K → Fin m → ℝ ↦ ‖stepWeightLinearMap G δU + c₀‖ ^ 2) :=
    strictConvexOn_sq_norm_comp_linear (stepWeightLinearMap G) (injective_stepWeightLinearMap G) c₀
  have h2 : ConvexOn ℝ univ
      (fun δU : Fin K → Fin m → ℝ ↦ ‖stepWeightLinearMap G δU + 0‖ ^ 2) :=
    convexOn_sq_norm_comp_linear (stepWeightLinearMap G) 0
  have heq : stage2Objective G U_bar mu =
      (fun δU ↦ ‖stepWeightLinearMap G δU + c₀‖ ^ 2) +
        mu • (fun δU ↦ ‖stepWeightLinearMap G δU + 0‖ ^ 2) := by
    ext δU
    have huncurry : Function.uncurry (U_bar + δU) =
        Function.uncurry U_bar + Function.uncurry δU := by ext ⟨k, i⟩; rfl
    simp only [stage2Objective, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero, c₀,
      stepWeightLinearMap, LinearMap.coe_mk, AddHom.coe_mk, huncurry, Matrix.mulVec_add,
      WithLp.toLp_add, add_comm]
  rw [heq]
  exact h1.add_convexOn (convexOn_const_mul h2 hmu)

/-- Existence and uniqueness of the Stage 2 minimum-energy QP global minimizer
(`\eqref{eq:ocp_discrete_min_energy}`) when `0 ≤ mu` and `U_bar` is discrete-control feasible. -/
theorem existsUnique_stage2Minimizer {n m p K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin p) (Fin n) ℝ)
    {U_min U_max dU_min dU_max : ℝ} (G : TimeGrid K) {U_bar : Fin K → Fin m → ℝ}
    (hU : IsDiscreteControlFeasible U_min U_max dU_min dU_max G U_bar)
    (x_bar : Fin (K + 1) → Fin n → ℝ) {mu : ℝ} (hmu : 0 ≤ mu) :
    ∃! δU_opt : Fin K → Fin m → ℝ,
      IsStage2Feasible A B P U_min U_max dU_min dU_max G U_bar x_bar δU_opt ∧
      ∀ δU : Fin K → Fin m → ℝ,
        IsStage2Feasible A B P U_min U_max dU_min dU_max G U_bar x_bar δU →
          stage2Objective G U_bar mu δU_opt ≤ stage2Objective G U_bar mu δU := by
  let S : Set (Fin K → Fin m → ℝ) :=
    {δU | IsStage2Feasible A B P U_min U_max dU_min dU_max G U_bar x_bar δU}
  have hlin_closed : IsClosed
      {δU : Fin K → Fin m → ℝ |
        P.mulVec ((evolutionMatrixH A B G U_bar x_bar).mulVec (Function.uncurry δU)) = 0} := by
    refine isClosed_eq ?_ continuous_const
    fun_prop
  have hcomp : IsCompact S :=
    (isCompact_discretePerturbationFeasible U_min U_max dU_min dU_max G U_bar).inter_left
      hlin_closed
  have h0_inv : IsStage2LinearizedTerminalInvariant A B P G U_bar x_bar 0 := by
    have huncurry : Function.uncurry (0 : Fin K → Fin m → ℝ) = 0 := by ext ⟨k, i⟩; rfl
    simp [IsStage2LinearizedTerminalInvariant, huncurry]
  have hne : S.Nonempty := ⟨0, ⟨h0_inv, zero_mem_discretePerturbationFeasible hU⟩⟩
  have hconv : Convex ℝ S := by
    intro δU₁ h₁ δU₂ h₂ a b ha hb hab
    refine ⟨?_, convex_discretePerturbationFeasible U_min U_max dU_min dU_max G U_bar
      h₁.2 h₂.2 ha hb hab⟩
    have huncurry : Function.uncurry (a • δU₁ + b • δU₂) =
        a • Function.uncurry δU₁ + b • Function.uncurry δU₂ := by ext ⟨k, i⟩; rfl
    simp only [IsStage2LinearizedTerminalInvariant, huncurry, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [h₁.1, h₂.1, smul_zero, smul_zero, add_zero]
  have hcont : ContinuousOn (stage2Objective G U_bar mu) S := by
    unfold stage2Objective
    fun_prop
  obtain ⟨δU_opt, hopt_mem, hopt_min⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨δU_opt, ⟨hopt_mem, fun δU hδU ↦ hopt_min hδU⟩, fun δU' ⟨hδU'_mem, hδU'_min⟩ ↦ ?_⟩
  by_contra hne_opt
  have hsc := strictConvexOn_stage2Objective G U_bar hmu
  have hmid_mem : (1 / 2 : ℝ) • δU' + (1 / 2 : ℝ) • δU_opt ∈ S :=
    hconv hδU'_mem hopt_mem (by norm_num) (by norm_num) (by norm_num)
  have hlt := hsc.2 (mem_univ δU') (mem_univ δU_opt) hne_opt
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hle1 : stage2Objective G U_bar mu δU' ≤ stage2Objective G U_bar mu δU_opt :=
    hδU'_min δU_opt hopt_mem
  have hle2 : stage2Objective G U_bar mu δU_opt ≤
      stage2Objective G U_bar mu ((1 / 2 : ℝ) • δU' + (1 / 2 : ℝ) • δU_opt) := hopt_min hmid_mem
  linarith

/-- Any feasible Stage 2 minimizer satisfies monotone weighted control-norm descent
`‖Λ(U_bar + δU*)‖² ≤ ‖Λ U_bar‖²`. -/
theorem stage2Minimizer_weightedNorm_le {n m p K : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin p) (Fin n) ℝ}
    {U_min U_max dU_min dU_max : ℝ} {G : TimeGrid K} {U_bar : Fin K → Fin m → ℝ}
    (hU : IsDiscreteControlFeasible U_min U_max dU_min dU_max G U_bar)
    {x_bar : Fin (K + 1) → Fin n → ℝ} {mu : ℝ} (hmu : 0 ≤ mu)
    {δU_opt : Fin K → Fin m → ℝ}
    (hmin : ∀ δU, IsStage2Feasible A B P U_min U_max dU_min dU_max G U_bar x_bar δU →
      stage2Objective G U_bar mu δU_opt ≤ stage2Objective G U_bar mu δU) :
    ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry (U_bar + δU_opt)))‖ ^ 2 ≤
      ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry U_bar))‖ ^ 2 := by
  have h0_inv : IsStage2LinearizedTerminalInvariant A B P G U_bar x_bar 0 := by
    have huncurry : Function.uncurry (0 : Fin K → Fin m → ℝ) = 0 := by ext ⟨k, i⟩; rfl
    simp [IsStage2LinearizedTerminalInvariant, huncurry]
  have h0 := hmin 0 ⟨h0_inv, zero_mem_discretePerturbationFeasible hU⟩
  rw [stage2Objective_zero] at h0
  have hpen : 0 ≤ mu *
      ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU_opt))‖ ^ 2 :=
    mul_nonneg hmu (sq_nonneg _)
  linarith [show stage2Objective G U_bar mu δU_opt =
    ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry (U_bar + δU_opt)))‖ ^ 2 +
    mu * ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU_opt))‖ ^ 2 from rfl]

/-- When `0 ≤ mu` and a feasible Stage 2 minimizer `δU_opt` is nonzero, the weighted control norm
decreases strictly: `‖Λ(U_bar + δU*)‖² < ‖Λ U_bar‖²`. -/
theorem stage2Minimizer_weightedNorm_lt {n m p K : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin p) (Fin n) ℝ}
    {U_min U_max dU_min dU_max : ℝ} {G : TimeGrid K} {U_bar : Fin K → Fin m → ℝ}
    (hU : IsDiscreteControlFeasible U_min U_max dU_min dU_max G U_bar)
    {x_bar : Fin (K + 1) → Fin n → ℝ} {mu : ℝ} (hmu : 0 ≤ mu)
    {δU_opt : Fin K → Fin m → ℝ}
    (hopt : IsStage2Feasible A B P U_min U_max dU_min dU_max G U_bar x_bar δU_opt)
    (hne : δU_opt ≠ 0)
    (hmin : ∀ δU, IsStage2Feasible A B P U_min U_max dU_min dU_max G U_bar x_bar δU →
      stage2Objective G U_bar mu δU_opt ≤ stage2Objective G U_bar mu δU) :
    ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry (U_bar + δU_opt)))‖ ^ 2 <
      ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry U_bar))‖ ^ 2 := by
  have h0_inv : IsStage2LinearizedTerminalInvariant A B P G U_bar x_bar 0 := by
    have huncurry : Function.uncurry (0 : Fin K → Fin m → ℝ) = 0 := by ext ⟨k, i⟩; rfl
    simp [IsStage2LinearizedTerminalInvariant, huncurry]
  have h0_feas : IsStage2Feasible A B P U_min U_max dU_min dU_max G U_bar x_bar 0 :=
    ⟨h0_inv, zero_mem_discretePerturbationFeasible hU⟩
  have hmid_inv : IsStage2LinearizedTerminalInvariant A B P G U_bar x_bar
      ((1 / 2 : ℝ) • (0 : Fin K → Fin m → ℝ) + (1 / 2 : ℝ) • δU_opt) := by
    have huncurry : Function.uncurry
        ((1 / 2 : ℝ) • (0 : Fin K → Fin m → ℝ) + (1 / 2 : ℝ) • δU_opt) =
        (1 / 2 : ℝ) • Function.uncurry (0 : Fin K → Fin m → ℝ) +
          (1 / 2 : ℝ) • Function.uncurry δU_opt := by ext ⟨k, i⟩; rfl
    simp only [IsStage2LinearizedTerminalInvariant, huncurry, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [h0_inv, hopt.1, smul_zero, add_zero]
  have hmid_pert : IsDiscretePerturbationFeasible U_min U_max dU_min dU_max G U_bar
      ((1 / 2 : ℝ) • (0 : Fin K → Fin m → ℝ) + (1 / 2 : ℝ) • δU_opt) :=
    convex_discretePerturbationFeasible U_min U_max dU_min dU_max G U_bar
      h0_feas.2 hopt.2 (by norm_num) (by norm_num) (by norm_num)
  have hsc := strictConvexOn_stage2Objective G U_bar hmu
  have hlt_mid := hsc.2 (mem_univ (0 : Fin K → Fin m → ℝ)) (mem_univ δU_opt) hne.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle_mid := hmin ((1 / 2 : ℝ) • (0 : Fin K → Fin m → ℝ) + (1 / 2 : ℝ) • δU_opt)
    ⟨hmid_inv, hmid_pert⟩
  rw [stage2Objective_zero] at hlt_mid
  simp only [smul_eq_mul] at hlt_mid
  have hobj_lt : stage2Objective G U_bar mu δU_opt <
      ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry U_bar))‖ ^ 2 := by
    linarith
  have hpen : 0 ≤ mu *
      ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU_opt))‖ ^ 2 :=
    mul_nonneg hmu (sq_nonneg _)
  linarith [show stage2Objective G U_bar mu δU_opt =
    ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry (U_bar + δU_opt)))‖ ^ 2 +
    mu * ‖WithLp.toLp 2 ((stepWeightMatrix G).mulVec (Function.uncurry δU_opt))‖ ^ 2 from rfl]

end TwoStageIQP

end IterativeQP

end Papers.arxiv_2403_18131
