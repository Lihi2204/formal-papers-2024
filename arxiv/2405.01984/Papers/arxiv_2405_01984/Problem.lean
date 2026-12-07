module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenija Stepanovic, Wendelin Böhmer,
   Mathijs de Weerdt, "A Penalty-Based Guardrail Algorithm for Non-Decreasing Optimization with
   Inequality Constraints", arXiv:2405.01984, https://arxiv.org/abs/2405.01984. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ExteriorPenalty
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.Compact

/-!
# Problem Formulation, Penalty Objective, and Guardrail Algorithm (PGA)

Foundational definitions and algorithm iterates for time-dependent minimization problems with
increasing objective functions and non-decreasing moving-window inequality constraints
(`arXiv:2405.01984`, Sections 1, 3, and 4):

- Moving time-window extraction `windowVec` with causal independence and monotonicity.
- Constrained optimization problem `MonotoneTimeProblem`, feasible box `boxSet`, constrained
  feasible set `feasibleSet`, and bridge to `Optimization.penaltyFeasibleSet`.
- Quadratic penalty objective `penaltyObj`, guardrail-shifted penalty objective
  `guardrailPenaltyObj`, and partial-derivative gradient `guardrailPenaltyGrad`.
- Componentwise Euclidean nearest-point box projection `boxProj` onto closed product sets.
- Standard penalty-based gradient descent method (`standardPenaltyStep`, `standardPenaltySeq`,
  `gdStoppingCriterion`) and the Penalty-Based Guardrail Algorithm (`guardrailMargin`,
  `guardrailUpdate`, `pgaInnerSeq`, `pgaOuterStep`, `pgaOuterSeq`) with feasibility and
  nonnegativity invariants.

## Main declarations

- **Moving window & problem**: `windowVec`, `windowVec_eq_of_eq_le`, `monotone_windowVec`,
  `differentiable_windowVec`, `MonotoneTimeProblem`, `MonotoneTimeProblem.boxSet`,
  `MonotoneTimeProblem.evalConstraint`, `MonotoneTimeProblem.totalObj`,
  `MonotoneTimeProblem.IsFeasible`, `MonotoneTimeProblem.feasibleSet`,
  `MonotoneTimeProblem.feasibleSet_eq_penaltyFeasibleSet`,
  `MonotoneTimeProblem.IsValid`.
- **Penalty & guardrail objectives**: `MonotoneTimeProblem.penaltyObj`,
  `MonotoneTimeProblem.guardrailPenaltyObj`, `MonotoneTimeProblem.guardrailPenaltyObj_zero`,
  `MonotoneTimeProblem.guardrailPenaltyObj_eq_penaltyObj_shifted`, `partialCoord`,
  `MonotoneTimeProblem.guardrailPenaltyGrad`, `MonotoneTimeProblem.penaltyGrad`,
  `MonotoneTimeProblem.hasFDerivAt_guardrailPenaltyObj`,
  `MonotoneTimeProblem.partialCoord_guardrailPenaltyObj`.
- **Euclidean box projection**: `exists_nearest_of_isClosed`, `closedRealProj`,
  `closedRealProj_mem`, `closedRealProj_dist_le`, `le_closedRealProj_of_le`, `boxProj`,
  `boxProj_mem`, `boxProj_sum_sq_le`, `le_boxProj_of_le`.
- **Algorithms & invariants**: `MonotoneTimeProblem.gdStep`,
  `MonotoneTimeProblem.standardPenaltyStep`, `MonotoneTimeProblem.standardPenaltySeq`,
  `gdStoppingCriterion`, `MonotoneTimeProblem.guardrailMargin`,
  `MonotoneTimeProblem.guardrailUpdate`, `MonotoneTimeProblem.pgaInnerSeq`,
  `MonotoneTimeProblem.pgaOuterStep`, `MonotoneTimeProblem.pgaOuterSeq`,
  `MonotoneTimeProblem.pgaOuterSeq_guardrail_nonneg`,
  `MonotoneTimeProblem.pgaOuterSeq_mem_boxSet`.

## Source correspondence

- Problem `(P)` (Section 1, `ecai.tex:104-112`): `windowVec`,
  `MonotoneTimeProblem`, `MonotoneTimeProblem.boxSet`, `MonotoneTimeProblem.feasibleSet`,
  `MonotoneTimeProblem.IsValid`.
- Section 3 (`ecai.tex:138-147`) and Algorithm 1 (`ecai.tex:148-160`):
  `MonotoneTimeProblem.penaltyObj`, `boxProj`, `MonotoneTimeProblem.standardPenaltyStep`,
  `MonotoneTimeProblem.standardPenaltySeq`, `gdStoppingCriterion`.
- Algorithm 2 (`ecai.tex:167-187`) and Definition 1 (`ecai.tex:219-222`):
  `MonotoneTimeProblem.guardrailPenaltyObj`, `MonotoneTimeProblem.guardrailMargin`,
  `MonotoneTimeProblem.guardrailUpdate`, `MonotoneTimeProblem.pgaInnerSeq`,
  `MonotoneTimeProblem.pgaOuterStep`, `MonotoneTimeProblem.pgaOuterSeq`.
-/

public section

namespace Papers.arxiv_2405_01984

open Set Finset PaperLib

/-! ### 1. Moving Time Window -/

/-- Index bound ensuring `(i - n_w + j).toNat < T` when `0 ≤ i - n_w + j`. -/
theorem windowIdx_toNat_lt {T n_w : ℕ} (i : Fin T) (j : Fin (n_w + 1))
    (h : 0 ≤ (i : ℤ) - (n_w : ℤ) + (j : ℤ)) :
    ((i : ℤ) - (n_w : ℤ) + (j : ℤ)).toNat < T := by
  have hj : (j : ℤ) ≤ (n_w : ℤ) := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp j.2)
  have hi : (i : ℤ) < (T : ℤ) := Int.ofNat_lt.mpr i.2
  have hlt : (i : ℤ) - (n_w : ℤ) + (j : ℤ) < (T : ℤ) := by omega
  exact (Int.toNat_lt h).mpr hlt

/-- Extracts the moving time window `(u_{i - n_w}, ..., u_i) ∈ ℝ^{n_w + 1}` at step `i`,
evaluating pre-horizon indices `idx < 0` using the historical trajectory `uHist`. -/
@[expose] noncomputable def windowVec {T : ℕ} (n_w : ℕ) (uHist : ℤ → ℝ) (u : Fin T → ℝ)
    (i : Fin T) : Fin (n_w + 1) → ℝ :=
  fun j ↦
    if h : 0 ≤ (i : ℤ) - (n_w : ℤ) + (j : ℤ) then
      u ⟨((i : ℤ) - (n_w : ℤ) + (j : ℤ)).toNat, windowIdx_toNat_lt i j h⟩
    else
      uHist ((i : ℤ) - (n_w : ℤ) + (j : ℤ))

lemma windowVec_def {T : ℕ} (n_w : ℕ) (uHist : ℤ → ℝ) (u : Fin T → ℝ)
    (i : Fin T) (j : Fin (n_w + 1)) :
    windowVec n_w uHist u i j =
      if h : 0 ≤ (i : ℤ) - (n_w : ℤ) + (j : ℤ) then
        u ⟨((i : ℤ) - (n_w : ℤ) + (j : ℤ)).toNat, windowIdx_toNat_lt i j h⟩
      else
        uHist ((i : ℤ) - (n_w : ℤ) + (j : ℤ)) :=
  rfl

/-- Causal independence: `windowVec n_w uHist u i` depends only on coordinates `k ≤ i`. -/
theorem windowVec_eq_of_eq_le {T : ℕ} (n_w : ℕ) (uHist : ℤ → ℝ) {u v : Fin T → ℝ}
    {i : Fin T} (huv : ∀ k : Fin T, k ≤ i → u k = v k) :
    windowVec n_w uHist u i = windowVec n_w uHist v i := by
  ext j
  simp only [windowVec_def]
  split_ifs with h
  · apply huv
    rw [Fin.le_def]
    have hj : (j : ℤ) ≤ (n_w : ℤ) := Int.ofNat_le.mpr (Nat.lt_succ_iff.mp j.2)
    have hle : ((i : ℤ) - (n_w : ℤ) + (j : ℤ)).toNat ≤ i := by
      have h1 : (i : ℤ) - (n_w : ℤ) + (j : ℤ) ≤ (i : ℤ) := by omega
      exact Int.ofNat_le.mp ((Int.toNat_of_nonneg h).trans_le h1)
    exact hle
  · rfl

/-- Coordinatewise monotonicity of the moving time-window extraction. -/
theorem monotone_windowVec {T : ℕ} (n_w : ℕ) (uHist : ℤ → ℝ) (i : Fin T) :
    Monotone (fun u : Fin T → ℝ ↦ windowVec n_w uHist u i) := by
  intro u v huv j
  simp only [windowVec_def]
  split_ifs with h
  · exact huv _
  · exact le_rfl

/-- Differentiability (`Differentiable ℝ`) of the affine moving time-window extraction. -/
theorem differentiable_windowVec {T : ℕ} (n_w : ℕ) (uHist : ℤ → ℝ) (i : Fin T) :
    Differentiable ℝ (fun u : Fin T → ℝ ↦ windowVec n_w uHist u i) := by
  rw [differentiable_pi]
  intro j
  simp only [windowVec_def]
  split_ifs with h
  · exact differentiable_apply _
  · exact differentiable_const _

/-! ### 2. Constrained Monotone Time-Dependent Optimization Problem -/

/-- A time-dependent minimization problem with box constraints `U = ∏ᵢ Uᵢ`, objective
`J(u) = ∑ᵢ Jᵢ(uᵢ)`, and moving-window inequality constraints `fᵢ(uᵢ) ≥ qᵢ` (`(P)`). -/
structure MonotoneTimeProblem (T n_w : ℕ) where
  /-- Componentwise closed feasible sets `Uᵢ ⊆ ℝ`. -/
  U : Fin T → Set ℝ
  /-- Pre-horizon decision history for `t < 0`. -/
  uHist : ℤ → ℝ
  /-- Single-step objective functions `Jᵢ : ℝ → ℝ`. -/
  J : Fin T → ℝ → ℝ
  /-- Moving-window constraint functions `fᵢ : ℝ^{n_w + 1} → ℝ`. -/
  f : Fin T → (Fin (n_w + 1) → ℝ) → ℝ
  /-- Right-hand side constraint thresholds `qᵢ ∈ ℝ`. -/
  q : Fin T → ℝ

namespace MonotoneTimeProblem

variable {T n_w : ℕ} (P : MonotoneTimeProblem T n_w)

/-- Cartesian product feasible region `U = ∏ᵢ Uᵢ ⊆ ℝ^T`. -/
@[expose] def boxSet : Set (Fin T → ℝ) :=
  Set.pi Set.univ P.U

theorem boxSet_def : P.boxSet = Set.pi Set.univ P.U := rfl

@[simp]
theorem mem_boxSet_iff {u : Fin T → ℝ} : u ∈ P.boxSet ↔ ∀ i : Fin T, u i ∈ P.U i := by
  simp [boxSet_def]

/-- Evaluates the `i`-th constraint function `fᵢ(uᵢ)` on the moving window at step `i`. -/
@[expose] noncomputable def evalConstraint (u : Fin T → ℝ) (i : Fin T) : ℝ :=
  P.f i (windowVec n_w P.uHist u i)

theorem evalConstraint_def (u : Fin T → ℝ) (i : Fin T) :
    P.evalConstraint u i = P.f i (windowVec n_w P.uHist u i) := rfl

/-- Total objective function `J(u) = ∑_{i=1}^T Jᵢ(uᵢ)`. -/
@[expose] def totalObj (u : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, P.J i (u i)

theorem totalObj_def (u : Fin T → ℝ) : P.totalObj u = ∑ i : Fin T, P.J i (u i) := rfl

/-- Feasibility predicate for problem `(P)`: `u ∈ U` and `fᵢ(uᵢ) ≥ qᵢ` for all `i`. -/
@[expose] def IsFeasible (u : Fin T → ℝ) : Prop :=
  u ∈ P.boxSet ∧ ∀ i : Fin T, P.q i ≤ P.evalConstraint u i

theorem isFeasible_def (u : Fin T → ℝ) :
    P.IsFeasible u = (u ∈ P.boxSet ∧ ∀ i : Fin T, P.q i ≤ P.evalConstraint u i) := rfl

@[simp]
theorem isFeasible_iff (u : Fin T → ℝ) :
    P.IsFeasible u ↔ u ∈ P.boxSet ∧ ∀ i : Fin T, P.q i ≤ P.evalConstraint u i :=
  Iff.rfl

/-- Feasible set `{u ∈ U | ∀ i, fᵢ(uᵢ) ≥ qᵢ}` of problem `(P)`. -/
@[expose] def feasibleSet : Set (Fin T → ℝ) :=
  {u | P.IsFeasible u}

theorem feasibleSet_def : P.feasibleSet = {u | P.IsFeasible u} := rfl

@[simp]
theorem mem_feasibleSet_iff {u : Fin T → ℝ} :
    u ∈ P.feasibleSet ↔ u ∈ P.boxSet ∧ ∀ i : Fin T, P.q i ≤ P.evalConstraint u i :=
  Iff.rfl

/-- Nonnegative squared constraint violation sum `∑ᵢ max(0, qᵢ - fᵢ(uᵢ))²`. -/
@[expose] noncomputable def violationSqSum (u : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, (max 0 (P.q i - P.evalConstraint u i)) ^ 2

theorem violationSqSum_def (u : Fin T → ℝ) :
    P.violationSqSum u = ∑ i : Fin T, (max 0 (P.q i - P.evalConstraint u i)) ^ 2 := rfl

/-- Exact bridge between `P.feasibleSet` and `Optimization.penaltyFeasibleSet`. -/
theorem feasibleSet_eq_penaltyFeasibleSet :
    P.feasibleSet = Optimization.penaltyFeasibleSet P.boxSet P.violationSqSum := by
  ext u
  rw [mem_feasibleSet_iff, Optimization.mem_penaltyFeasibleSet_iff, violationSqSum_def]
  constructor
  · rintro ⟨huU, hq⟩
    refine ⟨huU, Finset.sum_eq_zero fun i _ ↦ ?_⟩
    have hle : P.q i - P.evalConstraint u i ≤ 0 := sub_nonpos.mpr (hq i)
    simp [max_eq_left hle]
  · rintro ⟨huU, hsum⟩
    refine ⟨huU, fun i ↦ ?_⟩
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin T)),
        0 ≤ (max 0 (P.q j - P.evalConstraint u j)) ^ 2 := fun j _ ↦ sq_nonneg _
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    have hm0 : max 0 (P.q i - P.evalConstraint u i) = 0 := sq_eq_zero_iff.mp hi0
    have hle : P.q i - P.evalConstraint u i ≤ 0 := max_eq_left_iff.mp hm0
    exact sub_nonpos.mp hle

/-- Standing regularity and monotonicity hypotheses of problem `(P)`. -/
structure IsValid : Prop where
  /-- Each component feasible set `Uᵢ` is closed in `ℝ`. -/
  box_closed : ∀ i : Fin T, IsClosed (P.U i)
  /-- Each component feasible set `Uᵢ` is nonempty. -/
  box_nonempty : ∀ i : Fin T, (P.U i).Nonempty
  /-- Each single-step objective `Jᵢ` is non-decreasing. -/
  obj_mono : ∀ i : Fin T, Monotone (P.J i)
  /-- Each single-step objective `Jᵢ` is differentiable on `ℝ`. -/
  obj_diff : ∀ i : Fin T, Differentiable ℝ (P.J i)
  /-- Each constraint function `fᵢ` is non-decreasing in all window variables. -/
  constraint_mono : ∀ i : Fin T, Monotone (P.f i)
  /-- Each constraint function `fᵢ` is differentiable on `ℝ^{n_w + 1}`. -/
  constraint_diff : ∀ i : Fin T, Differentiable ℝ (P.f i)

/-! ### 3. Penalty Objective, Guardrail Objective, and Gradients -/

/-- Quadratic penalty function `Ĵ(u) = ∑ᵢ (Jᵢ(uᵢ) + C (fᵢ(uᵢ) - qᵢ)²)`. -/
@[expose] noncomputable def penaltyObj (C : ℝ) (u : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, (P.J i (u i) + C * (P.evalConstraint u i - P.q i) ^ 2)

theorem penaltyObj_def (C : ℝ) (u : Fin T → ℝ) :
    P.penaltyObj C u = ∑ i : Fin T, (P.J i (u i) + C * (P.evalConstraint u i - P.q i) ^ 2) :=
  rfl

/-- Guardrail-shifted penalty function `Ĵ'(u) = ∑ᵢ (Jᵢ(uᵢ) + C (fᵢ(uᵢ) - qᵢ - εᵢ)²)`
obtained by shifting the constraint thresholds to `q'ᵢ = qᵢ + εᵢ`. -/
@[expose] noncomputable def guardrailPenaltyObj (C : ℝ) (ε : Fin T → ℝ) (u : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, (P.J i (u i) + C * (P.evalConstraint u i - P.q i - ε i) ^ 2)

theorem guardrailPenaltyObj_def (C : ℝ) (ε : Fin T → ℝ) (u : Fin T → ℝ) :
    P.guardrailPenaltyObj C ε u =
      ∑ i : Fin T, (P.J i (u i) + C * (P.evalConstraint u i - P.q i - ε i) ^ 2) :=
  rfl

@[simp]
theorem guardrailPenaltyObj_zero (C : ℝ) :
    P.guardrailPenaltyObj C 0 = P.penaltyObj C := by
  ext u
  simp [guardrailPenaltyObj_def, penaltyObj_def]

/-- Definition 1: replacing `qᵢ` by `q'ᵢ = qᵢ + εᵢ` in `Ĵ(u)` yields `Ĵ'(u)`. -/
theorem guardrailPenaltyObj_eq_penaltyObj_shifted (C : ℝ) (ε : Fin T → ℝ) (u : Fin T → ℝ) :
    P.guardrailPenaltyObj C ε u =
      ({ P with q := fun i ↦ P.q i + ε i } : MonotoneTimeProblem T n_w).penaltyObj C u := by
  simp only [guardrailPenaltyObj_def, penaltyObj_def, evalConstraint_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end MonotoneTimeProblem

/-- Coordinate partial derivative `∂g/∂u_k (u)` defined as the Fréchet derivative along
`Pi.single k 1`. -/
@[expose] noncomputable def partialCoord {T : ℕ} (g : (Fin T → ℝ) → ℝ) (u : Fin T → ℝ)
    (k : Fin T) : ℝ :=
  fderiv ℝ g u (Pi.single k 1)

theorem partialCoord_def {T : ℕ} (g : (Fin T → ℝ) → ℝ) (u : Fin T → ℝ) (k : Fin T) :
    partialCoord g u k = fderiv ℝ g u (Pi.single k 1) :=
  rfl

namespace MonotoneTimeProblem

variable {T n_w : ℕ} (P : MonotoneTimeProblem T n_w)

/-- Explicit coordinate gradient `∇Ĵ'(u)` of the guardrail-shifted penalty function. -/
@[expose] noncomputable def guardrailPenaltyGrad (C : ℝ) (ε : Fin T → ℝ)
    (u : Fin T → ℝ) : Fin T → ℝ :=
  fun k ↦
    deriv (P.J k) (u k) +
      2 * C * ∑ i : Fin T,
        (P.evalConstraint u i - P.q i - ε i) * partialCoord (fun v ↦ P.evalConstraint v i) u k

theorem guardrailPenaltyGrad_def (C : ℝ) (ε : Fin T → ℝ) (u : Fin T → ℝ) (k : Fin T) :
    P.guardrailPenaltyGrad C ε u k =
      deriv (P.J k) (u k) +
        2 * C * ∑ i : Fin T,
          (P.evalConstraint u i - P.q i - ε i) * partialCoord (fun v ↦ P.evalConstraint v i) u k :=
  rfl

/-- Explicit coordinate gradient `∇Ĵ(u)` of the standard penalty function. -/
@[expose] noncomputable def penaltyGrad (C : ℝ) (u : Fin T → ℝ) : Fin T → ℝ :=
  P.guardrailPenaltyGrad C 0 u

theorem penaltyGrad_def (C : ℝ) (u : Fin T → ℝ) :
    P.penaltyGrad C u = P.guardrailPenaltyGrad C 0 u :=
  rfl

/-- Differentiability of `v ↦ P.evalConstraint v i` when `P.f i` is differentiable. -/
theorem differentiable_evalConstraint (hf : ∀ i : Fin T, Differentiable ℝ (P.f i)) (i : Fin T) :
    Differentiable ℝ (fun v ↦ P.evalConstraint v i) :=
  (hf i).comp (differentiable_windowVec n_w P.uHist i)

/-- Fréchet derivative of `guardrailPenaltyObj C ε` at `u` when `P.J` and `P.f` are
differentiable. -/
theorem hasFDerivAt_guardrailPenaltyObj
    (hJ : ∀ i : Fin T, Differentiable ℝ (P.J i))
    (hf : ∀ i : Fin T, Differentiable ℝ (P.f i))
    (C : ℝ) (ε : Fin T → ℝ) (u : Fin T → ℝ) :
    HasFDerivAt (P.guardrailPenaltyObj C ε)
      (∑ i : Fin T,
        (deriv (P.J i) (u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ ℝ) i +
          (2 * C * (P.evalConstraint u i - P.q i - ε i)) •
            fderiv ℝ (fun v ↦ P.evalConstraint v i) u)) u := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin T)),
      HasFDerivAt (fun v : Fin T → ℝ ↦ P.J i (v i) + C * (P.evalConstraint v i - P.q i - ε i) ^ 2)
        (deriv (P.J i) (u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ ℝ) i +
          (2 * C * (P.evalConstraint u i - P.q i - ε i)) •
            fderiv ℝ (fun v ↦ P.evalConstraint v i) u) u := by
    intro i _
    have hJi : HasFDerivAt (fun v : Fin T → ℝ ↦ P.J i (v i))
        (deriv (P.J i) (u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ ℝ) i) u := by
      have hd : HasDerivAt (P.J i) (deriv (P.J i) (u i)) (u i) := (hJ i (u i)).hasDerivAt
      have hcomp := HasFDerivAt.comp u hd.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ ℝ) i).hasFDerivAt
      have heq :
          ContinuousLinearMap.toSpanSingleton ℝ (deriv (P.J i) (u i)) ∘SL
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ ℝ) i =
            deriv (P.J i) (u i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T ↦ ℝ) i := by
        ext w
        simp [smul_eq_mul, mul_comm]
      rwa [heq] at hcomp
    have hfi : HasFDerivAt (fun v : Fin T → ℝ ↦ P.evalConstraint v i - P.q i - ε i)
        (fderiv ℝ (fun v ↦ P.evalConstraint v i) u) u := by
      simpa using ((P.differentiable_evalConstraint hf i u).hasFDerivAt.sub_const
        (P.q i)).sub_const (ε i)
    have hsq : HasFDerivAt (fun v : Fin T → ℝ ↦ (P.evalConstraint v i - P.q i - ε i) ^ 2)
        (((2 : ℝ) * (P.evalConstraint u i - P.q i - ε i) ^ (2 - 1)) •
          fderiv ℝ (fun v ↦ P.evalConstraint v i) u) u := by
      convert hfi.pow 2 using 2
      simp [nsmul_eq_mul]
    have hcsq : HasFDerivAt (fun v : Fin T → ℝ ↦ C * (P.evalConstraint v i - P.q i - ε i) ^ 2)
        ((2 * C * (P.evalConstraint u i - P.q i - ε i)) •
          fderiv ℝ (fun v ↦ P.evalConstraint v i) u) u := by
      convert hsq.const_mul C using 1
      ext w
      simp [smul_eq_mul]
      ring
    exact hJi.add hcsq
  have hsum := HasFDerivAt.sum hterm
  have hfn :
      (∑ i : Fin T, fun v : Fin T → ℝ ↦
        P.J i (v i) + C * (P.evalConstraint v i - P.q i - ε i) ^ 2) =
      P.guardrailPenaltyObj C ε := by
    ext v
    simp [guardrailPenaltyObj_def]
  rwa [hfn] at hsum

/-- Coordinate partial derivatives of `guardrailPenaltyObj` match `guardrailPenaltyGrad`. -/
theorem partialCoord_guardrailPenaltyObj
    (hJ : ∀ i : Fin T, Differentiable ℝ (P.J i))
    (hf : ∀ i : Fin T, Differentiable ℝ (P.f i))
    (C : ℝ) (ε : Fin T → ℝ) (u : Fin T → ℝ) (k : Fin T) :
    partialCoord (P.guardrailPenaltyObj C ε) u k = P.guardrailPenaltyGrad C ε u k := by
  have hd := P.hasFDerivAt_guardrailPenaltyObj hJ hf C ε u
  rw [partialCoord_def, hd.fderiv, guardrailPenaltyGrad_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialCoord_def]
  ring

end MonotoneTimeProblem

/-! ### 4. Euclidean Nearest-Point Box Projection -/

/-- Existence of a Euclidean nearest point in a nonempty closed subset `S ⊆ ℝ`. -/
theorem exists_nearest_of_isClosed {S : Set ℝ} (hne : S.Nonempty) (hcl : IsClosed S) (x : ℝ) :
    ∃ y ∈ S, ∀ z ∈ S, dist x y ≤ dist x z := by
  obtain ⟨y₀, hy₀⟩ := hne
  let K : Set ℝ := S ∩ Metric.closedBall x (dist x y₀)
  have hK_compact : IsCompact K := (isCompact_closedBall x (dist x y₀)).inter_left hcl
  have hy₀B : y₀ ∈ Metric.closedBall x (dist x y₀) :=
    Metric.mem_closedBall.mpr (dist_comm y₀ x).le
  have hK_ne : K.Nonempty := ⟨y₀, hy₀, hy₀B⟩
  obtain ⟨y, hyK, hymin⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_const.dist continuous_id).continuousOn
  refine ⟨y, hyK.1, fun z hz ↦ ?_⟩
  by_cases hzB : z ∈ Metric.closedBall x (dist x y₀)
  · exact hymin ⟨hz, hzB⟩
  · rw [Metric.mem_closedBall, dist_comm, not_le] at hzB
    exact (hymin ⟨hy₀, hy₀B⟩).trans hzB.le

/-- Euclidean nearest-point projection onto a nonempty closed subset `S ⊆ ℝ`
(returning `x` if `S` is empty or non-closed). -/
@[expose] noncomputable def closedRealProj (S : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : S.Nonempty ∧ IsClosed S then
    Classical.choose (exists_nearest_of_isClosed h.1 h.2 x)
  else
    x

theorem closedRealProj_mem {S : Set ℝ} (hne : S.Nonempty) (hcl : IsClosed S) (x : ℝ) :
    closedRealProj S x ∈ S := by
  classical
  have h : S.Nonempty ∧ IsClosed S := ⟨hne, hcl⟩
  simp only [closedRealProj, h]
  exact (Classical.choose_spec (exists_nearest_of_isClosed h.1 h.2 x)).1

theorem closedRealProj_dist_le {S : Set ℝ} (hne : S.Nonempty) (hcl : IsClosed S)
    (x : ℝ) {z : ℝ} (hz : z ∈ S) :
    dist x (closedRealProj S x) ≤ dist x z := by
  classical
  have h : S.Nonempty ∧ IsClosed S := ⟨hne, hcl⟩
  simp only [closedRealProj, h]
  exact (Classical.choose_spec (exists_nearest_of_isClosed h.1 h.2 x)).2 z hz

/-- Monotone step preservation for Euclidean nearest-point projection in `ℝ`:
if `uStar ∈ S` and `uStar ≤ x`, then `uStar ≤ closedRealProj S x`. -/
theorem le_closedRealProj_of_le {S : Set ℝ} (hcl : IsClosed S) {uStar x : ℝ}
    (hu : uStar ∈ S) (hux : uStar ≤ x) :
    uStar ≤ closedRealProj S x := by
  by_contra hlt
  push Not at hlt
  have hdist := closedRealProj_dist_le ⟨uStar, hu⟩ hcl x hu
  rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (hlt.trans_le hux)),
    abs_of_nonneg (sub_nonneg.mpr hux)] at hdist
  linarith

/-- Componentwise Euclidean nearest-point projection `P_U : ℝ^T → ℝ^T` onto `U = ∏ᵢ Uᵢ`. -/
@[expose] noncomputable def boxProj {T : ℕ} (U : Fin T → Set ℝ) (v : Fin T → ℝ) : Fin T → ℝ :=
  fun i ↦ closedRealProj (U i) (v i)

theorem boxProj_def {T : ℕ} (U : Fin T → Set ℝ) (v : Fin T → ℝ) (i : Fin T) :
    boxProj U v i = closedRealProj (U i) (v i) :=
  rfl

theorem boxProj_mem {T : ℕ} {U : Fin T → Set ℝ}
    (hne : ∀ i : Fin T, (U i).Nonempty) (hcl : ∀ i : Fin T, IsClosed (U i))
    (v : Fin T → ℝ) :
    boxProj U v ∈ Set.pi Set.univ U :=
  fun i _ ↦ closedRealProj_mem (hne i) (hcl i) (v i)

/-- Euclidean squared-distance optimality of `boxProj U v` over `U = ∏ᵢ Uᵢ`. -/
theorem boxProj_sum_sq_le {T : ℕ} {U : Fin T → Set ℝ}
    (hne : ∀ i : Fin T, (U i).Nonempty) (hcl : ∀ i : Fin T, IsClosed (U i))
    (v : Fin T → ℝ) {w : Fin T → ℝ} (hw : w ∈ Set.pi Set.univ U) :
    ∑ i : Fin T, (v i - boxProj U v i) ^ 2 ≤ ∑ i : Fin T, (v i - w i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hd := closedRealProj_dist_le (hne i) (hcl i) (v i) (hw i (Set.mem_univ i))
  rw [Real.dist_eq, Real.dist_eq] at hd
  have hsq : |v i - closedRealProj (U i) (v i)| ^ 2 ≤ |v i - w i| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hd 2
  simpa [boxProj_def, sq_abs] using hsq

/-- Componentwise lower-bound preservation under `boxProj`: if `uStar ∈ U` and `uStar ≤ v`,
then `uStar ≤ boxProj U v`. -/
theorem le_boxProj_of_le {T : ℕ} {U : Fin T → Set ℝ} (hcl : ∀ i : Fin T, IsClosed (U i))
    {uStar v : Fin T → ℝ} (hu : uStar ∈ Set.pi Set.univ U) (huv : uStar ≤ v) :
    uStar ≤ boxProj U v :=
  fun i ↦ le_closedRealProj_of_le (hcl i) (hu i (Set.mem_univ i)) (huv i)

/-! ### 5. Standard Penalty Method and Guardrail Algorithm (Algorithms 1 & 2) -/

namespace MonotoneTimeProblem

variable {T n_w : ℕ} (P : MonotoneTimeProblem T n_w)

/-- Projected gradient descent step `P_U(u - α ∇Ĵ'(u))` for guardrail `ε`. -/
@[expose] noncomputable def gdStep (C α : ℝ) (ε : Fin T → ℝ) (u : Fin T → ℝ) : Fin T → ℝ :=
  boxProj P.U (fun k ↦ u k - α * P.guardrailPenaltyGrad C ε u k)

theorem gdStep_def (C α : ℝ) (ε : Fin T → ℝ) (u : Fin T → ℝ) :
    P.gdStep C α ε u = boxProj P.U (fun k ↦ u k - α * P.guardrailPenaltyGrad C ε u k) :=
  rfl

/-- Projected gradient descent step `P_U(u - α ∇Ĵ(u))` of the standard penalty method
(Algorithm 1, line 5). -/
@[expose] noncomputable def standardPenaltyStep (C α : ℝ) (u : Fin T → ℝ) : Fin T → ℝ :=
  P.gdStep C α 0 u

theorem standardPenaltyStep_def (C α : ℝ) (u : Fin T → ℝ) :
    P.standardPenaltyStep C α u = P.gdStep C α 0 u :=
  rfl

/-- Iterated sequence `u^j` generated by the standard penalty-based method (Algorithm 1). -/
@[expose] noncomputable def standardPenaltySeq (C α : ℝ) (u₀ : Fin T → ℝ) (j : ℕ) : Fin T → ℝ :=
  Nat.rec u₀ (fun _ u ↦ P.standardPenaltyStep C α u) j

@[simp]
theorem standardPenaltySeq_zero (C α : ℝ) (u₀ : Fin T → ℝ) :
    P.standardPenaltySeq C α u₀ 0 = u₀ :=
  rfl

@[simp]
theorem standardPenaltySeq_succ (C α : ℝ) (u₀ : Fin T → ℝ) (j : ℕ) :
    P.standardPenaltySeq C α u₀ (j + 1) =
      P.standardPenaltyStep C α (P.standardPenaltySeq C α u₀ j) :=
  rfl

theorem standardPenaltySeq_mem_boxSet
    (hne : ∀ i : Fin T, (P.U i).Nonempty) (hcl : ∀ i : Fin T, IsClosed (P.U i))
    (C α : ℝ) {u₀ : Fin T → ℝ} (hu₀ : u₀ ∈ P.boxSet) (j : ℕ) :
    P.standardPenaltySeq C α u₀ j ∈ P.boxSet := by
  induction j with
  | zero => exact hu₀
  | succ j _ =>
    exact boxProj_mem hne hcl
      (fun k ↦ P.standardPenaltySeq C α u₀ j k -
        α * P.guardrailPenaltyGrad C 0 (P.standardPenaltySeq C α u₀ j) k)

/-- Gradient descent stopping criterion: for `N` consecutive steps ending at `j`, every
coordinatewise step difference is strictly below `Δ`. -/
@[expose] def gdStoppingCriterion {T : ℕ} (N : ℕ) (Δ : ℝ) (seq : ℕ → (Fin T → ℝ))
    (j : ℕ) : Prop :=
  N ≤ j ∧ ∀ m < N, ∀ i : Fin T, |seq (j - m) i - seq (j - m - 1) i| < Δ

theorem gdStoppingCriterion_def {T : ℕ} (N : ℕ) (Δ : ℝ) (seq : ℕ → (Fin T → ℝ)) (j : ℕ) :
    gdStoppingCriterion N Δ seq j =
      (N ≤ j ∧ ∀ m < N, ∀ i : Fin T, |seq (j - m) i - seq (j - m - 1) i| < Δ) :=
  rfl

/-- Constraint satisfaction margin `γᵢ = fᵢ(uᵢ) - qᵢ` (Algorithm 2, line 8). -/
@[expose] noncomputable def guardrailMargin (u : Fin T → ℝ) (i : Fin T) : ℝ :=
  P.evalConstraint u i - P.q i

theorem guardrailMargin_def (u : Fin T → ℝ) (i : Fin T) :
    P.guardrailMargin u i = P.evalConstraint u i - P.q i :=
  rfl

/-- Outer-loop guardrail update `εᵢ^{k+1} = max(0, εᵢ^k - γᵢ^k / (k + 1))`
(Algorithm 2, line 9). -/
@[expose] noncomputable def guardrailUpdate (k : ℕ) (ε u : Fin T → ℝ) : Fin T → ℝ :=
  fun i ↦ max 0 (ε i - (1 / ((k + 1 : ℕ) : ℝ)) * P.guardrailMargin u i)

theorem guardrailUpdate_def (k : ℕ) (ε u : Fin T → ℝ) (i : Fin T) :
    P.guardrailUpdate k ε u i =
      max 0 (ε i - (1 / ((k + 1 : ℕ) : ℝ)) * P.guardrailMargin u i) :=
  rfl

/-- Inner gradient descent sequence `u^{k, j}` of Algorithm 2 for fixed guardrail `ε`. -/
@[expose] noncomputable def pgaInnerSeq (C α : ℝ) (ε u₀ : Fin T → ℝ) (j : ℕ) : Fin T → ℝ :=
  Nat.rec u₀ (fun _ u ↦ P.gdStep C α ε u) j

@[simp]
theorem pgaInnerSeq_zero (C α : ℝ) (ε u₀ : Fin T → ℝ) :
    P.pgaInnerSeq C α ε u₀ 0 = u₀ :=
  rfl

@[simp]
theorem pgaInnerSeq_succ (C α : ℝ) (ε u₀ : Fin T → ℝ) (j : ℕ) :
    P.pgaInnerSeq C α ε u₀ (j + 1) = P.gdStep C α ε (P.pgaInnerSeq C α ε u₀ j) :=
  rfl

/-- Single outer iteration of the Penalty-Based Guardrail Algorithm (Algorithm 2), running
`innerSteps` inner GD steps and updating the guardrail vector `ε`. -/
@[expose] noncomputable def pgaOuterStep (C α : ℝ) (innerSteps : ℕ) (k : ℕ)
    (state : (Fin T → ℝ) × (Fin T → ℝ)) : (Fin T → ℝ) × (Fin T → ℝ) :=
  let uEnd := P.pgaInnerSeq C α state.2 state.1 innerSteps
  (uEnd, P.guardrailUpdate k state.2 uEnd)

/-- Outer iteration trajectory `(u^{k, innerSteps}, ε^k)` of the Penalty-Based Guardrail
Algorithm initialized at `(u₀, 0)` (Algorithm 2, lines 1–10). -/
@[expose] noncomputable def pgaOuterSeq (C α : ℝ) (innerSteps : ℕ) (u₀ : Fin T → ℝ) (k : ℕ) :
    (Fin T → ℝ) × (Fin T → ℝ) :=
  Nat.rec (u₀, (0 : Fin T → ℝ)) (fun n st ↦ P.pgaOuterStep C α innerSteps n st) k

@[simp]
theorem pgaOuterSeq_zero (C α : ℝ) (innerSteps : ℕ) (u₀ : Fin T → ℝ) :
    P.pgaOuterSeq C α innerSteps u₀ 0 = (u₀, 0) :=
  rfl

@[simp]
theorem pgaOuterSeq_succ (C α : ℝ) (innerSteps : ℕ) (u₀ : Fin T → ℝ) (k : ℕ) :
    P.pgaOuterSeq C α innerSteps u₀ (k + 1) =
      P.pgaOuterStep C α innerSteps k (P.pgaOuterSeq C α innerSteps u₀ k) :=
  rfl

/-- Nonnegativity invariant of the guardrail variables across all outer iterations. -/
theorem pgaOuterSeq_guardrail_nonneg (C α : ℝ) (innerSteps : ℕ) (u₀ : Fin T → ℝ)
    (k : ℕ) (i : Fin T) :
    0 ≤ (P.pgaOuterSeq C α innerSteps u₀ k).2 i := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [pgaOuterSeq_succ, pgaOuterStep, guardrailUpdate_def]
    exact le_max_left 0 _

/-- Feasibility invariant `u ∈ U` across all outer iterations of PGA. -/
theorem pgaOuterSeq_mem_boxSet
    (hne : ∀ i : Fin T, (P.U i).Nonempty) (hcl : ∀ i : Fin T, IsClosed (P.U i))
    (C α : ℝ) (innerSteps : ℕ) {u₀ : Fin T → ℝ} (hu₀ : u₀ ∈ P.boxSet) (k : ℕ) :
    (P.pgaOuterSeq C α innerSteps u₀ k).1 ∈ P.boxSet := by
  induction k with
  | zero => exact hu₀
  | succ k ih =>
    simp only [pgaOuterSeq_succ, pgaOuterStep]
    cases innerSteps with
    | zero => exact ih
    | succ m =>
      let st := P.pgaOuterSeq C α (m + 1) u₀ k
      let uPrev := P.pgaInnerSeq C α st.2 st.1 m
      exact boxProj_mem hne hcl (fun j ↦ uPrev j - α * P.guardrailPenaltyGrad C st.2 uPrev j)

end MonotoneTimeProblem

end Papers.arxiv_2405_01984
