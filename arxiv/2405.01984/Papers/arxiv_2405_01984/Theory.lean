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

public import Papers.arxiv_2405_01984.Problem
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Monotone

/-!
# Theoretical Properties of the Penalty-Based Guardrail Algorithm

Complete formalization of the theoretical propositions in Section 4 of `arXiv:2405.01984`:

1. **Monotonicity of the penalty function on the feasible set** (Section 4, Proposition 1):
   `monotoneOn_penaltyObj_feasible` and `strictMonoOn_penaltyObj_feasible`.
2. **Constraint infeasibility at unconstrained/interior minima of `Ĵ(u)`**
   (Section 4, Proposition 2):
   - Causal vanishing of partial derivatives `partialCoord_evalConstraint_eq_zero_of_lt`.
   - Last-coordinate optimality equation `last_partial_deriv_eq_of_isLocalMin`.
   - Strict violation of the final inequality constraint `last_constraint_violated_of_isLocalMin`
     and existence of a violated constraint `exists_constraint_violated_of_isLocalMin`.
3. **Non-decreasing first gradient descent step under guardrail update**
   (Section 4, Proposition 3):
   - Algebraic expansion `guardrailPenaltyObj_expansion`.
   - Gradient identity `guardrailPenaltyGrad_eq_sub` and nonpositivity
     `guardrailPenaltyGrad_nonpos_of_isLocalMin` at any local minimum of `Ĵ(u)`.
   - Componentwise non-decrease of the first unprojected and projected gradient descent steps
     (`first_gd_step_unprojected_ge`, `first_gd_step_projected_ge`, `pgaInnerSeq_one_ge`) and
     resulting constraint monotonicity (`evalConstraint_first_gd_step_ge`).
   - Non-monotonicity bound `guardrailUpdate_le_of_margin_nonneg` when `γᵢ^k ≥ 0`.

## Main declarations

- **Proposition 1 (Feasible-set monotonicity of `Ĵ`)**:
  `MonotoneTimeProblem.monotoneOn_penaltyObj_feasible`,
  `MonotoneTimeProblem.strictMonoOn_penaltyObj_feasible`.
- **Proposition 2 (Infeasibility at minima of `Ĵ`)**:
  `MonotoneTimeProblem.partialCoord_evalConstraint_eq_zero_of_lt`,
  `MonotoneTimeProblem.partialCoord_evalConstraint_nonneg`,
  `MonotoneTimeProblem.penaltyGrad_last_eq`,
  `MonotoneTimeProblem.last_partial_deriv_eq_of_isLocalMin`,
  `MonotoneTimeProblem.last_constraint_violated_of_isLocalMin`,
  `MonotoneTimeProblem.exists_constraint_violated_of_isLocalMin`.
- **Proposition 3 (Guardrail step non-decrease)**:
  `MonotoneTimeProblem.guardrailPenaltyObj_expansion`,
  `MonotoneTimeProblem.guardrailPenaltyGrad_eq_sub`,
  `MonotoneTimeProblem.guardrailPenaltyGrad_nonpos_of_isLocalMin`,
  `MonotoneTimeProblem.first_gd_step_unprojected_ge`,
  `MonotoneTimeProblem.first_gd_step_projected_ge`,
  `MonotoneTimeProblem.pgaInnerSeq_one_ge`,
  `MonotoneTimeProblem.evalConstraint_first_gd_step_ge`,
  `MonotoneTimeProblem.guardrailUpdate_le_of_margin_nonneg`.

## Source correspondence

- Unlabelled Proposition (`ecai.tex:190-192`): `MonotoneTimeProblem.monotoneOn_penaltyObj_feasible`,
  `MonotoneTimeProblem.strictMonoOn_penaltyObj_feasible`.
- `\label{prop:infeasibility}` (`ecai.tex:197-217`):
  `MonotoneTimeProblem.last_partial_deriv_eq_of_isLocalMin`,
  `MonotoneTimeProblem.last_constraint_violated_of_isLocalMin`,
  `MonotoneTimeProblem.exists_constraint_violated_of_isLocalMin`.
- `\label{prop:guardrail}` (`ecai.tex:223-241`):
  `MonotoneTimeProblem.guardrailPenaltyObj_expansion`,
  `MonotoneTimeProblem.guardrailPenaltyGrad_eq_sub`,
  `MonotoneTimeProblem.guardrailPenaltyGrad_nonpos_of_isLocalMin`,
  `MonotoneTimeProblem.first_gd_step_unprojected_ge`,
  `MonotoneTimeProblem.first_gd_step_projected_ge`,
  `MonotoneTimeProblem.pgaInnerSeq_one_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01984

open Set Finset

namespace MonotoneTimeProblem

variable {T n_w : ℕ} (P : MonotoneTimeProblem T n_w)

/-! ### 1. Proposition 1: Monotonicity of `Ĵ` on the Feasible Set -/

/-- Proposition 1: when `C ≥ 0`, each `Jᵢ` is non-decreasing, and each `fᵢ` is non-decreasing,
the quadratic penalty function `Ĵ(u)` is non-decreasing on the feasible set `{u ∈ U | fᵢ(uᵢ) ≥ qᵢ}`.
-/
theorem monotoneOn_penaltyObj_feasible {C : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ i : Fin T, Monotone (P.J i)) (hf : ∀ i : Fin T, Monotone (P.f i)) :
    MonotoneOn (P.penaltyObj C) P.feasibleSet := by
  intro u hu v hv huv
  rw [mem_feasibleSet_iff] at hu hv
  simp only [penaltyObj_def]
  refine Finset.sum_le_sum fun i _ ↦ add_le_add (hJ i (huv i)) ?_
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hfi : P.evalConstraint u i ≤ P.evalConstraint v i :=
    hf i (monotone_windowVec n_w P.uHist i huv)
  have h0 : 0 ≤ P.evalConstraint u i - P.q i := sub_nonneg.mpr (hu.2 i)
  have hsub : P.evalConstraint u i - P.q i ≤ P.evalConstraint v i - P.q i :=
    sub_le_sub_right hfi (P.q i)
  exact pow_le_pow_left₀ h0 hsub 2

/-- Strict monotonicity of `Ĵ(u)` on the feasible set when each `Jᵢ` is strictly increasing. -/
theorem strictMonoOn_penaltyObj_feasible {C : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ i : Fin T, StrictMono (P.J i)) (hf : ∀ i : Fin T, Monotone (P.f i)) :
    StrictMonoOn (P.penaltyObj C) P.feasibleSet := by
  intro u hu v hv huv
  rw [mem_feasibleSet_iff] at hu hv
  simp only [penaltyObj_def]
  have hex : ∃ k : Fin T, u k < v k := by
    by_contra hall
    push Not at hall
    exact huv.ne (funext fun k ↦ le_antisymm (huv.le k) (hall k))
  obtain ⟨k, hk⟩ := hex
  refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ k, ?_⟩
  · intro i _
    refine add_le_add ((hJ i).monotone (huv.le i)) (mul_le_mul_of_nonneg_left ?_ hC)
    have hfi : P.evalConstraint u i ≤ P.evalConstraint v i :=
      hf i (monotone_windowVec n_w P.uHist i huv.le)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hu.2 i)) (sub_le_sub_right hfi (P.q i)) 2
  · refine add_lt_add_of_lt_of_le (hJ k hk) (mul_le_mul_of_nonneg_left ?_ hC)
    have hfk : P.evalConstraint u k ≤ P.evalConstraint v k :=
      hf k (monotone_windowVec n_w P.uHist k huv.le)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hu.2 k)) (sub_le_sub_right hfk (P.q k)) 2

/-! ### 2. Proposition 2: Infeasibility at Minima of `Ĵ` -/

private lemma hasDerivAt_lineStep {T : ℕ} (u : Fin T → ℝ) (k : Fin T) :
    HasDerivAt (fun t : ℝ ↦ u + t • Pi.single k (1 : ℝ)) (Pi.single k (1 : ℝ)) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add u

/-- Causal partial derivative vanishing: for `i < k`, `fᵢ(uᵢ)` does not depend on `u_k`, so
`∂(fᵢ ∘ windowᵢ)/∂u_k (u) = 0`. -/
theorem partialCoord_evalConstraint_eq_zero_of_lt
    (hf : ∀ i : Fin T, Differentiable ℝ (P.f i)) (u : Fin T → ℝ) {i k : Fin T} (hik : i < k) :
    partialCoord (fun v ↦ P.evalConstraint v i) u k = 0 := by
  have hconst : (fun t : ℝ ↦ P.evalConstraint (u + t • Pi.single k 1) i) =
      fun _ : ℝ ↦ P.evalConstraint u i := by
    ext t
    simp only [evalConstraint_def]
    congr 1
    refine windowVec_eq_of_eq_le n_w P.uHist fun j hji ↦ ?_
    have hjk : j ≠ k := (lt_of_le_of_lt hji hik).ne
    simp [hjk]
  have hcomp : HasDerivAt (fun t : ℝ ↦ P.evalConstraint (u + t • Pi.single k 1) i)
      (fderiv ℝ (fun v ↦ P.evalConstraint v i) u (Pi.single k 1)) 0 := by
    have h0 : u + (0 : ℝ) • Pi.single k (1 : ℝ) = u := by simp
    have hf0 : HasFDerivAt (fun v ↦ P.evalConstraint v i)
        (fderiv ℝ (fun v ↦ P.evalConstraint v i) u) (u + (0 : ℝ) • Pi.single k 1) := by
      simpa [h0] using (P.differentiable_evalConstraint hf i u).hasFDerivAt
    exact hf0.comp_hasDerivAt 0 (hasDerivAt_lineStep u k)
  rw [hconst] at hcomp
  have hzero : HasDerivAt (fun _ : ℝ ↦ P.evalConstraint u i) 0 0 := hasDerivAt_const 0 _
  rw [partialCoord_def]
  exact hcomp.unique hzero

/-- Nonnegativity of coordinate partial derivatives of `evalConstraint · i` when `fᵢ` is
monotone and differentiable. -/
theorem partialCoord_evalConstraint_nonneg
    (hf_mono : ∀ i : Fin T, Monotone (P.f i))
    (hf_diff : ∀ i : Fin T, Differentiable ℝ (P.f i))
    (u : Fin T → ℝ) (i k : Fin T) :
    0 ≤ partialCoord (fun v ↦ P.evalConstraint v i) u k := by
  have hmono_line : Monotone (fun t : ℝ ↦ P.evalConstraint (u + t • Pi.single k 1) i) := by
    intro t₁ t₂ ht
    refine hf_mono i (monotone_windowVec n_w P.uHist i fun j ↦ ?_)
    by_cases hjk : j = k
    · subst hjk
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      linarith
    · simp [hjk]
  have hcomp : HasDerivAt (fun t : ℝ ↦ P.evalConstraint (u + t • Pi.single k 1) i)
      (partialCoord (fun v ↦ P.evalConstraint v i) u k) 0 := by
    have h0 : u + (0 : ℝ) • Pi.single k (1 : ℝ) = u := by simp
    have hf0 : HasFDerivAt (fun v ↦ P.evalConstraint v i)
        (fderiv ℝ (fun v ↦ P.evalConstraint v i) u) (u + (0 : ℝ) • Pi.single k 1) := by
      simpa [h0] using (P.differentiable_evalConstraint hf_diff i u).hasFDerivAt
    rw [partialCoord_def]
    exact hf0.comp_hasDerivAt 0 (hasDerivAt_lineStep u k)
  exact hmono_line.deriv_nonneg.trans_eq hcomp.deriv

/-- At the final time step `lastIdx = T - 1`, only `f_{T-1}` depends on `u_{T-1}`, so the
last-coordinate gradient of `Ĵ` reduces to the single `i = lastIdx` penalty term. -/
theorem penaltyGrad_last_eq (hT : 0 < T)
    (hf : ∀ i : Fin T, Differentiable ℝ (P.f i)) (C : ℝ) (u : Fin T → ℝ) :
    let lastIdx : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
    P.penaltyGrad C u lastIdx =
      deriv (P.J lastIdx) (u lastIdx) +
        2 * C * (P.evalConstraint u lastIdx - P.q lastIdx) *
          partialCoord (fun v ↦ P.evalConstraint v lastIdx) u lastIdx := by
  intro lastIdx
  simp only [penaltyGrad_def, guardrailPenaltyGrad_def, Pi.zero_apply, sub_zero]
  have hsum : ∑ i : Fin T,
      (P.evalConstraint u i - P.q i) * partialCoord (fun v ↦ P.evalConstraint v i) u lastIdx =
      (P.evalConstraint u lastIdx - P.q lastIdx) *
        partialCoord (fun v ↦ P.evalConstraint v lastIdx) u lastIdx := by
    refine Finset.sum_eq_single lastIdx ?_ (fun h ↦ absurd (Finset.mem_univ lastIdx) h)
    intro i _ hilast
    have hilt : i < lastIdx := by
      rw [Fin.lt_def]
      dsimp only [lastIdx]
      have hi : (i : ℕ) < T := i.2
      have hne : (i : ℕ) ≠ T - 1 := fun h ↦ hilast (Fin.ext h)
      omega
    rw [P.partialCoord_evalConstraint_eq_zero_of_lt hf u hilt, mul_zero]
  rw [hsum]
  ring

/-- Proposition 2 (stationarity equation): at any local minimum `uStar` of `Ĵ(u)`,
`(f_T(u^*_T) - q_T) ∂f_T/∂u_T (u^*_T) = -(1 / (2C)) J'_T(u^*_T)`. -/
theorem last_partial_deriv_eq_of_isLocalMin (hT : 0 < T)
    (hJ : ∀ i : Fin T, Differentiable ℝ (P.J i))
    (hf : ∀ i : Fin T, Differentiable ℝ (P.f i))
    {C : ℝ} (hC : C ≠ 0) {uStar : Fin T → ℝ}
    (hmin : IsLocalMin (P.penaltyObj C) uStar) :
    let lastIdx : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
    (P.evalConstraint uStar lastIdx - P.q lastIdx) *
        partialCoord (fun v ↦ P.evalConstraint v lastIdx) uStar lastIdx =
      -(1 / (2 * C)) * deriv (P.J lastIdx) (uStar lastIdx) := by
  intro lastIdx
  have hf0 : fderiv ℝ (P.penaltyObj C) uStar = 0 := hmin.fderiv_eq_zero
  have hp0 : partialCoord (P.penaltyObj C) uStar lastIdx = 0 := by
    simp [partialCoord_def, hf0]
  rw [← P.guardrailPenaltyObj_zero C, P.partialCoord_guardrailPenaltyObj hJ hf C 0 uStar lastIdx,
    ← P.penaltyGrad_def C uStar, P.penaltyGrad_last_eq hT hf C uStar] at hp0
  have h2C : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hC
  field_simp [hC, h2C] at hp0 ⊢
  linarith

/-- Proposition 2 (final constraint violation): at any local minimum `uStar` of `Ĵ(u)` with
`C > 0` and `J'_T(u^*_T) > 0`, the final inequality constraint `f_T(u^*_T) - q_T < 0` is
strictly violated. -/
theorem last_constraint_violated_of_isLocalMin (hT : 0 < T)
    (hJ : ∀ i : Fin T, Differentiable ℝ (P.J i))
    (hf_mono : ∀ i : Fin T, Monotone (P.f i))
    (hf_diff : ∀ i : Fin T, Differentiable ℝ (P.f i))
    {C : ℝ} (hC : 0 < C) {uStar : Fin T → ℝ}
    (hmin : IsLocalMin (P.penaltyObj C) uStar)
    (hJpos : 0 < deriv (P.J ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩)
      (uStar ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩)) :
    let lastIdx : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
    P.evalConstraint uStar lastIdx - P.q lastIdx < 0 := by
  intro lastIdx
  have heq := P.last_partial_deriv_eq_of_isLocalMin hT hJ hf_diff hC.ne' hmin
  have hnonneg : 0 ≤ partialCoord (fun v ↦ P.evalConstraint v lastIdx) uStar lastIdx :=
    P.partialCoord_evalConstraint_nonneg hf_mono hf_diff uStar lastIdx lastIdx
  have hrhs : -(1 / (2 * C)) * deriv (P.J lastIdx) (uStar lastIdx) < 0 := by
    have hinv : 0 < 1 / (2 * C) := one_div_pos.mpr (by linarith)
    nlinarith
  rw [← heq] at hrhs
  by_contra hge
  push Not at hge
  have hprod : 0 ≤ (P.evalConstraint uStar lastIdx - P.q lastIdx) *
      partialCoord (fun v ↦ P.evalConstraint v lastIdx) uStar lastIdx :=
    mul_nonneg hge hnonneg
  linarith

/-- Proposition 2: at any local minimum `uStar` of `Ĵ(u)` with `C > 0` and `J'_T(u^*_T) > 0`,
at least one inequality constraint `fᵢ(u^*_i) ≥ qᵢ` is violated (`¬ P.IsFeasible uStar`). -/
theorem exists_constraint_violated_of_isLocalMin (hT : 0 < T)
    (hJ : ∀ i : Fin T, Differentiable ℝ (P.J i))
    (hf_mono : ∀ i : Fin T, Monotone (P.f i))
    (hf_diff : ∀ i : Fin T, Differentiable ℝ (P.f i))
    {C : ℝ} (hC : 0 < C) {uStar : Fin T → ℝ}
    (hmin : IsLocalMin (P.penaltyObj C) uStar)
    (hJpos : 0 < deriv (P.J ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩)
      (uStar ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩)) :
    ∃ i : Fin T, P.evalConstraint uStar i < P.q i := by
  refine ⟨⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩, ?_⟩
  linarith [P.last_constraint_violated_of_isLocalMin hT hJ hf_mono hf_diff hC hmin hJpos]

/-! ### 3. Proposition 3: Non-Decrease of First Gradient Descent Step under Guardrail -/

/-- Algebraic expansion of the guardrail-shifted penalty function:
`Ĵ'(u) = Ĵ(u) + C ∑ᵢ (εᵢ² - 2 εᵢ (fᵢ(uᵢ) - qᵢ))`. -/
theorem guardrailPenaltyObj_expansion (C : ℝ) (ε : Fin T → ℝ) (u : Fin T → ℝ) :
    P.guardrailPenaltyObj C ε u =
      P.penaltyObj C u +
        C * ∑ i : Fin T, (ε i ^ 2 - 2 * ε i * (P.evalConstraint u i - P.q i)) := by
  simp only [guardrailPenaltyObj_def, penaltyObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Gradient identity relating `∇Ĵ'(u)` and `∇Ĵ(u)`:
`(∇Ĵ'(u))_k = (∇Ĵ(u))_k - 2C ∑ᵢ εᵢ ∂(fᵢ ∘ windowᵢ)/∂u_k (u)`. -/
theorem guardrailPenaltyGrad_eq_sub (C : ℝ) (ε : Fin T → ℝ) (u : Fin T → ℝ) (k : Fin T) :
    P.guardrailPenaltyGrad C ε u k =
      P.penaltyGrad C u k -
        2 * C * ∑ i : Fin T, ε i * partialCoord (fun v ↦ P.evalConstraint v i) u k := by
  simp only [guardrailPenaltyGrad_def, penaltyGrad_def, Pi.zero_apply, sub_zero,
    Finset.mul_sum]
  have hsum :
      ∑ x : Fin T,
        2 * C * ((P.evalConstraint u x - P.q x - ε x) *
          partialCoord (fun v ↦ P.evalConstraint v x) u k) =
      ∑ x : Fin T,
        (2 * C * ((P.evalConstraint u x - P.q x) *
            partialCoord (fun v ↦ P.evalConstraint v x) u k) -
          2 * C * (ε x * partialCoord (fun v ↦ P.evalConstraint v x) u k)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hsum, Finset.sum_sub_distrib]
  ring

/-- Proposition 3 (gradient nonpositivity): at any local minimum `uStar` of `Ĵ(u)`, for
`C ≥ 0`, `εᵢ ≥ 0`, and non-decreasing differentiable `fᵢ`, every coordinate of `∇Ĵ'(uStar)`
is nonpositive (`(∇Ĵ'(uStar))_k ≤ 0`). -/
theorem guardrailPenaltyGrad_nonpos_of_isLocalMin
    (hJ : ∀ i : Fin T, Differentiable ℝ (P.J i))
    (hf_mono : ∀ i : Fin T, Monotone (P.f i))
    (hf_diff : ∀ i : Fin T, Differentiable ℝ (P.f i))
    {C : ℝ} (hC : 0 ≤ C) {ε : Fin T → ℝ} (hε : ∀ i : Fin T, 0 ≤ ε i)
    {uStar : Fin T → ℝ} (hmin : IsLocalMin (P.penaltyObj C) uStar) (k : Fin T) :
    P.guardrailPenaltyGrad C ε uStar k ≤ 0 := by
  have hf0 : fderiv ℝ (P.penaltyObj C) uStar = 0 := hmin.fderiv_eq_zero
  have hp0 : P.penaltyGrad C uStar k = 0 := by
    have hpc : partialCoord (P.penaltyObj C) uStar k = 0 := by simp [partialCoord_def, hf0]
    rw [← P.guardrailPenaltyObj_zero C,
      P.partialCoord_guardrailPenaltyObj hJ hf_diff C 0 uStar k, ← P.penaltyGrad_def] at hpc
    exact hpc
  rw [P.guardrailPenaltyGrad_eq_sub C ε uStar k, hp0, zero_sub]
  have hsum_nonneg :
      0 ≤ ∑ i : Fin T, ε i * partialCoord (fun v ↦ P.evalConstraint v i) uStar k :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hε i) (P.partialCoord_evalConstraint_nonneg hf_mono hf_diff uStar i k)
  nlinarith

/-- Proposition 3 (unprojected first GD step): at any local minimum `uStar` of `Ĵ(u)` with
`α ≥ 0`, the unprojected first gradient descent step on `Ĵ'(u)` does not decrease any
coordinate `uStar_k`. -/
theorem first_gd_step_unprojected_ge
    (hJ : ∀ i : Fin T, Differentiable ℝ (P.J i))
    (hf_mono : ∀ i : Fin T, Monotone (P.f i))
    (hf_diff : ∀ i : Fin T, Differentiable ℝ (P.f i))
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    {ε : Fin T → ℝ} (hε : ∀ i : Fin T, 0 ≤ ε i)
    {uStar : Fin T → ℝ} (hmin : IsLocalMin (P.penaltyObj C) uStar) (k : Fin T) :
    uStar k ≤ uStar k - α * P.guardrailPenaltyGrad C ε uStar k := by
  have hg := P.guardrailPenaltyGrad_nonpos_of_isLocalMin hJ hf_mono hf_diff hC hε hmin k
  have hprod : α * P.guardrailPenaltyGrad C ε uStar k ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hα hg
  linarith

/-- Proposition 3 (projected first GD step): at any local minimum `uStar ∈ U` of `Ĵ(u)` with
`α ≥ 0`, the projected first gradient descent step `P_U(uStar - α ∇Ĵ'(uStar))` on `Ĵ'(u)`
does not decrease any coordinate `uStar_k`. -/
theorem first_gd_step_projected_ge
    (hcl : ∀ i : Fin T, IsClosed (P.U i))
    (hJ : ∀ i : Fin T, Differentiable ℝ (P.J i))
    (hf_mono : ∀ i : Fin T, Monotone (P.f i))
    (hf_diff : ∀ i : Fin T, Differentiable ℝ (P.f i))
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    {ε : Fin T → ℝ} (hε : ∀ i : Fin T, 0 ≤ ε i)
    {uStar : Fin T → ℝ} (huU : uStar ∈ P.boxSet)
    (hmin : IsLocalMin (P.penaltyObj C) uStar) :
    uStar ≤ P.gdStep C α ε uStar := by
  rw [gdStep_def]
  refine le_boxProj_of_le hcl huU fun k ↦ ?_
  exact P.first_gd_step_unprojected_ge hJ hf_mono hf_diff hC hα hε hmin k

/-- Proposition 3 expressed directly on the first inner iterate `pgaInnerSeq C α ε uStar 1`
of Algorithm 2. -/
theorem pgaInnerSeq_one_ge
    (hcl : ∀ i : Fin T, IsClosed (P.U i))
    (hJ : ∀ i : Fin T, Differentiable ℝ (P.J i))
    (hf_mono : ∀ i : Fin T, Monotone (P.f i))
    (hf_diff : ∀ i : Fin T, Differentiable ℝ (P.f i))
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    {ε : Fin T → ℝ} (hε : ∀ i : Fin T, 0 ≤ ε i)
    {uStar : Fin T → ℝ} (huU : uStar ∈ P.boxSet)
    (hmin : IsLocalMin (P.penaltyObj C) uStar) :
    uStar ≤ P.pgaInnerSeq C α ε uStar 1 :=
  P.first_gd_step_projected_ge hcl hJ hf_mono hf_diff hC hα hε huU hmin

/-- Consequence of Proposition 3 (lines 243–244): since each `fᵢ` is non-decreasing, the
constraint values `fᵢ(uᵢ)` do not decrease after the first guardrail GD step. -/
theorem evalConstraint_first_gd_step_ge
    (hcl : ∀ i : Fin T, IsClosed (P.U i))
    (hJ : ∀ i : Fin T, Differentiable ℝ (P.J i))
    (hf_mono : ∀ i : Fin T, Monotone (P.f i))
    (hf_diff : ∀ i : Fin T, Differentiable ℝ (P.f i))
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    {ε : Fin T → ℝ} (hε : ∀ i : Fin T, 0 ≤ ε i)
    {uStar : Fin T → ℝ} (huU : uStar ∈ P.boxSet)
    (hmin : IsLocalMin (P.penaltyObj C) uStar) (i : Fin T) :
    P.evalConstraint uStar i ≤ P.evalConstraint (P.gdStep C α ε uStar) i :=
  hf_mono i (monotone_windowVec n_w P.uHist i
    (P.first_gd_step_projected_ge hcl hJ hf_mono hf_diff hC hα hε huU hmin))

/-- Outer-loop non-monotonicity bound (line 246): when `γᵢ^k ≥ 0` and `εᵢ^k ≥ 0`, the updated
guardrail satisfies `εᵢ^{k+1} ≤ εᵢ^k`. -/
theorem guardrailUpdate_le_of_margin_nonneg (k : ℕ) {ε u : Fin T → ℝ} {i : Fin T}
    (hε : 0 ≤ ε i) (hγ : 0 ≤ P.guardrailMargin u i) :
    P.guardrailUpdate k ε u i ≤ ε i := by
  rw [guardrailUpdate_def, max_le_iff]
  refine ⟨hε, ?_⟩
  have hstep : 0 ≤ (1 / ((k + 1 : ℕ) : ℝ)) * P.guardrailMargin u i :=
    mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) hγ
  linarith

end MonotoneTimeProblem

end Papers.arxiv_2405_01984
