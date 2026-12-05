module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bosso, Marco Borghesi, Andrea
   Iannelli, Giuseppe Notarstefano, Andrew R. Teel, "Derivative-Free Data-Driven Control of
   Continuous-Time Linear Time-Invariant Systems", arXiv:2410.24167,
   https://arxiv.org/abs/2410.24167. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24167.OutputFeedbackControl
public import Papers.arxiv_2410_24167.OutputFeedbackRealization
public import Papers.arxiv_2410_24167.Preliminaries
public import Papers.arxiv_2410_24167.StateFeedback

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Intended-Domain Witnesses, Section 5 Benchmark Plants, and Source Discrepancies Verification

This module provides non-degenerate intended-domain instantiations, benchmark system
verifications from Section `\ref{sec:numerical_example}` of `arXiv:2410.24167`, and a compiling
counterexample for the typographical omission in Section 3.2 (`\eqref{eq:open_loop_state}`),
proved under standard Lean axioms:

1. **Joint non-vacuity of Theorem 1**: on an unstable open-loop SISO plant
   `(A, B) = ([1], [1])` with filter gains `λ = γ = 1`, sampling period `T_s = 1`, and `N = 3`
   samples under excitation input `u(t) = 2t + 1`, the trajectory `(x(t), ζ̂(t))` satisfies all
   hypotheses of `thm_state_feasible`, `thm_state_hurwitz`, and `thm_state_globallyExpStable`
   simultaneously (`thm_state_joint_nonvacuous`).
2. **Joint non-vacuity of Lemma 3 and Theorem 2**: on
   the unstable open-loop SISO plant `(A, b, c) = ([1], [1], [1])` with filter parameters
   `Λ = [-1]`, `ℓ = [1]`, sampling period `T_s = 1`, and `N = 4` samples, an explicit realization
   intertwiner `(Π₁, Π₂, θ₁, θ₂) = ([2], [1], [2], [1])` and sampled trajectory jointly satisfy
   all hypotheses of `thm_output_feasible`, `thm_output_hurwitz`, and
   `thm_output_globallyExpStable` (`thm_output_joint_nonvacuous`).
3. **Section 5 benchmark plants**:
   - The 4-state, 2-input unstable linearized batch reactor `(batchReactorA, batchReactorB)` of
     Section 5.1 is controllable (`batchReactorA_isControllable`).
   - The 3rd-order non-minimum phase SISO system `(nonMinPhaseA, nonMinPhaseB, nonMinPhaseC)`
     in controllability canonical form for `(s - 1)/(s(s^2 + 4))` of Section 5.2 is controllable
     and observable (`nonMinPhase_isControllable`, `nonMinPhase_isObservable`), and its filter
     parameters `Λ = diag(-1, -2, -3)`, `ℓ = col(1, 2, 3)` are Hurwitz and controllable.
4. **Section 3.2 display typo verification (`errata_open_loop_state_unit_matrix_false`)**:
   explicit counterexample showing that replacing `[A + λ I_n  B]` by `[A + I_n  B]` in the
   intermediate display equations for `\dot{ε}` breaks both equalities whenever `λ ≠ 1`.

## Main declarations

- `witnessStateA`, `witnessStateB`, `witnessStateU`, `witnessStateX`, `witnessStateZeta`,
  `witnessStateZetaDot`, `thm_state_joint_nonvacuous`.
- `witnessOutputOne`, `witnessOutputTwo`, `witnessOutputChi`, `witnessOutputChiDot`,
  `witnessOutput_intertwiner`, `thm_output_joint_nonvacuous`.
- `batchReactorA`, `batchReactorB`, `batchReactorA_isControllable`.
- `nonMinPhaseA`, `nonMinPhaseB`, `nonMinPhaseC`, `nonMinPhaseLam`, `nonMinPhaseEll`,
  `nonMinPhase_isControllable`, `nonMinPhase_isObservable`.
- `errata_open_loop_state_unit_matrix_false`.

## Source correspondence

Corresponds to `arxiv_continuous_time_data_driven.tex`,
Section `\ref{sec:numerical_example}` (lines 703–760), together with intended-domain witness
instantiations for Theorems `\ref{thm:state}` and `\ref{thm:output}` and counterexample
verification for Section 3.2 (lines 331–338), confirming in
`errata_open_loop_state_unit_matrix_false` that `[A + I_n  B]` in lines 332 and 337 of
`arxiv_continuous_time_data_driven.tex` is a typographical omission of `\lambda` in the
intermediate display step for `\dot{\epsilon}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_24167

open Matrix

private lemma hasDerivAt_of_coord {ι : Type*} {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t := by
  convert (hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt).hasDerivAt
  ext i
  simp

/-! ### 1. Joint Non-Vacuity Witness for Theorem 1 (Unstable Open-Loop Plant) -/

section Theorem1Witness

/-- Unstable 1-state open-loop plant matrix `A = [1]` for Theorem 1 witness. -/
def witnessStateA : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1

/-- Input matrix `B = [1]` for Theorem 1 witness. -/
def witnessStateB : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1

/-- Affine excitation input `u(t) = [2t + 1]` for Theorem 1 and Theorem 2 witnesses. -/
def witnessStateU : ℝ → Fin 1 → ℝ := fun t _ ↦ 2 * t + 1

/-- Exact state trajectory `x(t) = [3 e^t - 2t - 3]` of `x' = x + 2t + 1`, `x(0) = 0`. -/
noncomputable def witnessStateX : ℝ → Fin 1 → ℝ := fun t _ ↦ 3 * Real.exp t - 2 * t - 3

/-- Exact zero-initialized filter state
`ζ̂(t) = ((3 e^t - e^{-t})/2 - 2t - 1, 2t - 1 + e^{-t})`. -/
noncomputable def witnessStateZeta : ℝ → Fin 1 ⊕ Fin 1 → ℝ
  | t, Sum.inl _ => (3 * Real.exp t - Real.exp (-t)) / 2 - 2 * t - 1
  | t, Sum.inr _ => 2 * t - 1 + Real.exp (-t)

/-- Time derivative `ζ̂'(t) = ((3 e^t + e^{-t})/2 - 2, 2 - e^{-t})` of `witnessStateZeta`. -/
noncomputable def witnessStateZetaDot : ℝ → Fin 1 ⊕ Fin 1 → ℝ
  | t, Sum.inl _ => (3 * Real.exp t + Real.exp (-t)) / 2 - 2
  | t, Sum.inr _ => 2 - Real.exp (-t)

private lemma witnessState_isControllable : witnessStateA.IsControllable witnessStateB := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro v
  rw [Matrix.reachableSubmodule_def]
  refine Submodule.mem_iSup_of_mem 0 ⟨v, ?_⟩
  ext i
  fin_cases i
  simp [witnessStateB, Matrix.mulVec, dotProduct]

private lemma witnessState_hasDerivAt_x (t : ℝ) :
    HasDerivAt witnessStateX (witnessStateA *ᵥ witnessStateX t + witnessStateB *ᵥ witnessStateU t)
      t := by
  refine hasDerivAt_of_coord fun i ↦ ?_
  fin_cases i
  have h1 :
      HasDerivAt (fun s : ℝ ↦ 3 * Real.exp s - 2 * s - 3) (3 * Real.exp t - 2) t := by
    have hd :=
      (((Real.hasDerivAt_exp t).const_mul 3).sub ((hasDerivAt_id t).const_mul 2)).sub_const 3
    simpa using hd
  have heq :
      (witnessStateA *ᵥ witnessStateX t + witnessStateB *ᵥ witnessStateU t) 0 =
        3 * Real.exp t - 2 := by
    simp [witnessStateA, witnessStateB, witnessStateX, witnessStateU, Matrix.mulVec, dotProduct]
    ring
  simpa [witnessStateX, heq] using h1

private lemma witnessState_hasDerivAt_zeta (t : ℝ) :
    HasDerivAt witnessStateZeta (witnessStateZetaDot t) t := by
  refine hasDerivAt_of_coord fun i ↦ ?_
  rcases i with i | i <;> fin_cases i
  · have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hsum :
        HasDerivAt (fun s : ℝ ↦ (3 * Real.exp s - Real.exp (-s)) / 2 - 2 * s - 1)
          ((3 * Real.exp t - -Real.exp (-t)) / 2 - 2) t := by
      have hd :=
        (((((Real.hasDerivAt_exp t).const_mul 3).sub hneg).div_const 2).sub
          ((hasDerivAt_id t).const_mul 2)).sub_const 1
      simpa using hd
    simpa [witnessStateZeta, witnessStateZetaDot, sub_eq_add_neg] using hsum
  · have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hsub :
        HasDerivAt (fun s : ℝ ↦ 2 * s - 1 + Real.exp (-s)) (2 + -Real.exp (-t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s - 1) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
      exact hlin.add hneg
    simpa [witnessStateZeta, witnessStateZetaDot, sub_eq_add_neg] using hsub

private lemma witnessState_zetaDot_eq (t : ℝ) :
    witnessStateZetaDot t =
      -(1 : ℝ) • witnessStateZeta t + (1 : ℝ) • Sum.elim (witnessStateX t) (witnessStateU t) := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    simp [witnessStateZetaDot, witnessStateZeta, witnessStateX, witnessStateU] <;> ring

private lemma witnessState_filter :
    IsStateFilterTrajectoryOn 3 1 1 witnessStateU witnessStateX witnessStateZeta := by
  refine ⟨?_, fun t _ ↦ ?_⟩
  · ext i
    rcases i with i | i <;> fin_cases i <;> simp [witnessStateZeta]; norm_num
  · rw [← witnessState_zetaDot_eq t]
    exact (witnessState_hasDerivAt_zeta t).hasDerivWithinAt

private def witnessStateRowEquiv : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 3 where
  toFun
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr _) => 1
    | Sum.inr _ => 2
  invFun i := match i.val with
    | 0 => Sum.inl (Sum.inl 0)
    | 1 => Sum.inl (Sum.inr 0)
    | _ => Sum.inr 0
  left_inv := by
    rintro ((i | i) | i) <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

private lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (-1)]

private lemma witnessState_batch_reindexed_det_ne_zero :
    ((Matrix.fromRows (sampleBatch 1 3 witnessStateZeta) (sampleBatch 1 3 witnessStateU)).reindex
      witnessStateRowEquiv (Equiv.refl (Fin 3))).det ≠ 0 := by
  let M : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) (Fin 3) ℝ :=
    Matrix.fromRows (sampleBatch 1 3 witnessStateZeta) (sampleBatch 1 3 witnessStateU)
  let e := witnessStateRowEquiv
  let A3 := M.reindex e (Equiv.refl (Fin 3))
  change A3.det ≠ 0
  have hent : ∀ (i j : Fin 3),
      A3 i j =
        ![![0, (3 * Real.exp 1 - Real.exp (-1)) / 2 - 3,
            (3 * Real.exp 2 - Real.exp (-2)) / 2 - 5],
          ![0, 1 + Real.exp (-1), 3 + Real.exp (-2)],
          ![1, 3, 5]] i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [A3, M, e, witnessStateRowEquiv, sampleBatch_apply,
        witnessStateZeta, witnessStateU] <;> norm_num <;> ring
  have hdet :
      A3.det =
        0 * (1 + Real.exp (-1)) * 5 - 0 * (3 + Real.exp (-2)) * 3 -
          ((3 * Real.exp 1 - Real.exp (-1)) / 2 - 3) * 0 * 5 +
          ((3 * Real.exp 1 - Real.exp (-1)) / 2 - 3) * (3 + Real.exp (-2)) * 1 +
          ((3 * Real.exp 2 - Real.exp (-2)) / 2 - 5) * 0 * 3 -
          ((3 * Real.exp 2 - Real.exp (-2)) / 2 - 5) * (1 + Real.exp (-1)) * 1 := by
    rw [Matrix.det_fin_three]
    simp [hent]
  rw [hdet]
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hexpm2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hlt : Real.exp (-1) < 1 / 2 := exp_neg_one_lt_half
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  rw [hexp2, hexpm2]
  set r : ℝ := Real.exp (-1)
  set s : ℝ := Real.exp 1
  have hs : s = r⁻¹ := eq_inv_of_mul_eq_one_left hexp1
  intro h
  rw [hs] at h
  have hr_ne : r ≠ 0 := ne_of_gt hpos
  field_simp at h
  ring_nf at h
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hpos
  have hr3 : 0 < r ^ 3 := pow_pos hpos 3
  have hr4 : 0 < r ^ 4 := pow_pos hpos 4
  nlinarith

/-- **Joint non-vacuity of Theorem 1**:
for the unstable open-loop SISO plant `(A, B) = ([1], [1])` with tuning `λ = γ = 1`, `T_s = 1`,
and `N = 3` samples on `[0, 3]`, all hypotheses of `thm_state_feasible`, `thm_state_hurwitz`, and
`thm_state_globallyExpStable` hold simultaneously, yielding a feasible state-feedback data LMI
solution `Q` whose gain renders the closed-loop interconnection globally exponentially stable. -/
theorem thm_state_joint_nonvacuous :
    ∃ Q : Matrix (Fin 3) (Fin 1 ⊕ Fin 1) ℝ,
      isStateDataLMISol 1
        (sampleBatch 1 3 witnessStateZeta)
        (sampleBatch 1 3 witnessStateZetaDot)
        (stateErrorBatch 1 1 3 (witnessStateX 0)) Q ∧
      IsGloballyExpStable
        (stateClosedLoopMatrix witnessStateA witnessStateB 1 1
          (stateDataGain (sampleBatch 1 3 witnessStateU)
            (sampleBatch 1 3 witnessStateZeta) Q)) := by
  have hx : IsInputStateTrajectoryOn 3 witnessStateA witnessStateB witnessStateU witnessStateX :=
    fun t _ ↦ (witnessState_hasDerivAt_x t).hasDerivWithinAt
  have hζ' : ∀ k : Fin 3,
      HasDerivWithinAt witnessStateZeta (witnessStateZetaDot ((k : ℝ) * 1)) (Set.Icc 0 3)
        ((k : ℝ) * 1) :=
    fun k ↦ (witnessState_hasDerivAt_zeta ((k : ℝ) * 1)).hasDerivWithinAt
  have hexc :
      (Matrix.fromRows (sampleBatch 1 3 witnessStateZeta)
        (sampleBatch 1 3 witnessStateU)).rank = 1 + 2 * 1 := by
    let M := Matrix.fromRows (sampleBatch 1 3 witnessStateZeta) (sampleBatch 1 3 witnessStateU)
    let M' := M.reindex witnessStateRowEquiv (Equiv.refl (Fin 3))
    have hunit : IsUnit M' :=
      (Matrix.isUnit_iff_isUnit_det M').mpr
        (IsUnit.mk0 M'.det witnessState_batch_reindexed_det_ne_zero)
    have hfull : M'.rank = 3 := by
      simpa using Matrix.rank_of_isUnit M' hunit
    change M.rank = 1 + 2 * 1
    rw [← Matrix.rank_reindex witnessStateRowEquiv (Equiv.refl (Fin 3)) M]
    exact hfull
  obtain ⟨Q, hQ⟩ :=
    thm_state_feasible (by norm_num : (0 : ℝ) < 1) (by norm_num : (3 : ℝ) * 1 ≤ 3)
      (by norm_num : (1 : ℝ) ≠ 0) witnessState_isControllable hx witnessState_filter hζ' hexc
  refine ⟨Q, hQ, ?_⟩
  exact thm_state_globallyExpStable (by norm_num : (0 : ℝ) < 1) (by norm_num : (3 : ℝ) * 1 ≤ 3)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≠ 0) hx witnessState_filter hζ' hQ

end Theorem1Witness

/-! ### 2. Joint Non-Vacuity Witness for Lemma 3 and Theorem 2 -/

section Theorem2Witness

/-- Unit scalar vector `[1] : Fin 1 → ℝ` for SISO output-feedback witness. -/
def witnessOutputOne : Fin 1 → ℝ := fun _ ↦ 1

/-- Scalar `1 × 1` matrix `[2]` for SISO realization intertwiner witness. -/
def witnessOutputTwo : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 2

/-- Auxiliary filter state `χ(t) = [e^{-t}]` for Theorem 2 witness. -/
noncomputable def witnessOutputChi : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-t)

/-- Time derivative `χ'(t) = [-e^{-t}]` of `witnessOutputChi`. -/
noncomputable def witnessOutputChiDot : ℝ → Fin 1 → ℝ := fun t _ ↦ -Real.exp (-t)

/-- Concrete non-degenerate realization intertwiner witnessing Lemma 3 on
the unstable open-loop SISO plant `(A, b, c) = ([1], [1], [1])` with `Λ = [-1]` and `ℓ = [1]`. -/
theorem witnessOutput_intertwiner :
    IsOutputRealizationIntertwiner witnessStateA witnessOutputOne witnessOutputOne
      (Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ))) witnessOutputOne
      witnessOutputTwo (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 2) witnessOutputOne := by
  refine ⟨?_, ?_, ?_, ?_, (1 : Matrix (Fin 1) (Fin 1) ℝ), by simp, ?_⟩
  · intro v
    refine ⟨Sum.elim (fun _ ↦ 0) v, ?_⟩
    ext i
    fin_cases i
    simp [Matrix.fromCols, Matrix.mulVec, dotProduct]
  · ext i (j | k) <;> fin_cases i
    · fin_cases j
      simp [outputFilterF_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMulVec_apply,
        Matrix.fromCols, witnessStateA, witnessOutputTwo, witnessOutputOne]
      norm_num
    · fin_cases k
      simp [outputFilterF_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.vecMulVec_apply,
        Matrix.fromCols, witnessStateA, witnessOutputTwo, witnessOutputOne]
      norm_num
  · ext i j
    fin_cases i; fin_cases j
    simp [outputFilterG_def, Matrix.mul_apply, Fintype.sum_sum_type, witnessOutputOne]
  · ext i (j | k) <;> fin_cases i
    · fin_cases j
      simp [outputFilterC_def, Matrix.mul_apply, Matrix.fromCols,
        witnessOutputTwo, witnessOutputOne]
    · fin_cases k
      simp [outputFilterC_def, Matrix.mul_apply, Matrix.fromCols, witnessOutputOne]
  · ext i j
    fin_cases i; fin_cases j
    simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      witnessStateA, witnessOutputTwo, witnessOutputOne]
    norm_num

private def witnessOutputRowEquiv : (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ⊕ Fin 1 ≃ Fin 4 where
  toFun
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr (Sum.inl _)) => 1
    | Sum.inl (Sum.inr (Sum.inr _)) => 2
    | Sum.inr _ => 3
  invFun i := match i.val with
    | 0 => Sum.inl (Sum.inl 0)
    | 1 => Sum.inl (Sum.inr (Sum.inl 0))
    | 2 => Sum.inl (Sum.inr (Sum.inr 0))
    | _ => Sum.inr 0
  left_inv := by
    rintro ((i | (i | i)) | i) <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

private lemma det_fin_four_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
        M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
        M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
        M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h0 : ((-1 : ℝ) ^ (0 : Fin 4).val) = 1 := by norm_num
  have h1 : ((-1 : ℝ) ^ (1 : Fin 4).val) = -1 := by norm_num
  have h2 : ((-1 : ℝ) ^ (2 : Fin 4).val) = 1 := by norm_num
  have h3 : ((-1 : ℝ) ^ (3 : Fin 4).val) = -1 := by norm_num
  rw [h0, h1, h2, h3]
  ring

private lemma witnessOutput_batch_reindexed_det_ne_zero :
    ((Matrix.fromRows
      (sampleBatch 1 4 (fun t ↦ Sum.elim (witnessOutputChi t) (witnessStateZeta t)))
      (sampleBatch 1 4 witnessStateU)).reindex witnessOutputRowEquiv (Equiv.refl (Fin 4))).det ≠
      0 := by
  let M : Matrix ((Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ⊕ Fin 1) (Fin 4) ℝ :=
    Matrix.fromRows
      (sampleBatch 1 4 (fun t ↦ Sum.elim (witnessOutputChi t) (witnessStateZeta t)))
      (sampleBatch 1 4 witnessStateU)
  let e := witnessOutputRowEquiv
  let A4 := M.reindex e (Equiv.refl (Fin 4))
  change A4.det ≠ 0
  have hent : ∀ (i j : Fin 4),
      A4 i j =
        ![![1, Real.exp (-1), Real.exp (-2), Real.exp (-3)],
          ![0, (3 * Real.exp 1 - Real.exp (-1)) / 2 - 3,
            (3 * Real.exp 2 - Real.exp (-2)) / 2 - 5,
            (3 * Real.exp 3 - Real.exp (-3)) / 2 - 7],
          ![0, 1 + Real.exp (-1), 3 + Real.exp (-2), 5 + Real.exp (-3)],
          ![1, 3, 5, 7]] i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [A4, M, e, witnessOutputRowEquiv, sampleBatch_apply,
        witnessOutputChi, witnessStateZeta, witnessStateU] <;> norm_num <;> ring
  have hdet :
      A4.det =
        1 * (((3 * Real.exp 1 - Real.exp (-1)) / 2 - 3) * (3 + Real.exp (-2)) * 7 -
            ((3 * Real.exp 1 - Real.exp (-1)) / 2 - 3) * (5 + Real.exp (-3)) * 5 -
            ((3 * Real.exp 2 - Real.exp (-2)) / 2 - 5) * (1 + Real.exp (-1)) * 7 +
            ((3 * Real.exp 2 - Real.exp (-2)) / 2 - 5) * (5 + Real.exp (-3)) * 3 +
            ((3 * Real.exp 3 - Real.exp (-3)) / 2 - 7) * (1 + Real.exp (-1)) * 5 -
            ((3 * Real.exp 3 - Real.exp (-3)) / 2 - 7) * (3 + Real.exp (-2)) * 3) -
          Real.exp (-1) *
            (0 * (3 + Real.exp (-2)) * 7 - 0 * (5 + Real.exp (-3)) * 5 -
            ((3 * Real.exp 2 - Real.exp (-2)) / 2 - 5) * 0 * 7 +
            ((3 * Real.exp 2 - Real.exp (-2)) / 2 - 5) * (5 + Real.exp (-3)) * 1 +
            ((3 * Real.exp 3 - Real.exp (-3)) / 2 - 7) * 0 * 5 -
            ((3 * Real.exp 3 - Real.exp (-3)) / 2 - 7) * (3 + Real.exp (-2)) * 1) +
          Real.exp (-2) *
            (0 * (1 + Real.exp (-1)) * 7 - 0 * (5 + Real.exp (-3)) * 3 -
            ((3 * Real.exp 1 - Real.exp (-1)) / 2 - 3) * 0 * 7 +
            ((3 * Real.exp 1 - Real.exp (-1)) / 2 - 3) * (5 + Real.exp (-3)) * 1 +
            ((3 * Real.exp 3 - Real.exp (-3)) / 2 - 7) * 0 * 3 -
            ((3 * Real.exp 3 - Real.exp (-3)) / 2 - 7) * (1 + Real.exp (-1)) * 1) -
          Real.exp (-3) *
            (0 * (1 + Real.exp (-1)) * 5 - 0 * (3 + Real.exp (-2)) * 3 -
            ((3 * Real.exp 1 - Real.exp (-1)) / 2 - 3) * 0 * 5 +
            ((3 * Real.exp 1 - Real.exp (-1)) / 2 - 3) * (3 + Real.exp (-2)) * 1 +
            ((3 * Real.exp 2 - Real.exp (-2)) / 2 - 5) * 0 * 3 -
            ((3 * Real.exp 2 - Real.exp (-2)) / 2 - 5) * (1 + Real.exp (-1)) * 1) := by
    rw [det_fin_four_eq, Matrix.det_fin_three, Matrix.det_fin_three,
      Matrix.det_fin_three, Matrix.det_fin_three]
    simp [Matrix.submatrix_apply, hent,
      show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl,
      show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
      show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
      show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl,
      show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl,
      show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl]
  rw [hdet]
  have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hexp3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [pow_succ', sq, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hexpm2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hexpm3 : Real.exp (-3) = Real.exp (-1) ^ 3 := by
    rw [pow_succ', sq, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hlt : Real.exp (-1) < 1 / 2 := exp_neg_one_lt_half
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  rw [hexp2, hexp3, hexpm2, hexpm3]
  set r : ℝ := Real.exp (-1)
  set s : ℝ := Real.exp 1
  have hs : s = r⁻¹ := eq_inv_of_mul_eq_one_left hexp1
  intro h
  rw [hs] at h
  have hr_ne : r ≠ 0 := ne_of_gt hpos
  field_simp at h
  ring_nf at h
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hpos
  have hr3 : 0 < r ^ 3 := pow_pos hpos 3
  have hr4 : 0 < r ^ 4 := pow_pos hpos 4
  have hr5 : 0 < r ^ 5 := pow_pos hpos 5
  have hr6 : 0 < r ^ 6 := pow_pos hpos 6
  have hr7 : 0 < r ^ 7 := pow_pos hpos 7
  have hr8 : 0 < r ^ 8 := pow_pos hpos 8
  have hr9 : 0 < r ^ 9 := pow_pos hpos 9
  have hr10 : 0 < r ^ 10 := pow_pos hpos 10
  nlinarith

/-- **Joint non-vacuity of Theorem 2**:
for the unstable open-loop SISO plant `(A, b, c) = ([1], [1], [1])` with tuning `Λ = [-1]`,
`ℓ = [1]`, `T_s = 1`, and `N = 4` samples on `[0, 4]`, all hypotheses of `thm_output_feasible`,
`thm_output_hurwitz`, and `thm_output_globallyExpStable` hold simultaneously, yielding a
feasible output-feedback data LMI solution `Q` rendering the closed-loop observer-based
interconnection globally exponentially stable. -/
theorem thm_output_joint_nonvacuous :
    ∃ Q : Matrix (Fin 4) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) ℝ,
      isOutputDataLMISol
        (sampleBatch 1 4 (fun t ↦ Sum.elim (witnessOutputChi t) (witnessStateZeta t)))
        (sampleBatch 1 4 (fun t ↦ Sum.elim (witnessOutputChiDot t) (witnessStateZetaDot t)))
        Q ∧
      IsGloballyExpStable
        (outputClosedLoopMatrix witnessStateA witnessOutputOne witnessOutputOne
          (Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ))) witnessOutputOne
          (outputDataGain (sampleBatch 1 4 witnessStateU)
            (sampleBatch 1 4 (fun t ↦ Sum.elim (witnessOutputChi t) (witnessStateZeta t))) Q)) := by
  have hx : IsInputStateTrajectoryOn 4 witnessStateA
      (Matrix.replicateCol (Fin 1) witnessOutputOne) witnessStateU witnessStateX := by
    intro t _
    convert (witnessState_hasDerivAt_x t).hasDerivWithinAt using 2
    ext i
    fin_cases i
    simp [witnessStateB, witnessOutputOne, Matrix.mulVec, dotProduct]
  have hy : ∀ t ∈ Set.Icc (0 : ℝ) 4,
      witnessStateX t = Matrix.replicateRow (Fin 1) witnessOutputOne *ᵥ witnessStateX t := by
    intro t _
    ext i
    fin_cases i
    simp [witnessOutputOne, Matrix.mulVec, dotProduct]
  have hz : IsInputStateTrajectoryOn 4
      (Matrix.fromBlocks (Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ))) 0 0
        (Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ))))
      (Matrix.fromBlocks (Matrix.replicateCol (Fin 1) witnessOutputOne) 0 0
        (Matrix.replicateCol (Fin 1) witnessOutputOne))
      (fun t ↦ Sum.elim (witnessStateX t) (witnessStateU t)) witnessStateZeta := by
    intro t _
    convert (witnessState_hasDerivAt_zeta t).hasDerivWithinAt using 2
    rw [witnessState_zetaDot_eq t]
    ext i
    rcases i with i | i <;> fin_cases i <;>
      simp [witnessOutputOne, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct]
  have hz' : ∀ k : Fin 4,
      HasDerivWithinAt witnessStateZeta (witnessStateZetaDot ((k : ℝ) * 1)) (Set.Icc 0 4)
        ((k : ℝ) * 1) :=
    fun k ↦ (witnessState_hasDerivAt_zeta ((k : ℝ) * 1)).hasDerivWithinAt
  have hchi_all : ∀ t : ℝ,
      HasDerivAt witnessOutputChi
        (Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ)) *ᵥ witnessOutputChi t) t := by
    intro t
    refine hasDerivAt_of_coord fun i ↦ ?_
    fin_cases i
    have hneg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    simpa [witnessOutputChi, Matrix.mulVec, dotProduct] using hneg
  have hchi : ∀ t ∈ Set.Icc (0 : ℝ) 4,
      HasDerivWithinAt witnessOutputChi
        (Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ)) *ᵥ witnessOutputChi t) (Set.Icc 0 4) t :=
    fun t _ ↦ (hchi_all t).hasDerivWithinAt
  have hchi' : ∀ k : Fin 4,
      HasDerivWithinAt witnessOutputChi (witnessOutputChiDot ((k : ℝ) * 1)) (Set.Icc 0 4)
        ((k : ℝ) * 1) := by
    intro k
    convert (hchi_all ((k : ℝ) * 1)).hasDerivWithinAt using 2
    ext i
    fin_cases i
    simp [witnessOutputChi, witnessOutputChiDot, Matrix.mulVec, dotProduct]
  have hexc :
      (Matrix.fromRows
        (sampleBatch 1 4 (fun t ↦ Sum.elim (witnessOutputChi t) (witnessStateZeta t)))
        (sampleBatch 1 4 witnessStateU)).rank = 3 * 1 + 1 := by
    let M := Matrix.fromRows
      (sampleBatch 1 4 (fun t ↦ Sum.elim (witnessOutputChi t) (witnessStateZeta t)))
      (sampleBatch 1 4 witnessStateU)
    let M' := M.reindex witnessOutputRowEquiv (Equiv.refl (Fin 4))
    have hunit : IsUnit M' :=
      (Matrix.isUnit_iff_isUnit_det M').mpr
        (IsUnit.mk0 M'.det witnessOutput_batch_reindexed_det_ne_zero)
    have hfull : M'.rank = 4 := by
      simpa using Matrix.rank_of_isUnit M' hunit
    change M.rank = 3 * 1 + 1
    rw [← Matrix.rank_reindex witnessOutputRowEquiv (Equiv.refl (Fin 4)) M]
    exact hfull
  have hobs : witnessStateA.IsObservable (Matrix.replicateRow (Fin 1) witnessOutputOne) := by
    rw [Matrix.isObservable_iff_forall_fin]
    intro v hv
    ext i
    fin_cases i
    have h0 := congrFun (hv 0) 0
    simpa [witnessOutputOne, Matrix.mulVec, dotProduct] using h0
  obtain ⟨Q, hQ⟩ :=
    thm_output_feasible (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 ≤ 4)
      witnessState_isControllable hobs
      (fun _ ↦ by norm_num) (fun i j _ ↦ Subsingleton.elim i j)
      (fun i ↦ by fin_cases i; norm_num [witnessOutputOne])
      hx hy hz (by
        ext i
        rcases i with i | i <;> fin_cases i <;> simp [witnessStateZeta]; norm_num)
      hz' hchi (by ext i; fin_cases i; simp [witnessOutputChi]) hchi' hexc
  refine ⟨Q, hQ, ?_⟩
  exact thm_output_globallyExpStable (by norm_num : (0 : ℝ) < 1) (by norm_num : (4 : ℝ) * 1 ≤ 4)
    witnessState_isControllable hobs
    (fun _ ↦ by norm_num) (fun i j _ ↦ Subsingleton.elim i j)
    (fun i ↦ by fin_cases i; norm_num [witnessOutputOne])
    hx hy hz (by
      ext i
      rcases i with i | i <;> fin_cases i <;> simp [witnessStateZeta]; norm_num)
    hz' hchi (by ext i; fin_cases i; simp [witnessOutputChi]) hchi' hQ

end Theorem2Witness

/-! ### 3. Section 5 Numerical Benchmark Systems -/

section BenchmarkSystems

/-- State matrix `A ∈ ℝ^{4×4}` of the linearized unstable batch reactor benchmark in
Section 5.1. -/
def batchReactorA : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1.38, -0.2077, 6.715, -5.676],
    ![-0.5814, -4.29, 0, 0.675],
    ![1.067, 4.273, -6.654, 5.893],
    ![0.048, 4.273, 1.343, -2.104]]

/-- Input matrix `B ∈ ℝ^{4×2}` of the linearized unstable batch reactor benchmark in
Section 5.1. -/
def batchReactorB : Matrix (Fin 4) (Fin 2) ℝ :=
  ![![0, 0],
    ![5.679, 0],
    ![1.136, -3.146],
    ![1.136, 0]]

private noncomputable def batchReactorC4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match j.val with
    | 0 => batchReactorB i 0
    | 1 => batchReactorB i 1
    | 2 => (batchReactorA * batchReactorB) i 0
    | _ => (batchReactorA * batchReactorB) i 1

private lemma batchReactorC4_det_ne_zero : batchReactorC4.det ≠ 0 := by
  have hC4 : ∀ (i j : Fin 4),
      batchReactorC4 i j =
        ![![0, 0, 7757 / 10000000, -2112539 / 100000],
          ![5679 / 1000, 0, -2359611 / 100000, 0],
          ![142 / 125, -1573 / 500, 23401871 / 1000000, 5233371 / 250000],
          ![142 / 125, 0, 23401871 / 1000000, -2112539 / 500000]] i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [batchReactorC4, Matrix.mul_apply, Fin.sum_univ_four] <;>
      simp [batchReactorA, batchReactorB] <;>
      norm_num
  rw [det_fin_four_eq, Matrix.det_fin_three, Matrix.det_fin_three,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Matrix.submatrix_apply, hC4,
    show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl,
    show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl]
  norm_num

/-- **Section 5.1 structural verification**: the linearized batch reactor pair
`(batchReactorA, batchReactorB)` is controllable. -/
theorem batchReactorA_isControllable : batchReactorA.IsControllable batchReactorB := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro v
  let w : Fin 4 → ℝ := batchReactorC4⁻¹ *ᵥ v
  have hunit : IsUnit batchReactorC4.det := IsUnit.mk0 _ batchReactorC4_det_ne_zero
  have hv : v = batchReactorC4 *ᵥ w := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hcol : ∀ j : Fin 4,
      (fun i ↦ batchReactorC4 i j) ∈ Matrix.reachableSubmodule batchReactorA batchReactorB := by
    intro j
    rw [Matrix.reachableSubmodule_def]
    fin_cases j
    · refine Submodule.mem_iSup_of_mem 0 ⟨![1, 0], ?_⟩
      ext i; fin_cases i <;> simp [batchReactorC4, Matrix.mulVec, dotProduct]
    · refine Submodule.mem_iSup_of_mem 0 ⟨![0, 1], ?_⟩
      ext i; fin_cases i <;> simp [batchReactorC4, Matrix.mulVec, dotProduct]
    · refine Submodule.mem_iSup_of_mem 1 ⟨![1, 0], ?_⟩
      ext i; fin_cases i <;>
        simp [batchReactorC4, pow_one, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    · refine Submodule.mem_iSup_of_mem 1 ⟨![0, 1], ?_⟩
      ext i; fin_cases i <;>
        simp [batchReactorC4, pow_one, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hsum : (∑ j : Fin 4, w j • fun i ↦ batchReactorC4 i j) ∈
      Matrix.reachableSubmodule batchReactorA batchReactorB :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (w j) (hcol j)
  convert hsum using 1
  ext i
  rw [hv]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- State matrix `A ∈ ℝ^{3×3}` in controllability canonical form for the Section 5.2 SISO
transfer function `(s - 1)/(s(s^2 + 4))`. -/
def nonMinPhaseA : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 1, 0],
    ![0, 0, 1],
    ![0, -4, 0]]

/-- Input vector `b ∈ ℝ^3` in controllability canonical form for Section 5.2. -/
def nonMinPhaseB : Fin 3 → ℝ := ![0, 0, 1]

/-- Output vector `c ∈ ℝ^3` in controllability canonical form for `(s - 1)/(s(s^2 + 4))`. -/
def nonMinPhaseC : Fin 3 → ℝ := ![-1, 1, 0]

/-- Filter pole parameters `λ = (1, 2, 3)` of Section 5.2 (`Λ = diag(-1, -2, -3)`). -/
def nonMinPhaseLam : Fin 3 → ℝ := ![1, 2, 3]

/-- Filter input gains `ℓ = col(1, 2, 3)` of Section 5.2. -/
def nonMinPhaseEll : Fin 3 → ℝ := ![1, 2, 3]

/-- **Section 5.2 controllability verification**: `(nonMinPhaseA, nonMinPhaseB)` is controllable. -/
theorem nonMinPhase_isControllable :
    nonMinPhaseA.IsControllable (Matrix.replicateCol (Fin 1) nonMinPhaseB) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro v
  have hc0 : (fun i : Fin 3 ↦ ![0, 0, (1 : ℝ)] i) ∈
      Matrix.reachableSubmodule nonMinPhaseA (Matrix.replicateCol (Fin 1) nonMinPhaseB) := by
    rw [Matrix.reachableSubmodule_def]
    refine Submodule.mem_iSup_of_mem 0 ⟨fun _ ↦ 1, ?_⟩
    ext i; fin_cases i <;> simp [nonMinPhaseB, Matrix.mulVec, dotProduct]
  have hc1 : (fun i : Fin 3 ↦ ![0, (1 : ℝ), 0] i) ∈
      Matrix.reachableSubmodule nonMinPhaseA (Matrix.replicateCol (Fin 1) nonMinPhaseB) := by
    rw [Matrix.reachableSubmodule_def]
    refine Submodule.mem_iSup_of_mem 1 ⟨fun _ ↦ 1, ?_⟩
    rw [Matrix.mulVecLin_apply, pow_one, ← Matrix.mulVec_mulVec]
    ext i; fin_cases i <;>
      simp [nonMinPhaseA, nonMinPhaseB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hc2 : (fun i : Fin 3 ↦ ![(1 : ℝ), 0, -4] i) ∈
      Matrix.reachableSubmodule nonMinPhaseA (Matrix.replicateCol (Fin 1) nonMinPhaseB) := by
    rw [Matrix.reachableSubmodule_def]
    refine Submodule.mem_iSup_of_mem 2 ⟨fun _ ↦ 1, ?_⟩
    rw [Matrix.mulVecLin_apply, sq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    ext i; fin_cases i <;>
      simp [nonMinPhaseA, nonMinPhaseB, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcomb :
      v 2 • (fun i : Fin 3 ↦ ![0, 0, (1 : ℝ)] i) +
        v 1 • (fun i : Fin 3 ↦ ![0, (1 : ℝ), 0] i) +
        v 0 • (fun i : Fin 3 ↦ ![(1 : ℝ), 0, -4] i) +
        (4 * v 0) • (fun i : Fin 3 ↦ ![0, 0, (1 : ℝ)] i) ∈
      Matrix.reachableSubmodule nonMinPhaseA (Matrix.replicateCol (Fin 1) nonMinPhaseB) :=
    Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hc0) (Submodule.smul_mem _ _ hc1))
        (Submodule.smul_mem _ _ hc2))
      (Submodule.smul_mem _ _ hc0)
  convert hcomb using 1
  ext i; fin_cases i <;> simp; ring

/-- **Section 5.2 observability verification**: `(nonMinPhaseCᵀ, nonMinPhaseA)` is observable. -/
theorem nonMinPhase_isObservable :
    nonMinPhaseA.IsObservable (Matrix.replicateRow (Fin 1) nonMinPhaseC) := by
  rw [Matrix.isObservable_iff_forall_fin]
  intro v hv
  have h0 := congrFun (hv ⟨0, by decide⟩) 0
  have h1 := congrFun (hv ⟨1, by decide⟩) 0
  have h2 := congrFun (hv ⟨2, by decide⟩) 0
  rw [pow_zero, Matrix.mul_one] at h0
  rw [pow_one, ← Matrix.mulVec_mulVec] at h1
  rw [sq, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, nonMinPhaseA, nonMinPhaseC] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

end BenchmarkSystems

/-! ### 4. Source Discrepancy Counterexample (Section 3.2, lines 331–338) -/

section SourceErrata

/-- **Counterexample to the intermediate display equation in Section 3.2 (lines 331–338)**:
for the controllable pair `(A, B) = ([0], [1])` with `λ = 2 > 0`, `γ = 1 ≠ 0`, `x = [1]`, `u = [0]`,
and `ζ̂ = (1, 0)`, the printed intermediate expressions using `[A + I_n  B]` (with `1` in place of
`λ`) violate both equalities in lines 331–338 (`(A x + B u) - γ⁻¹ [A + I_n  B] (-λ ζ̂ + γ [x; u]) =
[1] ≠ [-1] = -λ x + (λ / γ) [A + I_n  B] ζ̂`, and `[-1] ≠ [-2] = -λ ε`), whereas using
`[A + λ I_n  B]` restores exact equality. -/
theorem errata_open_loop_state_unit_matrix_false :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : ℝ := 2
    let gam : ℝ := 1
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 1 → ℝ := fun _ ↦ 0
    let ζhat : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    let C_typo : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := stateFilterC A B 1 gam
    let C_true : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := stateFilterC A B lam gam
    let eps : Fin 1 → ℝ := x - C_true *ᵥ ζhat
    A.IsControllable B ∧ 0 < lam ∧ gam ≠ 0 ∧
      (A *ᵥ x + B *ᵥ u - C_typo *ᵥ (-lam • ζhat + gam • Sum.elim x u) ≠
        -lam • x + lam • (C_typo *ᵥ ζhat)) ∧
      (-lam • x + lam • (C_typo *ᵥ ζhat) ≠ -lam • eps) ∧
      (A *ᵥ x + B *ᵥ u - C_true *ᵥ (-lam • ζhat + gam • Sum.elim x u) = -lam • eps) := by
  intro A B lam gam x u ζhat C_typo C_true eps
  dsimp only [A, B, lam, gam, x, u, ζhat, C_typo, C_true, eps]
  refine ⟨?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    rw [Matrix.reachableSubmodule_def]
    refine Submodule.mem_iSup_of_mem 0 ⟨v, ?_⟩
    ext i; fin_cases i
    simp
  · intro h
    have h0 := congrFun h 0
    simp [stateFilterC_def] at h0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    simp [stateFilterC_def, Matrix.mulVec, dotProduct] at h0
    norm_num at h0
  · ext i; fin_cases i
    simp [stateFilterC_def, Matrix.mulVec, dotProduct]
    norm_num

end SourceErrata

end Papers.arxiv_2410_24167
