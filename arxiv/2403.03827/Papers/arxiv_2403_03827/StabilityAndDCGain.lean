module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03827.StabilityConstraints

import Mathlib.Analysis.Matrix.PosDef

/-!
# Steady-State DC-Gain Regularization and General Constraint Penalties

This module formalizes steady-state DC-gain regularization (Section 2.4) and general
inequality/equality constraint penalty functions (Section 3.1, Eq. (20)) from Alberto Bemporad,
*"An L-BFGS-B approach for linear and nonlinear system identification under $\ell_1$ and
group-Lasso regularization"* (`arXiv:2403.03827v3`), building on
`Papers.arxiv_2403_03827.StabilityConstraints` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2403_03827`:

- **Steady-state DC-gain regularization (Section 2.4) and Lemma 1 witness**:
  - `witness_lemma_stability_fin2`.
  - `ResidualStateSpaceModel.IsSteadyState`,
    `ResidualStateSpaceModel.stateTrajectory_eq_const_of_isSteadyState`,
    `ResidualStateSpaceModel.outputTrajectory_eq_const_of_isSteadyState`, `dcGainPenalty`,
    `dcGainPenalty_nonneg`, `dcGainPenalty_eq_zero_iff`.
  - `LinearStateSpaceModel.linearSteadyState`, `LinearStateSpaceModel.linearDcGainMatrix`,
    `LinearStateSpaceModel.isSteadyState_iff_eq_linearSteadyState`,
    `LinearStateSpaceModel.readout_linearSteadyState_eq_dcGainMatrix_mulVec`,
    `LinearStateSpaceModel.linearDcGainMatrix_transform`, `witness_dcGain_fin2`.
- **General constraint penalty (Section 3.1, Eq. (20))**:
  - `generalConstraintPenalty`, `generalConstraintPenalty_nonneg`,
    `generalConstraintPenalty_eq_zero_iff`, `generalConstraintPenalty_eq_stabilityPenalty`.

## Source correspondence

In `main.tex` (`arXiv:2403.03827v3`):
- Section 2.3 (`\label{lemma:stability}`, lines 278–284): `witness_lemma_stability_fin2`.
- Section 2.4 (`\label{eq:DCgain}`, lines 292–307): `ResidualStateSpaceModel.IsSteadyState`,
  `dcGainPenalty`, `LinearStateSpaceModel.linearSteadyState`,
  `LinearStateSpaceModel.linearDcGainMatrix`,
  `LinearStateSpaceModel.isSteadyState_iff_eq_linearSteadyState`,
  `LinearStateSpaceModel.readout_linearSteadyState_eq_dcGainMatrix_mulVec`, and
  `witness_dcGain_fin2`.
- Section 3.1, Eq. (20) (lines 450–457): `generalConstraintPenalty`,
  `generalConstraintPenalty_nonneg`, `generalConstraintPenalty_eq_zero_iff`, and
  `generalConstraintPenalty_eq_stabilityPenalty`.
-/

public section

open Matrix PaperLib

namespace Papers.arxiv_2403_03827

/-! ### Steady-state DC-gain regularization (Section 2.4) -/

section DcGain

namespace ResidualStateSpaceModel

variable {nx nu ny nθx nθy : ℕ}

/-- A state `xSS : Fin nx → ℝ` is a steady state of `M` for constant input `uSS : Fin nu → ℝ` when
`M.stepState xSS uSS = xSS`. -/
def IsSteadyState (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (uSS : Fin nu → ℝ) (xSS : Fin nx → ℝ) : Prop :=
  M.stepState xSS uSS = xSS

/-- Characterization of `ResidualStateSpaceModel.IsSteadyState`. -/
theorem isSteadyState_iff (M : ResidualStateSpaceModel nx nu ny nθx nθy)
    (uSS : Fin nu → ℝ) (xSS : Fin nx → ℝ) :
    M.IsSteadyState uSS xSS ↔ M.stepState xSS uSS = xSS := Iff.rfl

/-- Starting from a steady state `xSS` under constant input `uSS`, the open-loop state rollout
remains constant at `xSS`. -/
theorem stateTrajectory_eq_const_of_isSteadyState
    {M : ResidualStateSpaceModel nx nu ny nθx nθy} {uSS : Fin nu → ℝ} {xSS : Fin nx → ℝ}
    (hss : M.IsSteadyState uSS xSS) (k : ℕ) :
    M.stateTrajectory xSS (fun _ ↦ uSS) k = xSS := by
  induction k with
  | zero => rw [ResidualStateSpaceModel.stateTrajectory_zero]
  | succ k ih =>
    rw [stateTrajectory_succ, ih]
    exact hss

/-- Starting from a steady state `xSS` under constant input `uSS`, the open-loop output rollout
remains constant at `M.readout xSS uSS`. -/
theorem outputTrajectory_eq_const_of_isSteadyState
    {M : ResidualStateSpaceModel nx nu ny nθx nθy} {uSS : Fin nu → ℝ} {xSS : Fin nx → ℝ}
    (hss : M.IsSteadyState uSS xSS) (k : ℕ) :
    M.outputTrajectory xSS (fun _ ↦ uSS) k = M.readout xSS uSS := by
  rw [outputTrajectory_apply, stateTrajectory_eq_const_of_isSteadyState hss k]

end ResidualStateSpaceModel

/-- Steady-state DC-gain regularization penalty:
$r_s(z) = \frac{\rho_s}{S} \sum_{j=1}^S \|y^{\rm ss}_j - C x^{\rm ss}_j - D u^{\rm ss}_j -
f_y(x^{\rm ss}_j, u^{\rm ss}_j; \theta_y)\|_2^2$. -/
noncomputable def dcGainPenalty {nx nu ny nθx nθy : ℕ}
    (M : ResidualStateSpaceModel nx nu ny nθx nθy) (ρs : ℝ) {S : ℕ}
    (uSS : Fin S → Fin nu → ℝ) (ySS : Fin S → Fin ny → ℝ)
    (xSS : Fin S → Fin nx → ℝ) : ℝ :=
  (ρs / (S : ℝ)) * ∑ j : Fin S, Matrix.vecL2NormSq (ySS j - M.readout (xSS j) (uSS j))

/-- Definitional expansion of `dcGainPenalty`. -/
theorem dcGainPenalty_eq {nx nu ny nθx nθy : ℕ}
    (M : ResidualStateSpaceModel nx nu ny nθx nθy) (ρs : ℝ) {S : ℕ}
    (uSS : Fin S → Fin nu → ℝ) (ySS : Fin S → Fin ny → ℝ)
    (xSS : Fin S → Fin nx → ℝ) :
    dcGainPenalty M ρs uSS ySS xSS =
      (ρs / (S : ℝ)) * ∑ j : Fin S, Matrix.vecL2NormSq (ySS j - M.readout (xSS j) (uSS j)) := by
  rfl

/-- Zero weight yields zero `dcGainPenalty`. -/
@[simp]
theorem dcGainPenalty_zero_left {nx nu ny nθx nθy : ℕ}
    (M : ResidualStateSpaceModel nx nu ny nθx nθy) {S : ℕ}
    (uSS : Fin S → Fin nu → ℝ) (ySS : Fin S → Fin ny → ℝ)
    (xSS : Fin S → Fin nx → ℝ) :
    dcGainPenalty M 0 uSS ySS xSS = 0 := by
  simp [dcGainPenalty_eq]

/-- With zero steady-state pairs ($S = 0$), `dcGainPenalty` vanishes. -/
@[simp]
theorem dcGainPenalty_fin_zero {nx nu ny nθx nθy : ℕ}
    (M : ResidualStateSpaceModel nx nu ny nθx nθy) (ρs : ℝ)
    (uSS : Fin 0 → Fin nu → ℝ) (ySS : Fin 0 → Fin ny → ℝ)
    (xSS : Fin 0 → Fin nx → ℝ) :
    dcGainPenalty M ρs uSS ySS xSS = 0 := by
  simp [dcGainPenalty_eq]

/-- Nonnegativity of `dcGainPenalty` whenever `0 ≤ ρs`. -/
theorem dcGainPenalty_nonneg {nx nu ny nθx nθy : ℕ}
    (M : ResidualStateSpaceModel nx nu ny nθx nθy) {ρs : ℝ} (hρ : 0 ≤ ρs) {S : ℕ}
    (uSS : Fin S → Fin nu → ℝ) (ySS : Fin S → Fin ny → ℝ)
    (xSS : Fin S → Fin nx → ℝ) :
    0 ≤ dcGainPenalty M ρs uSS ySS xSS :=
  mul_nonneg (div_nonneg hρ (Nat.cast_nonneg S))
    (Finset.sum_nonneg fun _ _ ↦ Matrix.vecL2NormSq_nonneg _)

/-- For `0 < ρs` and `0 < S`, `dcGainPenalty` vanishes if and only if every steady-state pair
matches the model readout exactly. -/
theorem dcGainPenalty_eq_zero_iff {nx nu ny nθx nθy : ℕ}
    (M : ResidualStateSpaceModel nx nu ny nθx nθy) {ρs : ℝ} (hρ : 0 < ρs)
    {S : ℕ} (hS : 0 < S)
    (uSS : Fin S → Fin nu → ℝ) (ySS : Fin S → Fin ny → ℝ)
    (xSS : Fin S → Fin nx → ℝ) :
    dcGainPenalty M ρs uSS ySS xSS = 0 ↔
      ∀ j : Fin S, M.readout (xSS j) (uSS j) = ySS j := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hcoeff : 0 < ρs / (S : ℝ) := div_pos hρ hSpos
  rw [dcGainPenalty_eq, mul_eq_zero, or_iff_right hcoeff.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Matrix.vecL2NormSq_nonneg _)]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun j ↦ ?_
  rw [Matrix.vecL2NormSq_eq_zero_iff, sub_eq_zero, eq_comm]

namespace LinearStateSpaceModel

variable {nx nu ny : ℕ}

/-- Steady-state state vector $x^{\rm ss} = (I - A)^{-1} B u^{\rm ss}$ of a linear state-space
model for a constant input `uSS`. -/
noncomputable def linearSteadyState (L : LinearStateSpaceModel nx nu ny)
    (uSS : Fin nu → ℝ) : Fin nx → ℝ :=
  (1 - L.A)⁻¹ *ᵥ (L.B *ᵥ uSS)

/-- Definitional expansion of `LinearStateSpaceModel.linearSteadyState`. -/
theorem linearSteadyState_eq (L : LinearStateSpaceModel nx nu ny) (uSS : Fin nu → ℝ) :
    L.linearSteadyState uSS = (1 - L.A)⁻¹ *ᵥ (L.B *ᵥ uSS) := by rfl

/-- Static DC-gain matrix $G(1) = C (I - A)^{-1} B + D$ of a linear state-space model. -/
noncomputable def linearDcGainMatrix (L : LinearStateSpaceModel nx nu ny) :
    Matrix (Fin ny) (Fin nu) ℝ :=
  L.C * (1 - L.A)⁻¹ * L.B + L.D

/-- Definitional expansion of `LinearStateSpaceModel.linearDcGainMatrix`. -/
theorem linearDcGainMatrix_eq (L : LinearStateSpaceModel nx nu ny) :
    L.linearDcGainMatrix = L.C * (1 - L.A)⁻¹ * L.B + L.D := by rfl

/-- When `1 - L.A` is invertible (in particular whenever `L.IsAsymptoticallyStable`), `x` is a
steady state of `L` for input `uSS` if and only if `x = L.linearSteadyState uSS`. -/
theorem isSteadyState_iff_eq_linearSteadyState {L : LinearStateSpaceModel nx nu ny}
    (hunit : IsUnit (1 - L.A)) (uSS : Fin nu → ℝ) (x : Fin nx → ℝ) :
    L.toResidualModel.IsSteadyState uSS x ↔ x = L.linearSteadyState uSS := by
  have hdet : IsUnit (1 - L.A).det := (Matrix.isUnit_iff_isUnit_det (1 - L.A)).mp hunit
  have hinvL : (1 - L.A)⁻¹ * (1 - L.A) = 1 := Matrix.nonsing_inv_mul (1 - L.A) hdet
  have hinvR : (1 - L.A) * (1 - L.A)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - L.A) hdet
  rw [ResidualStateSpaceModel.isSteadyState_iff, stepState_toResidualModel, linearSteadyState_eq]
  constructor
  · intro h
    have hsub : (1 - L.A) *ᵥ x = L.B *ᵥ uSS := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_eq_of_eq_add' h.symm
    calc
      x = ((1 - L.A)⁻¹ * (1 - L.A)) *ᵥ x := by rw [hinvL, Matrix.one_mulVec]
      _ = (1 - L.A)⁻¹ *ᵥ ((1 - L.A) *ᵥ x) := (Matrix.mulVec_mulVec x (1 - L.A)⁻¹ (1 - L.A)).symm
      _ = (1 - L.A)⁻¹ *ᵥ (L.B *ᵥ uSS) := by rw [hsub]
  · rintro rfl
    have hsub : (1 - L.A) *ᵥ ((1 - L.A)⁻¹ *ᵥ (L.B *ᵥ uSS)) = L.B *ᵥ uSS := by
      rw [Matrix.mulVec_mulVec, hinvR, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hsub
    exact (eq_add_of_sub_eq' hsub).symm

/-- `L.linearSteadyState uSS` is a steady state of `L.toResidualModel` whenever `IsUnit (1 - L.A)`.
-/
theorem isSteadyState_linearSteadyState {L : LinearStateSpaceModel nx nu ny}
    (hunit : IsUnit (1 - L.A)) (uSS : Fin nu → ℝ) :
    L.toResidualModel.IsSteadyState uSS (L.linearSteadyState uSS) :=
  (isSteadyState_iff_eq_linearSteadyState hunit uSS _).mpr rfl

/-- Evaluating the readout at `L.linearSteadyState uSS` yields `L.linearDcGainMatrix *ᵥ uSS`. -/
theorem readout_linearSteadyState_eq_dcGainMatrix_mulVec
    (L : LinearStateSpaceModel nx nu ny) (uSS : Fin nu → ℝ) :
    L.toResidualModel.readout (L.linearSteadyState uSS) uSS =
      L.linearDcGainMatrix *ᵥ uSS := by
  rw [readout_toResidualModel, linearSteadyState_eq, linearDcGainMatrix_eq,
    Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The DC-gain penalty vanishes on steady-state pairs `(uSS j, L.linearDcGainMatrix *ᵥ uSS j)`
paired with `L.linearSteadyState (uSS j)`. -/
theorem dcGainPenalty_linearSteadyState_eq_zero (L : LinearStateSpaceModel nx nu ny)
    (ρs : ℝ) {S : ℕ} (uSS : Fin S → Fin nu → ℝ) :
    dcGainPenalty L.toResidualModel ρs uSS (fun j ↦ L.linearDcGainMatrix *ᵥ uSS j)
      (fun j ↦ L.linearSteadyState (uSS j)) = 0 := by
  rw [dcGainPenalty_eq]
  have hsum : (∑ j : Fin S,
      Matrix.vecL2NormSq (L.linearDcGainMatrix *ᵥ uSS j -
        L.toResidualModel.readout (L.linearSteadyState (uSS j)) (uSS j))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [readout_linearSteadyState_eq_dcGainMatrix_mulVec, sub_self, Matrix.vecL2NormSq_zero]
  rw [hsum, mul_zero]

/-- An invertible state-space similarity transformation `T` preserves the DC-gain matrix
$C (I - A)^{-1} B + D$ whenever `1 - L.A` is invertible. -/
theorem linearDcGainMatrix_transform {L : LinearStateSpaceModel nx nu ny}
    {T : Matrix (Fin nx) (Fin nx) ℝ} (hT : IsUnit T) (hunit : IsUnit (1 - L.A)) :
    (L.transform T).linearDcGainMatrix = L.linearDcGainMatrix := by
  have hdetT : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTinvL : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hdetT
  have hTinvR : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdetT
  have hdetA : IsUnit (1 - L.A).det := (Matrix.isUnit_iff_isUnit_det (1 - L.A)).mp hunit
  have hAinvL : (1 - L.A)⁻¹ * (1 - L.A) = 1 := Matrix.nonsing_inv_mul (1 - L.A) hdetA
  have hconj : 1 - (L.transform T).A = T * (1 - L.A) * T⁻¹ := by
    rw [transform_A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hTinvR]
  have hinv_conj : (1 - (L.transform T).A)⁻¹ = T * (1 - L.A)⁻¹ * T⁻¹ := by
    rw [hconj]
    refine Matrix.inv_eq_left_inv ?_
    calc
      (T * (1 - L.A)⁻¹ * T⁻¹) * (T * (1 - L.A) * T⁻¹)
          = T * (1 - L.A)⁻¹ * (T⁻¹ * T) * (1 - L.A) * T⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T * ((1 - L.A)⁻¹ * (1 - L.A)) * T⁻¹ := by
          rw [hTinvL, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAinvL, Matrix.mul_one, hTinvR]
  rw [linearDcGainMatrix_eq, linearDcGainMatrix_eq, transform_C, transform_B, transform_D,
    hinv_conj]
  congr 1
  calc
    (L.C * T⁻¹) * (T * (1 - L.A)⁻¹ * T⁻¹) * (T * L.B)
        = L.C * (T⁻¹ * T) * (1 - L.A)⁻¹ * (T⁻¹ * T) * L.B := by
          simp only [Matrix.mul_assoc]
    _ = L.C * (1 - L.A)⁻¹ * L.B := by
          rw [hTinvL, Matrix.mul_one, Matrix.mul_one]

end LinearStateSpaceModel

private lemma posDef_fin_two_of {M : Matrix (Fin 2) (Fin 2) ℝ} (hSym : M.IsSymm)
    (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hSym, fun x hx ↦ ?_⟩
  have h10 : M 1 0 = M 0 1 := hSym.apply 0 1
  have hmul : M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, h10]
    ring
  have hpos_prod : 0 < M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) := by
    rw [hmul]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 :=
        fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> [exact h0; exact hx1])
      have hsq : 0 < (M 0 0 * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
      rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      exact hsq
    · have h1 : 0 ≤ (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 := sq_nonneg _
      have h2 : 0 < (M 0 0 * M 1 1 - M 0 1 ^ 2) * (x 1) ^ 2 :=
        mul_pos hdet (sq_pos_of_ne_zero hx1)
      linarith
  exact pos_of_mul_pos_right hpos_prod h00.le

section StabilityWitness

open scoped Matrix.Norms.L2Operator

/-- Non-degenerate `Fin 2` witness for `lemma_stability`: the upper-triangular system
$A = \begin{bmatrix} 1/2 & 2 \\ 0 & 1/2 \end{bmatrix}$ is asymptotically stable (via the
diagonal Lyapunov matrix $P = \mathrm{diag}(1, 10)$), yet has Euclidean operator norm `1 < ‖L.A‖`,
and admits an invertible similarity transformation `T` making `‖(L.transform T).A‖ < 1` while
preserving output trajectories. -/
theorem witness_lemma_stability_fin2 :
    let L : LinearStateSpaceModel 2 1 1 :=
      { A := !![(1 / 2 : ℝ), 2; 0, 1 / 2]
        B := !![(1 : ℝ); 0]
        C := !![(1 : ℝ), 1]
        D := 0 }
    L.IsAsymptoticallyStable ∧ 1 < ‖L.A‖ ∧
      ∃ T : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit T ∧ ‖(L.transform T).A‖ < 1 ∧
          ∀ (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ),
            (L.transform T).toResidualModel.outputTrajectory (T *ᵥ x₀) u =
              L.toResidualModel.outputTrajectory x₀ u := by
  intro L
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 10]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := P - L.Aᵀ * P * L.A
  have hP_symm : P.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hQ_symm : Q.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, P, L, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_pos : P.PosDef :=
    posDef_fin_two_of hP_symm (by simp [P]) (by simp [P])
  have hQ_pos : Q.PosDef := by
    refine posDef_fin_two_of hQ_symm ?_ ?_ <;>
      · simp [Q, P, L, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
  have hL_stable : L.IsAsymptoticallyStable :=
    (LinearStateSpaceModel.isAsymptoticallyStable_iff_exists_posDef_stein L).mpr
      ⟨P, Q, hP_pos, hQ_pos, rfl⟩
  have hnorm_gt : 1 < ‖L.A‖ := by
    have h01 : ‖L.A 0 1‖ ≤ ‖L.A‖ := norm_entry_le_l2_opNorm L.A 0 1
    have hval : ‖L.A 0 1‖ = (2 : ℝ) := by simp [L]
    linarith
  obtain ⟨T, hT_unit, hT_norm, _, hT_out⟩ := lemma_stability hL_stable
  exact ⟨hL_stable, hnorm_gt, T, hT_unit, hT_norm, hT_out⟩

end StabilityWitness

/-- Non-degenerate `Fin 2` witness for DC-gain steady states and `dcGainPenalty` on an
asymptotically stable linear system with nonzero off-diagonal coupling and feedthrough. -/
theorem witness_dcGain_fin2 :
    let L : LinearStateSpaceModel 2 1 1 :=
      { A := !![(1 / 2 : ℝ), 1; 0, 1 / 4]
        B := !![(1 : ℝ); 1]
        C := !![(1 : ℝ), 2]
        D := !![(1 : ℝ)] }
    let uSS : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![3]
    let xSS : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![14, 4]
    let ySS : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![25]
    L.IsAsymptoticallyStable ∧
      IsUnit (1 - L.A) ∧
      L.toResidualModel.IsSteadyState (uSS 0) (xSS 0) ∧
      xSS 0 = L.linearSteadyState (uSS 0) ∧
      L.linearDcGainMatrix = !![(25 / 3 : ℝ)] ∧
      L.toResidualModel.readout (xSS 0) (uSS 0) = L.linearDcGainMatrix *ᵥ (uSS 0) ∧
      dcGainPenalty L.toResidualModel 1 uSS ySS xSS = 0 ∧
      0 < dcGainPenalty L.toResidualModel 1 uSS (fun _ ↦ ![0]) xSS := by
  intro L uSS xSS ySS
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, 4]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := P - L.Aᵀ * P * L.A
  have hP_symm : P.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hQ_symm : Q.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, P, L, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_pos : P.PosDef :=
    posDef_fin_two_of hP_symm (by simp [P]) (by simp [P])
  have hQ_pos : Q.PosDef := by
    refine posDef_fin_two_of hQ_symm ?_ ?_
    · simp [Q, P, L, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · simp [Q, P, L, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
  have hL_stable : L.IsAsymptoticallyStable :=
    (LinearStateSpaceModel.isAsymptoticallyStable_iff_exists_posDef_stein L).mpr
      ⟨P, Q, hP_pos, hQ_pos, rfl⟩
  have hunit : IsUnit (1 - L.A) :=
    isUnit_one_sub_of_isSchurStable
      ((LinearStateSpaceModel.isAsymptoticallyStable_iff L).mp hL_stable)
  have hinv : (1 - L.A)⁻¹ = !![(2 : ℝ), 8 / 3; 0, 4 / 3] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hss : L.toResidualModel.IsSteadyState (uSS 0) (xSS 0) := by
    rw [ResidualStateSpaceModel.isSteadyState_iff,
      LinearStateSpaceModel.stepState_toResidualModel]
    ext i
    fin_cases i <;>
      · simp [L, uSS, xSS]
        norm_num
  have hxSS_eq : xSS 0 = L.linearSteadyState (uSS 0) :=
    ((LinearStateSpaceModel.isSteadyState_iff_eq_linearSteadyState hunit (uSS 0) (xSS 0)).mp
      hss)
  have hG : L.linearDcGainMatrix = !![(25 / 3 : ℝ)] := by
    rw [LinearStateSpaceModel.linearDcGainMatrix_eq, hinv]
    ext i j
    fin_cases i; fin_cases j
    simp [L]
    norm_num
  have hread : L.toResidualModel.readout (xSS 0) (uSS 0) = L.linearDcGainMatrix *ᵥ (uSS 0) := by
    rw [hxSS_eq]
    exact LinearStateSpaceModel.readout_linearSteadyState_eq_dcGainMatrix_mulVec L (uSS 0)
  have hpen0 : dcGainPenalty L.toResidualModel 1 uSS ySS xSS = 0 := by
    rw [dcGainPenalty_eq_zero_iff _ zero_lt_one Nat.zero_lt_one]
    intro j
    fin_cases j
    ext i
    fin_cases i
    simp [L, uSS, xSS, ySS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hpen_pos : 0 < dcGainPenalty L.toResidualModel 1 uSS (fun _ ↦ ![0]) xSS := by
    rw [dcGainPenalty_eq]
    simp only [Fin.sum_univ_one, Nat.cast_one, div_one, one_mul, Matrix.vecL2NormSq_def,
      Pi.sub_apply]
    simp [L, uSS, xSS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨hL_stable, hunit, hss, hxSS_eq, hG, hread, hpen0, hpen_pos⟩

end DcGain

/-! ### General inequality/equality constraint penalty (Section 3.1, Eq. (20)) -/

section GeneralConstraintPenalty

open scoped Matrix.Norms.L2Operator

/-- Quadratic constraint-violation penalty for general inequality constraints $h_I(z) \le 0$ and
equality constraints $h_E(z) = 0$ (Section 3.1, Eq. (20)):
$\rho_h \left(\sum_{i=1}^{n_{hI}} \max\{h_{Ii}(z), 0\}^2 +
\sum_{j=1}^{n_{hE}} h_{Ej}(z)^2\right)$. -/
noncomputable def generalConstraintPenalty {Z : Type*} {nhI nhE : ℕ}
    (ρh : ℝ) (hI : Z → Fin nhI → ℝ) (hE : Z → Fin nhE → ℝ) (z : Z) : ℝ :=
  ρh * ((∑ i : Fin nhI, (max (hI z i) 0) ^ 2) + ∑ j : Fin nhE, (hE z j) ^ 2)

/-- Definitional expansion of `generalConstraintPenalty`. -/
theorem generalConstraintPenalty_eq {Z : Type*} {nhI nhE : ℕ}
    (ρh : ℝ) (hI : Z → Fin nhI → ℝ) (hE : Z → Fin nhE → ℝ) (z : Z) :
    generalConstraintPenalty ρh hI hE z =
      ρh * ((∑ i : Fin nhI, (max (hI z i) 0) ^ 2) + ∑ j : Fin nhE, (hE z j) ^ 2) := by rfl

/-- Zero penalty weight yields zero `generalConstraintPenalty`. -/
@[simp]
theorem generalConstraintPenalty_zero_left {Z : Type*} {nhI nhE : ℕ}
    (hI : Z → Fin nhI → ℝ) (hE : Z → Fin nhE → ℝ) (z : Z) :
    generalConstraintPenalty 0 hI hE z = 0 := by
  simp [generalConstraintPenalty_eq]

/-- Nonnegativity of `generalConstraintPenalty` whenever `0 ≤ ρh`. -/
theorem generalConstraintPenalty_nonneg {Z : Type*} {nhI nhE : ℕ}
    {ρh : ℝ} (hρ : 0 ≤ ρh) (hI : Z → Fin nhI → ℝ) (hE : Z → Fin nhE → ℝ) (z : Z) :
    0 ≤ generalConstraintPenalty ρh hI hE z :=
  mul_nonneg hρ
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- For `0 < ρh`, `generalConstraintPenalty ρh hI hE z = 0` holds if and only if `z` satisfies all
inequality constraints `hI z i ≤ 0` and equality constraints `hE z j = 0`. -/
theorem generalConstraintPenalty_eq_zero_iff {Z : Type*} {nhI nhE : ℕ}
    {ρh : ℝ} (hρ : 0 < ρh) (hI : Z → Fin nhI → ℝ) (hE : Z → Fin nhE → ℝ) (z : Z) :
    generalConstraintPenalty ρh hI hE z = 0 ↔
      (∀ i : Fin nhI, hI z i ≤ 0) ∧ (∀ j : Fin nhE, hE z j = 0) := by
  rw [generalConstraintPenalty_eq, mul_eq_zero, or_iff_right hρ.ne',
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- Specialization of `generalConstraintPenalty` (with a single scalar inequality constraint
$\|A\|_2^2 - 1 + \epsilon_A \le 0$ and zero equality constraints) to `stabilityPenalty`. -/
theorem generalConstraintPenalty_eq_stabilityPenalty {nx : ℕ} (ρA εA : ℝ)
    (hE : Matrix (Fin nx) (Fin nx) ℝ → Fin 0 → ℝ) (A : Matrix (Fin nx) (Fin nx) ℝ) :
    generalConstraintPenalty ρA (fun M (_ : Fin 1) ↦ ‖M‖ ^ 2 - 1 + εA) hE A =
      stabilityPenalty ρA εA A := by
  rw [generalConstraintPenalty_eq, stabilityPenalty_eq]
  simp

end GeneralConstraintPenalty

end Papers.arxiv_2403_03827
