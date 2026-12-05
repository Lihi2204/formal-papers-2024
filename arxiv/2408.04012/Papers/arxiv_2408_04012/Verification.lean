module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Laurent Bako, Necmiye Ozay,
   "Minimal L2-Consistent Data-Transmission", arXiv:2408.04012 (v1),
   https://arxiv.org/abs/2408.04012v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04012.ApproxCausalFactorization
public import Papers.arxiv_2408_04012.Robustness

import Mathlib.Tactic.NormNum

/-!
# Section V Double-Integrator Benchmark and Initial-State Energy Counterexample

This module instantiates the discrete-time two-dimensional double-integrator benchmark from
Section V of Aspeel, Bako, and Ozay (`n_x = 4`, `n_u = 2`, `n_w = 4`, horizon `T = 20`, forward
Euler step `0.1`, `D = I_4`, `Q = I_4`, `R = I_2`, and factorization tolerance `ε = 10⁻⁸`),
proving joint non-vacuity of all hypotheses and conclusions of Theorem 3
(`theorem3_robustness_bound`) and Algorithm 1 (`theorem2_eps_causal`).

It also provides a self-contained compiling counterexample demonstrating that omitting the
initial-state energy term `x_0ᵀ x_0` from the right-hand side of the finite-horizon $\ell_2$-gain
inequality (`HasLiteralPaperL2GainBound`) renders the specification infeasible even when `T = 0`,
`γ = 1`, and the equivalent SLS operator-norm constraint holds.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `doubleIntegratorA`, `doubleIntegratorB`, `doubleIntegratorD`, `doubleIntegratorQ`,
  `doubleIntegratorR`: exact discrete-time 2D double-integrator system and weighting matrices.
- `doubleIntegratorQ_posSemidef`, `doubleIntegratorR_posSemidef`, `doubleIntegratorA_ne_zero`,
  `doubleIntegratorB_ne_zero`: structural properties of the Section V benchmark matrices.
- `doubleIntegrator_joint_sls_nonvacuity`: joint instantiation of SLS achievability, Algorithm 1
  `ε`-causal factorization, and Theorem 3 (`theorem3_robustness_bound`) on the double integrator.
- `erratum_sls_achievable_and_gain_feasible`, `erratum_not_hasLiteralPaperL2GainBound`,
  `erratum_not_controller_literalL2GainBound`, `erratum_literal_l2_def_infeasible`: counterexample
  showing why the initial-state energy `x_0ᵀ x_0` is essential in `HasL2GainBound`.
-/

public section

namespace Papers.arxiv_2408_04012

open scoped _root_.Matrix _root_.MatrixOrder _root_.Matrix.Norms.L2Operator

/-! ### 1. Section V Two-Dimensional Double-Integrator Benchmark -/

section DoubleIntegratorBenchmark

/-- Forward-Euler state transition matrix `A ∈ ℝ^{4 × 4}` with step `0.1` for the two-dimensional
double integrator with state `[p_x, ṗ_x, p_y, ṗ_y]ᵀ`. -/
@[expose]
noncomputable def doubleIntegratorA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
    | 0, 1 | 2, 3 => 1 / 10
    | _, _ => 0

/-- Definitional unfolding of `doubleIntegratorA`. -/
lemma doubleIntegratorA_def :
    doubleIntegratorA =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
        | 0, 1 | 2, 3 => 1 / 10
        | _, _ => 0 :=
  rfl

/-- Entry evaluation of `doubleIntegratorA`. -/
@[simp]
lemma doubleIntegratorA_apply (i j : Fin 4) :
    doubleIntegratorA i j =
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 1
      | 0, 1 | 2, 3 => 1 / 10
      | _, _ => 0 :=
  rfl

/-- Forward-Euler input matrix `B ∈ ℝ^{4 × 2}` with step `0.1` for the two-dimensional double
integrator. -/
@[expose]
noncomputable def doubleIntegratorB : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 1, 0 | 3, 1 => 1 / 10
    | _, _ => 0

/-- Definitional unfolding of `doubleIntegratorB`. -/
lemma doubleIntegratorB_def :
    doubleIntegratorB =
      Matrix.of fun i j ↦
        match i, j with
        | 1, 0 | 3, 1 => 1 / 10
        | _, _ => 0 :=
  rfl

/-- Entry evaluation of `doubleIntegratorB`. -/
@[simp]
lemma doubleIntegratorB_apply (i : Fin 4) (j : Fin 2) :
    doubleIntegratorB i j =
      match i, j with
      | 1, 0 | 3, 1 => 1 / 10
      | _, _ => 0 :=
  rfl

/-- Process disturbance injection matrix `D = I_4` for the double-integrator benchmark. -/
@[expose]
def doubleIntegratorD : Matrix (Fin 4) (Fin 4) ℝ := 1

/-- Definitional unfolding of `doubleIntegratorD`. -/
lemma doubleIntegratorD_def : doubleIntegratorD = 1 := rfl

/-- Entry evaluation of `doubleIntegratorD`. -/
@[simp]
lemma doubleIntegratorD_apply (i j : Fin 4) :
    doubleIntegratorD i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j :=
  rfl

/-- State performance weight matrix `Q = I_4` for the double-integrator benchmark. -/
@[expose]
def doubleIntegratorQ : Matrix (Fin 4) (Fin 4) ℝ := 1

/-- Definitional unfolding of `doubleIntegratorQ`. -/
lemma doubleIntegratorQ_def : doubleIntegratorQ = 1 := rfl

/-- Entry evaluation of `doubleIntegratorQ`. -/
@[simp]
lemma doubleIntegratorQ_apply (i j : Fin 4) :
    doubleIntegratorQ i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j :=
  rfl

/-- Input performance weight matrix `R = I_2` for the double-integrator benchmark. -/
@[expose]
def doubleIntegratorR : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Definitional unfolding of `doubleIntegratorR`. -/
lemma doubleIntegratorR_def : doubleIntegratorR = 1 := rfl

/-- Entry evaluation of `doubleIntegratorR`. -/
@[simp]
lemma doubleIntegratorR_apply (i j : Fin 2) :
    doubleIntegratorR i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j :=
  rfl

/-- The state weight `doubleIntegratorQ` is positive semidefinite. -/
theorem doubleIntegratorQ_posSemidef : doubleIntegratorQ.PosSemidef := by
  rw [doubleIntegratorQ_def]
  exact Matrix.PosSemidef.one

/-- The input weight `doubleIntegratorR` is positive semidefinite. -/
theorem doubleIntegratorR_posSemidef : doubleIntegratorR.PosSemidef := by
  rw [doubleIntegratorR_def]
  exact Matrix.PosSemidef.one

/-- The double-integrator state matrix `doubleIntegratorA` is nonzero. -/
theorem doubleIntegratorA_ne_zero : doubleIntegratorA ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-- The double-integrator input matrix `doubleIntegratorB` is nonzero. -/
theorem doubleIntegratorB_ne_zero : doubleIntegratorB ≠ 0 := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp at h10

private lemma doubleIntegrator_disturbanceLift_ne_zero :
    Matrix.disturbanceInputLift 20 doubleIntegratorD ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h (0, 0)) (Sum.inl 0)
  simp at h00

private lemma doubleIntegrator_robustBeta_pos {ε : ℝ} (hε : 0 ≤ ε) :
    0 < robustBeta 20 doubleIntegratorB doubleIntegratorD ε := by
  rw [robustBeta_apply]
  refine mul_pos (norm_pos_iff.mpr doubleIntegrator_disturbanceLift_ne_zero) ?_
  have hmem : 0 ∈ Finset.range 21 := Finset.mem_range.mpr (by omega)
  have h1 :
      (1 : ℝ) ≤
        ∑ t ∈ Finset.range 21,
          (‖Matrix.blockDownshift 20 (Fin 4) ℝ * Matrix.perfLiftMatrix 20 doubleIntegratorB‖ *
            ε) ^ t := by
    calc (1 : ℝ)
        = (‖Matrix.blockDownshift 20 (Fin 4) ℝ * Matrix.perfLiftMatrix 20 doubleIntegratorB‖ *
            ε) ^ 0 := (pow_zero _).symm
      _ ≤ ∑ t ∈ Finset.range 21,
            (‖Matrix.blockDownshift 20 (Fin 4) ℝ * Matrix.perfLiftMatrix 20 doubleIntegratorB‖ *
              ε) ^ t :=
          Finset.single_le_sum
            (fun t _ ↦ pow_nonneg (mul_nonneg (norm_nonneg _) hε) t) hmem
  linarith

/-- Joint non-vacuity of SLS achievability, Algorithm 1 approximate causal factorization, and
Theorem 3 (`theorem3_robustness_bound`) on the Section V two-dimensional double integrator
(`T = 20`, `ε = 10⁻⁸`) evaluated at the open-loop baseline response `K = 0`. -/
theorem doubleIntegrator_joint_sls_nonvacuity :
    let Φ_x := Matrix.slsStateResponse 20 doubleIntegratorA doubleIntegratorB 0
    let Φ_u := Matrix.slsInputResponse 20 doubleIntegratorA doubleIntegratorB 0
    let ε : ℝ := (10 : ℝ) ^ (-8 : ℤ)
    let D_Φu := approxCausalDec 20 ε Φ_u
    let E_Φu := approxCausalEnc 20 ε Φ_u
    Matrix.IsSLSAchievable 20 doubleIntegratorA doubleIntegratorB Φ_x Φ_u ∧
      IsEpsCausalFactorization ε Φ_u D_Φu E_Φu ∧
      ∃ γ : ℝ,
        0 ≤ γ ∧
          ‖slsPerfWeightMatrix 20 doubleIntegratorQ doubleIntegratorR *
              slsStackedResponse Φ_x Φ_u‖ ≤
            robustGammaEps 20 doubleIntegratorB doubleIntegratorD doubleIntegratorR γ ε ∧
          ∃ hc : IsCausalFactorization (D_Φu * E_Φu * Φ_x⁻¹) D_Φu (E_Φu * Φ_x⁻¹),
            HasL2GainBound doubleIntegratorA doubleIntegratorB doubleIntegratorD
              doubleIntegratorQ doubleIntegratorR γ
              (EncoderDecoderController.ofCausalConstraint hc.2.2).control := by
  dsimp only
  set Φ_x := Matrix.slsStateResponse 20 doubleIntegratorA doubleIntegratorB 0
  set Φ_u := Matrix.slsInputResponse 20 doubleIntegratorA doubleIntegratorB 0
  set ε : ℝ := (10 : ℝ) ^ (-8 : ℤ)
  have hε : 0 ≤ ε := by positivity
  have hSLS : Matrix.IsSLSAchievable 20 doubleIntegratorA doubleIntegratorB Φ_x Φ_u :=
    (Matrix.sls_achievable_of_feedback 20 doubleIntegratorA doubleIntegratorB doubleIntegratorD
      Matrix.isBlockLowerTriangular_zero).1
  have hFacto :
      IsEpsCausalFactorization ε Φ_u (approxCausalDec 20 ε Φ_u) (approxCausalEnc 20 ε Φ_u) :=
    theorem2_eps_causal hSLS.2.1 hε
  let β := robustBeta 20 doubleIntegratorB doubleIntegratorD ε
  let α := robustAlpha 20 doubleIntegratorR ε
  let normW :=
    ‖slsPerfWeightMatrix 20 doubleIntegratorQ doubleIntegratorR * slsStackedResponse Φ_x Φ_u‖
  let γ := β * (normW + α)
  have hβ_pos : 0 < β := doubleIntegrator_robustBeta_pos hε
  have hα_nonneg : 0 ≤ α := mul_nonneg (norm_nonneg _) hε
  have hγ : 0 ≤ γ := mul_nonneg (le_of_lt hβ_pos) (add_nonneg (norm_nonneg _) hα_nonneg)
  have hRobust :
      normW ≤ robustGammaEps 20 doubleIntegratorB doubleIntegratorD doubleIntegratorR γ ε := by
    rw [robustGammaEps_apply]
    dsimp only [γ, β, α]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hβ_pos), add_sub_cancel_right]
  have hThm3 :=
    theorem3_robustness_bound doubleIntegratorQ_posSemidef doubleIntegratorR_posSemidef
      hγ hε hSLS hRobust hFacto
  exact ⟨hSLS, hFacto, γ, hγ, hRobust, hThm3⟩

end DoubleIntegratorBenchmark

/-! ### 2. Counterexample for Omitted Initial-State Energy in `HasLiteralPaperL2GainBound` -/

section InitialStateEnergyErratum

/-- For `T = 0`, `n_x = n_u = n_w = Fin 1`, `A = D = Q = R = 1`, `B = 0`, and `γ = 1`, the
response pair `(Φ_x, Φ_u) = (1, 0)` is SLS-achievable, satisfies the SLS operator-norm bound `≤ 1`,
and induces a zero feedback law achieving the corrected bound `HasL2GainBound`. -/
theorem erratum_sls_achievable_and_gain_feasible :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Φ_x : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let Φ_u : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
    Matrix.IsSLSAchievable 0 A B Φ_x Φ_u ∧
      ‖slsPerfWeightMatrix 0 Q R * slsStackedResponse Φ_x Φ_u *
          Matrix.disturbanceInputLift 0 D‖ ≤ 1 ∧
      HasL2GainBound (T := 0) A B D Q R 1 (fun _ _ _ ↦ 0) := by
  dsimp only
  have hZ0 : Matrix.blockDownshift 0 (Fin 1) ℝ = 0 := by
    ext ⟨t, i⟩ ⟨τ, j⟩
    fin_cases t
    fin_cases τ
    simp
  have hSLS :
      Matrix.IsSLSAchievable 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) 0 := by
    rw [Matrix.isSLSAchievable_iff]
    refine ⟨Matrix.isBlockLowerTriangular_one, Matrix.isBlockLowerTriangular_zero, ?_⟩
    simp [hZ0]
  have hGain :
      HasL2GainBound (T := 0) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 (fun _ _ _ ↦ 0) := by
    rw [hasL2GainBound_iff]
    intro x w _
    simp
  have hNorm :
      ‖slsPerfWeightMatrix 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) *
          slsStackedResponse (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ)
            (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) *
          Matrix.disturbanceInputLift 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
    have hiff :=
      sls_norm_le_iff_l2GainBound (T := 0) (D := (1 : Matrix (Fin 1) (Fin 1) ℝ))
        Matrix.PosSemidef.one Matrix.PosSemidef.one zero_le_one hSLS
    have hzero :
        (fun (x : Fin 1 → Fin 1 → ℝ) (t : Fin 1) (i : Fin 1) ↦
          (((0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) *
              (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ)⁻¹) *ᵥ
            Matrix.stackVec x) (t, i)) =
          fun _ _ _ ↦ 0 := by
      ext x t i
      simp
    rw [hiff, hzero]
    exact hGain
  exact ⟨hSLS, hNorm, hGain⟩

/-- No state-feedback control law `uMap` can satisfy `HasLiteralPaperL2GainBound` on the scalar
`T = 0` system `(A, B, D, Q, R, γ) = (1, 0, 1, 1, 1, 1)`, as witnessed by `x_0 = (1)` and
`w = Fin.elim0`, where the stage cost is at least `1` while the right-hand side vanishes. -/
theorem erratum_not_hasLiteralPaperL2GainBound
    (uMap : (Fin 1 → Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ) :
    ¬ HasLiteralPaperL2GainBound (T := 0) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 uMap := by
  rw [hasLiteralPaperL2GainBound_iff]
  intro hLit
  let x : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let w : Fin 0 → Fin 1 → ℝ := Fin.elim0
  have htraj : IsStateTrajectory (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) x (uMap x) w := by
    rw [isStateTrajectory_iff]
    intro t
    exact t.elim0
  have hineq := hLit x w htraj
  have hu_nonneg : 0 ≤ quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (uMap x 0) :=
    Matrix.PosSemidef.quadForm_nonneg Matrix.PosSemidef.one (uMap x 0)
  have hx0 : quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (x 0) = 1 := by
    simp [x, quadForm_apply, dotProduct]
  have hrhs :
      (1 : ℝ) ^ 2 * ∑ t : Fin 0, dotProduct (w t) (w t) = 0 := by
    simp
  have hlhs :
      ∑ t : Fin 1, (quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (x t) +
        quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (uMap x t)) =
        quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (x 0) +
          quadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) (uMap x 0) := by
    simp
  rw [hlhs, hx0, hrhs] at hineq
  linarith

/-- No encoder-decoder controller of any message count `r` satisfies `HasLiteralPaperL2GainBound`
on the scalar `T = 0` system `(A, B, D, Q, R, γ) = (1, 0, 1, 1, 1, 1)`. -/
theorem erratum_not_controller_literalL2GainBound (r : ℕ)
    (ctrl : EncoderDecoderController 0 (Fin 1) (Fin 1) r) :
    ¬ HasLiteralPaperL2GainBound (T := 0) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 ctrl.control :=
  erratum_not_hasLiteralPaperL2GainBound ctrl.control

/-- Combined counterexample showing that for `T = 0`, `n_x = n_u = n_w = Fin 1`, `A = 1`, `B = 0`,
`D = 1`, `Q = 1`, `R = 1`, and `γ = 1`, `(Φ_x, Φ_u) = (1, 0)` satisfies SLS achievability, the SLS
norm bound `≤ 1`, and `HasL2GainBound`, whereas no feedback map `uMap` (and hence no
encoder-decoder controller) satisfies `HasLiteralPaperL2GainBound`. -/
theorem erratum_literal_l2_def_infeasible :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Φ_x : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let Φ_u : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
    Matrix.IsSLSAchievable 0 A B Φ_x Φ_u ∧
      ‖slsPerfWeightMatrix 0 Q R * slsStackedResponse Φ_x Φ_u *
          Matrix.disturbanceInputLift 0 D‖ ≤ 1 ∧
      HasL2GainBound (T := 0) A B D Q R 1 (fun _ _ _ ↦ 0) ∧
      (∀ uMap : (Fin 1 → Fin 1 → ℝ) → Fin 1 → Fin 1 → ℝ,
        ¬ HasLiteralPaperL2GainBound (T := 0) A B D Q R 1 uMap) ∧
      (∀ (r : ℕ) (ctrl : EncoderDecoderController 0 (Fin 1) (Fin 1) r),
        ¬ HasLiteralPaperL2GainBound (T := 0) A B D Q R 1 ctrl.control) := by
  obtain ⟨hSLS, hNorm, hGain⟩ := erratum_sls_achievable_and_gain_feasible
  exact ⟨hSLS, hNorm, hGain, erratum_not_hasLiteralPaperL2GainBound,
    erratum_not_controller_literalL2GainBound⟩

end InitialStateEnergyErratum

end Papers.arxiv_2408_04012
