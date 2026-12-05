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

public import Papers.arxiv_2403_03827.StateSpace
public import Papers.arxiv_2403_03827.MatrixSteinBridge

/-!
# Asymptotic Stability, Similarity Transformations, and Stein/Spectrum Characterizations

This module formalizes asymptotic stability of discrete-time linear state-space models,
trajectory and stability equivalence under invertible similarity transformations, and the
unit-disk spectrum and Stein/Lyapunov characterizations (Section 2.3) from Alberto Bemporad,
*"An L-BFGS-B approach for linear and nonlinear system identification under $\ell_1$ and
group-Lasso regularization"* (`arXiv:2403.03827v3`), building on
`Papers.arxiv_2403_03827.MatrixSteinBridge` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2403_03827`:

- `LinearStateSpaceModel.IsAsymptoticallyStable`,
  `LinearStateSpaceModel.isAsymptoticallyStable_iff_tendsto_stateTrajectory_zero`,
  `LinearStateSpaceModel.isAsymptoticallyStable_iff_forall_mem_spectrum_norm_lt_one`,
  `LinearStateSpaceModel.isAsymptoticallyStable_iff_exists_posDef_stein`.
- `LinearStateSpaceModel.transform`, `LinearStateSpaceModel.stateTrajectory_transform`,
  `LinearStateSpaceModel.outputTrajectory_transform`,
  `LinearStateSpaceModel.isAsymptoticallyStable_transform_iff`.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2403_03827

namespace LinearStateSpaceModel

variable {nx nu ny : ℕ}

/-- A discrete-time linear state-space model `L` is asymptotically stable when its state-transition
matrix `L.A` is Schur stable (`L.A ^ k → 0` as `k → ∞`). -/
def IsAsymptoticallyStable (L : LinearStateSpaceModel nx nu ny) : Prop :=
  L.A.IsSchurStable

/-- Unfolding characterization of `LinearStateSpaceModel.IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_iff (L : LinearStateSpaceModel nx nu ny) :
    L.IsAsymptoticallyStable ↔ L.A.IsSchurStable := Iff.rfl

/-- Equivalence between asymptotic stability of `L` and convergence of every unforced
($u \equiv 0$) state trajectory to `0`. -/
theorem isAsymptoticallyStable_iff_tendsto_stateTrajectory_zero
    (L : LinearStateSpaceModel nx nu ny) :
    L.IsAsymptoticallyStable ↔
      ∀ x₀ : Fin nx → ℝ,
        Tendsto (fun k ↦ L.toResidualModel.stateTrajectory x₀ (fun _ ↦ 0) k) atTop (𝓝 0) := by
  have htraj : ∀ (x₀ : Fin nx → ℝ) (k : ℕ),
      L.toResidualModel.stateTrajectory x₀ (fun _ ↦ 0) k = (L.A ^ k) *ᵥ x₀ := by
    intro x₀ k
    rw [stateTrajectory_toResidualModel_eq_controlTrajectory]
    exact controlTrajectory_zero_control L.A L.B x₀ k
  simp_rw [htraj]
  rw [isAsymptoticallyStable_iff, Matrix.isSchurStable_iff]
  refine ⟨fun hA x₀ ↦ ?_, fun hx ↦ ?_⟩
  · have hcont : Continuous (fun M : Matrix (Fin nx) (Fin nx) ℝ ↦ M *ᵥ x₀) := by
      rw [continuous_pi_iff]
      intro i
      simp only [mulVec, dotProduct]
      fun_prop
    have h0 : (0 : Matrix (Fin nx) (Fin nx) ℝ) *ᵥ x₀ = 0 := zero_mulVec x₀
    exact (h0 ▸ hcont.tendsto 0).comp hA
  · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hj := tendsto_pi_nhds.mp (hx (Pi.single j 1)) i
    simpa [mulVec_single] using hj

/-- Spectral characterization of `LinearStateSpaceModel.IsAsymptoticallyStable`: every complex
eigenvalue of `L.A` lies strictly inside the open unit disk. -/
theorem isAsymptoticallyStable_iff_forall_mem_spectrum_norm_lt_one
    (L : LinearStateSpaceModel nx nu ny) :
    L.IsAsymptoticallyStable ↔
      ∀ μ ∈ spectrum ℂ (L.A.map Complex.ofRealHom), ‖μ‖ < 1 :=
  isSchurStable_iff_forall_mem_spectrum_norm_lt_one_real L.A

/-- Stein/Lyapunov characterization of `LinearStateSpaceModel.IsAsymptoticallyStable`: there exist
positive definite matrices `P, Q` solving `P - L.Aᵀ * P * L.A = Q`. -/
theorem isAsymptoticallyStable_iff_exists_posDef_stein
    (L : LinearStateSpaceModel nx nu ny) :
    L.IsAsymptoticallyStable ↔
      ∃ P Q : Matrix (Fin nx) (Fin nx) ℝ,
        P.PosDef ∧ Q.PosDef ∧ P - L.Aᵀ * P * L.A = Q :=
  isSchurStable_iff_exists_posDef_stein_real L.A

/-- Similarity transformation of a `LinearStateSpaceModel` by `T : Matrix (Fin nx) (Fin nx) ℝ`,
producing $(\bar A, \bar B, \bar C, \bar D) = (T A T^{-1}, T B, C T^{-1}, D)$. -/
noncomputable def transform (L : LinearStateSpaceModel nx nu ny)
    (T : Matrix (Fin nx) (Fin nx) ℝ) : LinearStateSpaceModel nx nu ny where
  A := T * L.A * T⁻¹
  B := T * L.B
  C := L.C * T⁻¹
  D := L.D

/-- State-transition matrix projection of `LinearStateSpaceModel.transform`. -/
@[simp, grind =]
lemma transform_A (L : LinearStateSpaceModel nx nu ny) (T : Matrix (Fin nx) (Fin nx) ℝ) :
    (L.transform T).A = T * L.A * T⁻¹ := by rfl

/-- Input-to-state matrix projection of `LinearStateSpaceModel.transform`. -/
@[simp, grind =]
lemma transform_B (L : LinearStateSpaceModel nx nu ny) (T : Matrix (Fin nx) (Fin nx) ℝ) :
    (L.transform T).B = T * L.B := by rfl

/-- State-to-output matrix projection of `LinearStateSpaceModel.transform`. -/
@[simp, grind =]
lemma transform_C (L : LinearStateSpaceModel nx nu ny) (T : Matrix (Fin nx) (Fin nx) ℝ) :
    (L.transform T).C = L.C * T⁻¹ := by rfl

/-- Feedthrough matrix projection of `LinearStateSpaceModel.transform`. -/
@[simp, grind =]
lemma transform_D (L : LinearStateSpaceModel nx nu ny) (T : Matrix (Fin nx) (Fin nx) ℝ) :
    (L.transform T).D = L.D := by rfl

/-- Similarity transformation by the identity matrix leaves `L` unchanged. -/
@[simp]
theorem transform_one (L : LinearStateSpaceModel nx nu ny) : L.transform 1 = L := by
  ext i j <;> simp

/-- State-trajectory equivariance under an invertible state-space similarity transformation `T`. -/
theorem stateTrajectory_transform {L : LinearStateSpaceModel nx nu ny}
    {T : Matrix (Fin nx) (Fin nx) ℝ} (hT : IsUnit T) (x₀ : Fin nx → ℝ)
    (u : ℕ → Fin nu → ℝ) (k : ℕ) :
    (L.transform T).toResidualModel.stateTrajectory (T *ᵥ x₀) u k =
      T *ᵥ (L.toResidualModel.stateTrajectory x₀ u k) := by
  have hTinv : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  induction k with
  | zero =>
    rw [ResidualStateSpaceModel.stateTrajectory_zero, ResidualStateSpaceModel.stateTrajectory_zero]
  | succ k ih =>
    rw [ResidualStateSpaceModel.stateTrajectory_succ, stepState_toResidualModel,
      ResidualStateSpaceModel.stateTrajectory_succ, stepState_toResidualModel,
      transform_A, transform_B, ih]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hTinv, Matrix.mul_one, Matrix.mulVec_add]

/-- Output-trajectory equivalence under an invertible state-space similarity transformation `T`. -/
theorem outputTrajectory_transform {L : LinearStateSpaceModel nx nu ny}
    {T : Matrix (Fin nx) (Fin nx) ℝ} (hT : IsUnit T) (x₀ : Fin nx → ℝ)
    (u : ℕ → Fin nu → ℝ) :
    (L.transform T).toResidualModel.outputTrajectory (T *ᵥ x₀) u =
      L.toResidualModel.outputTrajectory x₀ u := by
  have hTinv : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  funext k
  rw [ResidualStateSpaceModel.outputTrajectory_apply, readout_toResidualModel,
    ResidualStateSpaceModel.outputTrajectory_apply, readout_toResidualModel,
    transform_C, transform_D, stateTrajectory_transform hT x₀ u k]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hTinv, Matrix.mul_one]

/-- Invertible similarity transformations preserve asymptotic stability. -/
theorem isAsymptoticallyStable_transform_iff {L : LinearStateSpaceModel nx nu ny}
    {T : Matrix (Fin nx) (Fin nx) ℝ} (hT : IsUnit T) :
    (L.transform T).IsAsymptoticallyStable ↔ L.IsAsymptoticallyStable := by
  have hdet := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTinvL : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hdet
  have hTinvR : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  have hpow : ∀ k : ℕ, (T * L.A * T⁻¹) ^ k = T * L.A ^ k * T⁻¹ := by
    intro k
    induction k with
    | zero => simp [hTinvR]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        (T * L.A ^ k * T⁻¹) * (T * L.A * T⁻¹)
            = T * L.A ^ k * (T⁻¹ * T) * L.A * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = T * (L.A ^ k * L.A) * T⁻¹ := by
            rw [hTinvL, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [isAsymptoticallyStable_iff, Matrix.isSchurStable_iff,
    isAsymptoticallyStable_iff, Matrix.isSchurStable_iff, transform_A]
  simp_rw [hpow]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcont : Continuous (fun M : Matrix (Fin nx) (Fin nx) ℝ ↦ T⁻¹ * M * T) :=
      continuous_matrix fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop
    have h0 : T⁻¹ * (0 : Matrix (Fin nx) (Fin nx) ℝ) * T = 0 := by simp
    have hlim : Tendsto (fun k ↦ T⁻¹ * (T * L.A ^ k * T⁻¹) * T) atTop (𝓝 0) :=
      (h0 ▸ hcont.tendsto 0).comp h
    refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
    calc
      T⁻¹ * (T * L.A ^ k * T⁻¹) * T
          = (T⁻¹ * T) * L.A ^ k * (T⁻¹ * T) := by simp only [Matrix.mul_assoc]
      _ = L.A ^ k := by rw [hTinvL, Matrix.one_mul, Matrix.mul_one]
  · have hcont : Continuous (fun M : Matrix (Fin nx) (Fin nx) ℝ ↦ T * M * T⁻¹) :=
      continuous_matrix fun i j ↦ by simp only [Matrix.mul_apply]; fun_prop
    have h0 : T * (0 : Matrix (Fin nx) (Fin nx) ℝ) * T⁻¹ = 0 := by simp
    exact (h0 ▸ hcont.tendsto 0).comp h

end LinearStateSpaceModel

end Papers.arxiv_2403_03827
