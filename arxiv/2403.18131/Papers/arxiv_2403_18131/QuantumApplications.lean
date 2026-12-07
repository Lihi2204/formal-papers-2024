module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Andre Luiz P. de Lima,
   Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, "Convergence of Iterative Quadratic
   Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems", arXiv:2403.18131 (v2),
   https://arxiv.org/abs/2403.18131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_18131.OptimalControlProblem
public import Mathlib.Basic.Complex.Basic

import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantum Control Applications: NMR Bloch and Raman–Nath BEC Ensemble Systems

This module formalizes the two quantum control ensemble models and their structural invariants
from Section V of Luke S. Baker, Andre Luiz P. de Lima, Anatoly Zlotnik, Jr-Shin Li, and
Michael J. Martin, *"Convergence of Iterative Quadratic Programming for Robust Fixed-Endpoint
Transfer of Bilinear Systems"* (`arXiv:2403.18131v2`), in Lean with standard Lean axioms.

## Main declarations

In `Papers.arxiv_2403_18131.Applications`:
* **NMR Bloch ensemble system (Section V-A)**: `blochDrift`, `blochControl`, `blochInitialState`,
  `blochTargetStateA`, `blochTargetStateB`, `blochEnsembleGen_eq`, `blochDrift_skewSymmetric`,
  `blochControl_skewSymmetric`, `blochDrift_mul_blochControl_zero_ne`,
  `blochControl_one_mul_sub_blochControl_zero`, `blochControl_zero_mul_sub_blochDrift`,
  `blochDrift_mul_sub_blochControl_one`, `norm_toLp_blochTrajectory_eq_one`,
  `blochDrift_mulVec_blochInitialState`, `blochDrift_mulVec_blochTargetStateB`,
  `blochDrift_mulVec_blochTargetStateA_ne`, `controlEnergy_pos_of_blochTransfer`, and
  `exists_relaxedOCPAdmissible_blochTransfer`.
* **Matter-wave splitting Raman–Nath BEC ensemble system (Section V-B)**: `becFreeDiag`,
  `becCouplingTridiag`, `becEmbedComplex`, `becRealDrift`, `becRealControl`, `becInitialState`,
  `becTargetState`, `becFreeDiag_symmetric`, `becCouplingTridiag_symmetric`,
  `becRealDrift_skewSymmetric`, `becRealControl_skewSymmetric`,
  `becRealDrift_mul_sub_becRealControl_ne`, `becRealDrift_mulVec_becInitialState`,
  `becComplexGen`, `becEmbedComplex_becComplexGen_mulVec`,
  `isBilinearEnsembleTrajectory_bec_iff`, `norm_toLp_becTrajectory_eq_one`, and
  `sum_normSq_becComplexTrajectory_eq_one`.

## Source correspondence

Coverage of Section V of `main.tex`:
- Section V-A, Eq. (31) (rotating-frame NMR Bloch equations without relaxation,
  parameter box `[-1, 1] × [0.9, 1.1]`, equilibrium transfer `[0, 0, 1]' → [0, 0, -1]'`, and
  excited-state transfer `[0, 0, 1]' → [1, 0, 0]'`): `blochDrift`, `blochControl`,
  `blochInitialState`, `blochTargetStateA`, `blochTargetStateB`, `blochEnsembleGen_eq`,
  `norm_toLp_blochTrajectory_eq_one`, `blochDrift_mulVec_blochInitialState`,
  `blochDrift_mulVec_blochTargetStateB`, `blochDrift_mulVec_blochTargetStateA_ne`.
- Section V-B, Eqs. (33)–(34) (truncated Raman–Nath matter-wave splitting equations,
  parameter box `[0.95, 1.05] × [0.9, 1.1]`, and real-imaginary block embedding): `becFreeDiag`,
  `becCouplingTridiag`, `becEmbedComplex`, `becRealDrift`, `becRealControl`, `becInitialState`,
  `becTargetState`, `isBilinearEnsembleTrajectory_bec_iff`, `norm_toLp_becTrajectory_eq_one`,
  `sum_normSq_becComplexTrajectory_eq_one`.

## Formalization notes

None.
-/

public section

open Set
open scoped Matrix

namespace Papers.arxiv_2403_18131

namespace Applications

/-! ### Nuclear Magnetic Resonance (NMR) Bloch Ensemble System -/

section NMRBloch

/-- Drift generator matrix `A` for the rotating-frame NMR Bloch equations without relaxation,
encoding Larmor precession about the longitudinal axis. -/
def blochDrift : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

/-- Unfolded matrix definition of `blochDrift`. -/
theorem blochDrift_def :
    blochDrift =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `blochDrift`. -/
@[simp, grind =]
theorem blochDrift_apply (i j : Fin 3) :
    blochDrift i j = if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  rfl

/-- The NMR Bloch drift matrix `blochDrift` is skew-symmetric. -/
theorem blochDrift_skewSymmetric : blochDriftᵀ = -blochDrift := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Transverse radio-frequency control matrices `(B₀, B₁)` for the NMR Bloch ensemble system,
corresponding to the two applied transverse control channels `(U₁, U₂)`. -/
def blochControl : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun k ↦
  if k = 0 then
    Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1 else 0
  else
    Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0

/-- Unfolded definition of `blochControl`. -/
theorem blochControl_def :
    blochControl = fun k : Fin 2 ↦
      if k = 0 then
        Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1 else 0
      else
        Matrix.of fun i j ↦ if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `blochControl`. -/
@[simp, grind =]
theorem blochControl_apply (k : Fin 2) (i j : Fin 3) :
    blochControl k i j =
      if k = 0 then
        if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1 else 0
      else
        if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0 := by
  fin_cases k <;> rfl

/-- Each transverse control matrix `blochControl k` of the NMR Bloch system is skew-symmetric. -/
theorem blochControl_skewSymmetric (k : Fin 2) : (blochControl k)ᵀ = -(blochControl k) := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- Equilibrium longitudinal initial state `X₀ = [0, 0, 1]'` for the NMR Bloch ensemble. -/
def blochInitialState : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0

/-- Unfolded definition of `blochInitialState`. -/
theorem blochInitialState_def : blochInitialState = fun i : Fin 3 ↦ if i = 2 then 1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `blochInitialState`. -/
@[simp, grind =]
theorem blochInitialState_apply (i : Fin 3) : blochInitialState i = if i = 2 then 1 else 0 := by
  rfl

/-- Transverse excited target state `X_T = [1, 0, 0]'` for the first NMR Bloch transfer problem. -/
def blochTargetStateA : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0

/-- Unfolded definition of `blochTargetStateA`. -/
theorem blochTargetStateA_def : blochTargetStateA = fun i : Fin 3 ↦ if i = 0 then 1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `blochTargetStateA`. -/
@[simp, grind =]
theorem blochTargetStateA_apply (i : Fin 3) : blochTargetStateA i = if i = 0 then 1 else 0 := by
  rfl

/-- Inverted longitudinal target state `X_T = [0, 0, -1]'` for the second NMR Bloch transfer
problem. -/
def blochTargetStateB : Fin 3 → ℝ := fun i ↦ if i = 2 then -1 else 0

/-- Unfolded definition of `blochTargetStateB`. -/
theorem blochTargetStateB_def : blochTargetStateB = fun i : Fin 3 ↦ if i = 2 then -1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `blochTargetStateB`. -/
@[simp, grind =]
theorem blochTargetStateB_apply (i : Fin 3) : blochTargetStateB i = if i = 2 then -1 else 0 := by
  rfl

private theorem norm_toLp_fin3_eq_one {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    ‖WithLp.toLp 2 v‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simpa [Real.norm_eq_abs, sq_abs] using hv
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

/-- The NMR Bloch initial state `blochInitialState` lies on the unit Bloch sphere. -/
theorem norm_toLp_blochInitialState : ‖WithLp.toLp 2 blochInitialState‖ = 1 :=
  norm_toLp_fin3_eq_one (by simp)

/-- The transverse excited target state `blochTargetStateA` lies on the unit Bloch sphere. -/
theorem norm_toLp_blochTargetStateA : ‖WithLp.toLp 2 blochTargetStateA‖ = 1 :=
  norm_toLp_fin3_eq_one (by simp)

/-- The inverted longitudinal target state `blochTargetStateB` lies on the unit Bloch sphere. -/
theorem norm_toLp_blochTargetStateB : ‖WithLp.toLp 2 blochTargetStateB‖ = 1 :=
  norm_toLp_fin3_eq_one (by simp)

/-- Exact matrix identity equating `OptimalControl.bilinearEnsembleGen blochDrift blochControl`
to the explicit `3 × 3` rotating-frame Bloch generator matrix. -/
theorem blochEnsembleGen_eq (U : ℝ → Fin 2 → ℝ) (α β t : ℝ) :
    OptimalControl.bilinearEnsembleGen blochDrift blochControl U α β t =
      !![0, -α, β * U t 0;
         α, 0, -(β * U t 1);
         -(β * U t 0), β * U t 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- The NMR Bloch drift matrix `blochDrift` and the first transverse control matrix
`blochControl 0` do not commute. -/
theorem blochDrift_mul_blochControl_zero_ne :
    blochDrift * blochControl 0 ≠ blochControl 0 * blochDrift := fun h ↦ by
  have h12 := congrFun (congrFun h 1) 2
  simp [Matrix.mul_apply] at h12

/-- `𝔰𝔬(3)` Lie bracket identity `[blochControl 1, blochControl 0] = blochDrift`. -/
theorem blochControl_one_mul_sub_blochControl_zero :
    blochControl 1 * blochControl 0 - blochControl 0 * blochControl 1 = blochDrift := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `𝔰𝔬(3)` Lie bracket identity `[blochControl 0, blochDrift] = blochControl 1`. -/
theorem blochControl_zero_mul_sub_blochDrift :
    blochControl 0 * blochDrift - blochDrift * blochControl 0 = blochControl 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `𝔰𝔬(3)` Lie bracket identity `[blochDrift, blochControl 1] = blochControl 0`. -/
theorem blochDrift_mul_sub_blochControl_one :
    blochDrift * blochControl 1 - blochControl 1 * blochDrift = blochControl 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Bloch sphere Euclidean norm conservation: every NMR Bloch ensemble trajectory starting at
`blochInitialState` remains on the unit sphere `‖WithLp.toLp 2 (X t α β)‖ = 1` across the
parameter rectangle `[-1, 1] × [0.9, 1.1]` and time horizon `[0, T]`. -/
theorem norm_toLp_blochTrajectory_eq_one {U : ℝ → Fin 2 → ℝ} {T : ℝ} (hT : 0 < T)
    {X : ℝ → ℝ → ℝ → Fin 3 → ℝ}
    (hX : OptimalControl.IsBilinearEnsembleTrajectory blochDrift blochControl U
      (-1) 1 (9 / 10) (11 / 10) T X)
    (hX₀ : OptimalControl.HasUniformInitialState (-1) 1 (9 / 10) (11 / 10) blochInitialState X)
    {α β t : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1) (hβ : β ∈ Icc (9 / 10 : ℝ) (11 / 10))
    (ht : t ∈ Icc 0 T) : ‖WithLp.toLp 2 (X t α β)‖ = 1 := by
  have hinit : X 0 α β = blochInitialState :=
    (OptimalControl.hasUniformInitialState_iff _ _ _ _ _ _).1 hX₀ α hα β hβ
  rw [OptimalControl.norm_toLp_bilinearEnsemble_eq_init hT blochDrift_skewSymmetric
    blochControl_skewSymmetric hX hα hβ ht, hinit, norm_toLp_blochInitialState]

/-- The initial longitudinal state `blochInitialState = [0, 0, 1]'` is a zero-input equilibrium
of the NMR Bloch drift dynamics. -/
theorem blochDrift_mulVec_blochInitialState : blochDrift.mulVec blochInitialState = 0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- The inverted longitudinal target state `blochTargetStateB = [0, 0, -1]'` is also a zero-input
equilibrium of the NMR Bloch drift dynamics. -/
theorem blochDrift_mulVec_blochTargetStateB : blochDrift.mulVec blochTargetStateB = 0 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Action of `blochDrift` on the transverse excited target state `blochTargetStateA = [1, 0, 0]'`,
yielding `[0, 1, 0]'`. -/
theorem blochDrift_mulVec_blochTargetStateA :
    blochDrift.mulVec blochTargetStateA = ![0, 1, 0] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- The transverse excited target state `blochTargetStateA = [1, 0, 0]'` is not a zero-input
equilibrium of the NMR Bloch drift dynamics. -/
theorem blochDrift_mulVec_blochTargetStateA_ne :
    blochDrift.mulVec blochTargetStateA ≠ 0 := fun h ↦ by
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct] at h1

/-- Any continuous control achieving relaxed uniform transfer (`ε ≤ 1`) on `[0, T]` (`0 < T`)
from `blochInitialState` to either `blochTargetStateA` or `blochTargetStateB` requires strictly
positive control energy. -/
theorem controlEnergy_pos_of_blochTransfer {U U' : ℝ → Fin 2 → ℝ} {T ε : ℝ} (hT : 0 < T)
    {X_T : Fin 3 → ℝ} (hX_T : X_T = blochTargetStateA ∨ X_T = blochTargetStateB)
    (hε : ε ≤ 1) {U_min U_max dU_min dU_max : ℝ} {X : ℝ → ℝ → ℝ → Fin 3 → ℝ}
    (hadm : OptimalControl.IsRelaxedOCPAdmissible blochDrift blochControl
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (-1) 1 (9 / 10) (11 / 10)
      U_min U_max dU_min dU_max T ε blochInitialState X_T U U' X) :
    0 < OptimalControl.controlEnergy T U := by
  refine lt_of_le_of_ne (OptimalControl.controlEnergy_nonneg hT.le U) fun hzero ↦ ?_
  rw [OptimalControl.isRelaxedOCPAdmissible_iff, OptimalControl.hasUniformInitialState_iff,
    OptimalControl.hasRelaxedProjectedTerminalState_iff] at hadm
  have hcont : ContinuousOn U (Icc 0 T) :=
    OptimalControl.continuousOn_of_isControlDerivativeBounded hadm.2.2.2.2
  have hU0 : ∀ t ∈ Icc 0 T, U t = 0 :=
    (OptimalControl.controlEnergy_eq_zero_iff hT hcont).1 hzero.symm
  have hstay : X T 0 1 = blochInitialState :=
    OptimalControl.bilinearEnsemble_eq_const_of_mulVec_eq_zero hT
      blochDrift_mulVec_blochInitialState hU0 hadm.1 hadm.2.1
      (by norm_num) (by norm_num) (right_mem_Icc.2 hT.le)
  have hterm := hadm.2.2.1 0 (by norm_num) 1 (by norm_num)
  rw [Matrix.one_mulVec, hstay] at hterm
  have hdist : 1 < ‖WithLp.toLp 2 (blochInitialState - X_T)‖ := by
    have hsq : 1 ^ 2 < ‖WithLp.toLp 2 (blochInitialState - X_T)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      rcases hX_T with rfl | rfl
      · simp
      · simp; norm_num
    exact (sq_lt_sq₀ zero_le_one (norm_nonneg _)).1 hsq
  exact absurd (hterm.trans hε) hdist.not_ge

private theorem norm_toLp_fin3_le_sum_abs (v : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ |v 0| + |v 1| + |v 2| := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (|v 0| + |v 1| + |v 2|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← sq_abs (v 0), ← sq_abs (v 1), ← sq_abs (v 2)]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

section BlochWitnessHelpers

open scoped Matrix.Norms.Operator

private theorem norm_blochDrift_le : ‖blochDrift‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun i _ ↦ by
    fin_cases i <;> simp [Fin.sum_univ_three]

private theorem norm_blochControl_zero_le : ‖blochControl 0‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun i _ ↦ by
    fin_cases i <;> simp [Fin.sum_univ_three]

private noncomputable def mulVecBilin3 :=
  ({ toFun := fun M ↦ M.mulVecLin.toContinuousLinearMap
     map_add' := fun _ _ ↦ by ext v j; simp
     map_smul' := fun _ _ ↦ by ext v j; simp } :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).mkContinuous 1 fun M ↦ by
    rw [one_mul, ContinuousLinearMap.opNorm_le_iff (norm_nonneg M)]
    intro v
    exact Matrix.linfty_opNorm_mulVec M v

private theorem mulVecBilin3_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    mulVecBilin3 M v = M.mulVec v := rfl

private def mulVecRightLM3 (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun M := M.mulVec x
  map_add' M₁ M₂ := Matrix.add_mulVec M₁ M₂ x
  map_smul' c M := Matrix.smul_mulVec c M x

private theorem norm_exp_mat3_le (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  rw [NormedSpace.exp_eq_tsum_rat, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_rat]
  have hterm : ∀ k : ℕ,
      ‖((Nat.factorial k : ℚ)⁻¹) • A ^ k‖ ≤ ‖((Nat.factorial k : ℚ)⁻¹) • ‖A‖ ^ k‖ := fun k ↦ by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg A) k)]
    have hpow : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
      cases k with
      | zero =>
        simp only [pow_zero]
        rw [Matrix.linfty_opNorm_def]
        exact_mod_cast Finset.sup_le fun j _ ↦ by simp [Matrix.one_apply, apply_ite nnNorm]
      | succ k => exact norm_pow_le' A (Nat.succ_pos k)
    exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
  have hsum₂ : Summable fun k : ℕ ↦ ‖((Nat.factorial k : ℚ)⁻¹) • ‖A‖ ^ k‖ :=
    NormedSpace.norm_expSeries_summable' ‖A‖
  have hsum₁ : Summable fun k : ℕ ↦ ‖((Nat.factorial k : ℚ)⁻¹) • A ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum₂
  refine (norm_tsum_le_tsum_norm hsum₁).trans ((hsum₁.tsum_le_tsum hterm hsum₂).trans ?_)
  refine le_of_eq (tsum_congr fun k ↦ ?_)
  rw [Real.norm_of_nonneg]
  positivity

private theorem exp_smul_blochControl_zero_mulVec (θ : ℝ) :
    (NormedSpace.exp (θ • blochControl 0)).mulVec blochInitialState =
      ![Real.sin θ, 0, Real.cos θ] := by
  let v : ℝ → Fin 3 → ℝ := fun s ↦ Real.sin s • ![1, 0, 0] + Real.cos s • ![0, 0, 1]
  let g : ℝ → Fin 3 → ℝ := fun s ↦ (NormedSpace.exp ((θ - s) • blochControl 0)).mulVec (v s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hE : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((θ - τ) • blochControl 0))
        (-(blochControl 0) * NormedSpace.exp ((θ - s) • blochControl 0)) s := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ θ - τ) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub θ
      exact ((hasDerivAt_exp_smul_const' (blochControl 0) (θ - s)).scomp s h1).congr_deriv
        (by simp only [neg_smul, one_smul, neg_mul]; rfl)
    have hv_val : HasDerivAt v (Real.cos s • ![1, 0, 0] + (-Real.sin s) • ![0, 0, 1]) s :=
      ((Real.hasDerivAt_sin s).smul_const _).add ((Real.hasDerivAt_cos s).smul_const _)
    have hv_eq : Real.cos s • (![1, 0, 0] : Fin 3 → ℝ) + (-Real.sin s) • ![0, 0, 1] =
        (blochControl 0).mulVec (v s) := by
      ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct]
    have hv : HasDerivAt v ((blochControl 0).mulVec (v s)) s := hv_eq ▸ hv_val
    have hprod := (mulVecBilin3.hasFDerivAt.comp_hasDerivAt s hE).clm_apply hv
    have hcomm : blochControl 0 * NormedSpace.exp ((θ - s) • blochControl 0) =
        NormedSpace.exp ((θ - s) • blochControl 0) * blochControl 0 :=
      ((Commute.refl (blochControl 0)).smul_right (θ - s)).exp_right.eq
    refine hprod.congr_deriv ?_
    change ((-blochControl 0 * NormedSpace.exp ((θ - s) • blochControl 0)).mulVec (v s)) +
      (NormedSpace.exp ((θ - s) • blochControl 0)).mulVec ((blochControl 0).mulVec (v s)) = 0
    rw [Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.neg_mulVec, hcomm, neg_add_cancel]
  have hint : ∫ _s in (0 : ℝ)..θ, (0 : Fin 3 → ℝ) = g θ - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  have hconst : g θ = g 0 := eq_of_sub_eq_zero hint.symm
  have hgθ : g θ = ![Real.sin θ, 0, Real.cos θ] := by
    ext i; fin_cases i <;> simp [g, v]
  have hg0 : g 0 = (NormedSpace.exp (θ • blochControl 0)).mulVec blochInitialState := by
    have hv0 : v 0 = blochInitialState := by ext i; fin_cases i <;> simp [v]
    simp [g, hv0]
  rw [← hg0, ← hconst, hgθ]

private theorem norm_exp_add_sub_le (M₀ δM : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖NormedSpace.exp (M₀ + δM) - NormedSpace.exp M₀‖ ≤
      ‖δM‖ * Real.exp (2 * ‖M₀‖ + ‖δM‖) := by
  let F : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ NormedSpace.exp ((1 - s) • M₀) * NormedSpace.exp (s • (M₀ + δM))
  let F' : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s ↦ NormedSpace.exp ((1 - s) • M₀) * δM * NormedSpace.exp (s • (M₀ + δM))
  have hF : ∀ s : ℝ, HasDerivAt F (F' s) s := fun s ↦ by
    have hL : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • M₀))
        (-M₀ * NormedSpace.exp ((1 - s) • M₀)) s := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (1 : ℝ) - τ) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub 1
      exact ((hasDerivAt_exp_smul_const' M₀ (1 - s)).scomp s h1).congr_deriv
        (by simp only [neg_smul, one_smul, neg_mul]; rfl)
    have hR : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • (M₀ + δM)))
        ((M₀ + δM) * NormedSpace.exp (s • (M₀ + δM))) s :=
      hasDerivAt_exp_smul_const' (M₀ + δM) s
    have hcomm : M₀ * NormedSpace.exp ((1 - s) • M₀) = NormedSpace.exp ((1 - s) • M₀) * M₀ :=
      ((Commute.refl M₀).smul_right (1 - s)).exp_right.eq
    refine (hL.mul hR).congr_deriv ?_
    simp only [F', Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hcomm]
    abel
  have hint : ∫ s in (0 : ℝ)..1, F' s = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hdiff : NormedSpace.exp (M₀ + δM) - NormedSpace.exp M₀ = ∫ s in (0 : ℝ)..1, F' s := by
    simpa [F] using hint.symm
  rw [hdiff]
  have hC : ∀ s ∈ uIoc (0 : ℝ) 1, ‖F' s‖ ≤ ‖δM‖ * Real.exp (2 * ‖M₀‖ + ‖δM‖) := fun s hs ↦ by
    rw [uIoc_of_le zero_le_one] at hs
    have h1s : |1 - s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hA : ‖NormedSpace.exp ((1 - s) • M₀)‖ ≤ Real.exp ‖M₀‖ := by
      refine (norm_exp_mat3_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_right h1s (norm_nonneg M₀)
    have hB : ‖NormedSpace.exp (s • (M₀ + δM))‖ ≤ Real.exp (‖M₀‖ + ‖δM‖) := by
      refine (norm_exp_mat3_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)).trans
        (by simpa using norm_add_le M₀ δM)
    calc ‖F' s‖
        ≤ ‖NormedSpace.exp ((1 - s) • M₀)‖ * ‖δM‖ * ‖NormedSpace.exp (s • (M₀ + δM))‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp ‖M₀‖ * ‖δM‖ * Real.exp (‖M₀‖ + ‖δM‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) hB (norm_nonneg _)
            (by positivity)
      _ = ‖δM‖ * Real.exp (2 * ‖M₀‖ + ‖δM‖) := by
          have hexp_eq : Real.exp (2 * ‖M₀‖ + ‖δM‖) =
              Real.exp ‖M₀‖ * Real.exp (‖M₀‖ + ‖δM‖) := by
            rw [two_mul, add_assoc, Real.exp_add]
          rw [hexp_eq]; ring
  calc ‖∫ s in (0 : ℝ)..1, F' s‖
      ≤ (‖δM‖ * Real.exp (2 * ‖M₀‖ + ‖δM‖)) * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hC
    _ = ‖δM‖ * Real.exp (2 * ‖M₀‖ + ‖δM‖) := by norm_num

/-- Non-vacuity witness for relaxed uniform Bloch transfer: for each Bloch target `X_T`
(`blochTargetStateA` or `blochTargetStateB`), there exist horizon `T > 0`, tolerance `ε` with
`0 < ε ≤ 1`, box/slew bounds, constant control `(U, 0)`, and ensemble trajectory `X` satisfying
`IsRelaxedOCPAdmissible` (demonstrating that `controlEnergy_pos_of_blochTransfer` is non-vacuous).
-/
theorem exists_relaxedOCPAdmissible_blochTransfer
    {X_T : Fin 3 → ℝ} (hX_T : X_T = blochTargetStateA ∨ X_T = blochTargetStateB) :
    ∃ (U_min U_max dU_min dU_max T ε : ℝ) (U U' : ℝ → Fin 2 → ℝ) (X : ℝ → ℝ → ℝ → Fin 3 → ℝ),
      0 < T ∧ 0 < ε ∧ ε ≤ 1 ∧
      OptimalControl.IsRelaxedOCPAdmissible blochDrift blochControl
        (1 : Matrix (Fin 3) (Fin 3) ℝ) (-1) 1 (9 / 10) (11 / 10)
        U_min U_max dU_min dU_max T ε blochInitialState X_T U U' X := by
  let T : ℝ := 1 / 100000000
  let ε : ℝ := 3 / 4
  let θ₀ : ℝ := if X_T = blochTargetStateA then Real.pi / 2 else Real.pi
  let c : ℝ := θ₀ / T
  let U : ℝ → Fin 2 → ℝ := fun _ k ↦ if k = 0 then c else 0
  let X : ℝ → ℝ → ℝ → Fin 3 → ℝ := fun t α β ↦
    (NormedSpace.exp (t • (α • blochDrift + (β * c) • blochControl 0))).mulVec blochInitialState
  have hT : (0 : ℝ) < T := by norm_num [T]
  have hθ₀_pos : 0 < θ₀ := by
    dsimp [θ₀]; split_ifs <;> linarith [Real.pi_pos]
  have hc_nonneg : 0 ≤ c := div_nonneg hθ₀_pos.le hT.le
  refine ⟨0, c, -1, 1, T, ε, U, 0, X, hT, by norm_num [ε], by norm_num [ε], ?_⟩
  rw [OptimalControl.isRelaxedOCPAdmissible_iff, OptimalControl.isBilinearEnsembleTrajectory_iff,
    OptimalControl.hasUniformInitialState_iff, OptimalControl.hasRelaxedProjectedTerminalState_iff,
    OptimalControl.isControlAmplitudeBounded_iff, OptimalControl.isControlDerivativeBounded_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α _ β _ t _
    have hgen : OptimalControl.bilinearEnsembleGen blochDrift blochControl U α β t =
        α • blochDrift + (β * c) • blochControl 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, Fin.sum_univ_two]
    rw [hgen]
    let ev : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) :=
      (mulVecRightLM3 blochInitialState).toContinuousLinearMap
    have hE := hasDerivAt_exp_smul_const' (α • blochDrift + (β * c) • blochControl 0) t
    refine ((ev.hasFDerivAt.comp_hasDerivAt t hE).congr_deriv ?_).hasDerivWithinAt
    change ((α • blochDrift + (β * c) • blochControl 0) *
      NormedSpace.exp (t • (α • blochDrift + (β * c) • blochControl 0))).mulVec
        blochInitialState =
      (α • blochDrift + (β * c) • blochControl 0).mulVec
        ((NormedSpace.exp (t • (α • blochDrift + (β * c) • blochControl 0))).mulVec
          blochInitialState)
    rw [Matrix.mulVec_mulVec]
  · intro α _ β _
    simp [X]
  · intro α hα β hβ
    rw [Matrix.one_mulVec]
    let M₀ : Matrix (Fin 3) (Fin 3) ℝ := (β * θ₀) • blochControl 0
    let δM : Matrix (Fin 3) (Fin 3) ℝ := (α * T) • blochDrift
    have hsum : T • (α • blochDrift + (β * c) • blochControl 0) = M₀ + δM := by
      have hTc : T * (β * c) = β * θ₀ := by dsimp [c]; field_simp [hT.ne']
      rw [smul_add, smul_smul, smul_smul, hTc, add_comm]
      congr 2
      ring
    have hsplit : X T α β - X_T =
        (NormedSpace.exp (M₀ + δM) - NormedSpace.exp M₀).mulVec blochInitialState +
          ((NormedSpace.exp M₀).mulVec blochInitialState - X_T) := by
      dsimp [X]; rw [hsum, Matrix.sub_mulVec]; abel
    have hnorm_split : ‖WithLp.toLp 2 (X T α β - X_T)‖ ≤
        ‖WithLp.toLp 2 ((NormedSpace.exp (M₀ + δM) - NormedSpace.exp M₀).mulVec
            blochInitialState)‖ +
          ‖WithLp.toLp 2 ((NormedSpace.exp M₀).mulVec blochInitialState - X_T)‖ := by
      rw [hsplit, WithLp.toLp_add]
      exact norm_add_le _ _
    have hδM : ‖δM‖ ≤ T := by
      have hαabs : |α| ≤ 1 := abs_le.mpr ⟨hα.1, hα.2⟩
      calc ‖(α * T) • blochDrift‖ = |α * T| * ‖blochDrift‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (1 * T) * 1 := by
            rw [abs_mul, abs_of_pos hT]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hαabs hT.le) norm_blochDrift_le
              (norm_nonneg _) (by positivity)
        _ = T := by ring
    have hM₀ : ‖M₀‖ ≤ 9 / 2 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hθ_le : θ₀ ≤ Real.pi := by dsimp [θ₀]; split_ifs <;> linarith [Real.pi_pos]
      have hβabs : |β| ≤ 11 / 10 := abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩
      calc ‖(β * θ₀) • blochControl 0‖ = |β * θ₀| * ‖blochControl 0‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ((11 / 10) * 4) * 1 := by
            rw [abs_mul, abs_of_pos hθ₀_pos]
            exact mul_le_mul (mul_le_mul hβabs (by linarith) hθ₀_pos.le (by norm_num))
              norm_blochControl_zero_le (norm_nonneg _) (by positivity)
        _ ≤ 9 / 2 := by norm_num
    have hexp_bound : Real.exp (2 * ‖M₀‖ + ‖δM‖) ≤ 1048576 := by
      have hexp1 : Real.exp 1 ≤ 4 := by
        have hhalf : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
          have h := Real.add_one_le_exp (-1 / 2 : ℝ)
          rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h
          linarith
        have hle2 : Real.exp (1 / 2) ≤ 2 := by
          have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
          rw [le_inv_comm₀ (by norm_num) hpos] at hhalf
          linarith
        have h1 : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by
          rw [sq, ← Real.exp_add]; norm_num
        rw [h1]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hexp10 : 2 * ‖M₀‖ + ‖δM‖ ≤ 10 := by dsimp [T] at hδM; linarith
      calc Real.exp (2 * ‖M₀‖ + ‖δM‖) ≤ Real.exp 10 := Real.exp_le_exp.mpr hexp10
        _ = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 4 ^ 10 := by gcongr
        _ = 1048576 := by norm_num
    have hpert :
        ‖WithLp.toLp 2 ((NormedSpace.exp (M₀ + δM) - NormedSpace.exp M₀).mulVec
            blochInitialState)‖ ≤
          1 / 10 := by
      have hinf : ‖(NormedSpace.exp (M₀ + δM) - NormedSpace.exp M₀).mulVec blochInitialState‖ ≤
          1048576 / 100000000 := by
        have hinit_norm : ‖blochInitialState‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg (by norm_num)]
          intro i; fin_cases i <;> simp
        calc ‖(NormedSpace.exp (M₀ + δM) - NormedSpace.exp M₀).mulVec blochInitialState‖
            ≤ ‖NormedSpace.exp (M₀ + δM) - NormedSpace.exp M₀‖ * ‖blochInitialState‖ :=
              Matrix.linfty_opNorm_mulVec _ _
          _ ≤ (‖δM‖ * Real.exp (2 * ‖M₀‖ + ‖δM‖)) * 1 :=
              mul_le_mul (norm_exp_add_sub_le M₀ δM) hinit_norm (norm_nonneg _) (by positivity)
          _ ≤ (T * 1048576) * 1 := by gcongr
          _ = 1048576 / 100000000 := by norm_num [T]
      have hsum3 : ∀ v : Fin 3 → ℝ, |v 0| + |v 1| + |v 2| ≤ 3 * ‖v‖ := fun v ↦ by
        have h0 : |v 0| ≤ ‖v‖ := norm_le_pi_norm v 0
        have h1 : |v 1| ≤ ‖v‖ := norm_le_pi_norm v 1
        have h2 : |v 2| ≤ ‖v‖ := norm_le_pi_norm v 2
        linarith
      exact (norm_toLp_fin3_le_sum_abs _).trans ((hsum3 _).trans (by linarith))
    have hmain :
        ‖WithLp.toLp 2 ((NormedSpace.exp M₀).mulVec blochInitialState - X_T)‖ ≤ 3 / 5 := by
      dsimp [M₀]
      rw [exp_smul_blochControl_zero_mulVec]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hβ1 : |β - 1| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      rcases hX_T with rfl | rfl
      · have hθA : θ₀ = Real.pi / 2 := by simp [θ₀]
        rw [hθA]
        have hdiff : |β * (Real.pi / 2) - Real.pi / 2| ≤ 1 / 5 := by
          have : β * (Real.pi / 2) - Real.pi / 2 = (β - 1) * (Real.pi / 2) := by ring
          rw [this, abs_mul, abs_of_pos (div_pos Real.pi_pos two_pos)]
          calc |β - 1| * (Real.pi / 2) ≤ (1 / 10) * (4 / 2) := by gcongr
            _ = 1 / 5 := by norm_num
        have hsin : |Real.sin (β * (Real.pi / 2)) - 1| ≤ 1 / 5 := by
          simpa [Real.sin_pi_div_two] using
            (Real.abs_sin_sub_sin_le (β * (Real.pi / 2)) (Real.pi / 2)).trans hdiff
        have hcos : |Real.cos (β * (Real.pi / 2))| ≤ 1 / 5 := by
          simpa [Real.cos_pi_div_two] using
            (Real.abs_cos_sub_cos_le (β * (Real.pi / 2)) (Real.pi / 2)).trans hdiff
        have hb := norm_toLp_fin3_le_sum_abs (![Real.sin (β * (Real.pi / 2)), 0,
          Real.cos (β * (Real.pi / 2))] - blochTargetStateA)
        have hsum_eq :
            |(![Real.sin (β * (Real.pi / 2)), 0,
                Real.cos (β * (Real.pi / 2))] - blochTargetStateA) 0| +
              |(![Real.sin (β * (Real.pi / 2)), 0,
                Real.cos (β * (Real.pi / 2))] - blochTargetStateA) 1| +
              |(![Real.sin (β * (Real.pi / 2)), 0,
                Real.cos (β * (Real.pi / 2))] - blochTargetStateA) 2| =
              |Real.sin (β * (Real.pi / 2)) - 1| + |Real.cos (β * (Real.pi / 2))| := by
          simp [blochTargetStateA_apply]
        rw [hsum_eq] at hb
        exact hb.trans (by linarith)
      · have hne : blochTargetStateB ≠ blochTargetStateA := fun h ↦ by
          have h0 := congrFun h 0; simp at h0
        have hθB : θ₀ = Real.pi := by simp [θ₀, hne]
        rw [hθB]
        have hdiff : |β * Real.pi - Real.pi| ≤ 2 / 5 := by
          have : β * Real.pi - Real.pi = (β - 1) * Real.pi := by ring
          rw [this, abs_mul, abs_of_pos Real.pi_pos]
          calc |β - 1| * Real.pi ≤ (1 / 10) * 4 := by gcongr
            _ = 2 / 5 := by norm_num
        have hsin : |Real.sin (β * Real.pi)| ≤ 2 / 5 := by
          simpa [Real.sin_pi] using (Real.abs_sin_sub_sin_le (β * Real.pi) Real.pi).trans hdiff
        have hcos : |Real.cos (β * Real.pi) + 1| ≤ 2 / 5 := by
          simpa [Real.cos_pi, sub_neg_eq_add] using
            (Real.abs_cos_sub_cos_le (β * Real.pi) Real.pi).trans hdiff
        have hsq : ‖WithLp.toLp 2 (![Real.sin (β * Real.pi), 0,
              Real.cos (β * Real.pi)] - blochTargetStateB)‖ ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.sub_apply,
            Matrix.cons_val_zero, blochTargetStateB_apply, Fin.reduceEq, ↓reduceIte, sub_zero,
            Real.norm_eq_abs, sq_abs, Matrix.cons_val_one, sub_self, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Matrix.cons_val,
            sub_neg_eq_add]
          have hsin_sq : Real.sin (β * Real.pi) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
            nlinarith [sq_abs (Real.sin (β * Real.pi)), abs_nonneg (Real.sin (β * Real.pi))]
          have hcos_sq : (Real.cos (β * Real.pi) + 1) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
            nlinarith [sq_abs (Real.cos (β * Real.pi) + 1),
              abs_nonneg (Real.cos (β * Real.pi) + 1)]
          nlinarith
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
    dsimp [ε]
    exact hnorm_split.trans (by linarith)
  · intro _ _ k
    dsimp [U]
    split_ifs
    · exact ⟨hc_nonneg, le_rfl⟩
    · exact ⟨le_rfl, hc_nonneg⟩
  · intro t _ k
    refine ⟨?_, by norm_num, by norm_num⟩
    simpa [U] using hasDerivWithinAt_const t (Icc 0 T) (if k = 0 then c else 0)

end BlochWitnessHelpers

end NMRBloch

/-! ### Matter-Wave Splitting Raman–Nath BEC Ensemble System -/

section RamanNathBEC

/-- Diagonal photon-recoil drift matrix `𝒜₀ = ω_r · diag(0, 4, …, (2 N')²)` of size
`(N' + 1) × (N' + 1)` for the truncated Raman–Nath Bose–Einstein condensate diffraction system. -/
def becFreeDiag (N' : ℕ) (ω_r : ℝ) : Matrix (Fin (N' + 1)) (Fin (N' + 1)) ℝ :=
  Matrix.diagonal fun j : Fin (N' + 1) ↦ ω_r * ((2 * (j : ℝ)) ^ 2)

/-- Unfolded diagonal definition of `becFreeDiag`. -/
theorem becFreeDiag_def (N' : ℕ) (ω_r : ℝ) :
    becFreeDiag N' ω_r = Matrix.diagonal fun j : Fin (N' + 1) ↦ ω_r * ((2 * (j : ℝ)) ^ 2) := by
  rfl

/-- Entrywise evaluation of `becFreeDiag`. -/
@[simp, grind =]
theorem becFreeDiag_apply (N' : ℕ) (ω_r : ℝ) (j k : Fin (N' + 1)) :
    becFreeDiag N' ω_r j k = if j = k then ω_r * ((2 * (j : ℝ)) ^ 2) else 0 := by
  simp [becFreeDiag_def, Matrix.diagonal_apply]

/-- The diagonal recoil matrix `becFreeDiag N' ω_r` is symmetric. -/
theorem becFreeDiag_symmetric (N' : ℕ) (ω_r : ℝ) :
    (becFreeDiag N' ω_r)ᵀ = becFreeDiag N' ω_r := by
  simp [becFreeDiag_def]

/-- Symmetric tridiagonal optical-lattice coupling matrix `ℬ₀` of size `(N' + 1) × (N' + 1)`
with `(0, 1)` and `(1, 0)` entries `√2 / 2` and `(j, j + 1)`, `(j + 1, j)` entries `1 / 2` for
`1 ≤ j`. -/
noncomputable def becCouplingTridiag (N' : ℕ) : Matrix (Fin (N' + 1)) (Fin (N' + 1)) ℝ :=
  Matrix.of fun j k : Fin (N' + 1) ↦
    if ((j : ℕ) = 0 ∧ (k : ℕ) = 1) ∨ ((j : ℕ) = 1 ∧ (k : ℕ) = 0) then Real.sqrt 2 / 2
    else if (1 ≤ (j : ℕ) ∧ (k : ℕ) = (j : ℕ) + 1) ∨ (1 ≤ (k : ℕ) ∧ (j : ℕ) = (k : ℕ) + 1) then
      1 / 2
    else 0

/-- Unfolded matrix definition of `becCouplingTridiag`. -/
theorem becCouplingTridiag_def (N' : ℕ) :
    becCouplingTridiag N' = Matrix.of fun j k : Fin (N' + 1) ↦
      if ((j : ℕ) = 0 ∧ (k : ℕ) = 1) ∨ ((j : ℕ) = 1 ∧ (k : ℕ) = 0) then Real.sqrt 2 / 2
      else if (1 ≤ (j : ℕ) ∧ (k : ℕ) = (j : ℕ) + 1) ∨ (1 ≤ (k : ℕ) ∧ (j : ℕ) = (k : ℕ) + 1) then
        1 / 2
      else 0 := by
  rfl

/-- Entrywise evaluation of `becCouplingTridiag`. -/
@[simp, grind =]
theorem becCouplingTridiag_apply (N' : ℕ) (j k : Fin (N' + 1)) :
    becCouplingTridiag N' j k =
      if ((j : ℕ) = 0 ∧ (k : ℕ) = 1) ∨ ((j : ℕ) = 1 ∧ (k : ℕ) = 0) then Real.sqrt 2 / 2
      else if (1 ≤ (j : ℕ) ∧ (k : ℕ) = (j : ℕ) + 1) ∨ (1 ≤ (k : ℕ) ∧ (j : ℕ) = (k : ℕ) + 1) then
        1 / 2
      else 0 := by
  rfl

/-- The tridiagonal optical-lattice coupling matrix `becCouplingTridiag N'` is symmetric. -/
theorem becCouplingTridiag_symmetric (N' : ℕ) :
    (becCouplingTridiag N')ᵀ = becCouplingTridiag N' := by
  ext j k
  simp only [Matrix.transpose_apply, becCouplingTridiag_apply]
  by_cases h1 : ((k : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((k : ℕ) = 1 ∧ (j : ℕ) = 0)
  · have h1' : ((j : ℕ) = 0 ∧ (k : ℕ) = 1) ∨ ((j : ℕ) = 1 ∧ (k : ℕ) = 0) := by omega
    simp only [h1, h1', ↓reduceIte]
  · have h1' : ¬(((j : ℕ) = 0 ∧ (k : ℕ) = 1) ∨ ((j : ℕ) = 1 ∧ (k : ℕ) = 0)) := by omega
    simp only [h1, h1', ↓reduceIte]
    by_cases h2 : (1 ≤ (k : ℕ) ∧ (j : ℕ) = (k : ℕ) + 1) ∨ (1 ≤ (j : ℕ) ∧ (k : ℕ) = (j : ℕ) + 1)
    · have h2' : (1 ≤ (j : ℕ) ∧ (k : ℕ) = (j : ℕ) + 1) ∨ (1 ≤ (k : ℕ) ∧ (j : ℕ) = (k : ℕ) + 1) :=
        by omega
      simp only [h2, h2', ↓reduceIte]
    · have h2' :
          ¬((1 ≤ (j : ℕ) ∧ (k : ℕ) = (j : ℕ) + 1) ∨ (1 ≤ (k : ℕ) ∧ (j : ℕ) = (k : ℕ) + 1)) :=
        by omega
      simp only [h2, h2', ↓reduceIte]

/-- Real-imaginary block embedding `z ↦ [Re(z)', Im(z)']'` mapping a complex state vector in
`ℂ^(N' + 1)` to a real state vector in `ℝ^((N' + 1) + (N' + 1))`. -/
def becEmbedComplex (N' : ℕ) (z : Fin (N' + 1) → ℂ) : Fin ((N' + 1) + (N' + 1)) → ℝ :=
  Fin.addCases (fun j ↦ (z j).re) (fun j ↦ (z j).im)

/-- Unfolded block definition of `becEmbedComplex`. -/
theorem becEmbedComplex_def (N' : ℕ) (z : Fin (N' + 1) → ℂ) :
    becEmbedComplex N' z = Fin.addCases (fun j ↦ (z j).re) (fun j ↦ (z j).im) := by
  rfl

/-- Real-part block evaluation of `becEmbedComplex`. -/
@[simp, grind =]
theorem becEmbedComplex_castAdd (N' : ℕ) (z : Fin (N' + 1) → ℂ) (j : Fin (N' + 1)) :
    becEmbedComplex N' z (Fin.castAdd (N' + 1) j) = (z j).re := by
  rw [becEmbedComplex_def]
  exact Fin.addCases_left j

/-- Imaginary-part block evaluation of `becEmbedComplex`. -/
@[simp, grind =]
theorem becEmbedComplex_natAdd (N' : ℕ) (z : Fin (N' + 1) → ℂ) (j : Fin (N' + 1)) :
    becEmbedComplex N' z (j.addNat (N' + 1)) = (z j).im := by
  rw [becEmbedComplex_def, ← Fin.natAdd_eq_addNat]
  exact Fin.addCases_right j

private noncomputable def becEmbedComplexCLE (N' : ℕ) :
    (Fin (N' + 1) → ℂ) ≃L[ℝ] (Fin ((N' + 1) + (N' + 1)) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := becEmbedComplex N'
      invFun x j := ⟨x (Fin.castAdd (N' + 1) j), x (j.addNat (N' + 1))⟩
      map_add' z w := by
        ext r; refine Fin.addCases ?_ ?_ r <;> intro j
        · simp only [becEmbedComplex_castAdd, Pi.add_apply, Complex.add_re]
        · simp only [Fin.natAdd_eq_addNat, becEmbedComplex_natAdd, Pi.add_apply, Complex.add_im]
      map_smul' c z := by
        ext r; refine Fin.addCases ?_ ?_ r <;> intro j
        · simp only [becEmbedComplex_castAdd, Pi.smul_apply, Complex.smul_re, RingHom.id_apply,
            smul_eq_mul]
        · simp only [Fin.natAdd_eq_addNat, becEmbedComplex_natAdd, Pi.smul_apply, Complex.smul_im,
            RingHom.id_apply, smul_eq_mul]
      left_inv z := funext fun j ↦
        Complex.ext (becEmbedComplex_castAdd N' z j) (becEmbedComplex_natAdd N' z j)
      right_inv x := by
        ext r; refine Fin.addCases ?_ ?_ r <;> intro j
        · exact becEmbedComplex_castAdd N' _ j
        · rw [Fin.natAdd_eq_addNat]; exact becEmbedComplex_natAdd N' _ j }

private def blockSkewMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  Matrix.of fun r c ↦
    Fin.addCases (fun j ↦ Fin.addCases (fun _ ↦ 0) (fun k ↦ M j k) c)
      (fun j ↦ Fin.addCases (fun k ↦ -M j k) (fun _ ↦ 0) c) r

private theorem blockSkewMat_skewSymmetric {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : Mᵀ = M) : (blockSkewMat M)ᵀ = -blockSkewMat M := by
  have hM' : ∀ j k : Fin m, M k j = M j k := fun j k ↦ congrFun (congrFun hM j) k
  ext r c
  simp only [Matrix.transpose_apply, Matrix.neg_apply, blockSkewMat, Matrix.of_apply]
  refine Fin.addCases ?_ ?_ r <;> refine Fin.addCases ?_ ?_ c <;> intro k j
  · simp only [Fin.addCases_left, neg_zero]
  · simp only [Fin.addCases_left, Fin.addCases_right, hM']
  · simp only [Fin.addCases_left, Fin.addCases_right, hM', neg_neg]
  · simp only [Fin.addCases_right, neg_zero]

/-- Real-valued `2(N' + 1) × 2(N' + 1)` block drift matrix `[[0, 𝒜₀], [-𝒜₀, 0]]` of the
truncated Raman–Nath BEC ensemble system. -/
def becRealDrift (N' : ℕ) (ω_r : ℝ) :
    Matrix (Fin ((N' + 1) + (N' + 1))) (Fin ((N' + 1) + (N' + 1))) ℝ :=
  blockSkewMat (becFreeDiag N' ω_r)

/-- Unfolded block definition of `becRealDrift`. -/
theorem becRealDrift_def (N' : ℕ) (ω_r : ℝ) :
    becRealDrift N' ω_r = Matrix.of fun r c ↦
      Fin.addCases (fun j ↦ Fin.addCases (fun _ ↦ 0) (fun k ↦ becFreeDiag N' ω_r j k) c)
        (fun j ↦ Fin.addCases (fun k ↦ -becFreeDiag N' ω_r j k) (fun _ ↦ 0) c) r := by
  rfl

/-- Top-left block evaluation of `becRealDrift`. -/
@[simp, grind =]
theorem becRealDrift_castAdd_castAdd (N' : ℕ) (ω_r : ℝ) (j k : Fin (N' + 1)) :
    becRealDrift N' ω_r (Fin.castAdd (N' + 1) j) (Fin.castAdd (N' + 1) k) = 0 := by
  rw [becRealDrift_def, Matrix.of_apply, Fin.addCases_left, Fin.addCases_left]

/-- Top-right block evaluation of `becRealDrift`. -/
@[simp, grind =]
theorem becRealDrift_castAdd_natAdd (N' : ℕ) (ω_r : ℝ) (j k : Fin (N' + 1)) :
    becRealDrift N' ω_r (Fin.castAdd (N' + 1) j) (k.addNat (N' + 1)) =
      becFreeDiag N' ω_r j k := by
  simp only [becRealDrift_def, Matrix.of_apply, ← Fin.natAdd_eq_addNat, Fin.addCases_left,
    Fin.addCases_right]

/-- Bottom-left block evaluation of `becRealDrift`. -/
@[simp, grind =]
theorem becRealDrift_natAdd_castAdd (N' : ℕ) (ω_r : ℝ) (j k : Fin (N' + 1)) :
    becRealDrift N' ω_r (j.addNat (N' + 1)) (Fin.castAdd (N' + 1) k) =
      -becFreeDiag N' ω_r j k := by
  simp only [becRealDrift_def, Matrix.of_apply, ← Fin.natAdd_eq_addNat, Fin.addCases_right,
    Fin.addCases_left]

/-- Bottom-right block evaluation of `becRealDrift`. -/
@[simp, grind =]
theorem becRealDrift_natAdd_natAdd (N' : ℕ) (ω_r : ℝ) (j k : Fin (N' + 1)) :
    becRealDrift N' ω_r (j.addNat (N' + 1)) (k.addNat (N' + 1)) = 0 := by
  simp only [becRealDrift_def, Matrix.of_apply, ← Fin.natAdd_eq_addNat, Fin.addCases_right]

/-- Single-channel real-valued `2(N' + 1) × 2(N' + 1)` block control matrix `[[0, ℬ₀], [-ℬ₀, 0]]`
of the truncated Raman–Nath BEC ensemble system. -/
noncomputable def becRealControl (N' : ℕ) :
    Fin 1 → Matrix (Fin ((N' + 1) + (N' + 1))) (Fin ((N' + 1) + (N' + 1))) ℝ :=
  fun _ ↦ blockSkewMat (becCouplingTridiag N')

/-- Unfolded block definition of `becRealControl`. -/
theorem becRealControl_def (N' : ℕ) :
    becRealControl N' = fun _ : Fin 1 ↦ Matrix.of fun r c ↦
      Fin.addCases (fun j ↦ Fin.addCases (fun _ ↦ 0) (fun k ↦ becCouplingTridiag N' j k) c)
        (fun j ↦ Fin.addCases (fun k ↦ -becCouplingTridiag N' j k) (fun _ ↦ 0) c) r := by
  rfl

/-- Top-left block evaluation of `becRealControl`. -/
@[simp, grind =]
theorem becRealControl_castAdd_castAdd (N' : ℕ) (i : Fin 1) (j k : Fin (N' + 1)) :
    becRealControl N' i (Fin.castAdd (N' + 1) j) (Fin.castAdd (N' + 1) k) = 0 := by
  rw [becRealControl_def]; dsimp only
  rw [Matrix.of_apply, Fin.addCases_left, Fin.addCases_left]

/-- Top-right block evaluation of `becRealControl`. -/
@[simp, grind =]
theorem becRealControl_castAdd_natAdd (N' : ℕ) (i : Fin 1) (j k : Fin (N' + 1)) :
    becRealControl N' i (Fin.castAdd (N' + 1) j) (k.addNat (N' + 1)) =
      becCouplingTridiag N' j k := by
  simp only [becRealControl_def, Matrix.of_apply, ← Fin.natAdd_eq_addNat, Fin.addCases_left,
    Fin.addCases_right]

/-- Bottom-left block evaluation of `becRealControl`. -/
@[simp, grind =]
theorem becRealControl_natAdd_castAdd (N' : ℕ) (i : Fin 1) (j k : Fin (N' + 1)) :
    becRealControl N' i (j.addNat (N' + 1)) (Fin.castAdd (N' + 1) k) =
      -becCouplingTridiag N' j k := by
  simp only [becRealControl_def, Matrix.of_apply, ← Fin.natAdd_eq_addNat, Fin.addCases_right,
    Fin.addCases_left]

/-- Bottom-right block evaluation of `becRealControl`. -/
@[simp, grind =]
theorem becRealControl_natAdd_natAdd (N' : ℕ) (i : Fin 1) (j k : Fin (N' + 1)) :
    becRealControl N' i (j.addNat (N' + 1)) (k.addNat (N' + 1)) = 0 := by
  simp only [becRealControl_def, Matrix.of_apply, ← Fin.natAdd_eq_addNat, Fin.addCases_right]

/-- The real block drift matrix `becRealDrift N' ω_r` is skew-symmetric. -/
theorem becRealDrift_skewSymmetric (N' : ℕ) (ω_r : ℝ) :
    (becRealDrift N' ω_r)ᵀ = -(becRealDrift N' ω_r) :=
  blockSkewMat_skewSymmetric (becFreeDiag_symmetric N' ω_r)

/-- The real block control matrix `becRealControl N' i` is skew-symmetric. -/
theorem becRealControl_skewSymmetric (N' : ℕ) (i : Fin 1) :
    (becRealControl N' i)ᵀ = -(becRealControl N' i) :=
  blockSkewMat_skewSymmetric (becCouplingTridiag_symmetric N')

/-- Initial zero-momentum condensate state `X₀ = [1, 0, …, 0]'` in `ℝ^(2(N' + 1))`. -/
def becInitialState (N' : ℕ) : Fin ((N' + 1) + (N' + 1)) → ℝ :=
  fun r ↦ if r = 0 then 1 else 0

/-- Unfolded definition of `becInitialState`. -/
theorem becInitialState_def (N' : ℕ) :
    becInitialState N' = fun r : Fin ((N' + 1) + (N' + 1)) ↦ if r = 0 then 1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `becInitialState`. -/
@[simp, grind =]
theorem becInitialState_apply (N' : ℕ) (r : Fin ((N' + 1) + (N' + 1))) :
    becInitialState N' r = if r = 0 then 1 else 0 := by
  rfl

/-- Target diffraction state `X_T = e_{n'}` in `ℝ^(2(N' + 1))` representing the split momentum state
`|± 2 n' ħ k⟩`, whose sole nonzero entry is `1` at `Fin.castAdd (N' + 1) n'`. -/
def becTargetState (N' : ℕ) (n' : Fin (N' + 1)) : Fin ((N' + 1) + (N' + 1)) → ℝ :=
  fun r ↦ if r = Fin.castAdd (N' + 1) n' then 1 else 0

/-- Unfolded definition of `becTargetState`. -/
theorem becTargetState_def (N' : ℕ) (n' : Fin (N' + 1)) :
    becTargetState N' n' =
      fun r : Fin ((N' + 1) + (N' + 1)) ↦ if r = Fin.castAdd (N' + 1) n' then 1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `becTargetState`. -/
@[simp, grind =]
theorem becTargetState_apply (N' : ℕ) (n' : Fin (N' + 1)) (r : Fin ((N' + 1) + (N' + 1))) :
    becTargetState N' n' r = if r = Fin.castAdd (N' + 1) n' then 1 else 0 := by
  rfl

private theorem norm_toLp_indicator_eq_one {m : ℕ} (r₀ : Fin m) :
    ‖WithLp.toLp 2 (fun r : Fin m ↦ if r = r₀ then (1 : ℝ) else 0)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (fun r : Fin m ↦ if r = r₀ then (1 : ℝ) else 0)‖ ^ 2 = 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

/-- The initial BEC condensate state `becInitialState N'` has unit Euclidean `L²` norm. -/
theorem norm_toLp_becInitialState (N' : ℕ) : ‖WithLp.toLp 2 (becInitialState N')‖ = 1 :=
  norm_toLp_indicator_eq_one 0

/-- Every target diffraction state `becTargetState N' n'` has unit Euclidean `L²` norm. -/
theorem norm_toLp_becTargetState (N' : ℕ) (n' : Fin (N' + 1)) :
    ‖WithLp.toLp 2 (becTargetState N' n')‖ = 1 :=
  norm_toLp_indicator_eq_one (Fin.castAdd (N' + 1) n')

/-- For `1 ≤ N'` and `ω_r ≠ 0`, the real block drift and control matrices of the Raman–Nath BEC
system do not commute: `[becRealDrift N' ω_r, becRealControl N' 0] ≠ 0`. -/
theorem becRealDrift_mul_sub_becRealControl_ne {N' : ℕ} (hN' : 1 ≤ N') {ω_r : ℝ} (hω : ω_r ≠ 0) :
    becRealDrift N' ω_r * becRealControl N' 0 -
      becRealControl N' 0 * becRealDrift N' ω_r ≠ 0 := by
  intro h
  let j₀ : Fin (N' + 1) := ⟨0, by omega⟩
  let j₁ : Fin (N' + 1) := ⟨1, by omega⟩
  have h01 := congrFun (congrFun h (Fin.castAdd (N' + 1) j₀)) (Fin.castAdd (N' + 1) j₁)
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply] at h01
  rw [Fin.sum_univ_add (a := N' + 1) (b := N' + 1),
    Fin.sum_univ_add (a := N' + 1) (b := N' + 1)] at h01
  simp only [Fin.natAdd_eq_addNat, becRealDrift_castAdd_castAdd, becRealDrift_castAdd_natAdd,
    becRealDrift_natAdd_castAdd, becRealControl_castAdd_castAdd, becRealControl_castAdd_natAdd,
    becRealControl_natAdd_castAdd, mul_zero, Finset.sum_const_zero, zero_add] at h01
  have hsum1 : ∑ k : Fin (N' + 1), becFreeDiag N' ω_r j₀ k * (-becCouplingTridiag N' k j₁) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : j₀ = k
    · subst hk; simp [j₀]
    · simp [hk]
  have hsum2 : ∑ k : Fin (N' + 1), becCouplingTridiag N' j₀ k * (-becFreeDiag N' ω_r k j₁) =
      -(2 * Real.sqrt 2 * ω_r) := by
    rw [Finset.sum_eq_single j₁]
    · simp only [becCouplingTridiag_apply, becFreeDiag_apply, j₀, j₁]; norm_num; ring
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ j₁) hmem
  rw [hsum1, hsum2] at h01
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsqrt) hω (by linarith)

/-- The initial zero-momentum condensate state `becInitialState N'` is a zero-input equilibrium
of the Raman–Nath BEC drift dynamics. -/
theorem becRealDrift_mulVec_becInitialState (N' : ℕ) (ω_r : ℝ) :
    (becRealDrift N' ω_r).mulVec (becInitialState N') = 0 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, becInitialState_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
  have h0 : (0 : Fin ((N' + 1) + (N' + 1))) = Fin.castAdd (N' + 1) 0 := rfl
  rw [h0]
  refine Fin.addCases ?_ ?_ r <;> intro j
  · exact becRealDrift_castAdd_castAdd N' ω_r j 0
  · rw [Fin.natAdd_eq_addNat, becRealDrift_natAdd_castAdd, becFreeDiag_apply]
    split_ifs with hj
    · subst hj; simp
    · simp

/-- Instantaneous complex generator `-I • (α • 𝒜₀ + (U t 0 * β) • ℬ₀)` of the Raman–Nath
Schrödinger diffraction system over `ℂ`. -/
noncomputable def becComplexGen (N' : ℕ) (ω_r : ℝ) (U : ℝ → Fin 1 → ℝ) (α β t : ℝ) :
    Matrix (Fin (N' + 1)) (Fin (N' + 1)) ℂ :=
  (-Complex.I) •
    ((α : ℂ) • (becFreeDiag N' ω_r).map Complex.ofReal +
      ((U t 0 * β : ℝ) : ℂ) • (becCouplingTridiag N').map Complex.ofReal)

/-- Unfolded matrix definition of `becComplexGen`. -/
theorem becComplexGen_def (N' : ℕ) (ω_r : ℝ) (U : ℝ → Fin 1 → ℝ) (α β t : ℝ) :
    becComplexGen N' ω_r U α β t =
      (-Complex.I) •
        ((α : ℂ) • (becFreeDiag N' ω_r).map Complex.ofReal +
          ((U t 0 * β : ℝ) : ℂ) • (becCouplingTridiag N').map Complex.ofReal) := by
  rfl

/-- Real-imaginary embedding compatibility between the complex Raman–Nath generator
`becComplexGen` and the real block bilinear ensemble generator `bilinearEnsembleGen`. -/
theorem becEmbedComplex_becComplexGen_mulVec (N' : ℕ) (ω_r : ℝ) (U : ℝ → Fin 1 → ℝ)
    (α β t : ℝ) (z : Fin (N' + 1) → ℂ) :
    becEmbedComplex N' ((becComplexGen N' ω_r U α β t).mulVec z) =
      (OptimalControl.bilinearEnsembleGen (becRealDrift N' ω_r) (becRealControl N')
        U α β t).mulVec (becEmbedComplex N' z) := by
  ext r
  refine Fin.addCases ?_ ?_ r <;> intro j
  · rw [becEmbedComplex_castAdd]
    simp only [becComplexGen_def, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
      Matrix.map_apply, smul_eq_mul, neg_mul]
    rw [Fin.sum_univ_add (a := N' + 1) (b := N' + 1), Complex.re_sum]
    simp only [Fin.natAdd_eq_addNat, OptimalControl.bilinearEnsembleGen_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, becRealDrift_castAdd_castAdd,
      becRealControl_castAdd_castAdd, becRealDrift_castAdd_natAdd, becRealControl_castAdd_natAdd,
      becEmbedComplex_natAdd, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.neg_re, Complex.mul_re,
      Complex.I_mul_im, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [Fin.natAdd_eq_addNat, becEmbedComplex_natAdd]
    simp only [becComplexGen_def, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
      Matrix.map_apply, smul_eq_mul, neg_mul]
    rw [Fin.sum_univ_add (a := N' + 1) (b := N' + 1), Complex.im_sum]
    simp only [Fin.natAdd_eq_addNat, OptimalControl.bilinearEnsembleGen_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, becRealDrift_natAdd_castAdd,
      becRealControl_natAdd_castAdd, becRealDrift_natAdd_natAdd, becRealControl_natAdd_natAdd,
      becEmbedComplex_castAdd, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.neg_im, Complex.mul_im,
      Complex.I_mul_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Exact complex-to-real ODE equivalence for the Raman–Nath BEC ensemble system: a complex
ensemble state `𝒳 : ℝ → ℝ → ℝ → Fin (N' + 1) → ℂ` solves the Schrödinger diffraction ODE if and
only if its real-imaginary embedding satisfies `OptimalControl.IsBilinearEnsembleTrajectory` for
`becRealDrift` and `becRealControl`. -/
theorem isBilinearEnsembleTrajectory_bec_iff (N' : ℕ) (ω_r : ℝ) (U : ℝ → Fin 1 → ℝ)
    (α_min α_max β_min β_max T : ℝ) (𝒳 : ℝ → ℝ → ℝ → Fin (N' + 1) → ℂ) :
    (∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ 𝒳 s α β)
        ((becComplexGen N' ω_r U α β t).mulVec (𝒳 t α β)) (Icc 0 T) t) ↔
      OptimalControl.IsBilinearEnsembleTrajectory (becRealDrift N' ω_r) (becRealControl N')
        U α_min α_max β_min β_max T (fun t α β ↦ becEmbedComplex N' (𝒳 t α β)) := by
  rw [OptimalControl.isBilinearEnsembleTrajectory_iff]
  let e := becEmbedComplexCLE N'
  have he : ∀ z : Fin (N' + 1) → ℂ, (e : (Fin (N' + 1) → ℂ) →L[ℝ] _) z = becEmbedComplex N' z :=
    fun _ ↦ rfl
  constructor
  · intro h𝒳 α hα β hβ t ht
    have hd := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (h𝒳 α hα β hβ t ht)
    simpa only [Function.comp_def, he, becEmbedComplex_becComplexGen_mulVec] using hd
  · intro hX α hα β hβ t ht
    have hd := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hX α hα β hβ t ht)
    have hinv : ∀ z : Fin (N' + 1) → ℂ,
        (e.symm : (Fin ((N' + 1) + (N' + 1)) → ℝ) →L[ℝ] _) (becEmbedComplex N' z) = z :=
      fun z ↦ e.symm_apply_apply z
    simpa only [Function.comp_def, ← becEmbedComplex_becComplexGen_mulVec, hinv] using hd

/-- Probability / Euclidean norm conservation: every real-embedded Raman–Nath BEC ensemble
trajectory starting at `becInitialState N'` satisfies `‖WithLp.toLp 2 (X t α β)‖ = 1` across
`[0.95, 1.05] × [0.9, 1.1]` and `[0, T]`. -/
theorem norm_toLp_becTrajectory_eq_one {N' : ℕ} {ω_r : ℝ} {U : ℝ → Fin 1 → ℝ} {T : ℝ} (hT : 0 < T)
    {X : ℝ → ℝ → ℝ → Fin ((N' + 1) + (N' + 1)) → ℝ}
    (hX : OptimalControl.IsBilinearEnsembleTrajectory (becRealDrift N' ω_r) (becRealControl N')
      U (19 / 20) (21 / 20) (9 / 10) (11 / 10) T X)
    (hX₀ : OptimalControl.HasUniformInitialState (19 / 20) (21 / 20) (9 / 10) (11 / 10)
      (becInitialState N') X)
    {α β t : ℝ} (hα : α ∈ Icc (19 / 20 : ℝ) (21 / 20)) (hβ : β ∈ Icc (9 / 10 : ℝ) (11 / 10))
    (ht : t ∈ Icc 0 T) : ‖WithLp.toLp 2 (X t α β)‖ = 1 := by
  have hinit : X 0 α β = becInitialState N' :=
    (OptimalControl.hasUniformInitialState_iff _ _ _ _ _ _).1 hX₀ α hα β hβ
  rw [OptimalControl.norm_toLp_bilinearEnsemble_eq_init hT (becRealDrift_skewSymmetric N' ω_r)
    (becRealControl_skewSymmetric N') hX hα hβ ht, hinit, norm_toLp_becInitialState]

/-- Total quantum probability conservation `∑ j, Complex.normSq (𝒳 t α β j) = 1` for any
normalized complex Raman–Nath BEC ensemble trajectory starting at the zero-momentum state. -/
theorem sum_normSq_becComplexTrajectory_eq_one {N' : ℕ} {ω_r : ℝ} {U : ℝ → Fin 1 → ℝ}
    {T : ℝ} (hT : 0 < T) {𝒳 : ℝ → ℝ → ℝ → Fin (N' + 1) → ℂ}
    (h𝒳 : ∀ α ∈ Icc (19 / 20 : ℝ) (21 / 20), ∀ β ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ 𝒳 s α β)
        ((becComplexGen N' ω_r U α β t).mulVec (𝒳 t α β)) (Icc 0 T) t)
    (h𝒳₀ : ∀ α ∈ Icc (19 / 20 : ℝ) (21 / 20), ∀ β ∈ Icc (9 / 10 : ℝ) (11 / 10),
      𝒳 0 α β = fun j ↦ if j = 0 then 1 else 0)
    {α β t : ℝ} (hα : α ∈ Icc (19 / 20 : ℝ) (21 / 20)) (hβ : β ∈ Icc (9 / 10 : ℝ) (11 / 10))
    (ht : t ∈ Icc 0 T) :
    ∑ j : Fin (N' + 1), Complex.normSq (𝒳 t α β j) = 1 := by
  have hX := (isBilinearEnsembleTrajectory_bec_iff N' ω_r U (19 / 20) (21 / 20) (9 / 10) (11 / 10)
    T 𝒳).1 h𝒳
  have hX₀ : OptimalControl.HasUniformInitialState (19 / 20) (21 / 20) (9 / 10) (11 / 10)
      (becInitialState N') (fun s a b ↦ becEmbedComplex N' (𝒳 s a b)) := by
    rw [OptimalControl.hasUniformInitialState_iff]
    intro a ha b hb
    ext r
    rw [h𝒳₀ a ha b hb]
    simp only [becInitialState_apply]
    have h0 : (0 : Fin ((N' + 1) + (N' + 1))) = Fin.castAdd (N' + 1) 0 := rfl
    rw [h0]
    refine Fin.addCases ?_ ?_ r <;> intro j
    · simp only [becEmbedComplex_castAdd, Fin.castAdd_inj]; split_ifs <;> simp
    · rw [Fin.natAdd_eq_addNat, becEmbedComplex_natAdd]
      have hne : j.addNat (N' + 1) ≠ Fin.castAdd (N' + 1) 0 := by
        intro h_eq; have hv := congrArg Fin.val h_eq; simp at hv
      rw [ite_eq_right_iff.mpr fun h_eq ↦ False.elim (hne h_eq)]
      split_ifs <;> simp
  have hnorm := norm_toLp_becTrajectory_eq_one hT hX hX₀ hα hβ ht
  have hsq : ‖WithLp.toLp 2 (becEmbedComplex N' (𝒳 t α β))‖ ^ 2 = 1 := by rw [hnorm, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add (a := N' + 1) (b := N' + 1)] at hsq
  simp only [Fin.natAdd_eq_addNat, becEmbedComplex_castAdd, becEmbedComplex_natAdd,
    Real.norm_eq_abs, sq_abs] at hsq
  rw [← Finset.sum_add_distrib] at hsq
  simpa only [Complex.normSq_apply, sq] using hsq

end RamanNathBEC

end Applications

end Papers.arxiv_2403_18131
