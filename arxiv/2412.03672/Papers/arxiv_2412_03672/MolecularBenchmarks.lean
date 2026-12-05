module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2412_03672.ContinuousTDHF
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.NeuralNetworkModels
public import Papers.arxiv_2412_03672.RealRepresentation

import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

/-!
# STO-3G Molecular Benchmark Systems (H₂, HeH⁺, and LiH)

This module formalizes the STO-3G molecular benchmark configurations ($\mathrm{H}_2$,
$\mathrm{HeH}^+$, and $\mathrm{LiH}$) from Section 4 of Bhat, Bassi, and Isborn, *"Nonlinear
Optimal Control of Electron Dynamics within Hartree-Fock Theory"* (`arXiv:2412.03672`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03672.h2InitialState`, `Papers.arxiv_2412_03672.h2TargetState`,
  `Papers.arxiv_2412_03672.eq_h2InitialState_or_h2TargetState_of_diagonal_idempotent_trace_one`:
  initial and target $1$-electron reduced density matrices for $\mathrm{H}_2$ and $\mathrm{HeH}^+$
  and classification of trace-$1$ diagonal idempotent density matrices.
* `Papers.arxiv_2412_03672.h2HeHDipoleModel`,
  `Papers.arxiv_2412_03672.contDiff_h2HeHDipoleModel_control`,
  `Papers.arxiv_2412_03672.h2HeH_externalPotential_ne_zero`: $z$-axis dipole feedback control
  model with a $4 \to 4 \to 4 \to 1$ softplus-identity neural network ($45$ parameters), smoothness,
  and non-vacuity witness.
* `Papers.arxiv_2412_03672.lihInitialState`, `Papers.arxiv_2412_03672.lihTargetState`,
  `Papers.arxiv_2412_03672.lihDipoleModel`,
  `Papers.arxiv_2412_03672.contDiff_lihDipoleModel_control`,
  `Papers.arxiv_2412_03672.norm_lihDipoleModel_control_lt`,
  `Papers.arxiv_2412_03672.lih_externalPotential_ne_zero`: initial and target density matrices
  for $\mathrm{LiH}$, three-axis dipole feedback model with a $36 \to 4 \to 4 \to 4 \to 3$
  softplus-$10 \tanh$ neural network ($203$ parameters), strict amplitude bounds in $(-10, 10)$,
  and non-vacuity witness.
* `Papers.arxiv_2412_03672.h2HeHDt`, `Papers.arxiv_2412_03672.h2NumSteps`,
  `Papers.arxiv_2412_03672.hehNumSteps`, `Papers.arxiv_2412_03672.h2HeHRho`,
  `Papers.arxiv_2412_03672.lihDt`, `Papers.arxiv_2412_03672.lihNumSteps`,
  `Papers.arxiv_2412_03672.lihRho`: discretization step sizes, horizon lengths, and fidelity
  penalty weights.
-/

public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2412_03672

/-! ### STO-3G Molecular System: H₂ and HeH⁺ (N = 2, Nₑ = 2) -/

/-- Initial $1$-electron reduced density matrix $P_0 = \mathrm{diag}([0, 1])$ for $\mathrm{H}_2$
and $\mathrm{HeH}^+$ in the STO-3G canonically orthogonalized basis. -/
def h2InitialState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![0, 1]

/-- Unfolding lemma for `h2InitialState`. -/
theorem h2InitialState_def :
    h2InitialState = Matrix.diagonal ![0, 1] := by
  unfold h2InitialState
  rfl

/-- Target $1$-electron reduced density matrix $P_T = \mathrm{diag}([1, 0])$ for $\mathrm{H}_2$
and $\mathrm{HeH}^+$ in the STO-3G canonically orthogonalized basis. -/
def h2TargetState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, 0]

/-- Unfolding lemma for `h2TargetState`. -/
theorem h2TargetState_def :
    h2TargetState = Matrix.diagonal ![1, 0] := by
  unfold h2TargetState
  rfl

/-- `h2InitialState` is Hermitian. -/
theorem isHermitian_h2InitialState :
    h2InitialState.IsHermitian := by
  rw [h2InitialState_def, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- `h2TargetState` is Hermitian. -/
theorem isHermitian_h2TargetState :
    h2TargetState.IsHermitian := by
  rw [h2TargetState_def, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- `h2InitialState` is idempotent. -/
theorem h2InitialState_mul_self :
    h2InitialState * h2InitialState = h2InitialState := by
  rw [h2InitialState_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `h2TargetState` is idempotent. -/
theorem h2TargetState_mul_self :
    h2TargetState * h2TargetState = h2TargetState := by
  rw [h2TargetState_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `h2InitialState` has trace `1` (`Nₑ / 2 = 2 / 2 = 1`). -/
@[simp]
theorem trace_h2InitialState :
    h2InitialState.trace = 1 := by
  rw [h2InitialState_def, Matrix.trace_diagonal]
  simp

/-- `h2TargetState` has trace `1` (`Nₑ / 2 = 2 / 2 = 1`). -/
@[simp]
theorem trace_h2TargetState :
    h2TargetState.trace = 1 := by
  rw [h2TargetState_def, Matrix.trace_diagonal]
  simp

/-- The quantum state fidelity between `h2InitialState` and `h2TargetState` is `0`. -/
theorem fidelity_h2InitialState_h2TargetState :
    fidelity h2InitialState h2TargetState = 0 := by
  rw [fidelity_def, h2InitialState_def, h2TargetState_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp

/-- The self-fidelity of `h2TargetState` is `1`. -/
theorem fidelity_h2TargetState_self :
    fidelity h2TargetState h2TargetState = 1 := by
  rw [fidelity_self_eq isHermitian_h2TargetState h2TargetState_mul_self, trace_h2TargetState,
    Complex.one_re]

/-- Uniqueness of trace-`1` diagonal idempotents in `Matrix (Fin 2) (Fin 2) ℂ`: every trace-`1`
diagonal idempotent equals either `h2InitialState` or `h2TargetState`. -/
theorem eq_h2InitialState_or_h2TargetState_of_diagonal_idempotent_trace_one
    {d : Fin 2 → ℂ}
    (hidem : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d)
    (htr : (Matrix.diagonal d).trace = 1) :
    Matrix.diagonal d = h2InitialState ∨ Matrix.diagonal d = h2TargetState := by
  rw [Matrix.diagonal_mul_diagonal] at hidem
  rw [Matrix.trace_diagonal, Fin.sum_univ_two] at htr
  have h0 : d 0 * d 0 = d 0 := (Matrix.diagonal_eq_diagonal_iff.mp hidem) 0
  have h0_cases : d 0 = 0 ∨ d 0 = 1 := by
    have hfac : d 0 * (d 0 - 1) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with hz | h1
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h0_cases with hd0 | hd0
  · have hd1 : d 1 = 1 := by linear_combination htr - hd0
    left
    rw [h2InitialState_def]
    congr 1
    ext i
    fin_cases i <;> simp [hd0, hd1]
  · have hd1 : d 1 = 0 := by linear_combination htr - hd0
    right
    rw [h2TargetState_def]
    congr 1
    ext i
    fin_cases i <;> simp [hd0, hd1]

/-- Dipole feedback control model for $\mathrm{H}_2$ and $\mathrm{HeH}^+$ (`N = 2`, `M = 45`),
with active $z$-axis dipole `Mz` (`active := {2}`) and `4 → 4 → 4 → 1` softplus-identity
neural network feedback control. -/
def h2HeHDipoleModel (Mz : HermitianMatrix 2) : DipoleControlModel 2 45 where
  active := {2}
  dipole := ![0, 0, Mz]
  control p θ := ![0, 0, twoHiddenNetEval 4 4 4 1 p θ 0]

/-- Unfolding lemma for `h2HeHDipoleModel`. -/
theorem h2HeHDipoleModel_def (Mz : HermitianMatrix 2) :
    h2HeHDipoleModel Mz =
      { active := {2}
        dipole := ![0, 0, Mz]
        control := fun p θ ↦ ![0, 0, twoHiddenNetEval 4 4 4 1 p θ 0] } := by
  unfold h2HeHDipoleModel
  rfl

/-- Active dipole index set of `h2HeHDipoleModel Mz`. -/
@[simp, grind =]
theorem h2HeHDipoleModel_active (Mz : HermitianMatrix 2) :
    (h2HeHDipoleModel Mz).active = {2} := by
  unfold h2HeHDipoleModel
  rfl

/-- Dipole matrix family of `h2HeHDipoleModel Mz`. -/
@[simp, grind =]
theorem h2HeHDipoleModel_dipole (Mz : HermitianMatrix 2) :
    (h2HeHDipoleModel Mz).dipole = ![0, 0, Mz] := by
  unfold h2HeHDipoleModel
  rfl

/-- Feedback control function of `h2HeHDipoleModel Mz`. -/
@[simp, grind =]
theorem h2HeHDipoleModel_control (Mz : HermitianMatrix 2)
    (p : EuclideanSpace ℝ (Fin 4)) (θ : EuclideanSpace ℝ (Fin 45)) :
    (h2HeHDipoleModel Mz).control p θ = ![0, 0, twoHiddenNetEval 4 4 4 1 p θ 0] := by
  unfold h2HeHDipoleModel
  rfl

/-- The feedback control map of `h2HeHDipoleModel Mz` is jointly `C^∞` smooth in `(p, θ)`. -/
theorem contDiff_h2HeHDipoleModel_control (Mz : HermitianMatrix 2) :
    ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 45) ↦
        (h2HeHDipoleModel Mz).control q.1 q.2) := by
  simp_rw [h2HeHDipoleModel_control]
  refine contDiff_pi' fun i ↦ ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_apply ℝ _ 0).comp (contDiff_twoHiddenNetEval 4 4 4 1)

/-- The feedback control map of `h2HeHDipoleModel Mz` is differentiable in the state `p`. -/
theorem differentiableAt_h2HeHDipoleModel_control (Mz : HermitianMatrix 2)
    (p : EuclideanSpace ℝ (Fin 4)) (θ : EuclideanSpace ℝ (Fin 45)) :
    DifferentiableAt ℝ (fun q ↦ (h2HeHDipoleModel Mz).control q θ) p :=
  differentiableAt_left_of_prod (contDiff_h2HeHDipoleModel_control Mz) p θ

/-- The feedback control map of `h2HeHDipoleModel Mz` is differentiable in the parameters `θ`. -/
theorem differentiableAt_h2HeHDipoleModel_control_param (Mz : HermitianMatrix 2)
    (p : EuclideanSpace ℝ (Fin 4)) (θ : EuclideanSpace ℝ (Fin 45)) :
    DifferentiableAt ℝ (fun φ ↦ (h2HeHDipoleModel Mz).control p φ) θ :=
  differentiableAt_right_of_prod (contDiff_h2HeHDipoleModel_control Mz) p θ

/-- The external dipole potential `Q ↦ externalPotential (h2HeHDipoleModel Mz) Q θ` is
`ℝ`-differentiable at every complex matrix `P`. -/
theorem differentiableAt_externalPotential_h2HeH (Mz : HermitianMatrix 2)
    (P : Matrix (Fin 2) (Fin 2) ℂ) (θ : EuclideanSpace ℝ (Fin 45)) :
    DifferentiableAt ℝ (fun Q ↦ externalPotential (h2HeHDipoleModel Mz) Q θ) P :=
  differentiableAt_externalPotential (h2HeHDipoleModel Mz) P θ
    (differentiableAt_h2HeHDipoleModel_control Mz (unvecEuclidean P) θ)

/-- Time step `Δt = 8.268 × 10⁻³` a.u. used for $\mathrm{H}_2$ and $\mathrm{HeH}^+$. -/
def h2HeHDt : ℝ :=
  8.268e-3

/-- Unfolding lemma for `h2HeHDt`. -/
theorem h2HeHDt_def :
    h2HeHDt = 8.268e-3 := by
  unfold h2HeHDt
  rfl

/-- Positivity of `h2HeHDt`. -/
theorem h2HeHDt_pos :
    0 < h2HeHDt := by
  rw [h2HeHDt_def]
  norm_num

/-- Number of MMUT time steps `K = 700` used for $\mathrm{H}_2$. -/
def h2NumSteps : ℕ :=
  700

/-- Unfolding lemma for `h2NumSteps`. -/
theorem h2NumSteps_def :
    h2NumSteps = 700 := by
  unfold h2NumSteps
  rfl

/-- Number of MMUT time steps `K = 1000` used for $\mathrm{HeH}^+$. -/
def hehNumSteps : ℕ :=
  1000

/-- Unfolding lemma for `hehNumSteps`. -/
theorem hehNumSteps_def :
    hehNumSteps = 1000 := by
  unfold hehNumSteps
  rfl

/-- Fidelity penalty weight `ρ = 10⁴` used for $\mathrm{H}_2$ and $\mathrm{HeH}^+$. -/
def h2HeHRho : ℝ :=
  1e4

/-- Unfolding lemma for `h2HeHRho`. -/
theorem h2HeHRho_def :
    h2HeHRho = 1e4 := by
  unfold h2HeHRho
  rfl

/-- Positivity of `h2HeHRho`. -/
theorem h2HeHRho_pos :
    0 < h2HeHRho := by
  rw [h2HeHRho_def]
  norm_num

/-- Non-vacuity witness for `h2HeHDipoleModel` and `unpackTwoHiddenANN 4 4 4 1`: with a
nonzero $z$-dipole matrix and nonzero output bias, the external potential is nonzero. -/
theorem h2HeH_externalPotential_ne_zero :
    externalPotential (h2HeHDipoleModel (hermitianMatrixMk isHermitian_h2TargetState))
      h2InitialState (WithLp.toLp 2 (Pi.single 44 (1 : ℝ))) ≠ 0 := by
  let θ₀ : EuclideanSpace ℝ (Fin 45) := WithLp.toLp 2 (Pi.single 44 (1 : ℝ))
  let Mz : HermitianMatrix 2 := hermitianMatrixMk isHermitian_h2TargetState
  change externalPotential (h2HeHDipoleModel Mz) h2InitialState θ₀ ≠ 0
  rw [externalPotential_def, h2HeHDipoleModel_active, Finset.sum_singleton,
    h2HeHDipoleModel_dipole, h2HeHDipoleModel_control]
  have hnet : twoHiddenNetEval 4 4 4 1 (unvecEuclidean h2InitialState) θ₀ 0 = 1 := by
    rw [twoHiddenNetEval_def, unpackTwoHiddenChain_def, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply]
    let h3 : ((4 * 4 + 4) + (4 * 4 + 4)) + (1 * 4 + 1) ≤
        twoHiddenParamCount 4 4 4 1 := by
      decide
    have hW3 :
        (unpackAffineLayer ((4 * 4 + 4) + (4 * 4 + 4)) 4 1 h3 θ₀).weight = 0 := by
      ext i j
      rw [unpackAffineLayer_weight_apply _ _ _ _ _ i j
        (by rw [twoHiddenParamCount_def]; have := i.isLt; have := j.isLt; omega)]
      simp only [θ₀, Matrix.zero_apply]
      exact Pi.single_eq_of_ne (M := fun _ : Fin 45 ↦ ℝ)
        (i := 44)
        (i' := ⟨((4 * 4 + 4) + (4 * 4 + 4)) + (i.1 * 4 + j.1),
          by have := i.isLt; have := j.isLt; omega⟩)
        (Fin.ext_iff.ne.mpr (by dsimp; have := i.isLt; have := j.isLt; omega)) 1
    have hb3 :
        (unpackAffineLayer ((4 * 4 + 4) + (4 * 4 + 4)) 4 1 h3 θ₀).bias 0 = 1 := by
      rw [unpackAffineLayer_bias_apply _ _ _ _ _ 0
        (by rw [twoHiddenParamCount_def]; omega)]
      simp only [θ₀]
      exact Pi.single_eq_same (M := fun _ : Fin 45 ↦ ℝ) 44 1
    simp [hW3, hb3]
  intro hzero
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hzero
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h00
  have hMz : (![0, 0, Mz] : Fin 3 → HermitianMatrix 2) 2 = Mz := rfl
  have hMz00 : (Mz : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
    simp [Mz, coe_hermitianMatrixMk, h2TargetState_def]
  have ha2 : ((![0, 0, twoHiddenNetEval 4 4 4 1 (unvecEuclidean h2InitialState) θ₀ 0] :
      Fin 3 → ℝ) 2 : ℂ) = 1 := by
    simp [hnet]
  rw [hMz, ha2, hMz00, one_mul] at h00
  exact one_ne_zero h00

/-! ### STO-3G Molecular System: LiH (N = 6, Nₑ = 4) -/

/-- Initial $1$-electron reduced density matrix $P_0 = \mathrm{diag}([1, 1, 0, 0, 0, 0])$ for
$\mathrm{LiH}$ in the STO-3G canonically orthogonalized basis. -/
def lihInitialState : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal ![1, 1, 0, 0, 0, 0]

/-- Unfolding lemma for `lihInitialState`. -/
theorem lihInitialState_def :
    lihInitialState = Matrix.diagonal ![1, 1, 0, 0, 0, 0] := by
  unfold lihInitialState
  rfl

/-- Target $1$-electron reduced density matrix $P_T = \mathrm{diag}([0, 1, 0, 0, 0, 1])$ for
$\mathrm{LiH}$ in the STO-3G canonically orthogonalized basis. -/
def lihTargetState : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal ![0, 1, 0, 0, 0, 1]

/-- Unfolding lemma for `lihTargetState`. -/
theorem lihTargetState_def :
    lihTargetState = Matrix.diagonal ![0, 1, 0, 0, 0, 1] := by
  unfold lihTargetState
  rfl

/-- `lihInitialState` is Hermitian. -/
theorem isHermitian_lihInitialState :
    lihInitialState.IsHermitian := by
  rw [lihInitialState_def, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- `lihTargetState` is Hermitian. -/
theorem isHermitian_lihTargetState :
    lihTargetState.IsHermitian := by
  rw [lihTargetState_def, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- `lihInitialState` is idempotent. -/
theorem lihInitialState_mul_self :
    lihInitialState * lihInitialState = lihInitialState := by
  rw [lihInitialState_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `lihTargetState` is idempotent. -/
theorem lihTargetState_mul_self :
    lihTargetState * lihTargetState = lihTargetState := by
  rw [lihTargetState_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `lihInitialState` has trace `2` (`Nₑ / 2 = 4 / 2 = 2`). -/
@[simp]
theorem trace_lihInitialState :
    lihInitialState.trace = 2 := by
  rw [lihInitialState_def, Matrix.trace_diagonal]
  simp [Fin.sum_univ_six]
  norm_num

/-- `lihTargetState` has trace `2` (`Nₑ / 2 = 4 / 2 = 2`). -/
@[simp]
theorem trace_lihTargetState :
    lihTargetState.trace = 2 := by
  rw [lihTargetState_def, Matrix.trace_diagonal]
  simp [Fin.sum_univ_six]
  norm_num

/-- The quantum state fidelity between `lihInitialState` and `lihTargetState` is `1`. -/
theorem fidelity_lihInitialState_lihTargetState :
    fidelity lihInitialState lihTargetState = 1 := by
  rw [fidelity_def, lihInitialState_def, lihTargetState_def,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [Fin.sum_univ_six]

/-- The self-fidelity of `lihTargetState` is `2`. -/
theorem fidelity_lihTargetState_self :
    fidelity lihTargetState lihTargetState = 2 := by
  rw [fidelity_self_eq isHermitian_lihTargetState lihTargetState_mul_self, trace_lihTargetState]
  simp

/-- Dipole feedback control model for $\mathrm{LiH}$ (`N = 6`, `M = 203`), with all three
Cartesian dipole components active (`active := {0, 1, 2}`) and `36 → 4 → 4 → 4 → 3`
softplus-`10 tanh` neural network feedback control. -/
def lihDipoleModel (Mx My Mz : HermitianMatrix 6) : DipoleControlModel 6 203 where
  active := {0, 1, 2}
  dipole := ![Mx, My, Mz]
  control p θ := threeHiddenNetEval 36 4 4 4 3 p θ

/-- Unfolding lemma for `lihDipoleModel`. -/
theorem lihDipoleModel_def (Mx My Mz : HermitianMatrix 6) :
    lihDipoleModel Mx My Mz =
      { active := {0, 1, 2}
        dipole := ![Mx, My, Mz]
        control := fun p θ ↦ threeHiddenNetEval 36 4 4 4 3 p θ } := by
  unfold lihDipoleModel
  rfl

/-- Active dipole index set of `lihDipoleModel Mx My Mz`. -/
@[simp, grind =]
theorem lihDipoleModel_active (Mx My Mz : HermitianMatrix 6) :
    (lihDipoleModel Mx My Mz).active = {0, 1, 2} := by
  unfold lihDipoleModel
  rfl

/-- Dipole matrix family of `lihDipoleModel Mx My Mz`. -/
@[simp, grind =]
theorem lihDipoleModel_dipole (Mx My Mz : HermitianMatrix 6) :
    (lihDipoleModel Mx My Mz).dipole = ![Mx, My, Mz] := by
  unfold lihDipoleModel
  rfl

/-- Feedback control function of `lihDipoleModel Mx My Mz`. -/
@[simp, grind =]
theorem lihDipoleModel_control (Mx My Mz : HermitianMatrix 6)
    (p : EuclideanSpace ℝ (Fin 36)) (θ : EuclideanSpace ℝ (Fin 203)) :
    (lihDipoleModel Mx My Mz).control p θ = threeHiddenNetEval 36 4 4 4 3 p θ := by
  unfold lihDipoleModel
  rfl

/-- The feedback control map of `lihDipoleModel Mx My Mz` is jointly `C^∞` smooth in
`(p, θ)`. -/
theorem contDiff_lihDipoleModel_control (Mx My Mz : HermitianMatrix 6) :
    ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 36) × EuclideanSpace ℝ (Fin 203) ↦
        (lihDipoleModel Mx My Mz).control q.1 q.2) := by
  simp_rw [lihDipoleModel_control]
  exact contDiff_threeHiddenNetEval 36 4 4 4 3

/-- The feedback control map of `lihDipoleModel Mx My Mz` is differentiable in the state `p`. -/
theorem differentiableAt_lihDipoleModel_control (Mx My Mz : HermitianMatrix 6)
    (p : EuclideanSpace ℝ (Fin 36)) (θ : EuclideanSpace ℝ (Fin 203)) :
    DifferentiableAt ℝ (fun q ↦ (lihDipoleModel Mx My Mz).control q θ) p :=
  differentiableAt_left_of_prod (contDiff_lihDipoleModel_control Mx My Mz) p θ

/-- The feedback control map of `lihDipoleModel Mx My Mz` is differentiable in the parameters
`θ`. -/
theorem differentiableAt_lihDipoleModel_control_param (Mx My Mz : HermitianMatrix 6)
    (p : EuclideanSpace ℝ (Fin 36)) (θ : EuclideanSpace ℝ (Fin 203)) :
    DifferentiableAt ℝ (fun φ ↦ (lihDipoleModel Mx My Mz).control p φ) θ :=
  differentiableAt_right_of_prod (contDiff_lihDipoleModel_control Mx My Mz) p θ

/-- The external dipole potential `Q ↦ externalPotential (lihDipoleModel Mx My Mz) Q θ` is
`ℝ`-differentiable at every complex matrix `P`. -/
theorem differentiableAt_externalPotential_lih (Mx My Mz : HermitianMatrix 6)
    (P : Matrix (Fin 6) (Fin 6) ℂ) (θ : EuclideanSpace ℝ (Fin 203)) :
    DifferentiableAt ℝ (fun Q ↦ externalPotential (lihDipoleModel Mx My Mz) Q θ) P :=
  differentiableAt_externalPotential (lihDipoleModel Mx My Mz) P θ
    (differentiableAt_lihDipoleModel_control Mx My Mz (unvecEuclidean P) θ)

/-- Each Cartesian component of the $\mathrm{LiH}$ feedback control has magnitude strictly less
than `10`. -/
theorem abs_lihDipoleModel_control_lt (Mx My Mz : HermitianMatrix 6)
    (p : EuclideanSpace ℝ (Fin 36)) (θ : EuclideanSpace ℝ (Fin 203)) (j : Fin 3) :
    |(lihDipoleModel Mx My Mz).control p θ j| < 10 := by
  rw [lihDipoleModel_control]
  exact abs_threeHiddenNetEval_lt 36 4 4 4 3 p θ j

/-- Each Cartesian component of the $\mathrm{LiH}$ feedback control lies strictly inside the open
interval `(-10, 10)`. -/
theorem lihDipoleModel_control_mem_Ioo (Mx My Mz : HermitianMatrix 6)
    (p : EuclideanSpace ℝ (Fin 36)) (θ : EuclideanSpace ℝ (Fin 203)) (j : Fin 3) :
    (lihDipoleModel Mx My Mz).control p θ j ∈ Set.Ioo (-10 : ℝ) 10 :=
  abs_lt.mp (abs_lihDipoleModel_control_lt Mx My Mz p θ j)

/-- The supremum norm of the $\mathrm{LiH}$ feedback control vector is strictly less than `10`. -/
theorem norm_lihDipoleModel_control_lt (Mx My Mz : HermitianMatrix 6)
    (p : EuclideanSpace ℝ (Fin 36)) (θ : EuclideanSpace ℝ (Fin 203)) :
    ‖(lihDipoleModel Mx My Mz).control p θ‖ < 10 := by
  rw [pi_norm_lt_iff (by norm_num)]
  intro j
  rw [Real.norm_eq_abs]
  exact abs_lihDipoleModel_control_lt Mx My Mz p θ j

/-- The supremum norm of the $\mathrm{LiH}$ feedback control vector is bounded above by `10`
(with each component strictly bounded in `(-10, 10)`). -/
theorem norm_lihDipoleModel_control_le (Mx My Mz : HermitianMatrix 6)
    (p : EuclideanSpace ℝ (Fin 36)) (θ : EuclideanSpace ℝ (Fin 203)) :
    ‖(lihDipoleModel Mx My Mz).control p θ‖ ≤ 10 :=
  (norm_lihDipoleModel_control_lt Mx My Mz p θ).le

/-- Time step `Δt = 8.268 × 10⁻⁴` a.u. used for $\mathrm{LiH}$. -/
def lihDt : ℝ :=
  8.268e-4

/-- Unfolding lemma for `lihDt`. -/
theorem lihDt_def :
    lihDt = 8.268e-4 := by
  unfold lihDt
  rfl

/-- Positivity of `lihDt`. -/
theorem lihDt_pos :
    0 < lihDt := by
  rw [lihDt_def]
  norm_num

/-- Number of MMUT time steps `K = 1400` used for $\mathrm{LiH}$. -/
def lihNumSteps : ℕ :=
  1400

/-- Unfolding lemma for `lihNumSteps`. -/
theorem lihNumSteps_def :
    lihNumSteps = 1400 := by
  unfold lihNumSteps
  rfl

/-- Fidelity penalty weight `ρ = 10³` used for $\mathrm{LiH}$. -/
def lihRho : ℝ :=
  1e3

/-- Unfolding lemma for `lihRho`. -/
theorem lihRho_def :
    lihRho = 1e3 := by
  unfold lihRho
  rfl

/-- Positivity of `lihRho`. -/
theorem lihRho_pos :
    0 < lihRho := by
  rw [lihRho_def]
  norm_num

/-- Non-vacuity witness for `lihDipoleModel` and `unpackThreeHiddenANN 36 4 4 4 3`: with
nonzero dipole matrices and nonzero output bias, the external potential is nonzero. -/
theorem lih_externalPotential_ne_zero :
    externalPotential
      (lihDipoleModel (hermitianMatrixMk isHermitian_lihInitialState) 0 0)
      lihInitialState (WithLp.toLp 2 (Pi.single 200 (1 : ℝ))) ≠ 0 := by
  let θ₀ : EuclideanSpace ℝ (Fin 203) := WithLp.toLp 2 (Pi.single 200 (1 : ℝ))
  let Mx : HermitianMatrix 6 := hermitianMatrixMk isHermitian_lihInitialState
  change externalPotential (lihDipoleModel Mx 0 0) lihInitialState θ₀ ≠ 0
  rw [externalPotential_def, lihDipoleModel_active, lihDipoleModel_dipole, lihDipoleModel_control]
  have hsum :
      (∑ j ∈ ({0, 1, 2} : Finset (Fin 3)),
        (threeHiddenNetEval 36 4 4 4 3 (unvecEuclidean lihInitialState) θ₀ j : ℂ) •
          ((![Mx, 0, 0] : Fin 3 → HermitianMatrix 6) j : Matrix (Fin 6) (Fin 6) ℂ)) =
        (threeHiddenNetEval 36 4 4 4 3 (unvecEuclidean lihInitialState) θ₀ 0 : ℂ) •
          (Mx : Matrix (Fin 6) (Fin 6) ℂ) := by
    simp [Finset.sum_insert]
  rw [hsum]
  have hnet : threeHiddenNetEval 36 4 4 4 3 (unvecEuclidean lihInitialState) θ₀ 0 =
      scaledTanh 10 1 := by
    rw [threeHiddenNetEval_def, NeuralNetwork.multidimAct_apply, unpackThreeHiddenChain_def,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply]
    let h4 : ((4 * 36 + 4) + (4 * 4 + 4) + (4 * 4 + 4)) + (3 * 4 + 3) ≤
        threeHiddenParamCount 36 4 4 4 3 := by
      decide
    have hW4 :
        (unpackAffineLayer ((4 * 36 + 4) + (4 * 4 + 4) + (4 * 4 + 4)) 4 3 h4 θ₀).weight = 0 := by
      ext i j
      rw [unpackAffineLayer_weight_apply _ _ _ _ _ i j
        (by rw [threeHiddenParamCount_def]; have := i.isLt; have := j.isLt; omega)]
      simp only [θ₀, Matrix.zero_apply]
      exact Pi.single_eq_of_ne (M := fun _ : Fin 203 ↦ ℝ)
        (i := 200)
        (i' := ⟨((4 * 36 + 4) + (4 * 4 + 4) + (4 * 4 + 4)) + (i.1 * 4 + j.1),
          by have := i.isLt; have := j.isLt; omega⟩)
        (Fin.ext_iff.ne.mpr (by dsimp; have := i.isLt; have := j.isLt; omega)) 1
    have hb4 :
        (unpackAffineLayer ((4 * 36 + 4) + (4 * 4 + 4) + (4 * 4 + 4)) 4 3 h4 θ₀).bias 0 = 1 := by
      rw [unpackAffineLayer_bias_apply _ _ _ _ _ 0
        (by rw [threeHiddenParamCount_def]; omega)]
      simp only [θ₀]
      exact Pi.single_eq_same (M := fun _ : Fin 203 ↦ ℝ) 200 1
    simp [hW4, hb4]
  intro hzero
  have h00 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ ↦ M 0 0) hzero
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h00
  have hMx00 : (Mx : Matrix (Fin 6) (Fin 6) ℂ) 0 0 = 1 := by
    simp [Mx, coe_hermitianMatrixMk, lihInitialState_def]
  rw [hMx00, mul_one, Complex.ofReal_eq_zero, hnet, scaledTanh_def] at h00
  rcases mul_eq_zero.mp h00 with h10 | htanh
  · norm_num at h10
  · rw [Real.tanh_eq_sinh_div_cosh] at htanh
    have hsinh : Real.sinh 1 = 0 := by
      simp [(Real.cosh_pos 1).ne'] at htanh
    have hpos : (0 : ℝ) < Real.sinh 1 := Real.sinh_pos_iff.2 zero_lt_one
    linarith

end Papers.arxiv_2412_03672
