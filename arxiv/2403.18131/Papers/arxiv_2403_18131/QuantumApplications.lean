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

public import Papers.arxiv_2403_18131.OptimalControlProblem
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Complex.BigOperators

/-!
# Quantum Control Applications: NMR Bloch and Raman–Nath BEC Ensemble Systems

This module formalizes the two quantum control ensemble models and their structural invariants
from Section V (`\label{sec:examples}`) of Luke S. Baker, Andre Luiz P. de Lima, Anatoly Zlotnik,
Jr-Shin Li, and Michael J. Martin, *"Convergence of Iterative Quadratic Programming for Robust
Fixed-Endpoint Transfer of Bilinear Systems"* (`arXiv:2403.18131v1`), in Lean with standard Lean
axioms.

## Main declarations

In `Papers.«arxiv-2403.18131».Applications`:
* **NMR Bloch ensemble system (Section V-A)**: `blochDrift`, `blochControl`, `blochInitialState`,
  `blochTargetStateA`, `blochTargetStateB`, `blochEnsembleGen_eq`, `blochDrift_skewSymmetric`,
  `blochControl_skewSymmetric`, `blochDrift_mul_blochControl_zero_ne`,
  `blochControl_one_mul_sub_blochControl_zero`, `blochControl_zero_mul_sub_blochDrift`,
  `blochDrift_mul_sub_blochControl_one`, `norm_toLp_blochTrajectory_eq_one`,
  `blochDrift_mulVec_blochInitialState`, `blochDrift_mulVec_blochTargetStateB`,
  `blochDrift_mulVec_blochTargetStateA_ne`, and `controlEnergy_pos_of_blochTransfer`.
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
- `\label{sec:bloch}`, `\label{eq:bloch}` (rotating-frame NMR Bloch equations without relaxation,
  parameter box `[-1, 1] × [0.9, 1.1]`, equilibrium transfer `[0, 0, 1]' → [0, 0, -1]'`, and
  excited-state transfer `[0, 0, 1]' → [1, 0, 0]'`): `blochDrift`, `blochControl`,
  `blochInitialState`, `blochTargetStateA`, `blochTargetStateB`, `blochEnsembleGen_eq`,
  `norm_toLp_blochTrajectory_eq_one`, `blochDrift_mulVec_blochInitialState`,
  `blochDrift_mulVec_blochTargetStateB`, `blochDrift_mulVec_blochTargetStateA_ne`.
- `\label{sec:bec}`, `\label{eq:bec}`, `\label{eq:B0_matrix}` (truncated Raman–Nath matter-wave
  splitting equations, parameter box `[0.95, 1.05] × [0.9, 1.1]`, and real-imaginary block
  embedding): `becFreeDiag`, `becCouplingTridiag`, `becEmbedComplex`, `becRealDrift`,
  `becRealControl`, `becInitialState`, `becTargetState`, `isBilinearEnsembleTrajectory_bec_iff`,
  `norm_toLp_becTrajectory_eq_one`, `sum_normSq_becComplexTrajectory_eq_one`.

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

/-- Any continuous control achieving exact uniform transfer on `[0, T]` (`0 < T`) from
`blochInitialState` to either `blochTargetStateA` or `blochTargetStateB` requires strictly
positive control energy. -/
theorem controlEnergy_pos_of_blochTransfer {U U' : ℝ → Fin 2 → ℝ} {T : ℝ} (hT : 0 < T)
    {X_T : Fin 3 → ℝ} (hX_T : X_T = blochTargetStateA ∨ X_T = blochTargetStateB)
    {U_min U_max dU_min dU_max : ℝ} {X : ℝ → ℝ → ℝ → Fin 3 → ℝ}
    (hadm : OptimalControl.IsExactOCPAdmissible blochDrift blochControl
      (-1) 1 (9 / 10) (11 / 10) U_min U_max dU_min dU_max T blochInitialState X_T U U' X) :
    0 < OptimalControl.controlEnergy T U := by
  refine lt_of_le_of_ne (OptimalControl.controlEnergy_nonneg hT.le U) fun hzero ↦ ?_
  have hstay := (OptimalControl.eq_zero_of_isExactOCPAdmissible_of_controlEnergy_eq_zero
    hT blochDrift_mulVec_blochInitialState hadm hzero.symm).2.2
    0 (by norm_num) 1 (by norm_num) T (right_mem_Icc.2 hT.le)
  have hterm :=
    (OptimalControl.isExactOCPAdmissible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 hadm |>.2.2.1
  have hreach :=
    (OptimalControl.hasUniformTerminalState_iff _ _ _ _ _ _ _).1 hterm 0 (by norm_num) 1
      (by norm_num)
  have heq : X_T = blochInitialState := hreach.symm.trans hstay
  rcases hX_T with rfl | rfl
  · exact absurd (congrFun heq 0) (by simp)
  · exact absurd (congrFun heq 2) (by norm_num)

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
