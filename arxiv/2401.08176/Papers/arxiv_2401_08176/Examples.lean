module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya, Walaa
   M. Moursi, "Infeasible and Critically Feasible Optimal Control", arXiv:2401.08176 (v1),
   https://arxiv.org/abs/2401.08176. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.TimeVarying

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Section 5 Physical Optimal Control Models and Controllability

This module formalizes the state-space models, boundary conditions, parameter constants, and
discrete and continuous-time controllability theorems for the three physical optimal control
examples in Section 5 of Burachik, Kaya, and Moursi, *Infeasible and Critically Feasible Optimal
Control* (`arXiv:2401.08176v1`):

1. **Double integrator**: two-dimensional integrator `(doubleIntegratorA, doubleIntegratorB)`,
   boundary states `doubleIntegratorX0` and `doubleIntegratorXf`, Kalman rank `2`, discrete
   controllability `isControllable_doubleIntegrator`, and continuous-time controllability
   `isContinuousControllableOn_doubleIntegrator` on any nontrivial interval `[t₀, t_f]`.
2. **Damped oscillator**: parametric oscillator family `(dampedOscillatorA ωn ζ,
   dampedOscillatorB)` with natural frequency `ωn` and damping ratio `ζ`, Kalman rank `2` and
   controllability for all real `(ωn, ζ)`, together with the paper parameters
   `paperOmegaN = 20`, `paperZeta = 1 / 10` and continuous-time controllability on `[0, 1]`.
3. **Machine tool manipulator**: seven-state single-input manipulator `(machineToolA,
   machineToolB)` with exact rational system matrices, horizon `machineToolTf = 522 / 10000`,
   boundary states `machineToolX0` and `machineToolXf`, control bound `machineToolControlBound`,
   Kalman rank `7`, discrete controllability `isControllable_machineTool`, and continuous-time
   controllability `isContinuousControllableOn_machineTool` on `[0, machineToolTf]`.

## Main declarations

- `Papers.arxiv_2401_08176.doubleIntegratorA`, `Papers.arxiv_2401_08176.doubleIntegratorB`,
  `Papers.arxiv_2401_08176.doubleIntegratorX0`,
  `Papers.arxiv_2401_08176.doubleIntegratorXf`,
  `Papers.arxiv_2401_08176.rank_controllabilityMatrix_doubleIntegrator`,
  `Papers.arxiv_2401_08176.isControllable_doubleIntegrator`,
  `Papers.arxiv_2401_08176.isContinuousControllableOn_doubleIntegrator`,
  `Papers.arxiv_2401_08176.isContinuousControllableOn_doubleIntegrator_unit`.
- `Papers.arxiv_2401_08176.dampedOscillatorA`, `Papers.arxiv_2401_08176.dampedOscillatorB`,
  `Papers.arxiv_2401_08176.paperOmegaN`, `Papers.arxiv_2401_08176.paperZeta`,
  `Papers.arxiv_2401_08176.rank_controllabilityMatrix_dampedOscillator`,
  `Papers.arxiv_2401_08176.isControllable_dampedOscillator`,
  `Papers.arxiv_2401_08176.isContinuousControllableOn_dampedOscillator`,
  `Papers.arxiv_2401_08176.isContinuousControllableOn_dampedOscillator_paper`.
- `Papers.arxiv_2401_08176.machineToolA`, `Papers.arxiv_2401_08176.machineToolB`,
  `Papers.arxiv_2401_08176.machineToolTf`, `Papers.arxiv_2401_08176.machineToolX0`,
  `Papers.arxiv_2401_08176.machineToolXf`, `Papers.arxiv_2401_08176.machineToolControlBound`,
  `Papers.arxiv_2401_08176.rank_controllabilityMatrix_machineTool`,
  `Papers.arxiv_2401_08176.isControllable_machineTool`,
  `Papers.arxiv_2401_08176.isContinuousControllableOn_machineTool`.

## Source correspondence

Formalizes Section 5 (*Numerical Experiments*, `infeas_OC.tex`):
- Subsection 5.1 (*Double integrator*): `doubleIntegratorA`, `doubleIntegratorB`,
  `doubleIntegratorX0`, `doubleIntegratorXf`, `rank_controllabilityMatrix_doubleIntegrator`,
  `isControllable_doubleIntegrator`, `isContinuousControllableOn_doubleIntegrator`,
  `isContinuousControllableOn_doubleIntegrator_unit`.
- Subsection 5.2 (*Damped oscillator*): `dampedOscillatorA`, `dampedOscillatorB`,
  `paperOmegaN`, `paperZeta`, `dampedOscillatorX0`, `dampedOscillatorXf`,
  `rank_controllabilityMatrix_dampedOscillator`, `isControllable_dampedOscillator`,
  `isContinuousControllableOn_dampedOscillator`,
  `isContinuousControllableOn_dampedOscillator_paper`.
- Subsection 5.3 (*Machine tool manipulator*): `machineToolA`, `machineToolB`,
  `machineToolTf`, `machineToolX0`, `machineToolXf`, `machineToolControlBound`,
  `rank_controllabilityMatrix_machineTool`, `isControllable_machineTool`,
  `isContinuousControllableOn_machineTool`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2401_08176

/-! ### Double integrator -/

section DoubleIntegrator

/-- State matrix $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ of the double integrator
control system $\dot{x}_1 = x_2$, $\dot{x}_2 = u$, defined as `Matrix.shiftMatrixFinTwo`. -/
def doubleIntegratorA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.shiftMatrixFinTwo

/-- Definitional entry formula for `doubleIntegratorA`. -/
theorem doubleIntegratorA_def :
    doubleIntegratorA = Matrix.shiftMatrixFinTwo := rfl

/-- Entrywise evaluation of `doubleIntegratorA`. -/
@[simp, grind =]
lemma doubleIntegratorA_apply (i j : Fin 2) :
    doubleIntegratorA i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Input matrix $b = (0, 1)^\top$ of the double integrator control system, defined as
`Matrix.singleInputFinTwo`. -/
def doubleIntegratorB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.singleInputFinTwo

/-- Definitional entry formula for `doubleIntegratorB`. -/
theorem doubleIntegratorB_def :
    doubleIntegratorB = Matrix.singleInputFinTwo := rfl

/-- Entrywise evaluation of `doubleIntegratorB`. -/
@[simp, grind =]
lemma doubleIntegratorB_apply (i : Fin 2) (j : Fin 1) :
    doubleIntegratorB i j = if i = 1 then 1 else 0 := by
  fin_cases j
  simp [doubleIntegratorB, Matrix.singleInputFinTwo_apply]

/-- Initial state $x(0) = (0, 1)$ for the double integrator numerical example. -/
def doubleIntegratorX0 : Fin 2 → ℝ :=
  fun i ↦ if i = 1 then 1 else 0

/-- Definitional entry formula for `doubleIntegratorX0`. -/
theorem doubleIntegratorX0_def :
    doubleIntegratorX0 = fun (i : Fin 2) ↦ if i = 1 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `doubleIntegratorX0`. -/
@[simp, grind =]
lemma doubleIntegratorX0_apply (i : Fin 2) :
    doubleIntegratorX0 i = if i = 1 then 1 else 0 := rfl

/-- Terminal state $x(1) = (0, 0)$ for the double integrator numerical example. -/
def doubleIntegratorXf : Fin 2 → ℝ := 0

/-- Definitional formula for `doubleIntegratorXf`. -/
theorem doubleIntegratorXf_def : doubleIntegratorXf = (0 : Fin 2 → ℝ) := rfl

/-- Entrywise evaluation of `doubleIntegratorXf`. -/
@[simp, grind =]
lemma doubleIntegratorXf_apply (i : Fin 2) : doubleIntegratorXf i = 0 := rfl

/-- The Kalman controllability matrix $[b \mid A b]$ of the double integrator has full rank $2$. -/
theorem rank_controllabilityMatrix_doubleIntegrator :
    (Matrix.controllabilityMatrix doubleIntegratorA doubleIntegratorB).rank = 2 := by
  let M := Matrix.controllabilityMatrix doubleIntegratorA doubleIntegratorB
  let c : Fin 2 ↪ Fin (Fintype.card (Fin 2)) × Fin 1 :=
    ⟨fun k ↦ (Fin.cast (Fintype.card_fin 2).symm k, 0),
      fun _ _ h ↦ Fin.cast_injective (Fintype.card_fin 2).symm (Prod.ext_iff.mp h).1⟩
  have hdet : (M.submatrix (Function.Embedding.refl (Fin 2)) c).det = -1 := by
    rw [Matrix.det_fin_two]
    change (doubleIntegratorA ^ (0 : ℕ) * doubleIntegratorB) 0 0 *
        (doubleIntegratorA ^ (1 : ℕ) * doubleIntegratorB) 1 0 -
      (doubleIntegratorA ^ (1 : ℕ) * doubleIntegratorB) 0 0 *
        (doubleIntegratorA ^ (0 : ℕ) * doubleIntegratorB) 1 0 = -1
    simp only [pow_zero, pow_one, Matrix.mul_apply, Fin.sum_univ_two,
      doubleIntegratorA_apply, doubleIntegratorB_apply]
    norm_num
  have hle : 2 ≤ M.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    exact ⟨Function.Embedding.refl (Fin 2), c, by rw [hdet]; norm_num⟩
  exact le_antisymm (M.rank_le_card_height.trans (by simp)) hle

/-- The double integrator pair `(doubleIntegratorA, doubleIntegratorB)` is controllable. -/
theorem isControllable_doubleIntegrator :
    Matrix.IsControllable doubleIntegratorA doubleIntegratorB :=
  Matrix.isControllable_shiftMatrixFinTwo

/-- For any nontrivial time interval $[t_0, t_f]$ ($t_0 < t_f$), the continuous-time double
integrator control system is controllable on $[t_0, t_f]$. -/
theorem isContinuousControllableOn_doubleIntegrator {t₀ t_f : ℝ} (ht : t₀ < t_f) :
    Matrix.IsContinuousControllableOn (fun _ ↦ doubleIntegratorA)
      (fun _ ↦ doubleIntegratorB) t₀ t_f :=
  (Matrix.isContinuousControllableOn_const_iff ht).mpr isControllable_doubleIntegrator

/-- The continuous-time double integrator control system is controllable on $[0, 1]$. -/
theorem isContinuousControllableOn_doubleIntegrator_unit :
    Matrix.IsContinuousControllableOn (fun _ ↦ doubleIntegratorA)
      (fun _ ↦ doubleIntegratorB) 0 1 :=
  isContinuousControllableOn_doubleIntegrator zero_lt_one

end DoubleIntegrator

/-! ### Damped oscillator -/

section DampedOscillator

/-- State matrix $A(\omega_n, \zeta) = \begin{pmatrix} 0 & 1 \\ -\omega_n^2 &
-2 \zeta \omega_n \end{pmatrix}$ of the damped oscillator $\ddot{z} + 2 \zeta \omega_n \dot{z} +
\omega_n^2 z = u$ with natural frequency $\omega_n$ and damping ratio $\zeta$. -/
def dampedOscillatorA (ωn ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then 1 else 0)
    else if j = 0 then -(ωn ^ 2) else -(2 * ζ * ωn)

/-- Definitional entry formula for `dampedOscillatorA`. -/
theorem dampedOscillatorA_def (ωn ζ : ℝ) :
    dampedOscillatorA ωn ζ = Matrix.of fun (i j : Fin 2) ↦
      if i = 0 then (if j = 1 then (1 : ℝ) else 0)
      else if j = 0 then -(ωn ^ 2) else -(2 * ζ * ωn) := rfl

/-- Entrywise evaluation of `dampedOscillatorA`. -/
@[simp, grind =]
lemma dampedOscillatorA_apply (ωn ζ : ℝ) (i j : Fin 2) :
    dampedOscillatorA ωn ζ i j =
      if i = 0 then (if j = 1 then 1 else 0)
      else if j = 0 then -(ωn ^ 2) else -(2 * ζ * ωn) := rfl

/-- Input matrix $b = (0, 1)^\top$ of the damped oscillator control system. -/
def dampedOscillatorB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Definitional entry formula for `dampedOscillatorB`. -/
theorem dampedOscillatorB_def :
    dampedOscillatorB = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `dampedOscillatorB`. -/
@[simp, grind =]
lemma dampedOscillatorB_apply (i : Fin 2) (j : Fin 1) :
    dampedOscillatorB i j = if i = 1 then 1 else 0 := rfl

/-- Natural frequency parameter $\omega_n = 20$ used in the damped oscillator numerical
experiments. -/
def paperOmegaN : ℝ := 20

/-- Definitional value of `paperOmegaN`. -/
theorem paperOmegaN_def : paperOmegaN = 20 := rfl

/-- Positivity of `paperOmegaN`. -/
theorem paperOmegaN_pos : 0 < paperOmegaN := by
  rw [paperOmegaN_def]
  norm_num

/-- Damping ratio parameter $\zeta = 0.1 = 1 / 10$ used in the damped oscillator numerical
experiments. -/
noncomputable def paperZeta : ℝ := 1 / 10

/-- Definitional value of `paperZeta`. -/
theorem paperZeta_def : paperZeta = 1 / 10 := rfl

/-- Nonnegativity of `paperZeta`. -/
theorem paperZeta_nonneg : 0 ≤ paperZeta := by
  rw [paperZeta_def]
  norm_num

/-- Initial state $x(0) = (0, 1)$ for the damped oscillator numerical example. -/
def dampedOscillatorX0 : Fin 2 → ℝ :=
  fun i ↦ if i = 1 then 1 else 0

/-- Definitional entry formula for `dampedOscillatorX0`. -/
theorem dampedOscillatorX0_def :
    dampedOscillatorX0 = fun (i : Fin 2) ↦ if i = 1 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `dampedOscillatorX0`. -/
@[simp, grind =]
lemma dampedOscillatorX0_apply (i : Fin 2) :
    dampedOscillatorX0 i = if i = 1 then 1 else 0 := rfl

/-- Terminal state $x(1) = (0, 0)$ for the damped oscillator numerical example. -/
def dampedOscillatorXf : Fin 2 → ℝ := 0

/-- Definitional formula for `dampedOscillatorXf`. -/
theorem dampedOscillatorXf_def : dampedOscillatorXf = (0 : Fin 2 → ℝ) := rfl

/-- Entrywise evaluation of `dampedOscillatorXf`. -/
@[simp, grind =]
lemma dampedOscillatorXf_apply (i : Fin 2) : dampedOscillatorXf i = 0 := rfl

/-- The Kalman controllability matrix $[b \mid A(\omega_n, \zeta) b]$ of the damped oscillator has
full rank $2$ for all real parameters $\omega_n, \zeta \in \mathbb{R}$. -/
theorem rank_controllabilityMatrix_dampedOscillator (ωn ζ : ℝ) :
    (Matrix.controllabilityMatrix (dampedOscillatorA ωn ζ) dampedOscillatorB).rank = 2 := by
  let M := Matrix.controllabilityMatrix (dampedOscillatorA ωn ζ) dampedOscillatorB
  let c : Fin 2 ↪ Fin (Fintype.card (Fin 2)) × Fin 1 :=
    ⟨fun k ↦ (Fin.cast (Fintype.card_fin 2).symm k, 0),
      fun _ _ h ↦ Fin.cast_injective (Fintype.card_fin 2).symm (Prod.ext_iff.mp h).1⟩
  have hdet : (M.submatrix (Function.Embedding.refl (Fin 2)) c).det = -1 := by
    rw [Matrix.det_fin_two]
    change (dampedOscillatorA ωn ζ ^ (0 : ℕ) * dampedOscillatorB) 0 0 *
        (dampedOscillatorA ωn ζ ^ (1 : ℕ) * dampedOscillatorB) 1 0 -
      (dampedOscillatorA ωn ζ ^ (1 : ℕ) * dampedOscillatorB) 0 0 *
        (dampedOscillatorA ωn ζ ^ (0 : ℕ) * dampedOscillatorB) 1 0 = -1
    simp only [pow_zero, pow_one, Matrix.mul_apply, Fin.sum_univ_two,
      dampedOscillatorA_apply, dampedOscillatorB_apply]
    norm_num
  have hle : 2 ≤ M.rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    exact ⟨Function.Embedding.refl (Fin 2), c, by rw [hdet]; norm_num⟩
  exact le_antisymm (M.rank_le_card_height.trans (by simp)) hle

/-- The damped oscillator pair `(dampedOscillatorA ωn ζ, dampedOscillatorB)` is controllable for
all real parameters $\omega_n, \zeta \in \mathbb{R}$. -/
theorem isControllable_dampedOscillator (ωn ζ : ℝ) :
    Matrix.IsControllable (dampedOscillatorA ωn ζ) dampedOscillatorB :=
  (Matrix.controllabilityRank_eq_card_iff_isControllable (dampedOscillatorA ωn ζ)
      dampedOscillatorB).mp
    ((Matrix.controllabilityRank_eq_rank (dampedOscillatorA ωn ζ) dampedOscillatorB).trans
      (rank_controllabilityMatrix_dampedOscillator ωn ζ))

/-- For any nontrivial time interval $[t_0, t_f]$ ($t_0 < t_f$) and any $\omega_n, \zeta \in
\mathbb{R}$, the continuous-time damped oscillator control system is controllable on $[t_0, t_f]$.
-/
theorem isContinuousControllableOn_dampedOscillator (ωn ζ : ℝ) {t₀ t_f : ℝ} (ht : t₀ < t_f) :
    Matrix.IsContinuousControllableOn (fun _ ↦ dampedOscillatorA ωn ζ)
      (fun _ ↦ dampedOscillatorB) t₀ t_f :=
  (Matrix.isContinuousControllableOn_const_iff ht).mpr (isControllable_dampedOscillator ωn ζ)

/-- For the numerical parameter choice $\omega_n = 20$, $\zeta = 0.1$, the continuous-time damped
oscillator control system is controllable on $[0, 1]$. -/
theorem isContinuousControllableOn_dampedOscillator_paper :
    Matrix.IsContinuousControllableOn (fun _ ↦ dampedOscillatorA paperOmegaN paperZeta)
      (fun _ ↦ dampedOscillatorB) 0 1 :=
  isContinuousControllableOn_dampedOscillator paperOmegaN paperZeta zero_lt_one

end DampedOscillator

/-! ### Machine tool manipulator -/

section MachineToolManipulator

/-- State matrix $A \in M_7(\mathbb{R})$ of the seven-state machine tool manipulator control
system. -/
noncomputable def machineToolA : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 3 => 1
    | 1, 4 => 1
    | 2, 5 => 1
    | 3, 0 => -44410000 / 450
    | 3, 3 => -8500 / 450
    | 3, 6 => -1 / 450
    | 4, 6 => 1 / 750
    | 5, 2 => -8200000 / 40
    | 5, 5 => -1800 / 40
    | 5, 6 => (1 / 4) / 40
    | 6, 6 => -1 / (25 / 10000)
    | _, _ => 0

/-- Definitional entry formula for `machineToolA`. -/
theorem machineToolA_def :
    machineToolA = Matrix.of fun (i j : Fin 7) ↦
      match i.1, j.1 with
      | 0, 3 => (1 : ℝ)
      | 1, 4 => 1
      | 2, 5 => 1
      | 3, 0 => -44410000 / 450
      | 3, 3 => -8500 / 450
      | 3, 6 => -1 / 450
      | 4, 6 => 1 / 750
      | 5, 2 => -8200000 / 40
      | 5, 5 => -1800 / 40
      | 5, 6 => (1 / 4) / 40
      | 6, 6 => -1 / (25 / 10000)
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `machineToolA`. -/
@[simp, grind =]
lemma machineToolA_apply (i j : Fin 7) :
    machineToolA i j =
      match i.1, j.1 with
      | 0, 3 => 1
      | 1, 4 => 1
      | 2, 5 => 1
      | 3, 0 => -44410000 / 450
      | 3, 3 => -8500 / 450
      | 3, 6 => -1 / 450
      | 4, 6 => 1 / 750
      | 5, 2 => -8200000 / 40
      | 5, 5 => -1800 / 40
      | 5, 6 => (1 / 4) / 40
      | 6, 6 => -1 / (25 / 10000)
      | _, _ => 0 := rfl

/-- Input matrix $b \in M_{7 \times 1}(\mathbb{R})$ of the machine tool manipulator control
system, whose seventh entry equals $1 / 0.0025 = 400$. -/
noncomputable def machineToolB : Matrix (Fin 7) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 6 then 1 / (25 / 10000) else 0

/-- Definitional entry formula for `machineToolB`. -/
theorem machineToolB_def :
    machineToolB = Matrix.of fun (i : Fin 7) (_ : Fin 1) ↦
      if i = 6 then (1 / (25 / 10000) : ℝ) else 0 := rfl

/-- Entrywise evaluation of `machineToolB`. -/
@[simp, grind =]
lemma machineToolB_apply (i : Fin 7) (j : Fin 1) :
    machineToolB i j = if i = 6 then 1 / (25 / 10000) else 0 := rfl

/-- Final time $t_f = 0.0522 = 522 / 10000$ for the machine tool manipulator horizon
$[0, t_f]$. -/
noncomputable def machineToolTf : ℝ := 522 / 10000

/-- Definitional value of `machineToolTf`. -/
theorem machineToolTf_def : machineToolTf = 522 / 10000 := rfl

/-- Positivity of the machine tool manipulator horizon `machineToolTf`. -/
theorem machineToolTf_pos : 0 < machineToolTf := by
  rw [machineToolTf_def]
  norm_num

/-- Initial state $x(0) = (0, 0, 0, 0, 0, 0, 0)$ for the machine tool manipulator problem. -/
def machineToolX0 : Fin 7 → ℝ := 0

/-- Definitional formula for `machineToolX0`. -/
theorem machineToolX0_def : machineToolX0 = (0 : Fin 7 → ℝ) := rfl

/-- Entrywise evaluation of `machineToolX0`. -/
@[simp, grind =]
lemma machineToolX0_apply (i : Fin 7) : machineToolX0 i = 0 := rfl

/-- Terminal state $x(0.0522) = (0, 0.0027, 0, 0, 0.1, 0, 0)$ for the machine tool manipulator
problem. -/
noncomputable def machineToolXf : Fin 7 → ℝ :=
  fun i ↦ if i = 1 then 27 / 10000 else if i = 4 then 1 / 10 else 0

/-- Definitional entry formula for `machineToolXf`. -/
theorem machineToolXf_def :
    machineToolXf = fun (i : Fin 7) ↦
      if i = 1 then (27 / 10000 : ℝ) else if i = 4 then 1 / 10 else 0 := rfl

/-- Entrywise evaluation of `machineToolXf`. -/
@[simp, grind =]
lemma machineToolXf_apply (i : Fin 7) :
    machineToolXf i = if i = 1 then 27 / 10000 else if i = 4 then 1 / 10 else 0 := rfl

/-- Symmetric control box bound $|u(t)| \le 2000$ for the feasible machine tool manipulator
problem. -/
def machineToolControlBound : ℝ := 2000

/-- Definitional value of `machineToolControlBound`. -/
theorem machineToolControlBound_def : machineToolControlBound = 2000 := rfl

/-- Positivity of `machineToolControlBound`. -/
theorem machineToolControlBound_pos : 0 < machineToolControlBound := by
  rw [machineToolControlBound_def]
  norm_num

private lemma machineToolA_transpose_mulVec_coord (z : Fin 7 → ℝ) :
    (machineToolAᵀ *ᵥ z) 0 = (-44410000 / 450) * z 3 ∧
    (machineToolAᵀ *ᵥ z) 1 = 0 ∧
    (machineToolAᵀ *ᵥ z) 2 = (-8200000 / 40) * z 5 ∧
    (machineToolAᵀ *ᵥ z) 3 = z 0 + (-8500 / 450) * z 3 ∧
    (machineToolAᵀ *ᵥ z) 4 = z 1 ∧
    (machineToolAᵀ *ᵥ z) 5 = z 2 + (-1800 / 40) * z 5 ∧
    (machineToolAᵀ *ᵥ z) 6 =
      (-1 / 450) * z 3 + (1 / 750) * z 4 + ((1 / 4) / 40) * z 5 +
        (-1 / (25 / 10000)) * z 6 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_seven,
    machineToolA_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma machineTool_recurrence_trivial (y : ℕ → Fin 7 → ℝ)
    (hy0_6 : y 0 6 = 0) (hy1_6 : y 1 6 = 0) (hy2_6 : y 2 6 = 0)
    (hy3_6 : y 3 6 = 0) (hy4_6 : y 4 6 = 0) (hy5_6 : y 5 6 = 0) (hy6_6 : y 6 6 = 0)
    (hstep : ∀ k < 6,
      y (k + 1) 0 = (-44410000 / 450) * y k 3 ∧
      y (k + 1) 1 = 0 ∧
      y (k + 1) 2 = (-8200000 / 40) * y k 5 ∧
      y (k + 1) 3 = y k 0 + (-8500 / 450) * y k 3 ∧
      y (k + 1) 4 = y k 1 ∧
      y (k + 1) 5 = y k 2 + (-1800 / 40) * y k 5 ∧
      y (k + 1) 6 =
        (-1 / 450) * y k 3 + (1 / 750) * y k 4 + ((1 / 4) / 40) * y k 5 +
          (-1 / (25 / 10000)) * y k 6) :
    y 0 = 0 := by
  obtain ⟨h10, h11, h12, h13, h14, h15, h16⟩ := hstep 0 (by decide)
  obtain ⟨h20, h21, h22, h23, h24, h25, h26⟩ := hstep 1 (by decide)
  obtain ⟨h30, h31, h32, h33, h34, h35, h36⟩ := hstep 2 (by decide)
  obtain ⟨h40, h41, h42, h43, h44, h45, h46⟩ := hstep 3 (by decide)
  obtain ⟨h50, h51, h52, h53, h54, h55, h56⟩ := hstep 4 (by decide)
  obtain ⟨h60, h61, h62, h63, h64, h65, h66⟩ := hstep 5 (by decide)
  have hy2_4 : y 2 4 = 0 := by linarith only [h11, h24]
  have hy3_4 : y 3 4 = 0 := by linarith only [h21, h34]
  have hy4_4 : y 4 4 = 0 := by linarith only [h31, h44]
  have hy5_4 : y 5 4 = 0 := by linarith only [h41, h54]
  have hrec3_2 : y 4 3 = (-44410000 / 450) * y 2 3 + (-8500 / 450) * y 3 3 := by
    linarith only [h30, h43]
  have hrec3_3 : y 5 3 = (-44410000 / 450) * y 3 3 + (-8500 / 450) * y 4 3 := by
    linarith only [h40, h53]
  have hrec5_2 : y 4 5 = (-8200000 / 40) * y 2 5 + (-1800 / 40) * y 3 5 := by
    linarith only [h32, h45]
  have hrec5_3 : y 5 5 = (-8200000 / 40) * y 3 5 + (-1800 / 40) * y 4 5 := by
    linarith only [h42, h55]
  have hy2_5 : y 2 5 = (16 / 45) * y 2 3 := by linarith only [hy3_6, h36, hy2_4, hy2_6]
  have hy3_5 : y 3 5 = (16 / 45) * y 3 3 := by linarith only [hy4_6, h46, hy3_4, hy3_6]
  have hy4_5 : y 4 5 = (16 / 45) * y 4 3 := by linarith only [hy5_6, h56, hy4_4, hy4_6]
  have hy5_5 : y 5 5 = (16 / 45) * y 5 3 := by linarith only [hy6_6, h66, hy5_4, hy5_6]
  have heq2 : (-8200000 / 40 + 44410000 / 450) * y 2 3 +
      (-1800 / 40 + 8500 / 450) * y 3 3 = 0 := by
    linarith only [hrec3_2, hrec5_2, hy2_5, hy3_5, hy4_5]
  have heq3 : (-8200000 / 40 + 44410000 / 450) * y 3 3 +
      (-1800 / 40 + 8500 / 450) * y 4 3 = 0 := by
    linarith only [hrec3_3, hrec5_3, hy3_5, hy4_5, hy5_5]
  have hy2_3 : y 2 3 = 0 := by linarith only [hrec3_2, heq2, heq3]
  have hy3_3 : y 3 3 = 0 := by linarith only [heq2, hy2_3]
  have hy2_0 : y 2 0 = 0 := by linarith only [h33, hy2_3, hy3_3]
  have hy1_3 : y 1 3 = 0 := by linarith only [h20, hy2_0]
  have hy1_0 : y 1 0 = 0 := by linarith only [h23, hy1_3, hy2_3]
  have hy0_3 : y 0 3 = 0 := by linarith only [h10, hy1_0]
  have hy0_0 : y 0 0 = 0 := by linarith only [h13, hy0_3, hy1_3]
  have hy2_5_zero : y 2 5 = 0 := by linarith only [hy2_5, hy2_3]
  have hy3_5_zero : y 3 5 = 0 := by linarith only [hy3_5, hy3_3]
  have hy2_2 : y 2 2 = 0 := by linarith only [h35, hy2_5_zero, hy3_5_zero]
  have hy1_5 : y 1 5 = 0 := by linarith only [h22, hy2_2]
  have hy1_2 : y 1 2 = 0 := by linarith only [h25, hy1_5, hy2_5_zero]
  have hy0_5 : y 0 5 = 0 := by linarith only [h12, hy1_2]
  have hy0_2 : y 0 2 = 0 := by linarith only [h15, hy0_5, hy1_5]
  have hy0_1 : y 0 1 = 0 := by linarith only [hy2_6, h26, h14, hy1_3, hy1_5, hy1_6]
  have hy0_4 : y 0 4 = 0 := by linarith only [hy1_6, h16, hy0_3, hy0_5, hy0_6]
  ext i
  fin_cases i
  · exact hy0_0
  · exact hy0_1
  · exact hy0_2
  · exact hy0_3
  · exact hy0_4
  · exact hy0_5
  · exact hy0_6

private lemma machineTool_transpose_ker_trivial (x : Fin 7 → ℝ)
    (hx : ∀ k : Fin 7, ((machineToolAᵀ ^ (k : ℕ)) *ᵥ x) 6 = 0) :
    x = 0 := by
  let y : ℕ → Fin 7 → ℝ := fun k ↦ (machineToolAᵀ ^ k) *ᵥ x
  have hy_succ (k : ℕ) : y (k + 1) = machineToolAᵀ *ᵥ y k := by
    simp only [y, pow_succ', Matrix.mulVec_mulVec]
  have hstep : ∀ k < 6,
      y (k + 1) 0 = (-44410000 / 450) * y k 3 ∧
      y (k + 1) 1 = 0 ∧
      y (k + 1) 2 = (-8200000 / 40) * y k 5 ∧
      y (k + 1) 3 = y k 0 + (-8500 / 450) * y k 3 ∧
      y (k + 1) 4 = y k 1 ∧
      y (k + 1) 5 = y k 2 + (-1800 / 40) * y k 5 ∧
      y (k + 1) 6 =
        (-1 / 450) * y k 3 + (1 / 750) * y k 4 + ((1 / 4) / 40) * y k 5 +
          (-1 / (25 / 10000)) * y k 6 := fun k _ ↦ by
    simpa only [← hy_succ k] using machineToolA_transpose_mulVec_coord (y k)
  simpa [y] using machineTool_recurrence_trivial y
    (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) (hx 6) hstep

/-- The Kalman controllability matrix $[b \mid A b \mid \cdots \mid A^6 b]$ of the machine tool
manipulator has full rank $7$. -/
theorem rank_controllabilityMatrix_machineTool :
    (Matrix.controllabilityMatrix machineToolA machineToolB).rank = 7 := by
  let M := Matrix.controllabilityMatrix machineToolA machineToolB
  let e : Fin 7 ≃ Fin (Fintype.card (Fin 7)) × Fin 1 :=
    { toFun := fun k ↦ (Fin.cast (Fintype.card_fin 7).symm k, 0)
      invFun := fun p ↦ Fin.cast (Fintype.card_fin 7) p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _) }
  let N : Matrix (Fin 7) (Fin 7) ℝ := M.submatrix (Equiv.refl (Fin 7)) e
  have hrank_eq : N.rank = M.rank := Matrix.rank_submatrix M (Equiv.refl (Fin 7)) e
  have hker : ∀ x : Fin 7 → ℝ, Nᵀ *ᵥ x = 0 → x = 0 := by
    intro x hNx
    refine machineTool_transpose_ker_trivial x fun k ↦ ?_
    have hk : (Nᵀ *ᵥ x) k = 0 := congrFun hNx k
    have hdot : (Nᵀ *ᵥ x) k = 400 * ((machineToolAᵀ ^ (k : ℕ)) *ᵥ x) 6 := by
      have h1 : (Nᵀ *ᵥ x) k = x ⬝ᵥ ((machineToolA ^ (k : ℕ)) *ᵥ fun j ↦ machineToolB j 0) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, N, e, M,
          Matrix.submatrix_apply, Equiv.refl_apply, Equiv.coe_fn_mk,
          Matrix.controllabilityMatrix_apply, Fin.val_cast, Matrix.mul_apply, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [h1, ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_pow]
      simp only [dotProduct, Fin.sum_univ_seven, machineToolB_apply]
      norm_num
    rw [hdot] at hk
    linarith only [hk]
  have hinj : Function.Injective Nᵀ.mulVec := fun x₁ x₂ h ↦ by
    have hsub : Nᵀ *ᵥ (x₁ - x₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    exact sub_eq_zero.mp (hker (x₁ - x₂) hsub)
  have hNT : Nᵀ.rank = 7 := (Matrix.rank_eq_card_iff_mulVec_injective Nᵀ).mpr hinj
  rw [← hrank_eq, ← Matrix.rank_transpose N, hNT]

/-- The machine tool manipulator pair `(machineToolA, machineToolB)` is controllable. -/
theorem isControllable_machineTool :
    Matrix.IsControllable machineToolA machineToolB :=
  (Matrix.controllabilityRank_eq_card_iff_isControllable machineToolA machineToolB).mp
    ((Matrix.controllabilityRank_eq_rank machineToolA machineToolB).trans
      rank_controllabilityMatrix_machineTool)

/-- On the paper time horizon $[0, 0.0522]$, the continuous-time machine tool manipulator control
system is controllable. -/
theorem isContinuousControllableOn_machineTool :
    Matrix.IsContinuousControllableOn (fun _ ↦ machineToolA) (fun _ ↦ machineToolB)
      0 machineToolTf :=
  (Matrix.isContinuousControllableOn_const_iff machineToolTf_pos).mpr isControllable_machineTool

end MachineToolManipulator

end Papers.arxiv_2401_08176
