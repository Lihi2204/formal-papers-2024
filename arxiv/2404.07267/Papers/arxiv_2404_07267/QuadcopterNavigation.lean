module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Amiri, Mehdi Hosseinzadeh,
   "Closed-Loop Model Identification and MPC-based Navigation of Quadcopters: A Case Study of
   Parrot Bebop 2", arXiv:2404.07267 (v1), https://arxiv.org/abs/2404.07267v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07267.QuadcopterMPC
public import PaperLib.Optimization.Control.Riccati.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Experimental Navigation Trajectories and Errata Witnesses for Parrot Bebop 2 MPC

Formalization of the experimental setting, hover-to-target navigation, piecewise-constant and
3D lemniscate of Bernoulli reference trajectories (Sections 3.6–3.7), and compiling counterexamples
on genuine LTI and `SteadyStateMPC.TrackingPlant` carriers witnessing the statement discrepancies in
Mohsen Amiri and Mehdi Hosseinzadeh, *"Closed-Loop Model Identification and MPC-based Navigation of
Quadcopters: A Case Study of Parrot Bebop 2"*, `arXiv:2404.07267v1`, under standard Lean axioms.

## Main declarations

- **Hover-to-target feasibility and steady-state optimality (Section 3.6)**:
  `isFeasible_bebop2MPCPlant_zero`, `bebop2MPC_exists_closedLoopOptimalSeq_of_hover`,
  `isOptimal_bebop2MPCPlant_steady_state`.
- **Piecewise-constant setpoint tracking (Section 3.7)**:
  `piecewiseConstantRef`, `piecewiseConstantRef_zero`, `piecewiseConstantRef_succ`,
  `piecewiseConstantRef_mem_range`, `piecewiseConstantRef_eq_of_lt_first`,
  `piecewiseConstantRef_eq_of_mem_Ico`, `bebop2ExperimentSwitchingTimes`,
  `bebop2ExperimentSetpoints`, `bebop2ExperimentPiecewiseRef`.
- **3D lemniscate of Bernoulli reference trajectory (Section 3.7)**:
  `lemniscateBernoulliRef`, `lemniscateBernoulliRef_z`, `lemniscateBernoulliRef_zero`,
  `lemniscateBernoulliRef_quartic`, `lemniscateBernoulliRef_periodic`,
  `lemniscateBernoulliRef_bound`, `contDiff_lemniscateBernoulliRef`, `bebop2LemniscateRef`.
- **Compiling errata counterexamples (`arXiv:2404.07267v1`, Sections 3.2, 3.4, and 3.5)**:
  `controllable_observable_no_steadyState_counterexample`,
  `scalarErratumPlant`, `isWellPosed_scalarErratumPlant`,
  `terminalPredControl_missing_B_counterexample`,
  `injective_bebop2TerminalGain_mul_bebop2M`,
  `bebop2MPC_direct_target_substitution_infeasible`.

## Source correspondence

Corresponds to Subsections 3.6 and 3.7 of `arXiv:2404.07267v1`, together with formal verification of
the discrepancies in Subsections 3.2, 3.4, and 3.5:

- Experimental hover-to-target navigation (Section 3.6): `isFeasible_bebop2MPCPlant_zero`,
  `bebop2MPC_exists_closedLoopOptimalSeq_of_hover`, and `isOptimal_bebop2MPCPlant_steady_state`.
- Piecewise-constant reference tracking (Section 3.7, Fig. 6): `piecewiseConstantRef`,
  `bebop2ExperimentSwitchingTimes`, `bebop2ExperimentSetpoints`, and
  `bebop2ExperimentPiecewiseRef`.
- 3D lemniscate of Bernoulli trajectory tracking at $z = 1.5\text{ m}$ (Section 3.7, Fig. 7):
  `lemniscateBernoulliRef`, `lemniscateBernoulliRef_quartic`, `lemniscateBernoulliRef_periodic`,
  `lemniscateBernoulliRef_bound`, `contDiff_lemniscateBernoulliRef`, and `bebop2LemniscateRef`.
- Errata counterexamples: `controllable_observable_no_steadyState_counterexample` (Section 3.2,
  Footnote 1), `terminalPredControl_missing_B_counterexample` (Section 3.4, Eq. `(12)` and
  Theorem 3.1 proof), and `bebop2MPC_direct_target_substitution_infeasible` (Section 3.5,
  Eq. `(18)`).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical statements, exact source citations,
and repaired theorems for all compiled-source discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2404_07267

open Filter Matrix Topology

/-! ### Section 3.6: Hover-to-Target Navigation and Steady-State Optimality -/

/-- The origin hover state `x = 0` with zero artificial parameter `θ = 0` and zero control sequence
`u = 0` is feasible for `bebop2MPCPlant`. -/
theorem isFeasible_bebop2MPCPlant_zero :
    SteadyStateMPC.IsFeasible bebop2MPCPlant 0 0 0 := by
  simpa using isFeasible_bebop2MPCPlant_steady_state 0

/-- Starting from hover at the origin `x 0 = 0`, for **any** 3D target setpoint `r : Fin 3 → ℝ`,
there exists an infinite-horizon sequence of globally optimal Parrot Bebop 2 MPC solutions steering
`x k → bebop2DesiredState r`, `u k 0 → 0`, and `bebop2Cd *ᵥ x k → r` while respecting
`quadcopterInputSet` at every step. -/
theorem bebop2MPC_exists_closedLoopOptimalSeq_of_hover (r : Fin 3 → ℝ) :
    ∃ (x : ℕ → Fin 6 → ℝ) (θ : ℕ → Fin 3 → ℝ) (u : ℕ → Fin bebop2Horizon → (Fin 3 → ℝ)),
      x 0 = 0 ∧
      (∀ k, SteadyStateMPC.IsOptimal bebop2MPCPlant r (bebop2DesiredState r) 0
        (x k) (θ k) (u k)) ∧
      (∀ k, x (k + 1) = bebop2Ad *ᵥ x k + bebop2Bd *ᵥ u k 0) ∧
      Tendsto x atTop (𝓝 (bebop2DesiredState r)) ∧
      Tendsto (fun k ↦ u k 0) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ bebop2Cd *ᵥ x k) atTop (𝓝 r) ∧
      ∀ k s, u k s ∈ quadcopterInputSet :=
  bebop2MPC_exists_closedLoopOptimalSeq r ⟨0, 0, isFeasible_bebop2MPCPlant_zero⟩

/-- At the desired equilibrium `bebop2DesiredState r`, the parameter `θ = r` and zero control
sequence `u = 0` are globally optimal for `bebop2MPCPlant`. -/
theorem isOptimal_bebop2MPCPlant_steady_state (r : Fin 3 → ℝ) :
    SteadyStateMPC.IsOptimal bebop2MPCPlant r (bebop2DesiredState r) 0
      (bebop2DesiredState r) r 0 := by
  have hwp := isWellPosed_bebop2MPCPlant
  have hL : bebop2MPCPlant.L *ᵥ r = r := bebop2L_mulVec r
  have hW : bebop2MPCPlant.W *ᵥ r = 0 := bebop2W_mulVec r
  have hM : bebop2MPCPlant.M *ᵥ r = bebop2DesiredState r :=
    (bebop2DesiredState_eq_mulVec r).symm
  have hu0 : bebop2MPCPlant.W *ᵥ r ∈ bebop2MPCPlant.U := by
    rw [hW]
    exact zero_mem_quadcopterInputSet
  have hopt := SteadyStateMPC.isOptimal_steady_state hwp.posSemidef_Qx
    hwp.posDef_Qu.posSemidef hwp.posSemidef_QN hwp.posDef_Qr.posSemidef
    hwp.posSemidef_Qfx hwp.posSemidef_Qfu hwp.steady_state_eq (θ := r)
    hu0 (interior_subset (steady_state_mem_interior_bebop2TerminalSet r))
  rw [hL, hW, hM, ← Pi.zero_def] at hopt
  exact hopt

/-! ### Section 3.7: Piecewise-Constant Setpoints and 3D Lemniscate of Bernoulli -/

/-- Piecewise-constant 3D position reference trajectory with `n` switching instants
`times : Fin n → ℝ` and `n + 1` constant setpoints `setpoints : Fin (n + 1) → Fin 3 → ℝ`. -/
noncomputable def piecewiseConstantRef :
    {n : ℕ} → (Fin n → ℝ) → (Fin (n + 1) → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ
  | 0, _, setpoints, _ => setpoints 0
  | _ + 1, times, setpoints, t =>
      if t < times 0 then setpoints 0
      else piecewiseConstantRef (fun i ↦ times i.succ) (fun i ↦ setpoints i.succ) t

/-- Base case of `piecewiseConstantRef` with zero switching instants. -/
@[simp, grind =]
lemma piecewiseConstantRef_zero (times : Fin 0 → ℝ) (setpoints : Fin 1 → Fin 3 → ℝ) (t : ℝ) :
    piecewiseConstantRef times setpoints t = setpoints 0 :=
  rfl

/-- Recursive step of `piecewiseConstantRef` with `n + 1` switching instants. -/
@[simp, grind =]
lemma piecewiseConstantRef_succ {n : ℕ} (times : Fin (n + 1) → ℝ)
    (setpoints : Fin (n + 2) → Fin 3 → ℝ) (t : ℝ) :
    piecewiseConstantRef times setpoints t =
      if t < times 0 then setpoints 0
      else piecewiseConstantRef (fun i ↦ times i.succ) (fun i ↦ setpoints i.succ) t :=
  rfl

/-- Every value of `piecewiseConstantRef times setpoints t` belongs to the finite family
`Set.range setpoints`. -/
theorem piecewiseConstantRef_mem_range {n : ℕ} (times : Fin n → ℝ)
    (setpoints : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) :
    ∃ i : Fin (n + 1), piecewiseConstantRef times setpoints t = setpoints i := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rw [piecewiseConstantRef_succ]
    split_ifs with h
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := ih (fun j ↦ times j.succ) (fun j ↦ setpoints j.succ)
      exact ⟨i.succ, hi⟩

/-- Before the first switching instant `times 0`, `piecewiseConstantRef` equals `setpoints 0`. -/
theorem piecewiseConstantRef_eq_of_lt_first {n : ℕ} (times : Fin (n + 1) → ℝ)
    (setpoints : Fin (n + 2) → Fin 3 → ℝ) {t : ℝ} (ht : t < times 0) :
    piecewiseConstantRef times setpoints t = setpoints 0 := by
  rw [piecewiseConstantRef_succ]
  split_ifs
  rfl

/-- On each half-open switching interval `[times i.castSucc, times i.succ)` of a monotone
switching schedule, `piecewiseConstantRef` equals `setpoints i.succ.castSucc`. -/
theorem piecewiseConstantRef_eq_of_mem_Ico {n : ℕ} {times : Fin (n + 1) → ℝ}
    (htimes : Monotone times) (setpoints : Fin (n + 2) → Fin 3 → ℝ)
    {i : Fin n} {t : ℝ} (hlo : times i.castSucc ≤ t) (hhi : t < times i.succ) :
    piecewiseConstantRef times setpoints t = setpoints i.succ.castSucc := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [piecewiseConstantRef_succ]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr ((htimes (Fin.zero_le i.castSucc)).trans hlo))
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact piecewiseConstantRef_eq_of_lt_first
          (fun a ↦ times a.succ) (fun a ↦ setpoints a.succ) hhi
      · exact ih (fun a b hab ↦ htimes (Nat.succ_le_succ hab))
          (fun a ↦ setpoints a.succ) hlo hhi

/-- On the final interval `[times (Fin.last n), ∞)` of a monotone switching schedule,
`piecewiseConstantRef` equals `setpoints (Fin.last (n + 1))`. -/
theorem piecewiseConstantRef_eq_of_last_le {n : ℕ} {times : Fin (n + 1) → ℝ}
    (htimes : Monotone times) (setpoints : Fin (n + 2) → Fin 3 → ℝ)
    {t : ℝ} (hlo : times (Fin.last n) ≤ t) :
    piecewiseConstantRef times setpoints t = setpoints (Fin.last (n + 1)) := by
  induction n with
  | zero =>
    rw [piecewiseConstantRef_succ]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hlo)
    · rfl
  | succ n ih =>
    rw [piecewiseConstantRef_succ]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr ((htimes (Fin.zero_le (Fin.last (n + 1)))).trans hlo))
    · exact ih (fun a b hab ↦ htimes (Nat.succ_le_succ hab))
        (fun a ↦ setpoints a.succ) hlo

/-- Switching abscissae (read from the plotted horizontal axis of Figure 6) for the five-segment
piecewise-constant navigation experiment in Section 3.7. -/
def bebop2ExperimentSwitchingTimes : Fin 4 → ℝ :=
  ![0.64, 1.28, 1.87, 2.57]

/-- Five experimental 3D position setpoints (in meters) for the piecewise-constant navigation
experiment in Section 3.7. -/
def bebop2ExperimentSetpoints : Fin 5 → Fin 3 → ℝ :=
  ![![0.5, 1.5, 1.0],
    ![-0.5, 1.5, 1.0],
    ![-0.5, 1.5, 2.5],
    ![0.5, -1.0, 1.0],
    ![0.0, 0.0, 1.0]]

/-- Piecewise-constant 3D position reference trajectory used in the Section 3.7 navigation
experiment. -/
noncomputable def bebop2ExperimentPiecewiseRef (t : ℝ) : Fin 3 → ℝ :=
  piecewiseConstantRef bebop2ExperimentSwitchingTimes bebop2ExperimentSetpoints t

/-- Parametric 3D lemniscate of Bernoulli reference trajectory at constant altitude `z₀`,
half-axis `a`, and angular frequency `ω`:
$p_x^d(t) = \frac{a \sin(\omega t)\cos(\omega t)}{1 + \sin^2(\omega t)}$,
$p_y^d(t) = \frac{a \cos(\omega t)}{1 + \sin^2(\omega t)}$, $p_z^d(t) = z_0$. -/
noncomputable def lemniscateBernoulliRef (a ω z₀ t : ℝ) : Fin 3 → ℝ :=
  ![a * Real.sin (ω * t) * Real.cos (ω * t) / (1 + Real.sin (ω * t) ^ 2),
    a * Real.cos (ω * t) / (1 + Real.sin (ω * t) ^ 2),
    z₀]

/-- Definitional formula for `lemniscateBernoulliRef`. -/
lemma lemniscateBernoulliRef_def (a ω z₀ t : ℝ) :
    lemniscateBernoulliRef a ω z₀ t =
      ![a * Real.sin (ω * t) * Real.cos (ω * t) / (1 + Real.sin (ω * t) ^ 2),
        a * Real.cos (ω * t) / (1 + Real.sin (ω * t) ^ 2),
        z₀] :=
  rfl

/-- Constant altitude property `lemniscateBernoulliRef a ω z₀ t 2 = z₀`. -/
@[simp, grind =]
lemma lemniscateBernoulliRef_z (a ω z₀ t : ℝ) :
    lemniscateBernoulliRef a ω z₀ t 2 = z₀ :=
  rfl

/-- Initial value `lemniscateBernoulliRef a ω z₀ 0 = ![0, a, z₀]`. -/
@[simp]
lemma lemniscateBernoulliRef_zero (a ω z₀ : ℝ) :
    lemniscateBernoulliRef a ω z₀ 0 = ![0, a, z₀] := by
  ext i
  fin_cases i <;> simp [lemniscateBernoulliRef]

/-- Exact implicit quartic equation of the lemniscate of Bernoulli in the horizontal $(X, Y)$
plane: $((p_x^d(t))^2 + (p_y^d(t))^2)^2 = a^2 ((p_y^d(t))^2 - (p_x^d(t))^2)$. -/
theorem lemniscateBernoulliRef_quartic (a ω z₀ t : ℝ) :
    (lemniscateBernoulliRef a ω z₀ t 0 ^ 2 + lemniscateBernoulliRef a ω z₀ t 1 ^ 2) ^ 2 =
      a ^ 2 * (lemniscateBernoulliRef a ω z₀ t 1 ^ 2 -
        lemniscateBernoulliRef a ω z₀ t 0 ^ 2) := by
  have hden : (1 + Real.sin (ω * t) ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [lemniscateBernoulliRef, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  rw [← Real.cos_sq' (ω * t)]
  ring

/-- Periodicity of `lemniscateBernoulliRef a ω z₀` with period `2 * Real.pi / ω` for `ω ≠ 0`. -/
theorem lemniscateBernoulliRef_periodic (a ω z₀ t : ℝ) (hω : ω ≠ 0) :
    lemniscateBernoulliRef a ω z₀ (t + 2 * Real.pi / ω) =
      lemniscateBernoulliRef a ω z₀ t := by
  have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
    field_simp
  simp only [lemniscateBernoulliRef, harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Uniform horizontal spatial bounds `|p_x^d(t)| ≤ |a| / 2` and `|p_y^d(t)| ≤ |a|` along
`lemniscateBernoulliRef`. -/
theorem lemniscateBernoulliRef_bound (a ω z₀ t : ℝ) :
    |lemniscateBernoulliRef a ω z₀ t 0| ≤ |a| / 2 ∧
      |lemniscateBernoulliRef a ω z₀ t 1| ≤ |a| := by
  set s := Real.sin (ω * t)
  set c := Real.cos (ω * t)
  have hden : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * t)
  refine ⟨?_, ?_⟩
  · have h2sc : 2 * |s * c| ≤ 1 + s ^ 2 := by
      have hsq : 0 ≤ (|s| - |c|) ^ 2 := sq_nonneg _
      have habs : 2 * |s * c| ≤ s ^ 2 + c ^ 2 := by
        rw [abs_mul, ← sq_abs s, ← sq_abs c]
        linarith
      linarith [sq_nonneg s]
    simp only [lemniscateBernoulliRef, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    calc |a * s * c| * 2
        = |a| * (2 * |s * c|) := by
            rw [mul_assoc a s c, abs_mul a (s * c)]
            ring
      _ ≤ |a| * (1 + s ^ 2) := mul_le_mul_of_nonneg_left h2sc (abs_nonneg a)
  · have hc_le : |c| ≤ 1 + s ^ 2 := by
      have hc1 : |c| ≤ 1 := Real.abs_cos_le_one (ω * t)
      linarith [sq_nonneg s]
    simp only [lemniscateBernoulliRef, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    calc |a * c|
        = |a| * |c| := abs_mul a c
      _ ≤ |a| * (1 + s ^ 2) := mul_le_mul_of_nonneg_left hc_le (abs_nonneg a)

/-- Infinite differentiability (`ContDiff ℝ ⊤`) of `lemniscateBernoulliRef a ω z₀`. -/
theorem contDiff_lemniscateBernoulliRef (a ω z₀ : ℝ) :
    ContDiff ℝ ⊤ (lemniscateBernoulliRef a ω z₀) := by
  rw [contDiff_pi]
  intro i
  have hsin : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.sin (ω * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hcos : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (ω * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hden : ContDiff ℝ ⊤ (fun t : ℝ ↦ 1 + Real.sin (ω * t) ^ 2) :=
    contDiff_const.add (hsin.pow 2)
  have hne : ∀ t : ℝ, 1 + Real.sin (ω * t) ^ 2 ≠ 0 := fun t ↦ by positivity
  fin_cases i
  · exact ((contDiff_const.mul hsin).mul hcos).div hden hne
  · exact (contDiff_const.mul hcos).div hden hne
  · exact contDiff_const

/-- Parrot Bebop 2 3D lemniscate of Bernoulli trajectory at constant altitude
$p_z^d(t) = 1.5\text{ m}$ (Section 3.7, Fig. 7). -/
noncomputable def bebop2LemniscateRef (a ω t : ℝ) : Fin 3 → ℝ :=
  lemniscateBernoulliRef a ω 1.5 t

/-! ### Compiling Counterexamples for `arXiv:2404.07267v1` Discrepancies -/

/-- Counterexample for Section 3.2, Footnote 1: a genuine 2-state, 1-input, 1-output LTI system
`(A_ex, B_ex, C_ex)` that is both Kalman controllable and Kalman observable, yet every steady-state
equilibrium `x_f = A_ex *ᵥ x_f + B_ex *ᵥ u_f` yields `C_ex *ᵥ x_f = 0 ≠ 1`. -/
theorem controllable_observable_no_steadyState_counterexample :
    let A_ex : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
    let B_ex : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![1]]
    let C_ex : Matrix (Fin 1) (Fin 2) ℝ := ![![1, -1]]
    Matrix.IsControllable A_ex B_ex ∧
      Matrix.IsObservable A_ex C_ex ∧
      ¬ ∃ (x_f : Fin 2 → ℝ) (u_f : Fin 1 → ℝ),
        x_f = A_ex *ᵥ x_f + B_ex *ᵥ u_f ∧ (fun _ : Fin 1 ↦ (1 : ℝ)) = C_ex *ᵥ x_f := by
  intro A_ex B_ex C_ex
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.isControllable_iff]
    refine top_unique fun x _ ↦ ?_
    let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then x 0 else x 1
    have hx : Matrix.forcedResponseLinearMap A_ex B_ex 2 u = x := by
      rw [Matrix.forcedResponseLinearMap_apply, Matrix.controlTrajectory_succ,
        Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, Matrix.mulVec_zero, zero_add]
      ext i
      fin_cases i <;>
        simp [A_ex, B_ex, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact Matrix.reachableSubmoduleUpTo_le_reachableSubmodule A_ex B_ex 2
      (by rw [← Matrix.range_forcedResponseLinearMap]; exact ⟨u, hx⟩)
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congrFun (hx 0) 0
    have h1 := congrFun (hx 1) 0
    rw [pow_zero, Matrix.mul_one] at h0
    rw [pow_one, ← Matrix.mulVec_mulVec] at h1
    have hA : A_ex *ᵥ x = ![x 1, 0] := by
      ext i; fin_cases i <;> simp [A_ex, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hA] at h1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C_ex, Pi.zero_apply] at h0 h1
    norm_num at h0 h1
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  · rintro ⟨x_f, u_f, hx, hr⟩
    have hx0 := congrFun hx 0
    have hr0 := congrFun hr 0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      A_ex, B_ex, C_ex] at hx0 hr0
    norm_num at hx0 hr0
    linarith

/-- Well-posed 1-state, 1-input tracking plant with `A = 1`, `B = 2`, `M = 1`, `W = 0`, `Qx = 4/3`,
`Qu = 4`, and stabilizing DARE solution `QN = 2` (so terminal gain `K = -1/3` and
`A_cl = 1/3`), used to witness the extra `B` factor in Eq. `(12)`. -/
noncomputable def scalarErratumPlant :
    SteadyStateMPC.TrackingPlant (Fin 1) (Fin 1) (Fin 1) (Fin 1) where
  A := 1
  B := (2 : ℝ) • 1
  C := 1
  M := 1
  L := 1
  W := 0
  N := 1
  Qx := (4 / 3 : ℝ) • 1
  Qu := (4 : ℝ) • 1
  QN := (2 : ℝ) • 1
  Qr := 1
  Qfx := 1
  Qfu := 0
  U := Set.univ
  Omega := Set.univ

private lemma scalarErratumPlant_hessian_inv :
    (Matrix.lqrControlHessian scalarErratumPlant.B scalarErratumPlant.Qu
      scalarErratumPlant.QN)⁻¹ = (1 / 12 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hS : Matrix.lqrControlHessian scalarErratumPlant.B scalarErratumPlant.Qu
      scalarErratumPlant.QN = (12 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.lqrControlHessian_def]
    ext i j
    fin_cases i; fin_cases j
    simp [scalarErratumPlant]
    norm_num
  rw [hS]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i; fin_cases j
  simp

/-- `scalarErratumPlant` satisfies `SteadyStateMPC.TrackingPlant.IsWellPosed`. -/
theorem isWellPosed_scalarErratumPlant : scalarErratumPlant.IsWellPosed := by
  rw [SteadyStateMPC.TrackingPlant.isWellPosed_iff]
  have hQN_psd : scalarErratumPlant.QN.PosSemidef :=
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef
  refine ⟨Nat.zero_lt_one, ?_, ?_,
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4 / 3)).posSemidef,
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4),
    hQN_psd, Matrix.PosDef.one, Matrix.PosDef.one.posSemidef, Matrix.PosSemidef.zero,
    ⟨hQN_psd, ?_, ?_⟩⟩
  · ext i j; fin_cases i; fin_cases j; simp [scalarErratumPlant]
  · ext i j; fin_cases i; fin_cases j; simp [scalarErratumPlant]
  · rw [Matrix.riccatiStep_def, scalarErratumPlant_hessian_inv]
    ext i j
    fin_cases i; fin_cases j
    simp [scalarErratumPlant]
    norm_num
  · have hAcl_eq : scalarErratumPlant.A -
        scalarErratumPlant.B *
          Matrix.lqrGain scalarErratumPlant.A scalarErratumPlant.B
            scalarErratumPlant.Qu scalarErratumPlant.QN =
        (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Matrix.lqrGain_def, scalarErratumPlant_hessian_inv]
      ext i j
      fin_cases i; fin_cases j
      simp [scalarErratumPlant]
      norm_num
    rw [hAcl_eq]
    exact Matrix.isSchurStable_smul_one (by norm_num)

/-- Counterexample for Section 3.4, Eq. `(12)` and the Theorem 3.1 proof: at step `ω = 1` from
`x = 0` and `θ = 1` on `scalarErratumPlant`, the formula with `- B K M θ` evaluates to `4/9`,
disagreeing with `terminalPredControl scalarErratumPlant 1 0 1 = 1/9`. -/
theorem terminalPredControl_missing_B_counterexample :
    let K := SteadyStateMPC.terminalGain scalarErratumPlant
    let Acl := SteadyStateMPC.terminalClosedLoopMat scalarErratumPlant
    let x : Fin 1 → ℝ := 0
    let θ : Fin 1 → ℝ := 1
    (K *ᵥ ((Acl ^ 1) *ᵥ x) - K *ᵥ (scalarErratumPlant.B *ᵥ (K *ᵥ (scalarErratumPlant.M *ᵥ θ))) -
        scalarErratumPlant.B *ᵥ (K *ᵥ (scalarErratumPlant.M *ᵥ θ))) ≠
      SteadyStateMPC.terminalPredControl scalarErratumPlant 1 x θ := by
  intro K Acl x θ
  have hK : K = (-1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    change -Matrix.lqrGain scalarErratumPlant.A scalarErratumPlant.B
      scalarErratumPlant.Qu scalarErratumPlant.QN = _
    rw [Matrix.lqrGain_def, scalarErratumPlant_hessian_inv]
    ext i j
    fin_cases i; fin_cases j
    simp [scalarErratumPlant]
    norm_num
  have hAM : scalarErratumPlant.A * scalarErratumPlant.M = scalarErratumPlant.M := by
    ext i j; fin_cases i; fin_cases j; simp [scalarErratumPlant]
  have hB : scalarErratumPlant.B = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  have hM : scalarErratumPlant.M = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
  have htrue : SteadyStateMPC.terminalPredControl scalarErratumPlant 1 x θ =
      (1 / 9 : ℝ) • (1 : Fin 1 → ℝ) := by
    rw [SteadyStateMPC.terminalPredControl_eq_sum_of_W_eq_zero rfl hAM]
    change K *ᵥ ((Acl ^ 1) *ᵥ x) -
        K *ᵥ (∑ j ∈ Finset.range 1,
          (Acl ^ j) *ᵥ (scalarErratumPlant.B *ᵥ (K *ᵥ (scalarErratumPlant.M *ᵥ θ)))) -
        K *ᵥ (scalarErratumPlant.M *ᵥ θ) = (1 / 9 : ℝ) • (1 : Fin 1 → ℝ)
    rw [hK, hB, hM]
    simp only [x, θ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
      Matrix.mulVec_zero, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    fin_cases i
    simp
    norm_num
  intro hEq
  have h0 := congrFun hEq 0
  rw [htrue, hK, hB, hM] at h0
  simp only [x, θ, pow_one, Matrix.mulVec_zero, Matrix.one_mulVec, Matrix.smul_mulVec] at h0
  simp at h0
  norm_num at h0

/-- Injectivity of the steady-state terminal feedback matrix `bebop2TerminalGain * bebop2M` on
`Fin 3 → ℝ`. -/
theorem injective_bebop2TerminalGain_mul_bebop2M :
    Function.Injective (bebop2TerminalGain * bebop2M).mulVec := by
  intro r₁ r₂ hr
  set r := r₁ - r₂
  have hKr : bebop2TerminalGain *ᵥ (bebop2M *ᵥ r) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub, hr, sub_self]
  have hfix : bebop2TerminalClosedLoopMat *ᵥ (bebop2M *ᵥ r) = bebop2M *ᵥ r := by
    change (bebop2Ad + bebop2Bd * bebop2TerminalGain) *ᵥ (bebop2M *ᵥ r) = bebop2M *ᵥ r
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, bebop2Ad_mul_bebop2M,
      ← Matrix.mulVec_mulVec, hKr, Matrix.mulVec_zero, add_zero]
  have hpow : ∀ k : ℕ, (bebop2TerminalClosedLoopMat ^ k) *ᵥ (bebop2M *ᵥ r) = bebop2M *ᵥ r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hfix]
  have hlim : Tendsto (fun k : ℕ ↦ (bebop2TerminalClosedLoopMat ^ k) *ᵥ (bebop2M *ᵥ r))
      atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ M *ᵥ (bebop2M *ᵥ r)) := by
      fun_prop
    simpa [Function.comp_def] using
      (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp isSchurStable_bebop2TerminalClosedLoopMat)
  have hconst : Tendsto (fun _ : ℕ ↦ bebop2M *ᵥ r) atTop (𝓝 0) := hlim.congr hpow
  have hMr : bebop2M *ᵥ r = 0 := (tendsto_nhds_unique hconst tendsto_const_nhds).symm
  exact sub_eq_zero.mp (injective_bebop2M_mulVec (hMr.trans (Matrix.mulVec_zero bebop2M).symm))

/-- Counterexample for Section 3.5, Eq. `(18)`: at the Parrot Bebop 2 steady state
`(x, u) = (0, 0)`, there exists a target `r : Fin 3 → ℝ` for which the direct substitution `(r, 0)`
violates the terminal constraint `(0, r) ∈ bebop2TerminalSet` and is therefore infeasible for
`bebop2MPCPlant`. -/
theorem bebop2MPC_direct_target_substitution_infeasible :
    ∃ r : Fin 3 → ℝ,
      SteadyStateMPC.IsFeasible bebop2MPCPlant 0 0 0 ∧
        ¬ SteadyStateMPC.IsFeasible bebop2MPCPlant 0 r 0 := by
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  let v₀ : Fin 3 → ℝ := (bebop2TerminalGain * bebop2M) *ᵥ e₀
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    have he₀ : e₀ = 0 := injective_bebop2TerminalGain_mul_bebop2M (by simpa [v₀] using h)
    have h0 := congrFun he₀ 0
    simp [e₀] at h0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv₀_ne
  let c : ℝ := 1 / |v₀ i|
  let r : Fin 3 → ℝ := c • e₀
  refine ⟨r, isFeasible_bebop2MPCPlant_zero, fun hfeas ↦ ?_⟩
  have hterm := hfeas.terminal_mem
  have hpred0 : SteadyStateMPC.predState bebop2MPCPlant 0 (0 : Fin bebop2Horizon → Fin 3 → ℝ)
      bebop2Horizon = 0 := by
    have hM0 : bebop2MPCPlant.M *ᵥ (0 : Fin 3 → ℝ) = 0 := Matrix.mulVec_zero _
    have hW0 : (fun _ : Fin bebop2MPCPlant.N ↦ bebop2MPCPlant.W *ᵥ (0 : Fin 3 → ℝ)) = 0 := by
      ext s j
      simp
    have hss := SteadyStateMPC.predState_steady_state isWellPosed_bebop2MPCPlant.steady_state_eq
      (0 : Fin 3 → ℝ) le_rfl
    rw [hM0, hW0] at hss
    exact hss
  change (SteadyStateMPC.predState bebop2MPCPlant 0 (0 : Fin bebop2Horizon → Fin 3 → ℝ)
    bebop2Horizon, r) ∈ bebop2TerminalSet at hterm
  rw [hpred0, mem_bebop2TerminalSet_iff] at hterm
  have hu0 := hterm 0 (Nat.zero_le bebop2OmegaStar)
  have hu0_eq : SteadyStateMPC.terminalPredControl bebop2MPCPlant 0 0 r = -(c • v₀) := by
    have hss := isWellPosed_bebop2MPCPlant.steady_state_eq
    rw [SteadyStateMPC.terminalPredControl_eq hss]
    change bebop2TerminalGain *ᵥ ((bebop2TerminalClosedLoopMat ^ 0) *ᵥ (0 - bebop2M *ᵥ r)) +
      bebop2W *ᵥ r = -(c • v₀)
    rw [pow_zero, Matrix.one_mulVec, zero_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      bebop2W_mulVec, add_zero]
    dsimp only [v₀, r]
    rw [Matrix.mulVec_smul]
  rw [hu0_eq, mem_quadcopterInputSet_iff] at hu0
  have habs_i : |(c • v₀) i| = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos one_pos (abs_pos.mpr hi)),
      one_div_mul_cancel (abs_ne_zero.mpr hi)]
  fin_cases i
  · have h0 : |(c • v₀) 0| ≤ 6e-2 := by simpa using hu0.1
    have h1 : |(c • v₀) 0| = 1 := habs_i
    linarith
  · have h0 : |(c • v₀) 1| ≤ 6e-2 := by simpa using hu0.2.1
    have h1 : |(c • v₀) 1| = 1 := habs_i
    linarith
  · have h0 : |(c • v₀) 2| ≤ 0.6 := by simpa using hu0.2.2
    have h1 : |(c • v₀) 2| = 1 := habs_i
    linarith

end Papers.arxiv_2404_07267
