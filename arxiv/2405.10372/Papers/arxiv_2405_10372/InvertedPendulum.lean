module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianglin Lan, "Efficient model predictive
   control for nonlinear systems modelled by deep neural networks", arXiv:2405.10372 (v1),
   https://arxiv.org/abs/2405.10372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10372.RelaxationsAndComparison
public import PaperLib.Optimization.Control.Controllability.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inverted Pendulum Benchmark System, Controllability, and Non-Vacuity Witnesses

Formalizes Section 5 (`sections/simulation.tex`) of `arXiv:2405.10372v1`:
- Discrete-time inverted pendulum dynamics (`\eqref{sim:sys1}`) and its reformulation into the
  affine-plus-nonlinearity state-space model (`\eqref{sim:sys2}`) with matrices `(A, B, D, C)`
  and nonlinearity `f(x) = g sin(x₁) - c x₂ / (m l)`.
- Proof of controllability of `(A, B)` for nonzero sampling time, mass, and length.
- Simulation parameters (`t_s = 0.1`, `m = 1`, `l = 1`, `g = 9.8`, `c = 0.01`), box constraints
  `|u| ≤ 3`, `|x| ≤ [π/2, 5]ᵀ`, and positive definiteness of the LQR/MPC weight matrices
  `R_s = 1`, `Q = diag(10⁵, 10²)`, `R = 1`, `Φ = 100`.
- Intended-domain joint non-vacuity witness on a concrete 3-layer ReLU neural network
  (`3 → 2 → 1`) over horizon `N = 2`, together with compiling counterexamples illustrating the
  errata documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2405.10372».pendulumDirectStep`, `Papers.«arxiv-2405.10372».pendulumA`,
  `Papers.«arxiv-2405.10372».pendulumB`, `Papers.«arxiv-2405.10372».pendulumD`,
  `Papers.«arxiv-2405.10372».pendulumC`, `Papers.«arxiv-2405.10372».pendulumNonlinearity`:
  inverted pendulum dynamics and state-space matrices (`\eqref{sim:sys1}`–`\eqref{sim:sys2}`).
- `Papers.«arxiv-2405.10372».pendulum_reformulation_eq`: exact identity between
  `\eqref{sim:sys1}` and `\eqref{sim:sys2}`.
- `Papers.«arxiv-2405.10372».pendulum_controllable`: controllability of `(pendulumA, pendulumB)`.
- `Papers.«arxiv-2405.10372».pendulum_weights_posDef`: positive definiteness of `Q, R, R_s, Φ`.
- `Papers.«arxiv-2405.10372».exists_pendulum_mpc_feasible`: joint intended-domain non-vacuity
  witness for the original, MIP, and LR MPC formulations.

## Source correspondence

- `sections/simulation.tex`, `\eqref{sim:sys1}`–`\eqref{sim:sys2}` and lines 1–36
  (`arXiv:2405.10372v1`).
-/

public section

namespace Papers.arxiv_2405_10372

open NeuralNetwork

/-! ### Discrete-Time Inverted Pendulum Model (`\eqref{sim:sys1}`, `\eqref{sim:sys2}`) -/

/-- Direct discrete-time inverted pendulum state update (`\eqref{sim:sys1}`):
`x₁(t+1) = x₁(t) + t_s x₂(t)`,
`x₂(t+1) = x₂(t) + (t_s g sin(x₁(t)))/l - (t_s c x₂(t))/(m l²) + (t_s u(t))/(m l²)`. -/
noncomputable def pendulumDirectStep (ts m l g c : ℝ) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    Fin 2 → ℝ :=
  ![x 0 + ts * x 1,
    x 1 + ts * g * Real.sin (x 0) / l - ts * c * x 1 / (m * l ^ 2) + ts * u 0 / (m * l ^ 2)]

/-- Direct inverted pendulum measured output `y(t) = x₁(t)` (`\eqref{sim:sys1}`). -/
def pendulumDirectOutput (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  ![x 0]

/-- State transition matrix `A = [[1, t_s], [0, 1]]` of the inverted pendulum
(`\eqref{sim:sys2}`). -/
def pendulumA (ts : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, ts], ![0, 1]]

/-- Control input matrix `B = [[0], [t_s / (m l²)]]` (`\eqref{sim:sys2}`). -/
noncomputable def pendulumB (ts m l : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  ![![0], ![ts / (m * l ^ 2)]]

/-- Nonlinearity coupling matrix `D = [[0], [t_s / l]]` (`\eqref{sim:sys2}`). -/
noncomputable def pendulumD (ts l : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  ![![0], ![ts / l]]

/-- Output measurement matrix `C = [1, 0]` (`\eqref{sim:sys2}`). -/
def pendulumC : Matrix (Fin 1) (Fin 2) ℝ :=
  ![![1, 0]]

/-- Unknown nonlinear friction-gravity term `f(x) = g sin(x₁) - c x₂ / (m l)`
(`sections/simulation.tex`, line 31). -/
noncomputable def pendulumNonlinearity (m l g c : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  g * Real.sin (x 0) - c * x 1 / (m * l)

/-- Exact equivalence between the direct discrete-time pendulum equations `\eqref{sim:sys1}` and
the affine-plus-nonlinearity reformulation `\eqref{sim:sys2}` whenever `l ≠ 0`. -/
theorem pendulum_reformulation_eq {ts m l g c : ℝ} (hl : l ≠ 0)
    (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    (pendulumA ts).mulVec x + (pendulumB ts m l).mulVec u +
        (pendulumD ts l).mulVec ![pendulumNonlinearity m l g c x] =
      pendulumDirectStep ts m l g c x u ∧
    pendulumC.mulVec x = pendulumDirectOutput x := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    · simp only [pendulumA, pendulumB, pendulumD, pendulumDirectStep,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.add_apply]
      ring
    · simp only [pendulumA, pendulumB, pendulumD, pendulumDirectStep, pendulumNonlinearity,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.add_apply]
      field_simp [hl]
      ring
  · ext j
    fin_cases j
    simp only [pendulumC, pendulumDirectOutput, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Controllability of `(pendulumA ts, pendulumB ts m l)` whenever `t_s ≠ 0`, `m ≠ 0`, and
`l ≠ 0` (`sections/preliminary.tex`, line 10). -/
theorem pendulum_controllable {ts m l : ℝ} (hts : ts ≠ 0) (hm : m ≠ 0) (hl : l ≠ 0) :
    Matrix.IsControllable (pendulumA ts) (pendulumB ts m l) := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card]
  simp only [Fintype.card_fin]
  rw [eq_top_iff]
  intro v _
  set R₂ := Matrix.reachableSubmoduleUpTo (pendulumA ts) (pendulumB ts m l) 2
  have h0 : ((pendulumA ts) ^ 0 * pendulumB ts m l).mulVec (![1] : Fin 1 → ℝ) ∈ R₂ :=
    Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega : 0 < 2) _
  have h1 : ((pendulumA ts) ^ 1 * pendulumB ts m l).mulVec (![1] : Fin 1 → ℝ) ∈ R₂ :=
    Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega : 1 < 2) _
  have hv0 : ((pendulumA ts) ^ 0 * pendulumB ts m l).mulVec (![1] : Fin 1 → ℝ) =
      ![0, ts / (m * l ^ 2)] := by
    rw [pow_zero, Matrix.one_mul]
    ext i
    fin_cases i <;>
      simp [pendulumB, Matrix.mulVec, dotProduct]
  have hv1 : ((pendulumA ts) ^ 1 * pendulumB ts m l).mulVec (![1] : Fin 1 → ℝ) =
      ![ts ^ 2 / (m * l ^ 2), ts / (m * l ^ 2)] := by
    rw [pow_one, ← Matrix.mulVec_mulVec]
    have hB1 : (pendulumB ts m l).mulVec (![1] : Fin 1 → ℝ) = ![0, ts / (m * l ^ 2)] := by
      simpa [pow_zero, Matrix.one_mul] using hv0
    rw [hB1]
    ext i
    fin_cases i
    · simp [pendulumA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sq]; ring
    · simp [pendulumA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hv0] at h0
  rw [hv1] at h1
  have hdiff : (![ts ^ 2 / (m * l ^ 2), 0] : Fin 2 → ℝ) ∈ R₂ := by
    have hsub := R₂.sub_mem h1 h0
    convert hsub using 1
    ext i
    fin_cases i <;> simp
  have hden1 : ts ^ 2 / (m * l ^ 2) ≠ 0 := div_ne_zero (pow_ne_zero 2 hts)
    (mul_ne_zero hm (pow_ne_zero 2 hl))
  have hden2 : ts / (m * l ^ 2) ≠ 0 := div_ne_zero hts (mul_ne_zero hm (pow_ne_zero 2 hl))
  have hterm1 : (v 0 / (ts ^ 2 / (m * l ^ 2))) • (![ts ^ 2 / (m * l ^ 2), 0] : Fin 2 → ℝ) ∈ R₂ :=
    R₂.smul_mem _ hdiff
  have hterm2 : (v 1 / (ts / (m * l ^ 2))) • (![0, ts / (m * l ^ 2)] : Fin 2 → ℝ) ∈ R₂ :=
    R₂.smul_mem _ h0
  have hsum := R₂.add_mem hterm1 hterm2
  convert hsum using 1
  ext i
  fin_cases i
  · simp [div_mul_cancel₀ _ hden1]
  · simp [div_mul_cancel₀ _ hden2]

/-! ### Simulation Parameters and Weight Matrices (`sections/simulation.tex`, lines 9, 35) -/

/-- Simulation sampling time `t_s = 0.1 s`. -/
noncomputable def pendulumTs : ℝ := 1 / 10

/-- Simulation pendulum mass `m = 1`. -/
def pendulumMass : ℝ := 1

/-- Simulation pendulum length `l = 1`. -/
def pendulumLength : ℝ := 1

/-- Simulation gravitational acceleration `g = 9.8`. -/
noncomputable def pendulumGravity : ℝ := 49 / 5

/-- Simulation rotational friction coefficient `c = 0.01`. -/
noncomputable def pendulumFriction : ℝ := 1 / 100

/-- Lower state constraint bound `x̲ = [-π/2, -5]ᵀ`. -/
noncomputable def pendulumXLower : Fin 2 → ℝ := ![-Real.pi / 2, -5]

/-- Upper state constraint bound `x̄ = [π/2, 5]ᵀ`. -/
noncomputable def pendulumXUpper : Fin 2 → ℝ := ![Real.pi / 2, 5]

/-- Lower control constraint bound `u̲ = [-3]`. -/
def pendulumULower : Fin 1 → ℝ := ![-3]

/-- Upper control constraint bound `ū = [3]`. -/
def pendulumUUpper : Fin 1 → ℝ := ![3]

/-- Steady-state input weight `R_s = [1]`. -/
def pendulumRs : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Stage state weight `Q = diag(10⁵, 10²)`. -/
def pendulumQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![100000, 100]

/-- Stage input weight `R = [1]`. -/
def pendulumR : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Enhanced LR NN-output penalty weight `Φ = [100]`. -/
def pendulumPhi : Matrix (Fin 1) (Fin 1) ℝ := !![100]

/-- Simulation initial state `x(0) = [0, 0]ᵀ`. -/
def pendulumXInit : Fin 2 → ℝ := ![0, 0]

/-- Simulation reference output `y_r = [π/5]`. -/
noncomputable def pendulumYRef : Fin 1 → ℝ := ![Real.pi / 5]

/-- Positive definiteness of the simulation weight matrices `Q`, `R`, `R_s`, and `Φ`. -/
theorem pendulum_weights_posDef :
    pendulumQ.PosDef ∧ pendulumR.PosDef ∧ pendulumRs.PosDef ∧ pendulumPhi.PosDef := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  · have hR : pendulumR = Matrix.diagonal ![1] := by
      ext i j; fin_cases i; fin_cases j; simp [pendulumR]
    rw [hR]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  · have hRs : pendulumRs = Matrix.diagonal ![1] := by
      ext i j; fin_cases i; fin_cases j; simp [pendulumRs]
    rw [hRs]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  · have hPhi : pendulumPhi = Matrix.diagonal ![100] := by
      ext i j; fin_cases i; fin_cases j; simp [pendulumPhi]
    rw [hPhi]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num

/-! ### Intended-Domain Non-Vacuity Witness and Errata Verification -/

/-- Concrete non-degenerate 3-layer ReLU neural network (`3 → 2 → 1`) for the inverted
pendulum system:
- Hidden layer `W₁ = [[1, 0, 0], [0, -1, 0]]`, `b₁ = [0, 0]ᵀ`,
- Output layer `W₂ = [9.8, 0.01]`, `b₂ = [0]`. -/
noncomputable def pendulumSampleNet : ANN where
  inDim := 3
  outDim := 1
  chain := ANNChain.cons
    { weight := ![![1, 0, 0], ![0, -1, 0]], bias := ![0, 0] }
    (ANNChain.single { weight := ![![49 / 5, 1 / 100]], bias := ![0] })

/-- Concrete inverted pendulum `NNDynamicSystem 2 1 1 1` equipped with `pendulumSampleNet` and the
simulation matrices and box constraints from Section 5. -/
noncomputable def pendulumSampleSystem : NNDynamicSystem 2 1 1 1 where
  A := pendulumA pendulumTs
  B := pendulumB pendulumTs pendulumMass pendulumLength
  D := pendulumD pendulumTs pendulumLength
  C := pendulumC
  net := pendulumSampleNet
  hin := rfl
  hout := rfl
  xLower := pendulumXLower
  xUpper := pendulumXUpper
  uLower := pendulumULower
  uUpper := pendulumUUpper

private lemma pendulumSampleSystem_stateStep (x₀ x₁ u₀ : ℝ) :
    pendulumSampleSystem.stateStep ![x₀, x₁] ![u₀] =
      ![x₀ + 1 / 10 * x₁,
        x₁ + 1 / 10 * u₀ + 1 / 10 * (49 / 5 * max x₀ 0 + 1 / 100 * max (-x₁) 0)] := by
  have hnet : pendulumSampleSystem.nnEval ![x₀, x₁] ![u₀] =
      ![49 / 5 * max x₀ 0 + 1 / 100 * max (-x₁) 0] := by
    rw [NNDynamicSystem.nnEval_def, ANN.realizeAt_def]
    ext j
    fin_cases j
    simp only [castVec_apply]
    change (ANNChain.cons { weight := ![![1, 0, 0], ![0, -1, 0]], bias := ![0, 0] }
      (ANNChain.single { weight := ![![49 / 5, 1 / 100]], bias := ![0] })).realize
      relu (concatStateInput ![x₀, x₁] ![u₀]) 0 = _
    rw [ANNChain.realize_cons, ANNChain.realize_single]
    simp [AffineLayer.eval_apply, multidimAct_apply, relu_def, concatStateInput_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    rfl
  rw [NNDynamicSystem.stateStep_def, hnet]
  ext i
  fin_cases i <;>
    simp [pendulumSampleSystem, pendulumA, pendulumB, pendulumD, pendulumTs, pendulumMass,
      pendulumLength, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Intended-domain joint non-vacuity witness: on `pendulumSampleSystem` over prediction horizon
`N = 2` from a non-zero initial state `xInit = [1/10, 0]ᵀ` with steady-state target
`xStar = [0, 0]ᵀ`, `uStar = [0]`, feedback gain `K = [-1, -1]`, and terminal box `𝒳_f`, there
exists a feasible trajectory satisfying `IsOriginMPCFeasible`, `IsMIPMPCFeasible`, and
`IsLRMPCFeasible` simultaneously. -/
theorem exists_pendulum_mpc_feasible :
    ∃ (xInit xStar : Fin 2 → ℝ) (uStar : Fin 1 → ℝ)
      (K : Matrix (Fin 1) (Fin 2) ℝ) (H : Matrix (Fin 4) (Fin 2) ℝ) (h : Fin 4 → ℝ)
      (x : ℕ → Fin 2 → ℝ) (c : ℕ → Fin 1 → ℝ) (fPred : ℕ → Fin 1 → ℝ),
      xInit ≠ 0 ∧
      pendulumSampleSystem.IsSteadyState ![0] xStar uStar ∧
      pendulumSampleSystem.IsOriginMPCFeasible 2 xInit xStar uStar K H h x c fPred ∧
      pendulumSampleSystem.IsMIPMPCFeasible 2 xInit xStar uStar K H h x c fPred ∧
      pendulumSampleSystem.IsLRMPCFeasible 2 xInit xStar uStar K H h x c fPred := by
  let xInit : Fin 2 → ℝ := ![1 / 10, 0]
  let xStar : Fin 2 → ℝ := ![0, 0]
  let uStar : Fin 1 → ℝ := ![0]
  let K : Matrix (Fin 1) (Fin 2) ℝ := !![-1, -1]
  let H : Matrix (Fin 4) (Fin 2) ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
  let h : Fin 4 → ℝ := ![1, 1, 1, 1]
  let c : ℕ → Fin 1 → ℝ := fun _ ↦ ![0]
  let x : ℕ → Fin 2 → ℝ := Nat.rec xInit fun k xk ↦
    pendulumSampleSystem.stateStep xk (dualModeControl K xStar uStar xk (c k))
  let fPred : ℕ → Fin 1 → ℝ := fun k ↦
    pendulumSampleSystem.nnEval (x k) (dualModeControl K xStar uStar (x k) (c k))
  have hxInit_ne : xInit ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num [xInit] at this
  have hpi : 1 ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
  have hss : pendulumSampleSystem.IsSteadyState ![0] xStar uStar := by
    rw [pendulumSampleSystem.isSteadyState_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [xStar, uStar]
      rw [pendulumSampleSystem_stateStep]
      ext i
      fin_cases i <;> norm_num
    · ext j
      fin_cases j
      simp [pendulumSampleSystem, NNDynamicSystem.outputAt_def, pendulumC, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, xStar]
    · rw [pendulumSampleSystem.mem_stateConstraintSet_iff, inBox_iff]
      intro i
      fin_cases i
      · simp only [pendulumSampleSystem, pendulumXLower, pendulumXUpper, xStar,
          Fin.zero_eta, Matrix.cons_val_zero]
        constructor <;> linarith
      · simp only [pendulumSampleSystem, pendulumXLower, pendulumXUpper, xStar,
          Fin.mk_one, Matrix.cons_val_one]
        constructor <;> norm_num
    · rw [pendulumSampleSystem.mem_inputConstraintSet_iff, inBox_iff]
      intro j
      fin_cases j
      simp [pendulumSampleSystem, pendulumULower, pendulumUUpper, uStar]
  have hx0_val : x 0 = ![1 / 10, 0] := rfl
  have hx0_in : x 0 ∈ pendulumSampleSystem.stateConstraintSet := by
    rw [hx0_val, pendulumSampleSystem.mem_stateConstraintSet_iff, inBox_iff]
    intro i
    fin_cases i
    · simp only [pendulumSampleSystem, pendulumXLower, pendulumXUpper,
        Fin.zero_eta, Matrix.cons_val_zero]
      constructor <;> linarith
    · simp only [pendulumSampleSystem, pendulumXLower, pendulumXUpper,
        Fin.mk_one, Matrix.cons_val_one]
      constructor <;> norm_num
  have hu0_val : dualModeControl K xStar uStar (x 0) (c 0) = ![-1 / 10] := by
    rw [hx0_val]
    ext j
    fin_cases j
    simp only [dualModeControl_def, K, xStar, uStar, c, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.sub_apply, Pi.add_apply]
    norm_num
  have hu0_in : dualModeControl K xStar uStar (x 0) (c 0) ∈
      pendulumSampleSystem.inputConstraintSet := by
    rw [hu0_val, pendulumSampleSystem.mem_inputConstraintSet_iff, inBox_iff]
    intro j
    fin_cases j
    simp only [pendulumSampleSystem, pendulumULower, pendulumUUpper,
      Fin.zero_eta, Matrix.cons_val_fin_one]
    constructor <;> norm_num
  have hx1_val : x 1 = ![1 / 10, 44 / 500] := by
    have hx1_step : x 1 =
        pendulumSampleSystem.stateStep (x 0) (dualModeControl K xStar uStar (x 0) (c 0)) := rfl
    rw [hx1_step, hu0_val, hx0_val, pendulumSampleSystem_stateStep]
    ext i
    fin_cases i <;> norm_num
  have hx1_in : x 1 ∈ pendulumSampleSystem.stateConstraintSet := by
    rw [hx1_val, pendulumSampleSystem.mem_stateConstraintSet_iff, inBox_iff]
    intro i
    fin_cases i
    · simp only [pendulumSampleSystem, pendulumXLower, pendulumXUpper,
        Fin.zero_eta, Matrix.cons_val_zero]
      constructor <;> linarith
    · simp only [pendulumSampleSystem, pendulumXLower, pendulumXUpper,
        Fin.mk_one, Matrix.cons_val_one]
      constructor <;> norm_num
  have hu1_val : dualModeControl K xStar uStar (x 1) (c 1) = ![-47 / 250] := by
    rw [hx1_val]
    ext j
    fin_cases j
    simp only [dualModeControl_def, K, xStar, uStar, c, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.sub_apply, Pi.add_apply]
    norm_num
  have hu1_in : dualModeControl K xStar uStar (x 1) (c 1) ∈
      pendulumSampleSystem.inputConstraintSet := by
    rw [hu1_val, pendulumSampleSystem.mem_inputConstraintSet_iff, inBox_iff]
    intro j
    fin_cases j
    simp only [pendulumSampleSystem, pendulumULower, pendulumUUpper,
      Fin.zero_eta, Matrix.cons_val_fin_one]
    constructor <;> norm_num
  have hx2_val : x 2 = ![544 / 5000, 209 / 1250] := by
    have hx2_step : x 2 =
        pendulumSampleSystem.stateStep (x 1) (dualModeControl K xStar uStar (x 1) (c 1)) := rfl
    rw [hx2_step, hu1_val, hx1_val, pendulumSampleSystem_stateStep]
    ext i
    fin_cases i <;> norm_num
  have hx2_term : x 2 ∈ terminalSet H h xStar := by
    rw [hx2_val, mem_terminalSet_iff]
    intro i
    fin_cases i <;>
      simp only [H, h, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have horig : pendulumSampleSystem.IsOriginMPCFeasible 2 xInit xStar uStar K H h x c fPred := by
    rw [pendulumSampleSystem.isOriginMPCFeasible_iff]
    refine ⟨rfl, hx2_term, fun k hk ↦ ?_⟩
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · refine ⟨pendulumSampleSystem.stateStep_def (x 0) (dualModeControl K xStar uStar (x 0) (c 0)),
        hu0_in, hx0_in, ?_, pendulumSampleSystem.iaOutputBounds_sound hx0_in hu0_in⟩
      rw [chainRelTrace_exact_iff]
      ext j
      fin_cases j
      simp only [fPred, NNDynamicSystem.nnEval_def, ANN.realizeAt_apply, castVec_apply]
      rfl
    · refine ⟨pendulumSampleSystem.stateStep_def (x 1) (dualModeControl K xStar uStar (x 1) (c 1)),
        hu1_in, hx1_in, ?_, pendulumSampleSystem.iaOutputBounds_sound hx1_in hu1_in⟩
      rw [chainRelTrace_exact_iff]
      ext j
      fin_cases j
      simp only [fPred, NNDynamicSystem.nnEval_def, ANN.realizeAt_apply, castVec_apply]
      rfl
  refine ⟨xInit, xStar, uStar, K, H, h, x, c, fPred, hxInit_ne, hss, horig, ?_, ?_⟩
  · exact (pendulumSampleSystem.mipMPC_feasible_iff_originMPC_feasible 2 xInit xStar uStar
      K H h x c fPred).mpr horig
  · exact pendulumSampleSystem.originMPC_feasible_imp_lrMPC_feasible horig

/-- Counterexample demonstrating why bias terms `+ bᵢ` are required in `\eqref{eq:IA bounds}`:
for a single-layer network `y = 0 · v + 1`, omitting `+ b` yields `[0, 0]`, which fails to
contain the true output `y = 1`. -/
theorem iaBounds_omitted_bias_counterexample :
    let L : AffineLayer 1 1 := { weight := 0, bias := ![1] }
    let omittedLower := (posPartMatrix L.weight).mulVec ![0] + (negPartMatrix L.weight).mulVec ![0]
    let omittedUpper := (negPartMatrix L.weight).mulVec ![0] + (posPartMatrix L.weight).mulVec ![0]
    ¬ inBox omittedLower omittedUpper (L.eval ![0]) := by
  intro L omittedLower omittedUpper hbox
  have h0 := (inBox_iff.mp hbox) 0
  simp only [L, omittedUpper, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.zero_apply, posPartMatrix_apply, negPartMatrix_apply, max_self, min_self,
    zero_mul, Pi.add_apply, add_zero, Matrix.cons_val_fin_one] at h0
  linarith

end Papers.arxiv_2405_10372
