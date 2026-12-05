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

public import Papers.arxiv_2405_10372.System
public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.Control.Riccati.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual-Mode Model Predictive Control Design and Terminal Invariance

Formalizes Section 3 (`sections/tracking.tex`) of `arXiv:2405.10372v1`:
- Steady-state equilibrium conditions (`\eqref{eq:set point}`) and equivalence with the block-matrix
  target system (`\eqref{op:set point}`).
- Dual-mode control law `u(t) = u_s(t) + u_c(t)` (`\eqref{eq:controller form}`,
  `\eqref{eq:control law form2}`) and tracking error dynamics (`\eqref{eq:error sys}`,
  `\eqref{eq:error sys2}`).
- Polyhedral robust positively invariant (RPI) error set `𝒳_δ = {δx | H δx ≤ h}` and shifted
  terminal constraint set `𝒳_f = {x | H x ≤ h + H x^*}` (`\eqref{RPI}`), proving positive
  invariance of `𝒳_f` under the terminal state-feedback law.
- Discrete-time algebraic Riccati equation (DARE) terminal Lyapunov identity
  (`\eqref{OP:origin mpc}`).
- Layer-by-layer neural network constraint trace and the original nonlinear MPC optimization
  problem (`\eqref{OP:origin mpc}`).

## Main declarations

- `Papers.«arxiv-2405.10372».NNDynamicSystem.IsSteadyState`: steady-state target condition
  `x^* = A x^* + B u^* + D f_nn(x^*, u^*)`, `C x^* = y_r`, `x^* ∈ 𝒳`, `u^* ∈ 𝒰`.
- `Papers.«arxiv-2405.10372».NNDynamicSystem.steadyStateEq_iff_blockMatrix`: equivalence with
  the block-matrix equation `\eqref{op:set point const1}`.
- `Papers.«arxiv-2405.10372».dualModeControl`,
  `Papers.«arxiv-2405.10372».NNDynamicSystem.dualMode_trackingError_step`: dual-mode tracking
  error dynamics `\eqref{eq:error sys2}`.
- `Papers.«arxiv-2405.10372».NNDynamicSystem.terminalSet_isPositiveInvariant`: positive
  invariance of `𝒳_f` from RPI invariance of `𝒳_δ`.
- `Papers.«arxiv-2405.10372».dare_terminal_lyapunov_identity`: LQR/DARE stage-cost decrease
  identity.
- `Papers.«arxiv-2405.10372».NNDynamicSystem.IsOriginMPCFeasible`,
  `Papers.«arxiv-2405.10372».mpcCost`: original nonlinear MPC problem `\eqref{OP:origin mpc}`.

## Source correspondence

- `sections/tracking.tex`, `\eqref{eq:controller form}`–`\eqref{OP:origin mpc}`
  (`arXiv:2405.10372v1`).
-/

public section

namespace Papers.arxiv_2405_10372

open NeuralNetwork

/-! ### Weighted Quadratic Norms -/

/-- Weighted quadratic form `‖v‖_M² = vᵀ M v` for `M ∈ ℝ^{d × d}` and `v ∈ ℝ^d`. -/
def weightedNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  v ⬝ᵥ M.mulVec v

lemma weightedNormSq_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    weightedNormSq M v = v ⬝ᵥ M.mulVec v := by
  dsimp [weightedNormSq]

@[simp, grind =]
lemma weightedNormSq_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    weightedNormSq M 0 = 0 := by
  simp only [weightedNormSq, Matrix.mulVec_zero, dotProduct_zero]

/-- Nonnegativity `0 ≤ vᵀ M v` when `M` is positive semidefinite. -/
theorem weightedNormSq_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : Fin d → ℝ) :
    0 ≤ weightedNormSq M v := by
  simpa only [weightedNormSq, star_trivial] using hM.dotProduct_mulVec_nonneg v

/-- Strict positivity `0 < vᵀ M v` for `v ≠ 0` when `M` is positive definite. -/
theorem weightedNormSq_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {v : Fin d → ℝ} (hv : v ≠ 0) :
    0 < weightedNormSq M v := by
  simpa only [weightedNormSq, star_trivial] using hM.dotProduct_mulVec_pos hv

/-- For positive definite `M`, `vᵀ M v = 0 ↔ v = 0`. -/
theorem weightedNormSq_eq_zero_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (v : Fin d → ℝ) :
    weightedNormSq M v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    by_contra hv
    exact (weightedNormSq_pos hM hv).ne' h0
  · rintro rfl
    exact weightedNormSq_zero M

/-! ### Steady-State Target Characterization -/

namespace NNDynamicSystem

variable {n m p s : ℕ} (sys : NNDynamicSystem n m p s)

/-- Steady-state equilibrium condition `\eqref{eq:set point}` for reference output `y_r`:
`x^* = A x^* + B u^* + D f_nn(x^*, u^*)`, `C x^* = y_r`, `x^* ∈ 𝒳`, and `u^* ∈ 𝒰`. -/
def IsSteadyState (yRef : Fin p → ℝ) (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) : Prop :=
  xStar = sys.stateStep xStar uStar ∧
    sys.outputAt xStar = yRef ∧
    xStar ∈ sys.stateConstraintSet ∧
    uStar ∈ sys.inputConstraintSet

lemma isSteadyState_def (yRef : Fin p → ℝ) (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) :
    sys.IsSteadyState yRef xStar uStar =
      (xStar = sys.stateStep xStar uStar ∧
        sys.outputAt xStar = yRef ∧
        xStar ∈ sys.stateConstraintSet ∧
        uStar ∈ sys.inputConstraintSet) := by
  dsimp [IsSteadyState]

/-- Equivalence between the block-matrix steady-state equation `\eqref{op:set point const1}`
`[[I_n - A, -B], [C, 0]] [x_r; u_r] = [D f_nn(x_r, u_r); y_r]` and the system equilibrium
equations `x_r = A x_r + B u_r + D f_nn(x_r, u_r)` and `C x_r = y_r`. -/
theorem steadyStateEq_iff_blockMatrix (yRef : Fin p → ℝ) (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) :
    (Matrix.fromBlocks (1 - sys.A) (-sys.B) sys.C 0).mulVec (Sum.elim xStar uStar) =
        Sum.elim (sys.D.mulVec (sys.nnEval xStar uStar)) yRef ↔
      xStar = sys.stateStep xStar uStar ∧ sys.outputAt xStar = yRef := by
  rw [Matrix.fromBlocks_mulVec, stateStep_def, outputAt_def]
  simp only [funext_iff, Sum.forall, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.neg_apply, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ by linarith [h1 i], fun j ↦ h2 j⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ by linarith [h1 i], fun j ↦ h2 j⟩

/-- Optimal steady-state target `(x^*, u^*)` solving `\eqref{op:set point}` with weight `R_s`. -/
def IsOptimalSteadyState (yRef : Fin p → ℝ) (Rs : Matrix (Fin m) (Fin m) ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) : Prop :=
  sys.IsSteadyState yRef xStar uStar ∧
    ∀ x u, sys.IsSteadyState yRef x u → weightedNormSq Rs uStar ≤ weightedNormSq Rs u

end NNDynamicSystem

/-! ### Dual-Mode Control Law and Tracking Error Dynamics -/

/-- Dual-mode control law `u(t) = u_s(t) + u_c(t) = K (x - x^*) + u^* + c`
(`\eqref{eq:controller form}`, `\eqref{eq:control law form2}`). -/
def dualModeControl {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) (x : Fin n → ℝ) (c : Fin m → ℝ) : Fin m → ℝ :=
  K.mulVec (x - xStar) + uStar + c

lemma dualModeControl_def {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) (x : Fin n → ℝ) (c : Fin m → ℝ) :
    dualModeControl K xStar uStar x c = K.mulVec (x - xStar) + uStar + c := by
  dsimp [dualModeControl]

/-- Terminal state-feedback control law `u_s(t) = K (x - x^*) + u^*` (`c = 0`). -/
def terminalControl {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  dualModeControl K xStar uStar x 0

lemma terminalControl_def {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    terminalControl K xStar uStar x = K.mulVec (x - xStar) + uStar := by
  simp only [terminalControl, dualModeControl, add_zero]

namespace NNDynamicSystem

variable {n m p s : ℕ} (sys : NNDynamicSystem n m p s)

/-- Neural network output deviation `δf_nn = f_nn(x, u) - f_nn(x^*, u^*)`
(`\eqref{eq:error sys}`). -/
def nnError (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    Fin s → ℝ :=
  sys.nnEval x u - sys.nnEval xStar uStar

lemma nnError_def (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    sys.nnError xStar uStar x u = sys.nnEval x u - sys.nnEval xStar uStar := by
  dsimp [nnError]

/-- Tracking error dynamics `\eqref{eq:error sys}`:
`δx(t+1) = A δx(t) + B (u(t) - u^*) + D δf_nn(t)`. -/
theorem trackingError_step {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    (hss : xStar = sys.stateStep xStar uStar) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    sys.stateStep x u - xStar =
      sys.A.mulVec (x - xStar) + sys.B.mulVec (u - uStar) +
        sys.D.mulVec (sys.nnError xStar uStar x u) := by
  rw [stateStep_def, nnError_def, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub]
  ext i
  have hssi := congrFun hss i
  rw [stateStep_def] at hssi
  simp only [Pi.sub_apply, Pi.add_apply] at hssi ⊢
  linarith

/-- Dual-mode closed-loop tracking error dynamics `\eqref{eq:error sys2}`:
`δx(t+1) = (A + B K) δx(t) + B u_c(t) + D δf_nn(t)`. -/
theorem dualMode_trackingError_step (K : Matrix (Fin m) (Fin n) ℝ)
    {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    (hss : xStar = sys.stateStep xStar uStar) (x : Fin n → ℝ) (c : Fin m → ℝ) :
    sys.stateStep x (dualModeControl K xStar uStar x c) - xStar =
      (sys.A + sys.B * K).mulVec (x - xStar) + sys.B.mulVec c +
        sys.D.mulVec (sys.nnError xStar uStar x (dualModeControl K xStar uStar x c)) := by
  rw [sys.trackingError_step hss x (dualModeControl K xStar uStar x c)]
  have hu : dualModeControl K xStar uStar x c - uStar = K.mulVec (x - xStar) + c := by
    rw [dualModeControl_def]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hu, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  ext i
  simp only [Pi.add_apply]
  ring

end NNDynamicSystem

/-! ### Polyhedral RPI Set and Shifted Terminal Constraint Set -/

/-- Polyhedral set `{v ∈ ℝ^n | H v ≤ h}`. -/
def polyhedralSet {q n : ℕ} (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ) : Set (Fin n → ℝ) :=
  {v | ∀ i : Fin q, H.mulVec v i ≤ h i}

lemma polyhedralSet_def {q n : ℕ} (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ) :
    polyhedralSet H h = {v | ∀ i : Fin q, H.mulVec v i ≤ h i} := by
  dsimp [polyhedralSet]

@[simp, grind =]
lemma mem_polyhedralSet_iff {q n : ℕ} {H : Matrix (Fin q) (Fin n) ℝ} {h : Fin q → ℝ}
    {v : Fin n → ℝ} :
    v ∈ polyhedralSet H h ↔ ∀ i : Fin q, H.mulVec v i ≤ h i := by
  dsimp [polyhedralSet]; exact Iff.rfl

/-- Shifted polyhedral terminal constraint set `𝒳_f = {x ∈ ℝ^n | H x ≤ h + H x^*}`
(`\eqref{RPI}`). -/
def terminalSet {q n : ℕ} (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (xStar : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin q, H.mulVec x i ≤ h i + H.mulVec xStar i}

lemma terminalSet_def {q n : ℕ} (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (xStar : Fin n → ℝ) :
    terminalSet H h xStar = {x | ∀ i : Fin q, H.mulVec x i ≤ h i + H.mulVec xStar i} := by
  dsimp [terminalSet]

@[simp, grind =]
lemma mem_terminalSet_iff {q n : ℕ} {H : Matrix (Fin q) (Fin n) ℝ} {h : Fin q → ℝ}
    {xStar x : Fin n → ℝ} :
    x ∈ terminalSet H h xStar ↔ ∀ i : Fin q, H.mulVec x i ≤ h i + H.mulVec xStar i := by
  dsimp [terminalSet]; exact Iff.rfl

/-- Equivalence `x ∈ 𝒳_f ↔ x - x^* ∈ 𝒳_δ` between the terminal set `𝒳_f` and the error RPI set
`𝒳_δ = {δx | H δx ≤ h}`. -/
theorem mem_terminalSet_iff_sub_mem {q n : ℕ} (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (xStar x : Fin n → ℝ) :
    x ∈ terminalSet H h xStar ↔ x - xStar ∈ polyhedralSet H h := by
  simp only [mem_terminalSet_iff, mem_polyhedralSet_iff, Matrix.mulVec_sub, Pi.sub_apply]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro hi <;> linarith

namespace NNDynamicSystem

variable {n m p s : ℕ} (sys : NNDynamicSystem n m p s)

/-- Disturbance bounding box `[f̲_nn - f_nn(x^*, u^*), f̄_nn - f_nn(x^*, u^*)]` for `δf_nn(t)`
(`sections/tracking.tex`, lines 87–88). -/
def nnErrorDisturbanceSet (xStar : Fin n → ℝ) (uStar : Fin m → ℝ) : Set (Fin s → ℝ) :=
  {w | inBox (sys.iaOutputBounds.1 - sys.nnEval xStar uStar)
    (sys.iaOutputBounds.2 - sys.nnEval xStar uStar) w}

/-- Every admissible state-input pair `(x, u) ∈ 𝒳 × 𝒰` produces a neural network deviation
`δf_nn(x, u) ∈ 𝕎`. -/
theorem nnError_mem_disturbanceSet (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hx : x ∈ sys.stateConstraintSet) (hu : u ∈ sys.inputConstraintSet) :
    sys.nnError xStar uStar x u ∈ sys.nnErrorDisturbanceSet xStar uStar := by
  change inBox (sys.iaOutputBounds.1 - sys.nnEval xStar uStar)
    (sys.iaOutputBounds.2 - sys.nnEval xStar uStar) (sys.nnError xStar uStar x u)
  rw [inBox_iff]
  intro j
  have h := (inBox_iff.mp (sys.iaOutputBounds_sound hx hu)) j
  simp only [nnError, Pi.sub_apply]
  exact ⟨sub_le_sub_right h.1 _, sub_le_sub_right h.2 _⟩

/-- Positive invariance of the terminal set `𝒳_f` (`\eqref{RPI}`) under the terminal feedback
policy `u_s(x) = K(x - x^*) + u^*` whenever `𝒳_δ = {δx | H δx ≤ h}` is robust positively
invariant for the error dynamics `δx^+ = (A + B K) δx + D w` (`w ∈ 𝕎`) and `𝒳_f ⊆ 𝒳`,
`u_s(𝒳_f) ⊆ 𝒰`. -/
theorem terminalSet_isPositiveInvariant {q : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    (hss : xStar = sys.stateStep xStar uStar)
    (hrpi : Dynamics.IsRobustPositiveInvariantSet
      (fun δx w ↦ (sys.A + sys.B * K).mulVec δx + sys.D.mulVec w)
      Set.univ (sys.nnErrorDisturbanceSet xStar uStar) (polyhedralSet H h))
    (hsubX : terminalSet H h xStar ⊆ sys.stateConstraintSet)
    (hsubU : ∀ x ∈ terminalSet H h xStar,
      terminalControl K xStar uStar x ∈ sys.inputConstraintSet) :
    Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.stateStep x (terminalControl K xStar uStar x))
      sys.stateConstraintSet (terminalSet H h xStar) := by
  rw [Dynamics.isPositiveInvariantSet_iff]
  refine ⟨hsubX, fun x hx ↦ ?_⟩
  rw [mem_terminalSet_iff_sub_mem] at hx ⊢
  have hxX : x ∈ sys.stateConstraintSet :=
    hsubX ((mem_terminalSet_iff_sub_mem H h xStar x).mpr hx)
  have huU : terminalControl K xStar uStar x ∈ sys.inputConstraintSet :=
    hsubU x ((mem_terminalSet_iff_sub_mem H h xStar x).mpr hx)
  have hw : sys.nnError xStar uStar x (terminalControl K xStar uStar x) ∈
      sys.nnErrorDisturbanceSet xStar uStar :=
    sys.nnError_mem_disturbanceSet xStar uStar hxX huU
  have herr := sys.dualMode_trackingError_step K hss x 0
  rw [Matrix.mulVec_zero, add_zero] at herr
  change sys.stateStep x (terminalControl K xStar uStar x) - xStar =
    (sys.A + sys.B * K).mulVec (x - xStar) +
      sys.D.mulVec (sys.nnError xStar uStar x (terminalControl K xStar uStar x)) at herr
  rw [herr]
  exact hrpi.step_mem hx hw

end NNDynamicSystem

/-! ### DARE Terminal Cost Lyapunov Identity -/

/-- Discrete-time algebraic Riccati equation (DARE) stage-cost Lyapunov identity
(`sections/tracking.tex`, line 122): if `P` satisfies
`Aᵀ P A - P - (Aᵀ P B)(R + Bᵀ P B)⁻¹(Bᵀ P A) + Q = 0` (`Matrix.riccatiStep A B Q R P = P`)
and `K = -Matrix.lqrGain A B R P`, then
`‖δx‖_Q² + ‖K δx‖_R² + ‖(A + B K) δx‖_P² = ‖δx‖_P²`. -/
theorem dare_terminal_lyapunov_identity {n m : ℕ} [DecidableEq (Fin m)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P) (δx : Fin n → ℝ) :
    weightedNormSq Q δx +
      weightedNormSq R ((-Matrix.lqrGain A B R P).mulVec δx) +
      weightedNormSq P ((A + B * (-Matrix.lqrGain A B R P)).mulVec δx) =
    weightedNormSq P δx := by
  have hstep :=
    (Matrix.lqr_step_cost_eq_iff A B Q hR hP δx (-(Matrix.lqrGain A B R P).mulVec δx)).mpr rfl
  rw [hdare] at hstep
  have hK : (-Matrix.lqrGain A B R P).mulVec δx = -(Matrix.lqrGain A B R P).mulVec δx := by
    rw [Matrix.neg_mulVec]
  have hAB : (A + B * (-Matrix.lqrGain A B R P)).mulVec δx =
      A.mulVec δx + B.mulVec (-(Matrix.lqrGain A B R P).mulVec δx) := by
    rw [Matrix.mul_neg, Matrix.add_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_neg]
  simp only [weightedNormSq, hK, hAB]
  exact hstep

/-! ### Layer-by-Layer Network Trace and Original Nonlinear MPC Problem -/

/-- Layer-by-layer trace relation `chainRelTrace rel c z₀ y` asserting the existence of
intermediate activations `zᵢ` satisfying the layerwise relation `rel i ẑᵢ zᵢ` at every hidden
layer `i ∈ [1, L-1]` and final output `y = W_L z_{L-1} + b_L`. Specializing `rel` yields exact
ReLU (`\eqref{eq:origin mpc const5}`), MIP (`\eqref{MIP relaxation}`), and LR
(`\eqref{LR relaxation}`). -/
def chainRelTrace (rel : ℕ → ∀ {d : ℕ}, (Fin d → ℝ) → (Fin d → ℝ) → Prop) :
    {dIn dOut : ℕ} → ANNChain dIn dOut → (Fin dIn → ℝ) → (Fin dOut → ℝ) → Prop
  | _, _, ANNChain.single L, z₀, y => y = L.eval z₀
  | _, _, ANNChain.cons head tail, z₀, y =>
    ∃ z₁, rel 0 (head.eval z₀) z₁ ∧ chainRelTrace (fun i ↦ rel (i + 1)) tail z₁ y

@[simp, grind =]
lemma chainRelTrace_single (rel : ℕ → ∀ {d : ℕ}, (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    {dIn dOut : ℕ} (L : AffineLayer dIn dOut) (z₀ : Fin dIn → ℝ) (y : Fin dOut → ℝ) :
    chainRelTrace rel (ANNChain.single L) z₀ y ↔ y = L.eval z₀ := by
  dsimp [chainRelTrace]; exact Iff.rfl

@[simp, grind =]
lemma chainRelTrace_cons (rel : ℕ → ∀ {d : ℕ}, (Fin d → ℝ) → (Fin d → ℝ) → Prop)
    {dIn dMid dOut : ℕ} (head : AffineLayer dIn dMid) (tail : ANNChain dMid dOut)
    (z₀ : Fin dIn → ℝ) (y : Fin dOut → ℝ) :
    chainRelTrace rel (ANNChain.cons head tail) z₀ y ↔
      ∃ z₁, rel 0 (head.eval z₀) z₁ ∧ chainRelTrace (fun i ↦ rel (i + 1)) tail z₁ y := by
  dsimp [chainRelTrace]; exact Iff.rfl

/-- Monotonicity of `chainRelTrace` under implication of layerwise neuron relations. -/
theorem chainRelTrace_mono :
    ∀ {dIn dOut : ℕ} (c : ANNChain dIn dOut)
      {rel₁ rel₂ : ℕ → ∀ {d : ℕ}, (Fin d → ℝ) → (Fin d → ℝ) → Prop},
      (∀ i {d : ℕ} (zHat z : Fin d → ℝ), rel₁ i zHat z → rel₂ i zHat z) →
      ∀ {z₀ : Fin dIn → ℝ} {y : Fin dOut → ℝ},
      chainRelTrace rel₁ c z₀ y → chainRelTrace rel₂ c z₀ y
  | _, _, ANNChain.single _, _, _, _, _, _, h => h
  | _, _, ANNChain.cons head tail, _, _, hrel, z₀, y, h => by
    rw [chainRelTrace_cons] at h ⊢
    rcases h with ⟨z₁, h1, htail⟩
    exact ⟨z₁, hrel 0 (head.eval z₀) z₁ h1, chainRelTrace_mono tail (fun i ↦ hrel (i + 1)) htail⟩

/-- Exact ReLU layer trace (`\eqref{eq:origin mpc const5}`–`\eqref{eq:origin mpc const6}`) is
equivalent to exact network evaluation `y = c.realize relu z₀`. -/
theorem chainRelTrace_exact_iff :
    ∀ {dIn dOut : ℕ} (c : ANNChain dIn dOut) (z₀ : Fin dIn → ℝ) (y : Fin dOut → ℝ),
      chainRelTrace (fun _ _ zHat z ↦ z = multidimAct relu zHat) c z₀ y ↔
        y = c.realize relu z₀
  | _, _, ANNChain.single _, _, _ => Iff.rfl
  | _, _, ANNChain.cons head tail, z₀, y => by
    simp only [chainRelTrace_cons, ANNChain.realize_cons, exists_eq_left]
    exact chainRelTrace_exact_iff tail _ y

/-- Stage-plus-terminal quadratic MPC cost `V_t` (`sections/tracking.tex`, line 121):
`V_t = ∑_{k=0}^{N-1} (‖x(k) - x^*‖_Q² + ‖u(k) - u^*‖_R²) + ‖x(N) - x^*‖_P²`. -/
def mpcCost {n m : ℕ} (N : ℕ) (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N,
      (weightedNormSq Q (x k - xStar) +
        weightedNormSq R (dualModeControl K xStar uStar (x k) (c k) - uStar))) +
    weightedNormSq P (x N - xStar)

lemma mpcCost_def {n m : ℕ} (N : ℕ) (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) :
    mpcCost N xStar uStar K Q R P x c =
      (∑ k ∈ Finset.range N,
          (weightedNormSq Q (x k - xStar) +
            weightedNormSq R (dualModeControl K xStar uStar (x k) (c k) - uStar))) +
        weightedNormSq P (x N - xStar) := by
  dsimp [mpcCost]

namespace NNDynamicSystem

variable {n m p s : ℕ} (sys : NNDynamicSystem n m p s)

/-- Feasibility predicate for the original nonlinear MPC problem `\eqref{OP:origin mpc}` over
prediction horizon `N`, initial state `xInit`, steady-state target `(xStar, uStar)`, feedback
gain `K`, terminal set `𝒳_f = {x | H x ≤ h + H x^*}`, decision trajectory `(x, c)`, and
predicted NN outputs `fPred`. -/
def IsOriginMPCFeasible {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) : Prop :=
  x 0 = xInit ∧
  x N ∈ terminalSet H h xStar ∧
  ∀ k < N,
    let u_k := dualModeControl K xStar uStar (x k) (c k)
    x (k + 1) = sys.A.mulVec (x k) + sys.B.mulVec u_k + sys.D.mulVec (fPred k) ∧
    u_k ∈ sys.inputConstraintSet ∧
    x k ∈ sys.stateConstraintSet ∧
    chainRelTrace (fun _ _ zHat z ↦ z = multidimAct relu zHat)
      sys.net.chain (castVec sys.hin (concatStateInput (x k) u_k))
      (castVec sys.hout (fPred k)) ∧
    inBox sys.iaOutputBounds.1 sys.iaOutputBounds.2 (fPred k)

theorem isOriginMPCFeasible_iff {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) :
    sys.IsOriginMPCFeasible N xInit xStar uStar K H h x c fPred ↔
      x 0 = xInit ∧
      x N ∈ terminalSet H h xStar ∧
      ∀ k < N,
        let u_k := dualModeControl K xStar uStar (x k) (c k)
        x (k + 1) = sys.A.mulVec (x k) + sys.B.mulVec u_k + sys.D.mulVec (fPred k) ∧
        u_k ∈ sys.inputConstraintSet ∧
        x k ∈ sys.stateConstraintSet ∧
        chainRelTrace (fun _ _ zHat z ↦ z = multidimAct relu zHat)
          sys.net.chain (castVec sys.hin (concatStateInput (x k) u_k))
          (castVec sys.hout (fPred k)) ∧
        inBox sys.iaOutputBounds.1 sys.iaOutputBounds.2 (fPred k) := by
  dsimp [IsOriginMPCFeasible]; exact Iff.rfl

/-- In any feasible solution of `\eqref{OP:origin mpc}`, `fPred k = sys.nnEval (x k) (u k)` for
every `k < N`. -/
theorem IsOriginMPCFeasible.fPred_eq_nnEval {q : ℕ} {N : ℕ} {xInit : Fin n → ℝ}
    {xStar : Fin n → ℝ} {uStar : Fin m → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H : Matrix (Fin q) (Fin n) ℝ} {h : Fin q → ℝ}
    {x : ℕ → Fin n → ℝ} {c : ℕ → Fin m → ℝ} {fPred : ℕ → Fin s → ℝ}
    (hfeas : sys.IsOriginMPCFeasible N xInit xStar uStar K H h x c fPred)
    {k : ℕ} (hk : k < N) :
    fPred k = sys.nnEval (x k) (dualModeControl K xStar uStar (x k) (c k)) := by
  rcases (sys.isOriginMPCFeasible_iff N xInit xStar uStar K H h x c fPred).mp hfeas with
    ⟨_, _, hstep⟩
  rcases hstep k hk with ⟨_, _, _, htrace, _⟩
  have hcast := (chainRelTrace_exact_iff sys.net.chain _ _).mp htrace
  rw [nnEval_def]
  ext j
  have hj := congrFun hcast (j.cast sys.hout.symm)
  simp only [ANN.realizeAt_apply, castVec_apply] at hj ⊢
  exact hj

/-- Optimality predicate for `\eqref{OP:origin mpc}`: `(x, c, fPred)` is feasible and achieves
minimum cost `V_t` among all feasible trajectories. -/
def IsOriginMPCOptimal {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) : Prop :=
  sys.IsOriginMPCFeasible N xInit xStar uStar K H h x c fPred ∧
    ∀ x' c' fPred', sys.IsOriginMPCFeasible N xInit xStar uStar K H h x' c' fPred' →
      mpcCost N xStar uStar K Q R P x c ≤ mpcCost N xStar uStar K Q R P x' c'

theorem isOriginMPCOptimal_iff {q : ℕ} (N : ℕ) (xInit : Fin n → ℝ)
    (xStar : Fin n → ℝ) (uStar : Fin m → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin q) (Fin n) ℝ) (h : Fin q → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Fin n → ℝ) (c : ℕ → Fin m → ℝ) (fPred : ℕ → Fin s → ℝ) :
    sys.IsOriginMPCOptimal N xInit xStar uStar K H h Q R P x c fPred ↔
      sys.IsOriginMPCFeasible N xInit xStar uStar K H h x c fPred ∧
        ∀ x' c' fPred', sys.IsOriginMPCFeasible N xInit xStar uStar K H h x' c' fPred' →
          mpcCost N xStar uStar K Q R P x c ≤ mpcCost N xStar uStar K Q R P x' c' := by
  dsimp [IsOriginMPCOptimal]; exact Iff.rfl

end NNDynamicSystem

end Papers.arxiv_2405_10372
