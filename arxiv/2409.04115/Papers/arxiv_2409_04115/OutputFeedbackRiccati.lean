module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Kjellqvist, Anders Rantzer, "Output
   Feedback Minimax Adaptive Control", arXiv:2409.04115 (v1), https://arxiv.org/abs/2409.04115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Papers.arxiv_2409_04115.Defs

/-!
# Output-Feedback Problem Formulation, Regularity, and Forward Riccati Recursions

Formalization of the output-feedback minimax adaptive control problem, three-step past-trajectory
value decomposition, plant regularity and minimum-norm disturbance feasibility, forward `H_∞`
Riccati recursions, observer state rollouts, matrix Woodbury identities, and admissibility of the
reduced stage-cost Hessian for `arXiv:2409.04115v1` under standard Lean axioms.

## Main declarations

- `OutputFeedbackModel`, `OutputFeedbackProblem`, `OutputFeedbackPolicy`, `policyControl`,
  `openLoopState`, `outputFeedbackState`, `outputFeedbackOutput`, `outputFeedbackControl`,
  `openLoopCost`, `outputFeedbackCost`, `outputFeedbackWorstCost`, `outputFeedbackValue`,
  `IsFeasiblePast`, `worstPastValue`, `outputFeedbackWorstCost_eq_iSup_worstPastValue`.
- `IsRegularOutputFeedbackModel`, `fromCols_A_G_mul_transpose`, `minNormOutputNoise`,
  `output_eq_of_minNormOutputNoise`, `dotProduct_outputNoise_decomp`, `exists_openLoopState_eq`,
  `exists_isFeasiblePast`.
- `riccatiX`, `riccatiL`, `riccatiNextS`, `riccatiSeq`, `hinfObserverStep`, `hinfObserverState`,
  `posDef_riccatiX`, `posDef_riccatiNextS`, `inv_inv_sub_inv_eq`, `woodbury_output_inv`,
  `outputFeedbackStageHessian`, `schurComplementDD_outputFeedbackStageHessian`,
  `isAdmissibleHessian_outputFeedbackStageHessian`, `quadForm₃_outputFeedbackStageHessian`.

## Source correspondence

Corresponds to `tex/output_feedback.tex` (`arXiv:2409.04115v1`):
- `\label{prob:output_feedback}`, `\eqref{eq:output_feedback:objective_function}`,
  `\eqref{eq:output_feedback:system}`, `\eqref{eq:output_feedback:objective}`, and
  `\eqref{eq:output_feedback:W}`.
- `\label{assumption:output_feedback:problem}` (`IsRegularOutputFeedbackModel`).
- `\eqref{eq:certain:output_feedback:forward_riccati}`, `\eqref{eq:Hinf_observer}`,
  `\eqref{eq:certain:output_feedback:Q_tau}`, and the stage-cost identity in
  `\label{lemma:prel:output_feedback:W}` lines 88–90.

## Formalization Notes

In `tex/output_feedback.tex` lines 28–35, `arXiv:2409.04115v1` states that `[A  G]` and `D`
have full column rank and `[Aᵀ  √Q]ᵀ` has full row rank. The words "column rank" and "row rank"
are transposed: invertibility of `D Dᵀ` and `A X_t⁻¹ Aᵀ + γ⁻² G Gᵀ` in
`\eqref{eq:certain:output_feedback:forward_riccati}` requires `[A  G]` and `D` to have full row
rank (`(A Aᵀ + G Gᵀ).PosDef` and `(D Dᵀ).PosDef`), whereas `[Aᵀ  √Q]ᵀ` automatically has full
column rank whenever `Q ≻ 0`.
-/

@[expose] public section

open Matrix PaperLib
open scoped MatrixOrder

namespace Papers.arxiv_2409_04115

/-! ## Output-Feedback Problem Formulation and Past-Trajectory Decomposition -/

/-- Linear discrete-time state-space plant model `M = (A, B, G, C, D)` with state transition `A`,
control input matrix `B`, process disturbance matrix `G`, state measurement matrix `C`, and
measurement noise matrix `D`. -/
@[ext]
structure OutputFeedbackModel (ιX ιU ιW ιY ιV : Type*) where
  /-- State transition matrix `A`. -/
  A : Matrix ιX ιX ℝ
  /-- Control input matrix `B`. -/
  B : Matrix ιX ιU ℝ
  /-- Process disturbance input matrix `G`. -/
  G : Matrix ιX ιW ℝ
  /-- Output measurement matrix `C`. -/
  C : Matrix ιY ιX ℝ
  /-- Measurement noise matrix `D`. -/
  D : Matrix ιY ιV ℝ

/-- Output-feedback minimax adaptive control problem with state penalty `Q ≻ 0`, control penalty
`R ≻ 0`, disturbance attenuation level `γ > 0`, nonempty uncertainty set `M` of plant models, and
positive semidefinite initial state-estimation weights `S₀`. -/
structure OutputFeedbackProblem (ιX ιU ιW ιY ιV : Type*) [Fintype ιX] [Fintype ιU] where
  /-- State stage-cost weight matrix `Q`. -/
  Q : Matrix ιX ιX ℝ
  /-- Control stage-cost weight matrix `R`. -/
  R : Matrix ιU ιU ℝ
  /-- Strict positive definiteness of `Q`. -/
  hQ : Q.PosDef
  /-- Strict positive definiteness of `R`. -/
  hR : R.PosDef
  /-- Disturbance attenuation parameter `γ`. -/
  γ : ℝ
  /-- Positivity of `γ`. -/
  hγ : 0 < γ
  /-- Set of candidate linear plant models. -/
  M : Set (OutputFeedbackModel ιX ιU ιW ιY ιV)
  /-- Nonemptiness of the candidate model set `M`. -/
  nonempty_M : M.Nonempty
  /-- Model-indexed initial state-mismatch weight `S_{M, 0}`. -/
  S₀ : M → Matrix ιX ιX ℝ
  /-- Positive semidefiniteness of each initial weight `S₀ m`. -/
  hS₀ : ∀ m, (S₀ m).PosSemidef

/-- Causal output-feedback control policy mapping past output and control histories
`(y_0^{t-1}, u_0^{t-1})` to the control action `u_t`. -/
abbrev OutputFeedbackPolicy (ιY ιU : Type*) :=
  ∀ t : ℕ, (Fin t → ιY → ℝ) → (Fin t → ιU → ℝ) → (ιU → ℝ)

section PolicyRollout

variable {ιY ιU : Type*}

/-- Finite control history `u_0^{t-1}` recursively generated by an output-feedback policy `μ`
along an output sequence `y : ℕ → ιY → ℝ`. -/
def policyControlHist (μ : OutputFeedbackPolicy ιY ιU) (y : ℕ → ιY → ℝ) :
    ∀ t : ℕ, Fin t → ιU → ℝ
  | 0 => Fin.elim0
  | t + 1 =>
    let prev := policyControlHist μ y t
    Fin.snoc prev (μ t (fun i ↦ y i.1) prev)

/-- Control sequence `u_t` recursively generated by an output-feedback policy `μ` along an output
sequence `y : ℕ → ιY → ℝ`. -/
def policyControl (μ : OutputFeedbackPolicy ιY ιU) (y : ℕ → ιY → ℝ) (t : ℕ) : ιU → ℝ :=
  policyControlHist μ y (t + 1) (Fin.last t)

theorem policyControl_def (μ : OutputFeedbackPolicy ιY ιU) (y : ℕ → ιY → ℝ) (t : ℕ) :
    policyControl μ y t = policyControlHist μ y (t + 1) (Fin.last t) := rfl

private lemma policyControlHist_castSucc (μ : OutputFeedbackPolicy ιY ιU) (y : ℕ → ιY → ℝ)
    (t : ℕ) (i : Fin t) :
    policyControlHist μ y (t + 1) i.castSucc = policyControlHist μ y t i := by
  simp [policyControlHist, Fin.snoc_castSucc]

private lemma policyControlHist_eq (μ : OutputFeedbackPolicy ιY ιU) (y : ℕ → ιY → ℝ)
    (t : ℕ) (i : Fin t) :
    policyControlHist μ y t i = policyControl μ y i.1 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [policyControl]
    · rw [policyControlHist_castSucc, ih j]; rfl

/-- Recursive unfolding of `policyControl` on the past output and control prefixes. -/
theorem policyControl_eq (μ : OutputFeedbackPolicy ιY ιU) (y : ℕ → ιY → ℝ) (t : ℕ) :
    policyControl μ y t =
      μ t (fun i ↦ y i.1) (fun i ↦ policyControl μ y i.1) := by
  have h : policyControlHist μ y t = fun i ↦ policyControl μ y i.1 :=
    funext (policyControlHist_eq μ y t)
  simp only [policyControl, policyControlHist, Fin.snoc_last, h]

/-- Strict causality of `policyControl`: outputs up to `t - 1` determine controls up to `t`. -/
theorem policyControl_congr (μ : OutputFeedbackPolicy ιY ιU) {y₁ y₂ : ℕ → ιY → ℝ} {t : ℕ}
    (hy : ∀ s < t, y₁ s = y₂ s) :
    ∀ s ≤ t, policyControl μ y₁ s = policyControl μ y₂ s := by
  induction t with
  | zero =>
    intro s hs
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    rw [policyControl_eq, policyControl_eq]
    congr 1 <;> (ext i; exact Fin.elim0 i)
  | succ t ih =>
    have hprev := ih fun s hs ↦ hy s (Nat.lt_succ_of_lt hs)
    intro s hs
    rcases Nat.of_le_succ hs with h | rfl
    · exact hprev s h
    · rw [policyControl_eq, policyControl_eq]
      congr 1
      · ext i k; exact congrFun (hy i.1 i.2) k
      · ext i k; exact congrFun (hprev i.1 (Nat.le_of_lt_succ i.2)) k

end PolicyRollout

section OpenLoop

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιU] [Fintype ιW]

/-- Open-loop state rollout `x_{t+1} = A x_t + B u_t + G w_t` from initial state `x₀` under
control sequence `u` and process disturbance sequence `w`. -/
def openLoopState (M : OutputFeedbackModel ιX ιU ιW ιY ιV) (x₀ : ιX → ℝ)
    (u : ℕ → ιU → ℝ) (w : ℕ → ιW → ℝ) : ℕ → ιX → ℝ :=
  Dynamics.stateRollout (fun _ x p ↦ M.A *ᵥ x + M.B *ᵥ p.1 + M.G *ᵥ p.2) x₀
    (fun t ↦ (u t, w t))

theorem openLoopState_def (M : OutputFeedbackModel ιX ιU ιW ιY ιV) (x₀ : ιX → ℝ)
    (u : ℕ → ιU → ℝ) (w : ℕ → ιW → ℝ) :
    openLoopState M x₀ u w =
      Dynamics.stateRollout (fun _ x p ↦ M.A *ᵥ x + M.B *ᵥ p.1 + M.G *ᵥ p.2) x₀
        (fun t ↦ (u t, w t)) := rfl

@[simp] theorem openLoopState_zero (M : OutputFeedbackModel ιX ιU ιW ιY ιV) (x₀ : ιX → ℝ)
    (u : ℕ → ιU → ℝ) (w : ℕ → ιW → ℝ) :
    openLoopState M x₀ u w 0 = x₀ :=
  Dynamics.stateRollout_zero _ _ _

@[simp] theorem openLoopState_succ (M : OutputFeedbackModel ιX ιU ιW ιY ιV) (x₀ : ιX → ℝ)
    (u : ℕ → ιU → ℝ) (w : ℕ → ιW → ℝ) (t : ℕ) :
    openLoopState M x₀ u w (t + 1) =
      M.A *ᵥ openLoopState M x₀ u w t + M.B *ᵥ u t + M.G *ᵥ w t :=
  Dynamics.stateRollout_succ _ _ _ t

/-- Strict causality of `openLoopState` with respect to `(u, w)` on `0 .. k - 1`. -/
theorem openLoopState_congr (M : OutputFeedbackModel ιX ιU ιW ιY ιV) (x₀ : ιX → ℝ)
    {u₁ u₂ : ℕ → ιU → ℝ} {w₁ w₂ : ℕ → ιW → ℝ} {k : ℕ}
    (hu : ∀ t < k, u₁ t = u₂ t) (hw : ∀ t < k, w₁ t = w₂ t) :
    openLoopState M x₀ u₁ w₁ k = openLoopState M x₀ u₂ w₂ k :=
  Dynamics.stateRollout_congr_control fun t ht ↦ Prod.ext (hu t ht) (hw t ht)

end OpenLoop

section ClosedLoop

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιV]

/-- Joint closed-loop state-output-control history `(x_0^t, y_0^{t-1}, u_0^{t-1})` generated by
plant `M`, policy `μ`, initial state `x₀`, process disturbance `w`, and measurement noise `v`. -/
def outputFeedbackStep (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ)
    (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    ∀ t : ℕ, (Fin (t + 1) → ιX → ℝ) × (Fin t → ιY → ℝ) × (Fin t → ιU → ℝ)
  | 0 => (fun _ ↦ x₀, Fin.elim0, Fin.elim0)
  | t + 1 =>
    let prev := outputFeedbackStep M μ x₀ w v t
    let xt := prev.1 (Fin.last t)
    let yt := M.C *ᵥ xt + M.D *ᵥ v t
    let ut := μ t prev.2.1 prev.2.2
    let xNext := M.A *ᵥ xt + M.B *ᵥ ut + M.G *ᵥ w t
    (Fin.snoc prev.1 xNext, Fin.snoc prev.2.1 yt, Fin.snoc prev.2.2 ut)

/-- Closed-loop state trajectory `x_t` under plant `M` and output-feedback policy `μ`. -/
def outputFeedbackState (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ)
    (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) (t : ℕ) : ιX → ℝ :=
  (outputFeedbackStep M μ x₀ w v t).1 (Fin.last t)

/-- Closed-loop measured output trajectory `y_t = C x_t + D v_t` under plant `M` and policy `μ`. -/
def outputFeedbackOutput (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ)
    (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) (t : ℕ) : ιY → ℝ :=
  M.C *ᵥ outputFeedbackState M μ x₀ w v t + M.D *ᵥ v t

/-- Closed-loop control trajectory `u_t = μ_t(y_0^{t-1}, u_0^{t-1})` under plant `M` and policy
`μ`. -/
def outputFeedbackControl (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ)
    (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) (t : ℕ) : ιU → ℝ :=
  (outputFeedbackStep M μ x₀ w v (t + 1)).2.2 (Fin.last t)

private lemma outputFeedbackStep_out_eq (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ)
    (t : ℕ) (i : Fin t) :
    (outputFeedbackStep M μ x₀ w v t).2.1 i = outputFeedbackOutput M μ x₀ w v i.1 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [outputFeedbackStep, outputFeedbackOutput, outputFeedbackState]
    · simp only [outputFeedbackStep, Fin.snoc_castSucc]
      exact ih j

private lemma outputFeedbackStep_ctrl_eq (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ)
    (t : ℕ) (i : Fin t) :
    (outputFeedbackStep M μ x₀ w v t).2.2 i = outputFeedbackControl M μ x₀ w v i.1 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [outputFeedbackControl]
    · simp only [outputFeedbackStep, Fin.snoc_castSucc]
      exact ih j

@[simp] theorem outputFeedbackState_zero (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    outputFeedbackState M μ x₀ w v 0 = x₀ := rfl

@[simp] theorem outputFeedbackState_succ (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) (t : ℕ) :
    outputFeedbackState M μ x₀ w v (t + 1) =
      M.A *ᵥ outputFeedbackState M μ x₀ w v t +
        M.B *ᵥ outputFeedbackControl M μ x₀ w v t + M.G *ᵥ w t := by
  simp [outputFeedbackState, outputFeedbackControl, outputFeedbackStep, Fin.snoc_last]

@[simp] theorem outputFeedbackOutput_apply (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) (t : ℕ) :
    outputFeedbackOutput M μ x₀ w v t =
      M.C *ᵥ outputFeedbackState M μ x₀ w v t + M.D *ᵥ v t := rfl

/-- Feedback law evaluation identity for `outputFeedbackControl`. -/
theorem outputFeedbackControl_eq (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) (t : ℕ) :
    outputFeedbackControl M μ x₀ w v t =
      μ t (fun i ↦ outputFeedbackOutput M μ x₀ w v i.1)
          (fun i ↦ outputFeedbackControl M μ x₀ w v i.1) := by
  have h1 : (outputFeedbackStep M μ x₀ w v t).2.1 =
      fun i ↦ outputFeedbackOutput M μ x₀ w v i.1 :=
    funext (outputFeedbackStep_out_eq M μ x₀ w v t)
  have h2 : (outputFeedbackStep M μ x₀ w v t).2.2 =
      fun i ↦ outputFeedbackControl M μ x₀ w v i.1 :=
    funext (outputFeedbackStep_ctrl_eq M μ x₀ w v t)
  simp only [outputFeedbackControl, outputFeedbackStep, Fin.snoc_last, h1, h2]

/-- Bridge identifying `outputFeedbackState` with `Dynamics.stateRollout`. -/
theorem outputFeedbackState_eq_stateRollout (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    outputFeedbackState M μ x₀ w v =
      Dynamics.stateRollout (fun _ x p ↦ M.A *ᵥ x + M.B *ᵥ p.1 + M.G *ᵥ p.2) x₀
        (fun t ↦ (outputFeedbackControl M μ x₀ w v t, w t)) :=
  (Dynamics.isStateTrajectory_iff_eq_stateRollout _ _ _ _).mp
    ⟨outputFeedbackState_zero M μ x₀ w v, outputFeedbackState_succ M μ x₀ w v⟩

/-- Closed-loop state trajectory equals `openLoopState` driven by `outputFeedbackControl`. -/
theorem outputFeedbackState_eq_openLoopState (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    outputFeedbackState M μ x₀ w v =
      openLoopState M x₀ (outputFeedbackControl M μ x₀ w v) w :=
  outputFeedbackState_eq_stateRollout M μ x₀ w v

/-- Closed-loop control trajectory coincides with `policyControl` driven by
`outputFeedbackOutput`. -/
theorem outputFeedbackControl_eq_policyControl (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    outputFeedbackControl M μ x₀ w v =
      policyControl μ (outputFeedbackOutput M μ x₀ w v) := by
  have hall : ∀ t s, s ≤ t →
      outputFeedbackControl M μ x₀ w v s =
        policyControl μ (outputFeedbackOutput M μ x₀ w v) s := by
    intro t
    induction t with
    | zero =>
      intro s hs
      obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
      rw [outputFeedbackControl_eq, policyControl_eq]
      congr 1; ext i; exact Fin.elim0 i
    | succ t ih =>
      intro s hs
      rcases Nat.of_le_succ hs with h | rfl
      · exact ih s h
      · rw [outputFeedbackControl_eq, policyControl_eq]
        congr 1
        ext i k
        exact congrFun (ih i.1 (Nat.le_of_lt_succ i.2)) k
  funext t
  exact hall t t le_rfl

end ClosedLoop

section ObjectiveAndPastValue

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιV]

/-- Open-loop finite-horizon soft-constrained `H_∞` objective value for a single plant `M` and
prescribed control trajectory `u`. -/
def openLoopCost (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ)
    (S₀ : Matrix ιX ιX ℝ) (xhat₀ : ιX → ℝ) (N : ℕ)
    (u : ℕ → ιU → ℝ) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) : ℝ :=
  -vecQuadForm S₀ (x₀ - xhat₀) +
    ∑ t ∈ Finset.range N,
      (vecQuadForm Q (openLoopState M x₀ u w t) + vecQuadForm R (u t) -
        γ ^ 2 * (w t ⬝ᵥ w t + v t ⬝ᵥ v t))

theorem openLoopCost_def (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ)
    (S₀ : Matrix ιX ιX ℝ) (xhat₀ : ιX → ℝ) (N : ℕ)
    (u : ℕ → ιU → ℝ) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    openLoopCost M Q R γ S₀ xhat₀ N u x₀ w v =
      -vecQuadForm S₀ (x₀ - xhat₀) +
        ∑ t ∈ Finset.range N,
          (vecQuadForm Q (openLoopState M x₀ u w t) + vecQuadForm R (u t) -
            γ ^ 2 * (w t ⬝ᵥ w t + v t ⬝ᵥ v t)) := rfl

@[simp] theorem openLoopCost_zero (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ)
    (S₀ : Matrix ιX ιX ℝ) (xhat₀ : ιX → ℝ)
    (u : ℕ → ιU → ℝ) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    openLoopCost M Q R γ S₀ xhat₀ 0 u x₀ w v = -vecQuadForm S₀ (x₀ - xhat₀) := by
  simp [openLoopCost]

@[simp] theorem openLoopCost_succ (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ)
    (S₀ : Matrix ιX ιX ℝ) (xhat₀ : ιX → ℝ) (N : ℕ)
    (u : ℕ → ιU → ℝ) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    openLoopCost M Q R γ S₀ xhat₀ (N + 1) u x₀ w v =
      openLoopCost M Q R γ S₀ xhat₀ N u x₀ w v +
        (vecQuadForm Q (openLoopState M x₀ u w N) + vecQuadForm R (u N) -
          γ ^ 2 * (w N ⬝ᵥ w N + v N ⬝ᵥ v N)) := by
  simp only [openLoopCost, Finset.sum_range_succ]
  ring

/-- Finite-horizon closed-loop objective `J_μ^N(\hat x_0, M, w, v, x_0)` for an output-feedback
minimax control problem `P` under causal policy `μ`. -/
def outputFeedbackCost (P : OutputFeedbackProblem ιX ιU ιW ιY ιV)
    (xhat₀ : P.M → ιX → ℝ) (μ : OutputFeedbackPolicy ιY ιU)
    (m : P.M) (N : ℕ) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) : ℝ :=
  -vecQuadForm (P.S₀ m) (x₀ - xhat₀ m) +
    ∑ t ∈ Finset.range N,
      (vecQuadForm P.Q (outputFeedbackState m.1 μ x₀ w v t) +
        vecQuadForm P.R (outputFeedbackControl m.1 μ x₀ w v t) -
        P.γ ^ 2 * (w t ⬝ᵥ w t + v t ⬝ᵥ v t))

theorem outputFeedbackCost_def (P : OutputFeedbackProblem ιX ιU ιW ιY ιV)
    (xhat₀ : P.M → ιX → ℝ) (μ : OutputFeedbackPolicy ιY ιU)
    (m : P.M) (N : ℕ) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    outputFeedbackCost P xhat₀ μ m N x₀ w v =
      -vecQuadForm (P.S₀ m) (x₀ - xhat₀ m) +
        ∑ t ∈ Finset.range N,
          (vecQuadForm P.Q (outputFeedbackState m.1 μ x₀ w v t) +
            vecQuadForm P.R (outputFeedbackControl m.1 μ x₀ w v t) -
            P.γ ^ 2 * (w t ⬝ᵥ w t + v t ⬝ᵥ v t)) := rfl

theorem outputFeedbackCost_eq_openLoopCost (P : OutputFeedbackProblem ιX ιU ιW ιY ιV)
    (xhat₀ : P.M → ιX → ℝ) (μ : OutputFeedbackPolicy ιY ιU)
    (m : P.M) (N : ℕ) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    outputFeedbackCost P xhat₀ μ m N x₀ w v =
      openLoopCost m.1 P.Q P.R P.γ (P.S₀ m) (xhat₀ m) N
        (outputFeedbackControl m.1 μ x₀ w v) x₀ w v := by
  simp only [outputFeedbackCost, openLoopCost, outputFeedbackState_eq_openLoopState]

/-- Worst-case infinite-horizon cost of an output-feedback policy `μ` across all candidate models,
horizons, initial states, process disturbances, and measurement noises. -/
noncomputable def outputFeedbackWorstCost (P : OutputFeedbackProblem ιX ιU ιW ιY ιV)
    (xhat₀ : P.M → ιX → ℝ) (μ : OutputFeedbackPolicy ιY ιU) : EReal :=
  ⨆ (m : P.M) (N : ℕ) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ),
    (outputFeedbackCost P xhat₀ μ m N x₀ w v : EReal)

theorem outputFeedbackWorstCost_def (P : OutputFeedbackProblem ιX ιU ιW ιY ιV)
    (xhat₀ : P.M → ιX → ℝ) (μ : OutputFeedbackPolicy ιY ιU) :
    outputFeedbackWorstCost P xhat₀ μ =
      ⨆ (m : P.M) (N : ℕ) (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ),
        (outputFeedbackCost P xhat₀ μ m N x₀ w v : EReal) := rfl

/-- Optimal minimax value `\inf_μ \sup_{M, N, x_0, w, v} J_μ^N` of the output-feedback control
problem `P`. -/
noncomputable def outputFeedbackValue (P : OutputFeedbackProblem ιX ιU ιW ιY ιV)
    (xhat₀ : P.M → ιX → ℝ) : EReal :=
  ⨅ μ : OutputFeedbackPolicy ιY ιU, outputFeedbackWorstCost P xhat₀ μ

theorem outputFeedbackValue_def (P : OutputFeedbackProblem ιX ιU ιW ιY ιV)
    (xhat₀ : P.M → ιX → ℝ) :
    outputFeedbackValue P xhat₀ =
      ⨅ μ : OutputFeedbackPolicy ιY ιU, outputFeedbackWorstCost P xhat₀ μ := rfl

/-- Feasibility of `(x₀, w, v)` for terminal state `x` and control-output trajectories `(u, y)` on
horizon `N`: the open-loop rollout reaches `x_N = x` and produces `C x_t + D v_t = y_t` for all
`t < N`. -/
def IsFeasiblePast (M : OutputFeedbackModel ιX ιU ιW ιY ιV) (N : ℕ)
    (x : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ)
    (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) : Prop :=
  openLoopState M x₀ u w N = x ∧
    ∀ t < N, M.C *ᵥ openLoopState M x₀ u w t + M.D *ᵥ v t = y t

theorem isFeasiblePast_iff (M : OutputFeedbackModel ιX ιU ιW ιY ιV) (N : ℕ)
    (x : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ)
    (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ) :
    IsFeasiblePast M N x u y x₀ w v ↔
      openLoopState M x₀ u w N = x ∧
        ∀ t < N, M.C *ᵥ openLoopState M x₀ u w t + M.D *ᵥ v t = y t := Iff.rfl

/-- Worst-case past-trajectory value `W_M^N(x, u_0^{N-1}, y_0^{N-1})` maximizing the finite-horizon
open-loop objective over all `(x₀, w, v)` consistent with `(x, u, y)` up to step `N`. -/
noncomputable def worstPastValue (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ)
    (S₀ : Matrix ιX ιX ℝ) (xhat₀ : ιX → ℝ) (N : ℕ)
    (x : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) : EReal :=
  ⨆ (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ)
    (_ : IsFeasiblePast M N x u y x₀ w v),
    (openLoopCost M Q R γ S₀ xhat₀ N u x₀ w v : EReal)

theorem worstPastValue_def (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ)
    (S₀ : Matrix ιX ιX ℝ) (xhat₀ : ιX → ℝ) (N : ℕ)
    (x : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) :
    worstPastValue M Q R γ S₀ xhat₀ N x u y =
      ⨆ (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ)
        (_ : IsFeasiblePast M N x u y x₀ w v),
        (openLoopCost M Q R γ S₀ xhat₀ N u x₀ w v : EReal) := rfl

/-- Any `(x₀, w, v)` feasible for `(x, policyControl μ y, y)` on horizon `N` generates the exact
same state, control, and output prefixes under closed-loop policy `μ`. -/
theorem closedLoop_eq_openLoop_of_isFeasiblePast (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (μ : OutputFeedbackPolicy ιY ιU) {N : ℕ} {x : ιX → ℝ} {y : ℕ → ιY → ℝ}
    {x₀ : ιX → ℝ} {w : ℕ → ιW → ℝ} {v : ℕ → ιV → ℝ}
    (hfeas : IsFeasiblePast M N x (policyControl μ y) y x₀ w v) :
    (∀ t ≤ N, outputFeedbackState M μ x₀ w v t = openLoopState M x₀ (policyControl μ y) w t) ∧
      (∀ t ≤ N, outputFeedbackControl M μ x₀ w v t = policyControl μ y t) ∧
      (∀ t < N, outputFeedbackOutput M μ x₀ w v t = y t) := by
  have hmain : ∀ k ≤ N,
      (∀ t ≤ k, outputFeedbackState M μ x₀ w v t = openLoopState M x₀ (policyControl μ y) w t) ∧
        (∀ t < k, outputFeedbackOutput M μ x₀ w v t = y t) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun t ht ↦ ?_, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
      simp
    | succ k ih =>
      obtain ⟨hx_le, hy_lt⟩ := ih (Nat.le_of_succ_le hk)
      have hy_k : outputFeedbackOutput M μ x₀ w v k = y k := by
        rw [outputFeedbackOutput_apply, hx_le k le_rfl]
        exact hfeas.2 k hk
      have hy_le : ∀ t < k + 1, outputFeedbackOutput M μ x₀ w v t = y t := fun t ht ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
        · exact hy_lt t h
        · exact hy_k
      have hu_k : outputFeedbackControl M μ x₀ w v k = policyControl μ y k := by
        rw [outputFeedbackControl_eq_policyControl]
        exact policyControl_congr μ hy_lt k le_rfl
      refine ⟨fun t ht ↦ ?_, hy_le⟩
      rcases Nat.of_le_succ ht with h | rfl
      · exact hx_le t h
      · rw [outputFeedbackState_succ, openLoopState_succ, hx_le k le_rfl, hu_k]
  obtain ⟨hx, hy⟩ := hmain N le_rfl
  refine ⟨hx, fun t ht ↦ ?_, hy⟩
  rw [outputFeedbackControl_eq_policyControl]
  exact policyControl_congr μ (fun s hs ↦ hy s (lt_of_lt_of_le hs ht)) t le_rfl

/-- Three-step past-trajectory decomposition of `outputFeedbackWorstCost` in terms of
`worstPastValue` along `policyControl μ y`. -/
theorem outputFeedbackWorstCost_eq_iSup_worstPastValue
    (P : OutputFeedbackProblem ιX ιU ιW ιY ιV)
    (xhat₀ : P.M → ιX → ℝ) (μ : OutputFeedbackPolicy ιY ιU) :
    outputFeedbackWorstCost P xhat₀ μ =
      ⨆ (m : P.M) (N : ℕ) (y : ℕ → ιY → ℝ) (x : ιX → ℝ),
        worstPastValue m.1 P.Q P.R P.γ (P.S₀ m) (xhat₀ m) N x (policyControl μ y) y := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m ↦ iSup_le fun N ↦ iSup_le fun x₀ ↦ iSup_le fun w ↦ iSup_le fun v ↦ ?_
    let y := outputFeedbackOutput m.1 μ x₀ w v
    let x := outputFeedbackState m.1 μ x₀ w v N
    have hu : outputFeedbackControl m.1 μ x₀ w v = policyControl μ y :=
      outputFeedbackControl_eq_policyControl m.1 μ x₀ w v
    have hx : openLoopState m.1 x₀ (policyControl μ y) w = outputFeedbackState m.1 μ x₀ w v := by
      rw [← hu, ← outputFeedbackState_eq_openLoopState]
    have hfeas : IsFeasiblePast m.1 N x (policyControl μ y) y x₀ w v := by
      refine ⟨by rw [hx], fun t _ ↦ ?_⟩
      rw [hx]; rfl
    have hcost : outputFeedbackCost P xhat₀ μ m N x₀ w v =
        openLoopCost m.1 P.Q P.R P.γ (P.S₀ m) (xhat₀ m) N (policyControl μ y) x₀ w v := by
      rw [outputFeedbackCost_eq_openLoopCost, hu]
    rw [hcost]
    exact le_iSup_of_le m (le_iSup_of_le N (le_iSup_of_le y (le_iSup_of_le x
      (le_iSup_of_le x₀ (le_iSup_of_le w (le_iSup_of_le v (le_iSup_of_le hfeas le_rfl)))))))
  · refine iSup_le fun m ↦ iSup_le fun N ↦ iSup_le fun y ↦ iSup_le fun x ↦
      iSup_le fun x₀ ↦ iSup_le fun w ↦ iSup_le fun v ↦ iSup_le fun hfeas ↦ ?_
    obtain ⟨hx_eq, hu_eq, -⟩ := closedLoop_eq_openLoop_of_isFeasiblePast m.1 μ hfeas
    have hcost : openLoopCost m.1 P.Q P.R P.γ (P.S₀ m) (xhat₀ m) N (policyControl μ y) x₀ w v =
        outputFeedbackCost P xhat₀ μ m N x₀ w v := by
      simp only [openLoopCost, outputFeedbackCost]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hlt := Finset.mem_range.mp ht
      rw [hx_eq t hlt.le, hu_eq t hlt.le]
    rw [hcost]
    exact le_iSup_of_le m (le_iSup_of_le N (le_iSup_of_le x₀
      (le_iSup_of_le w (le_iSup_of_le v le_rfl))))

end ObjectiveAndPastValue

/-! ## Regularity Conditions and Past-Trajectory Feasibility -/

section Regularity

variable {ιX ιU ιW ιY ιV : Type*}

/-- Regularity condition on an output-feedback plant `M`: `[A  G]` has full row rank
(`(A Aᵀ + G Gᵀ).PosDef`) and `D` has full row rank (`(D Dᵀ).PosDef`). -/
def IsRegularOutputFeedbackModel [Fintype ιX] [Fintype ιW] [Fintype ιV]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV) : Prop :=
  (M.A * M.Aᵀ + M.G * M.Gᵀ).PosDef ∧ (M.D * M.Dᵀ).PosDef

theorem isRegularOutputFeedbackModel_iff [Fintype ιX] [Fintype ιW] [Fintype ιV]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV) :
    IsRegularOutputFeedbackModel M ↔
      (M.A * M.Aᵀ + M.G * M.Gᵀ).PosDef ∧ (M.D * M.Dᵀ).PosDef := Iff.rfl

/-- Gram identity `[A  G] [A  G]ᵀ = A Aᵀ + G Gᵀ` connecting `IsRegularOutputFeedbackModel` to full
row rank of `[A  G]`. -/
theorem fromCols_A_G_mul_transpose [Fintype ιX] [Fintype ιW]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV) :
    fromCols M.A M.G * (fromCols M.A M.G)ᵀ = M.A * M.Aᵀ + M.G * M.Gᵀ := by
  rw [transpose_fromCols, fromCols_mul_fromRows]

end Regularity

section MatrixInvHelpers

private lemma mul_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : P * P⁻¹ = 1 :=
  mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP.isUnit)

private lemma inv_mul_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : P⁻¹ * P = 1 :=
  nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hP.isUnit)

private lemma inv_neg_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.PosDef) : (-Ψ⁻¹)⁻¹ = -Ψ := by
  have hmul : (-Ψ⁻¹) * (-Ψ) = 1 := by rw [neg_mul_neg, inv_mul_of_posDef hΨ]
  have hdet : IsUnit (-Ψ⁻¹).det := by
    have hd : (-Ψ⁻¹).det * (-Ψ).det = 1 := by rw [← det_mul, hmul, det_one]
    exact isUnit_iff_ne_zero.mpr fun h ↦ by simp [h] at hd
  calc (-Ψ⁻¹)⁻¹
      = (-Ψ⁻¹)⁻¹ * ((-Ψ⁻¹) * (-Ψ)) := by rw [hmul, Matrix.mul_one]
    _ = ((-Ψ⁻¹)⁻¹ * (-Ψ⁻¹)) * (-Ψ) := by rw [Matrix.mul_assoc]
    _ = -Ψ := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]

end MatrixInvHelpers

section MinNormOutput

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιY] [Fintype ιV] [DecidableEq ιY]

/-- Minimum-norm measurement noise `v* = Dᵀ (D Dᵀ)⁻¹ (y - C x)` solving `C x + D v = y`. -/
noncomputable def minNormOutputNoise
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV) (x : ιX → ℝ) (y : ιY → ℝ) : ιV → ℝ :=
  M.Dᵀ *ᵥ ((M.D * M.Dᵀ)⁻¹ *ᵥ (y - M.C *ᵥ x))

theorem minNormOutputNoise_def
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV) (x : ιX → ℝ) (y : ιY → ℝ) :
    minNormOutputNoise M x y = M.Dᵀ *ᵥ ((M.D * M.Dᵀ)⁻¹ *ᵥ (y - M.C *ᵥ x)) := rfl

/-- Right-inverse property `C x + D (minNormOutputNoise M x y) = y` when `(D Dᵀ).PosDef`. -/
theorem output_eq_of_minNormOutputNoise
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV} (hD : (M.D * M.Dᵀ).PosDef)
    (x : ιX → ℝ) (y : ιY → ℝ) :
    M.C *ᵥ x + M.D *ᵥ minNormOutputNoise M x y = y := by
  rw [minNormOutputNoise_def, mulVec_mulVec, mulVec_mulVec,
    mul_inv_of_posDef hD, one_mulVec, add_sub_cancel]

/-- Orthogonal norm decomposition `v ⬝ᵥ v = |y - C x|^2_{(D Dᵀ)⁻¹} + |v - v*|^2` for every noise
vector `v` solving `C x + D v = y`. -/
theorem dotProduct_outputNoise_decomp
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV} (hD : (M.D * M.Dᵀ).PosDef)
    {x : ιX → ℝ} {y : ιY → ℝ} {v : ιV → ℝ} (hv : M.C *ᵥ x + M.D *ᵥ v = y) :
    v ⬝ᵥ v =
      vecQuadForm (M.D * M.Dᵀ)⁻¹ (y - M.C *ᵥ x) +
        (v - minNormOutputNoise M x y) ⬝ᵥ (v - minNormOutputNoise M x y) := by
  let e := y - M.C *ᵥ x
  let vStar := minNormOutputNoise M x y
  let dv := v - vStar
  have he : M.D *ᵥ v = e := eq_sub_of_add_eq' hv
  have heStar : M.D *ᵥ vStar = e :=
    eq_sub_of_add_eq' (output_eq_of_minNormOutputNoise hD x y)
  have hDdv : M.D *ᵥ dv = 0 := by
    simp only [dv, mulVec_sub, he, heStar, sub_self]
  have horth : vStar ⬝ᵥ dv = 0 := by
    simp only [vStar, minNormOutputNoise_def]
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hDdv,
      dotProduct_zero]
  have hnormStar : vStar ⬝ᵥ vStar = vecQuadForm (M.D * M.Dᵀ)⁻¹ e := by
    simp only [vStar, minNormOutputNoise_def, vecQuadForm_def, e]
    rw [dotProduct_mulVec, vecMul_transpose]
    change (M.D *ᵥ (M.Dᵀ *ᵥ ((M.D * M.Dᵀ)⁻¹ *ᵥ (y - M.C *ᵥ x)))) ⬝ᵥ
        ((M.D * M.Dᵀ)⁻¹ *ᵥ (y - M.C *ᵥ x)) = _
    rw [mulVec_mulVec, mulVec_mulVec, mul_inv_of_posDef hD, one_mulVec]
  have hv_split : v = vStar + dv := (add_sub_cancel vStar v).symm
  conv_lhs => rw [hv_split]
  simp only [add_dotProduct, dotProduct_add, horth, dotProduct_comm dv vStar, hnormStar, dv, e]
  ring

end MinNormOutput

section ReachabilityAndFeasibility

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιU] [Fintype ιW]

set_option linter.unusedFintypeInType false in
/-- Surjectivity of `(x₀, w) ↦ openLoopState M x₀ u w N` when `(A Aᵀ + G Gᵀ).PosDef`. -/
theorem exists_openLoopState_eq {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    (hAG : (M.A * M.Aᵀ + M.G * M.Gᵀ).PosDef)
    (N : ℕ) (u : ℕ → ιU → ℝ) (x : ιX → ℝ) :
    ∃ (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ), openLoopState M x₀ u w N = x := by
  classical
  induction N generalizing x with
  | zero => exact ⟨x, 0, openLoopState_zero M x u 0⟩
  | succ N ih =>
    let q := (M.A * M.Aᵀ + M.G * M.Gᵀ)⁻¹ *ᵥ (x - M.B *ᵥ u N)
    let xN := M.Aᵀ *ᵥ q
    let wN := M.Gᵀ *ᵥ q
    obtain ⟨x₀, w', hw'⟩ := ih xN
    refine ⟨x₀, fun s ↦ if s = N then wN else w' s, ?_⟩
    have hprev : openLoopState M x₀ u (fun s ↦ if s = N then wN else w' s) N = xN := by
      rw [openLoopState_congr M x₀ (fun _ _ ↦ rfl)
        (fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs.ne)]
      exact hw'
    rw [openLoopState_succ, hprev]
    simp only [↓reduceIte, xN, wN, mulVec_mulVec]
    have hsum : (M.A * M.Aᵀ) *ᵥ q + M.B *ᵥ u N + (M.G * M.Gᵀ) *ᵥ q =
        (M.A * M.Aᵀ + M.G * M.Gᵀ) *ᵥ q + M.B *ᵥ u N := by
      rw [add_mulVec]; abel
    rw [hsum]
    simp only [q, mulVec_mulVec, mul_inv_of_posDef hAG, one_mulVec, sub_add_cancel]

set_option linter.unusedFintypeInType false in
/-- Nonemptiness of the feasible past-trajectory set of `worstPastValue` for every `(N, x, u, y)`
under `IsRegularOutputFeedbackModel M`. -/
theorem exists_isFeasiblePast [Finite ιY] [Fintype ιV]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    (hM : IsRegularOutputFeedbackModel M)
    (N : ℕ) (x : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) :
    ∃ (x₀ : ιX → ℝ) (w : ℕ → ιW → ℝ) (v : ℕ → ιV → ℝ),
      IsFeasiblePast M N x u y x₀ w v := by
  classical
  cases nonempty_fintype ιY
  obtain ⟨x₀, w, hx⟩ := exists_openLoopState_eq hM.1 N u x
  refine ⟨x₀, w, fun t ↦ minNormOutputNoise M (openLoopState M x₀ u w t) (y t), hx, ?_⟩
  intro t _
  exact output_eq_of_minNormOutputNoise hM.2 _ (y t)

end ReachabilityAndFeasibility

/-! ## Forward Riccati Recursions, Observer Dynamics, and Stage-Cost Hessian -/

section RiccatiDefs

variable {ιX ιU ιW ιY ιV : Type*}

/-- Auxiliary Riccati matrix `X = S + γ^2 Cᵀ (D Dᵀ)⁻¹ C - Q`. -/
noncomputable def riccatiX [Fintype ιY] [Fintype ιV] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) : Matrix ιX ιX ℝ :=
  S + γ ^ 2 • (M.Cᵀ * (M.D * M.Dᵀ)⁻¹ * M.C) - Q

theorem riccatiX_def [Fintype ιY] [Fintype ιV] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) :
    riccatiX M Q γ S = S + γ ^ 2 • (M.Cᵀ * (M.D * M.Dᵀ)⁻¹ * M.C) - Q := rfl

/-- Observer output-injection gain `L = γ^2 A X⁻¹ Cᵀ (D Dᵀ)⁻¹`. -/
noncomputable def riccatiL [Fintype ιX] [Fintype ιY] [Fintype ιV] [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) : Matrix ιX ιY ℝ :=
  γ ^ 2 • (M.A * (riccatiX M Q γ S)⁻¹ * M.Cᵀ * (M.D * M.Dᵀ)⁻¹)

theorem riccatiL_def [Fintype ιX] [Fintype ιY] [Fintype ιV] [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) :
    riccatiL M Q γ S = γ ^ 2 • (M.A * (riccatiX M Q γ S)⁻¹ * M.Cᵀ * (M.D * M.Dᵀ)⁻¹) := rfl

/-- One-step forward Riccati update `S_+ = (A X⁻¹ Aᵀ + γ⁻² G Gᵀ)⁻¹`. -/
noncomputable def riccatiNextS [Fintype ιX] [Fintype ιW] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) : Matrix ιX ιX ℝ :=
  (M.A * (riccatiX M Q γ S)⁻¹ * M.Aᵀ + (γ ^ 2)⁻¹ • (M.G * M.Gᵀ))⁻¹

theorem riccatiNextS_def [Fintype ιX] [Fintype ιW] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) :
    riccatiNextS M Q γ S =
      (M.A * (riccatiX M Q γ S)⁻¹ * M.Aᵀ + (γ ^ 2)⁻¹ • (M.G * M.Gᵀ))⁻¹ := rfl

/-- Forward Riccati matrix sequence `S_0, S_{t+1} = riccatiNextS M Q γ S_t`. -/
noncomputable def riccatiSeq [Fintype ιX] [Fintype ιW] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S₀ : Matrix ιX ιX ℝ) : ℕ → Matrix ιX ιX ℝ
  | 0 => S₀
  | t + 1 => riccatiNextS M Q γ (riccatiSeq M Q γ S₀ t)

@[simp] theorem riccatiSeq_zero [Fintype ιX] [Fintype ιW] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S₀ : Matrix ιX ιX ℝ) :
    riccatiSeq M Q γ S₀ 0 = S₀ := rfl

@[simp] theorem riccatiSeq_succ [Fintype ιX] [Fintype ιW] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S₀ : Matrix ιX ιX ℝ) (t : ℕ) :
    riccatiSeq M Q γ S₀ (t + 1) = riccatiNextS M Q γ (riccatiSeq M Q γ S₀ t) := rfl

/-- Single-step `H_∞` observer update `A x̂ + B u + L (y - C x̂) + A X⁻¹ Q x̂`. -/
noncomputable def hinfObserverStep [Fintype ιX] [Fintype ιU] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ)
    (xhat : ιX → ℝ) (u : ιU → ℝ) (y : ιY → ℝ) : ιX → ℝ :=
  M.A *ᵥ xhat + M.B *ᵥ u + riccatiL M Q γ S *ᵥ (y - M.C *ᵥ xhat) +
    M.A *ᵥ ((riccatiX M Q γ S)⁻¹ *ᵥ (Q *ᵥ xhat))

theorem hinfObserverStep_def [Fintype ιX] [Fintype ιU] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ)
    (xhat : ιX → ℝ) (u : ιU → ℝ) (y : ιY → ℝ) :
    hinfObserverStep M Q γ S xhat u y =
      M.A *ᵥ xhat + M.B *ᵥ u + riccatiL M Q γ S *ᵥ (y - M.C *ᵥ xhat) +
        M.A *ᵥ ((riccatiX M Q γ S)⁻¹ *ᵥ (Q *ᵥ xhat)) := rfl

/-- `H_∞` observer state trajectory `x̂_t` driven by `(u, y)` along `riccatiSeq M Q γ S₀`. -/
noncomputable def hinfObserverState [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιY]
    [Fintype ιV] [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S₀ : Matrix ιX ιX ℝ)
    (xhat₀ : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) : ℕ → ιX → ℝ
  | 0 => xhat₀
  | t + 1 =>
    hinfObserverStep M Q γ (riccatiSeq M Q γ S₀ t)
      (hinfObserverState M Q γ S₀ xhat₀ u y t) (u t) (y t)

@[simp] theorem hinfObserverState_zero [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιY]
    [Fintype ιV] [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S₀ : Matrix ιX ιX ℝ)
    (xhat₀ : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) :
    hinfObserverState M Q γ S₀ xhat₀ u y 0 = xhat₀ := rfl

@[simp] theorem hinfObserverState_succ [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιY]
    [Fintype ιV] [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S₀ : Matrix ιX ιX ℝ)
    (xhat₀ : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) (t : ℕ) :
    hinfObserverState M Q γ S₀ xhat₀ u y (t + 1) =
      hinfObserverStep M Q γ (riccatiSeq M Q γ S₀ t)
        (hinfObserverState M Q γ S₀ xhat₀ u y t) (u t) (y t) := rfl

/-- Bridge identifying `hinfObserverState` with `Dynamics.stateRollout`. -/
theorem hinfObserverState_eq_stateRollout [Fintype ιX] [Fintype ιU] [Fintype ιW] [Fintype ιY]
    [Fintype ιV] [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (γ : ℝ) (S₀ : Matrix ιX ιX ℝ)
    (xhat₀ : ιX → ℝ) (u : ℕ → ιU → ℝ) (y : ℕ → ιY → ℝ) :
    hinfObserverState M Q γ S₀ xhat₀ u y =
      Dynamics.stateRollout
        (fun t xhat p ↦ hinfObserverStep M Q γ (riccatiSeq M Q γ S₀ t) xhat p.1 p.2)
        xhat₀ (fun t ↦ (u t, y t)) :=
  (Dynamics.isStateTrajectory_iff_eq_stateRollout _ _ _ _).mp ⟨rfl, fun _ ↦ rfl⟩

/-- If `Q` and `S - Q` are positive definite, then `S` is positive definite. -/
theorem posDef_of_sub_posDef {Q S : Matrix ιX ιX ℝ} (hQ : Q.PosDef) (hSQ : (S - Q).PosDef) :
    S.PosDef :=
  posDef_of_posDef_of_posSemidef_sub hQ hSQ.posSemidef

/-- Reduced stage-cost Hessian `\hat Q` on `((ιX ⊕ ιU) ⊕ ιY)` associated with Riccati matrix `S`. -/
noncomputable def outputFeedbackStageHessian [Fintype ιX] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) :
    Matrix ((ιX ⊕ ιU) ⊕ ιY) ((ιX ⊕ ιU) ⊕ ιY) ℝ :=
  let X := riccatiX M Q γ S
  let DD := M.D * M.Dᵀ
  let Qxy := γ ^ 2 • (S * X⁻¹ * M.Cᵀ * DD⁻¹)
  fromBlocks
    (fromBlocks (S * X⁻¹ * S - S) 0 0 R)
    (fromRows Qxy 0)
    (fromCols Qxyᵀ 0)
    (-((γ ^ 2)⁻¹ • DD + M.C * (S - Q)⁻¹ * M.Cᵀ)⁻¹)

theorem outputFeedbackStageHessian_def [Fintype ιX] [Fintype ιY] [Fintype ιV]
    [DecidableEq ιX] [DecidableEq ιY]
    (M : OutputFeedbackModel ιX ιU ιW ιY ιV)
    (Q : Matrix ιX ιX ℝ) (R : Matrix ιU ιU ℝ) (γ : ℝ) (S : Matrix ιX ιX ℝ) :
    outputFeedbackStageHessian M Q R γ S =
      let X := riccatiX M Q γ S
      let DD := M.D * M.Dᵀ
      let Qxy := γ ^ 2 • (S * X⁻¹ * M.Cᵀ * DD⁻¹)
      fromBlocks
        (fromBlocks (S * X⁻¹ * S - S) 0 0 R)
        (fromRows Qxy 0)
        (fromCols Qxyᵀ 0)
        (-((γ ^ 2)⁻¹ • DD + M.C * (S - Q)⁻¹ * M.Cᵀ)⁻¹) := rfl

end RiccatiDefs

section InvSubInv

variable {ιX : Type*} [Fintype ιX] [DecidableEq ιX]

/-- Algebraic identity `(Q⁻¹ - S⁻¹)⁻¹ = S (S - Q)⁻¹ S - S = Q + Q (S - Q)⁻¹ Q` and positive
definiteness of `(Q⁻¹ - S⁻¹)⁻¹` when `Q ≻ 0` and `S - Q ≻ 0`. -/
theorem inv_inv_sub_inv_eq {Q S : Matrix ιX ιX ℝ}
    (hQ : Q.PosDef) (hSQ : (S - Q).PosDef) :
    (Q⁻¹ - S⁻¹)⁻¹ = S * (S - Q)⁻¹ * S - S ∧ ((Q⁻¹ - S⁻¹)⁻¹).PosDef := by
  have hS : S.PosDef := posDef_of_sub_posDef hQ hSQ
  have hQ_symm : Q.IsSymm := isHermitian_iff_isSymm.mp hQ.isHermitian
  let SQ := S - Q
  have hSQ' : SQ.PosDef := hSQ
  let W := Q + Q * SQ⁻¹ * Q
  have hW_posDef : W.PosDef := by
    have hpsd : (Q * SQ⁻¹ * Q).PosSemidef := by
      have := hSQ'.inv.posSemidef.conjTranspose_mul_mul_same Q
      simpa only [conjTranspose_eq_transpose_of_trivial, hQ_symm.eq] using this
    exact hQ.add_posSemidef hpsd
  have h1 : (Q⁻¹ - S⁻¹) * Q = S⁻¹ * SQ := by
    dsimp only [SQ]
    rw [Matrix.sub_mul, inv_mul_of_posDef hQ, Matrix.mul_sub, inv_mul_of_posDef hS]
  have hmul : (Q⁻¹ - S⁻¹) * W = 1 := by
    dsimp only [W]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
      Matrix.mul_assoc S⁻¹ SQ SQ⁻¹, mul_inv_of_posDef hSQ', Matrix.mul_one,
      ← Matrix.mul_add]
    dsimp only [SQ]
    rw [sub_add_cancel, inv_mul_of_posDef hS]
  have hdet_sub : IsUnit (Q⁻¹ - S⁻¹).det := by
    have hd : (Q⁻¹ - S⁻¹).det * W.det = 1 := by rw [← det_mul, hmul, det_one]
    exact isUnit_iff_ne_zero.mpr fun h ↦ by simp [h] at hd
  have hinv_eq_W : (Q⁻¹ - S⁻¹)⁻¹ = W := by
    calc (Q⁻¹ - S⁻¹)⁻¹
        = (Q⁻¹ - S⁻¹)⁻¹ * ((Q⁻¹ - S⁻¹) * W) := by rw [hmul, Matrix.mul_one]
      _ = ((Q⁻¹ - S⁻¹)⁻¹ * (Q⁻¹ - S⁻¹)) * W := by rw [Matrix.mul_assoc]
      _ = W := by rw [nonsing_inv_mul _ hdet_sub, Matrix.one_mul]
  have hW_eq : W = S * SQ⁻¹ * S - S := by
    dsimp only [W]
    have hS_decomp : S = Q + SQ := by dsimp only [SQ]; abel
    calc Q + Q * SQ⁻¹ * Q
        = Q * SQ⁻¹ * Q + Q * (SQ⁻¹ * SQ) + (SQ * SQ⁻¹) * Q + SQ * (SQ⁻¹ * SQ) - (Q + SQ) := by
          rw [inv_mul_of_posDef hSQ', mul_inv_of_posDef hSQ', Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_one]
          abel
      _ = (Q + SQ) * SQ⁻¹ * (Q + SQ) - (Q + SQ) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
      _ = S * SQ⁻¹ * S - S := by rw [← hS_decomp]
  exact ⟨hinv_eq_W.trans hW_eq, hinv_eq_W ▸ hW_posDef⟩

end InvSubInv

private lemma posDef_outputWeight {ιX ιU ιW ιY ιV : Type*}
    [Fintype ιX] [Fintype ιW] [Finite ιY] [Fintype ιV] [DecidableEq ιX]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q S : Matrix ιX ιX ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef) :
    ((γ ^ 2)⁻¹ • (M.D * M.Dᵀ) + M.C * (S - Q)⁻¹ * M.Cᵀ).PosDef := by
  have h1 : ((γ ^ 2)⁻¹ • (M.D * M.Dᵀ)).PosDef := hM.2.smul (inv_pos.mpr (pow_pos hγ 2))
  have h2 : (M.C * (S - Q)⁻¹ * M.Cᵀ).PosSemidef := by
    have := hSQ.inv.posSemidef.conjTranspose_mul_mul_same M.Cᵀ
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using this
  exact h1.add_posSemidef h2

section RiccatiProperties

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιW] [Fintype ιY] [Fintype ιV]

/-- Positive definiteness of `riccatiX M Q γ S` whenever `(S - Q).PosDef` and `(D Dᵀ).PosDef`. -/
theorem posDef_riccatiX [DecidableEq ιY] {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q S : Matrix ιX ιX ℝ} {γ : ℝ} (hM : IsRegularOutputFeedbackModel M)
    (hSQ : (S - Q).PosDef) :
    (riccatiX M Q γ S).PosDef := by
  have hDD_psd : ((M.D * M.Dᵀ)⁻¹).PosSemidef := hM.2.inv.posSemidef
  have hC_psd : (M.Cᵀ * (M.D * M.Dᵀ)⁻¹ * M.C).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hDD_psd.conjTranspose_mul_mul_same M.C
  have hsmul_psd : (γ ^ 2 • (M.Cᵀ * (M.D * M.Dᵀ)⁻¹ * M.C)).PosSemidef :=
    hC_psd.smul (sq_nonneg γ)
  have heq : riccatiX M Q γ S = (S - Q) + γ ^ 2 • (M.Cᵀ * (M.D * M.Dᵀ)⁻¹ * M.C) := by
    rw [riccatiX_def]; abel
  rw [heq]
  exact hSQ.add_posSemidef hsmul_psd

private lemma posDef_riccatiNextS_inner [DecidableEq ιX] [DecidableEq ιY]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q S : Matrix ιX ιX ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef) :
    (M.A * (riccatiX M Q γ S)⁻¹ * M.Aᵀ + (γ ^ 2)⁻¹ • (M.G * M.Gᵀ)).PosDef := by
  have hX : (riccatiX M Q γ S).PosDef := posDef_riccatiX hM hSQ
  have hXinv : ((riccatiX M Q γ S)⁻¹).PosDef := hX.inv
  have hA_psd : (M.A * (riccatiX M Q γ S)⁻¹ * M.Aᵀ).PosSemidef := by
    have := hXinv.posSemidef.conjTranspose_mul_mul_same M.Aᵀ
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using this
  have hG_psd : ((γ ^ 2)⁻¹ • (M.G * M.Gᵀ)).PosSemidef := by
    have hGG : (M.G * M.Gᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose M.G
    exact hGG.smul (inv_nonneg.mpr (sq_nonneg γ))
  have hpsd := hA_psd.add hG_psd
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun z hz ↦ ?_⟩
  simp only [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hterm1 : z ⬝ᵥ ((M.A * (riccatiX M Q γ S)⁻¹ * M.Aᵀ) *ᵥ z) =
      (M.Aᵀ *ᵥ z) ⬝ᵥ ((riccatiX M Q γ S)⁻¹ *ᵥ (M.Aᵀ *ᵥ z)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hterm2 : z ⬝ᵥ ((M.G * M.Gᵀ) *ᵥ z) = (M.Gᵀ *ᵥ z) ⬝ᵥ (M.Gᵀ *ᵥ z) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  rw [hterm1, hterm2]
  have hnn1 : 0 ≤ (M.Aᵀ *ᵥ z) ⬝ᵥ ((riccatiX M Q γ S)⁻¹ *ᵥ (M.Aᵀ *ᵥ z)) :=
    vecQuadForm_nonneg_of_posSemidef hXinv.posSemidef (M.Aᵀ *ᵥ z)
  have hγpos : 0 < (γ ^ 2)⁻¹ := inv_pos.mpr (pow_pos hγ 2)
  have hnn2 : 0 ≤ (M.Gᵀ *ᵥ z) ⬝ᵥ (M.Gᵀ *ᵥ z) := dotProduct_self_star_nonneg _
  by_contra hle
  push Not at hle
  have hzero1 : (M.Aᵀ *ᵥ z) ⬝ᵥ ((riccatiX M Q γ S)⁻¹ *ᵥ (M.Aᵀ *ᵥ z)) = 0 := by nlinarith
  have hzero2 : (M.Gᵀ *ᵥ z) ⬝ᵥ (M.Gᵀ *ᵥ z) = 0 := by nlinarith
  have hAz : M.Aᵀ *ᵥ z = 0 := by
    by_contra hne
    exact (ne_of_gt (vecQuadForm_pos_of_posDef hXinv hne)) hzero1
  have hAG_pos : 0 < z ⬝ᵥ ((M.A * M.Aᵀ + M.G * M.Gᵀ) *ᵥ z) :=
    vecQuadForm_pos_of_posDef hM.1 hz
  have hAG_zero : z ⬝ᵥ ((M.A * M.Aᵀ + M.G * M.Gᵀ) *ᵥ z) = 0 := by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec z M.A, ← mulVec_transpose,
      hAz, zero_dotProduct, hterm2, hzero2, add_zero]
  linarith

/-- Positive definiteness of `riccatiNextS M Q γ S` under regularity, `0 < γ`, and
`(S - Q).PosDef`. -/
theorem posDef_riccatiNextS [DecidableEq ιX] [DecidableEq ιY]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q S : Matrix ιX ιX ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef) :
    (riccatiNextS M Q γ S).PosDef :=
  (posDef_riccatiNextS_inner hγ hM hSQ).inv

/-- Matrix Woodbury identity for the output innovation weight
`((γ^2)⁻¹ D Dᵀ + C (S - Q)⁻¹ Cᵀ)⁻¹`. -/
theorem woodbury_output_inv [DecidableEq ιX] [DecidableEq ιY]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q S : Matrix ιX ιX ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef) :
    ((γ ^ 2)⁻¹ • (M.D * M.Dᵀ) + M.C * (S - Q)⁻¹ * M.Cᵀ)⁻¹ =
      γ ^ 2 • (M.D * M.Dᵀ)⁻¹ -
        γ ^ 4 • ((M.D * M.Dᵀ)⁻¹ * M.C * (riccatiX M Q γ S)⁻¹ * M.Cᵀ * (M.D * M.Dᵀ)⁻¹) := by
  let DD := M.D * M.Dᵀ
  let SQ := S - Q
  let X := riccatiX M Q γ S
  let Ψ := (γ ^ 2)⁻¹ • DD + M.C * SQ⁻¹ * M.Cᵀ
  let W := γ ^ 2 • DD⁻¹ - γ ^ 4 • (DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹)
  have hΨ : Ψ.PosDef := posDef_outputWeight hγ hM hSQ
  have hX : X.PosDef := posDef_riccatiX hM hSQ
  have hγ2_ne : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
  have hK : γ ^ 2 • (M.Cᵀ * DD⁻¹ * M.C) = X - SQ := by
    dsimp only [X, SQ, DD]
    rw [riccatiX_def]; abel
  have hmiddle : SQ⁻¹ * (γ ^ 2 • (M.Cᵀ * DD⁻¹ * M.C)) * X⁻¹ = SQ⁻¹ - X⁻¹ := by
    rw [hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc SQ⁻¹ X X⁻¹,
      mul_inv_of_posDef hX, Matrix.mul_one, inv_mul_of_posDef hSQ, Matrix.one_mul]
  have hmul : Ψ * W = 1 := by
    dsimp only [Ψ, W]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    have ht1 : ((γ ^ 2)⁻¹ • DD) * (γ ^ 2 • DD⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hγ2_ne, one_smul,
        mul_inv_of_posDef hM.2]
    have ht2 : ((γ ^ 2)⁻¹ • DD) * (γ ^ 4 • (DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹)) =
        γ ^ 2 • (M.C * X⁻¹ * M.Cᵀ * DD⁻¹) := by
      have hpow : (γ ^ 2)⁻¹ * γ ^ 4 = γ ^ 2 := by field_simp
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpow]
      congr 1
      have hassoc : DD * (DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹) =
          (DD * DD⁻¹) * M.C * X⁻¹ * M.Cᵀ * DD⁻¹ := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, mul_inv_of_posDef hM.2, Matrix.one_mul]
    have ht3 : (M.C * SQ⁻¹ * M.Cᵀ) * (γ ^ 2 • DD⁻¹) = γ ^ 2 • (M.C * SQ⁻¹ * M.Cᵀ * DD⁻¹) := by
      rw [Matrix.mul_smul]
    have ht4 : (M.C * SQ⁻¹ * M.Cᵀ) * (γ ^ 4 • (DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹)) =
        γ ^ 2 • (M.C * SQ⁻¹ * M.Cᵀ * DD⁻¹) - γ ^ 2 • (M.C * X⁻¹ * M.Cᵀ * DD⁻¹) := by
      calc (M.C * SQ⁻¹ * M.Cᵀ) * (γ ^ 4 • (DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹))
          = (γ ^ 2 * γ ^ 2) • ((M.C * SQ⁻¹ * M.Cᵀ) * (DD⁻¹ * M.C * X⁻¹ * M.Cᵀ * DD⁻¹)) := by
            rw [Matrix.mul_smul]; congr 1; ring
        _ = γ ^ 2 • (γ ^ 2 • (M.C * (SQ⁻¹ * (M.Cᵀ * DD⁻¹ * M.C) * X⁻¹) * (M.Cᵀ * DD⁻¹))) := by
            rw [← smul_smul]; congr 2; simp only [Matrix.mul_assoc]
        _ = γ ^ 2 • (M.C * (SQ⁻¹ * (γ ^ 2 • (M.Cᵀ * DD⁻¹ * M.C)) * X⁻¹) * (M.Cᵀ * DD⁻¹)) := by
            congr 1
            rw [Matrix.mul_smul SQ⁻¹, Matrix.smul_mul _ _ X⁻¹, Matrix.mul_smul M.C,
              Matrix.smul_mul]
        _ = γ ^ 2 • (M.C * (SQ⁻¹ - X⁻¹) * (M.Cᵀ * DD⁻¹)) := by rw [hmiddle]
        _ = γ ^ 2 • (M.C * SQ⁻¹ * M.Cᵀ * DD⁻¹) - γ ^ 2 • (M.C * X⁻¹ * M.Cᵀ * DD⁻¹) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_assoc]
    rw [ht1, ht2, ht3, ht4]
    abel
  calc Ψ⁻¹
      = Ψ⁻¹ * (Ψ * W) := by rw [hmul, Matrix.mul_one]
    _ = (Ψ⁻¹ * Ψ) * W := by rw [Matrix.mul_assoc]
    _ = W := by rw [inv_mul_of_posDef hΨ, Matrix.one_mul]

private lemma outputWeight_mul_Qxy_transpose [DecidableEq ιX] [DecidableEq ιY]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q S : Matrix ιX ιX ℝ} {γ : ℝ} (hQ : Q.PosDef) (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef) :
    let X := riccatiX M Q γ S
    let DD := M.D * M.Dᵀ
    let Qxy := γ ^ 2 • (S * X⁻¹ * M.Cᵀ * DD⁻¹)
    ((γ ^ 2)⁻¹ • DD + M.C * (S - Q)⁻¹ * M.Cᵀ) * Qxyᵀ = M.C * (S - Q)⁻¹ * S := by
  intro X DD Qxy
  have hS : S.IsSymm := isHermitian_iff_isSymm.mp (posDef_of_sub_posDef hQ hSQ).isHermitian
  have hX : X.PosDef := posDef_riccatiX hM hSQ
  have hXinv_symm : (X⁻¹).IsSymm := isHermitian_iff_isSymm.mp hX.inv.isHermitian
  have hDDinv_symm : (DD⁻¹).IsSymm := isHermitian_iff_isSymm.mp hM.2.inv.isHermitian
  have hQxyT : Qxyᵀ = γ ^ 2 • (DD⁻¹ * M.C * X⁻¹ * S) := by
    dsimp only [Qxy]
    rw [transpose_smul, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
      hDDinv_symm.eq, hXinv_symm.eq, hS.eq]
    simp only [Matrix.mul_assoc]
  have hγ2_ne : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
  have hK : γ ^ 2 • (M.Cᵀ * DD⁻¹ * M.C) = X - (S - Q) := by
    dsimp only [X, DD]
    rw [riccatiX_def]; abel
  have hmiddle : (S - Q)⁻¹ * (γ ^ 2 • (M.Cᵀ * DD⁻¹ * M.C)) * X⁻¹ = (S - Q)⁻¹ - X⁻¹ := by
    rw [hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (S - Q)⁻¹ X X⁻¹,
      mul_inv_of_posDef hX, Matrix.mul_one, inv_mul_of_posDef hSQ, Matrix.one_mul]
  rw [hQxyT, Matrix.add_mul]
  have ht1 : ((γ ^ 2)⁻¹ • DD) * (γ ^ 2 • (DD⁻¹ * M.C * X⁻¹ * S)) = M.C * X⁻¹ * S := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hγ2_ne, one_smul]
    have hassoc : DD * (DD⁻¹ * M.C * X⁻¹ * S) = (DD * DD⁻¹) * M.C * X⁻¹ * S := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, mul_inv_of_posDef hM.2, Matrix.one_mul]
  have ht2 : (M.C * (S - Q)⁻¹ * M.Cᵀ) * (γ ^ 2 • (DD⁻¹ * M.C * X⁻¹ * S)) =
      M.C * (S - Q)⁻¹ * S - M.C * X⁻¹ * S := by
    calc (M.C * (S - Q)⁻¹ * M.Cᵀ) * (γ ^ 2 • (DD⁻¹ * M.C * X⁻¹ * S))
        = γ ^ 2 • (M.C * ((S - Q)⁻¹ * (M.Cᵀ * DD⁻¹ * M.C) * X⁻¹) * S) := by
          rw [Matrix.mul_smul]; congr 1; simp only [Matrix.mul_assoc]
      _ = M.C * ((S - Q)⁻¹ * (γ ^ 2 • (M.Cᵀ * DD⁻¹ * M.C)) * X⁻¹) * S := by
          rw [Matrix.mul_smul (S - Q)⁻¹, Matrix.smul_mul _ _ X⁻¹, Matrix.mul_smul M.C,
            Matrix.smul_mul]
      _ = M.C * ((S - Q)⁻¹ - X⁻¹) * S := by rw [hmiddle]
      _ = M.C * (S - Q)⁻¹ * S - M.C * X⁻¹ * S := by simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [ht1, ht2]
  abel

private lemma isSymm_outputFeedbackStageHessian [DecidableEq ιX] [DecidableEq ιY]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {R : Matrix ιU ιU ℝ} {S : Matrix ιX ιX ℝ} {γ : ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef) :
    (outputFeedbackStageHessian M Q R γ S).IsSymm := by
  have hS : S.IsSymm := isHermitian_iff_isSymm.mp (posDef_of_sub_posDef hQ hSQ).isHermitian
  have hXinv : ((riccatiX M Q γ S)⁻¹).IsSymm :=
    isHermitian_iff_isSymm.mp (posDef_riccatiX hM hSQ).inv.isHermitian
  have hR_symm : R.IsSymm := isHermitian_iff_isSymm.mp hR.isHermitian
  have hΨinv : (((γ ^ 2)⁻¹ • (M.D * M.Dᵀ) + M.C * (S - Q)⁻¹ * M.Cᵀ)⁻¹).IsSymm :=
    isHermitian_iff_isSymm.mp (posDef_outputWeight hγ hM hSQ).inv.isHermitian
  have hQxx : (S * (riccatiX M Q γ S)⁻¹ * S - S).IsSymm := by
    refine IsSymm.sub ?_ hS
    rw [IsSymm, transpose_mul, transpose_mul, hS.eq, hXinv.eq, Matrix.mul_assoc]
  rw [outputFeedbackStageHessian_def, IsSymm]
  dsimp only
  simp only [fromBlocks_transpose, transpose_fromRows, transpose_fromCols,
    transpose_transpose, transpose_zero, transpose_neg, hQxx.eq, hR_symm.eq, hΨinv.eq]

/-- Exact Schur complement `outputFeedbackStageHessian / Q̂^{yy} = diag((Q⁻¹ - S⁻¹)⁻¹, R)`. -/
theorem schurComplementDD_outputFeedbackStageHessian [DecidableEq ιX] [DecidableEq ιY]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {R : Matrix ιU ιU ℝ} {γ : ℝ} {S : Matrix ιX ιX ℝ}
    (hQ : Q.PosDef) (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef) :
    schurComplementDD (outputFeedbackStageHessian M Q R γ S) =
      fromBlocks (Q⁻¹ - S⁻¹)⁻¹ 0 0 R := by
  let X := riccatiX M Q γ S
  let DD := M.D * M.Dᵀ
  let Qxy := γ ^ 2 • (S * X⁻¹ * M.Cᵀ * DD⁻¹)
  let Ψ := (γ ^ 2)⁻¹ • DD + M.C * (S - Q)⁻¹ * M.Cᵀ
  have hΨ : Ψ.PosDef := posDef_outputWeight hγ hM hSQ
  have hinv_inv : (-Ψ⁻¹)⁻¹ = -Ψ := inv_neg_inv_of_posDef hΨ
  have hΨQxyT : Ψ * Qxyᵀ = M.C * (S - Q)⁻¹ * S :=
    outputWeight_mul_Qxy_transpose hQ hγ hM hSQ
  have hX : X.PosDef := posDef_riccatiX hM hSQ
  have hK : γ ^ 2 • (M.Cᵀ * DD⁻¹ * M.C) = X - (S - Q) := by
    dsimp only [X, DD]
    rw [riccatiX_def]; abel
  have hprod : Qxy * (M.C * (S - Q)⁻¹ * S) =
      S * (S - Q)⁻¹ * S - S * X⁻¹ * S := by
    let SQ := S - Q
    have hSQ' : SQ.PosDef := hSQ
    dsimp only [Qxy]
    calc (γ ^ 2 • (S * X⁻¹ * M.Cᵀ * DD⁻¹)) * (M.C * SQ⁻¹ * S)
        = γ ^ 2 • ((S * X⁻¹) * (M.Cᵀ * DD⁻¹ * M.C) * (SQ⁻¹ * S)) := by
          rw [Matrix.smul_mul]; congr 1; simp only [Matrix.mul_assoc]
      _ = (S * X⁻¹) * (γ ^ 2 • (M.Cᵀ * DD⁻¹ * M.C)) * (SQ⁻¹ * S) := by
          rw [Matrix.mul_smul (S * X⁻¹), Matrix.smul_mul]
      _ = (S * X⁻¹) * (X - SQ) * (SQ⁻¹ * S) := by rw [hK]
      _ = S * SQ⁻¹ * S - S * X⁻¹ * S := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc S X⁻¹ X,
            inv_mul_of_posDef hX, Matrix.mul_one, ← Matrix.mul_assoc S SQ⁻¹ S,
            ← Matrix.mul_assoc (S * X⁻¹ * SQ) SQ⁻¹ S, Matrix.mul_assoc (S * X⁻¹) SQ SQ⁻¹,
            mul_inv_of_posDef hSQ', Matrix.mul_one]
  rw [schurComplementDD_def, outputFeedbackStageHessian_def]
  change fromBlocks (S * X⁻¹ * S - S) 0 0 R -
      fromRows Qxy 0 * (-Ψ⁻¹)⁻¹ * fromCols Qxyᵀ 0 = fromBlocks (Q⁻¹ - S⁻¹)⁻¹ 0 0 R
  rw [hinv_inv, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
    Matrix.mul_assoc (fromRows Qxy 0), mul_fromCols, Matrix.mul_zero, hΨQxyT,
    fromRows_mul_fromCols, hprod]
  simp only [Matrix.mul_zero, Matrix.zero_mul, fromBlocks_add, add_zero]
  congr 1
  calc (S * X⁻¹ * S - S) + (S * (S - Q)⁻¹ * S - S * X⁻¹ * S)
      = S * (S - Q)⁻¹ * S - S := by abel
    _ = (Q⁻¹ - S⁻¹)⁻¹ := (inv_inv_sub_inv_eq hQ hSQ).1.symm

end RiccatiProperties

section StageHessianAdmissibility

private lemma posSemidef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hsymmA : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hsymmB : B.IsSymm := isHermitian_iff_isSymm.mp hB.isHermitian
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero,
      hsymmA.eq, hsymmB.eq]
  · have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := (Sum.elim_comp_inl_inr v).symm
    rw [hv]
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, add_zero, zero_add]
    have hdot : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) ⬝ᵥ
        Sum.elim (A *ᵥ (v ∘ Sum.inl)) (B *ᵥ (v ∘ Sum.inr)) =
        vecQuadForm A (v ∘ Sum.inl) + vecQuadForm B (v ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type, vecQuadForm_def]
    rw [hdot]
    exact add_nonneg (vecQuadForm_nonneg_of_posSemidef hA _)
      (vecQuadForm_nonneg_of_posSemidef hB _)

variable {ιX ιU ιW ιY ιV : Type*} [Fintype ιX] [Fintype ιW] [Fintype ιY] [Fintype ιV]
  [DecidableEq ιX] [DecidableEq ιY]

/-- Admissibility of the reduced stage-cost Hessian `outputFeedbackStageHessian M Q R γ S`. -/
theorem isAdmissibleHessian_outputFeedbackStageHessian [Finite ιU]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {R : Matrix ιU ιU ℝ} {γ : ℝ} {S : Matrix ιX ιX ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef) :
    IsAdmissibleHessian (outputFeedbackStageHessian M Q R γ S) where
  isSymm := isSymm_outputFeedbackStageHessian hQ hR hγ hM hSQ
  dd_negDef := by
    rw [outputFeedbackStageHessian_def]
    simpa only [toBlocks_fromBlocks₂₂, neg_neg] using (posDef_outputWeight hγ hM hSQ).inv
  schur_posSemidef := by
    rw [schurComplementDD_outputFeedbackStageHessian hQ hγ hM hSQ]
    exact posSemidef_fromBlocks_diag (inv_inv_sub_inv_eq hQ hSQ).2.posSemidef hR.posSemidef
  schur_uu_posDef := by
    rw [schurComplementDD_outputFeedbackStageHessian hQ hγ hM hSQ]
    exact hR

/-- Stage-cost quadratic form identity expressing `quadForm₃ (outputFeedbackStageHessian ...)` as
`|x̂|^2_{(Q⁻¹ - S⁻¹)⁻¹} + |u|^2_R` minus the weighted output-innovation norm. -/
theorem quadForm₃_outputFeedbackStageHessian [Fintype ιU]
    {M : OutputFeedbackModel ιX ιU ιW ιY ιV}
    {Q : Matrix ιX ιX ℝ} {R : Matrix ιU ιU ℝ} {γ : ℝ} {S : Matrix ιX ιX ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hγ : 0 < γ)
    (hM : IsRegularOutputFeedbackModel M) (hSQ : (S - Q).PosDef)
    (xhat : ιX → ℝ) (u : ιU → ℝ) (y : ιY → ℝ) :
    quadForm₃ (outputFeedbackStageHessian M Q R γ S) xhat u y =
      vecQuadForm (Q⁻¹ - S⁻¹)⁻¹ xhat + vecQuadForm R u -
        vecQuadForm ((γ ^ 2)⁻¹ • (M.D * M.Dᵀ) + M.C * (S - Q)⁻¹ * M.Cᵀ)⁻¹
          (y - M.C *ᵥ ((S - Q)⁻¹ *ᵥ (S *ᵥ xhat))) := by
  have hadm := isAdmissibleHessian_outputFeedbackStageHessian hQ hR hγ hM hSQ
  rw [quadForm₃_completion hadm.isSymm hadm.dd_negDef xhat u y,
    schurComplementDD_outputFeedbackStageHessian hQ hγ hM hSQ]
  have hdiag : vecQuadForm (fromBlocks (Q⁻¹ - S⁻¹)⁻¹ 0 0 R) (Sum.elim xhat u) =
      vecQuadForm (Q⁻¹ - S⁻¹)⁻¹ xhat + vecQuadForm R u := by
    simp [vecQuadForm_def, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  let Ψ := (γ ^ 2)⁻¹ • (M.D * M.Dᵀ) + M.C * (S - Q)⁻¹ * M.Cᵀ
  have hΨ : Ψ.PosDef := posDef_outputWeight hγ hM hSQ
  have hinv_inv : (-Ψ⁻¹)⁻¹ = -Ψ := inv_neg_inv_of_posDef hΨ
  have hΨQxyT := outputWeight_mul_Qxy_transpose hQ hγ hM hSQ
  have hdStar :
      -((outputFeedbackStageHessian M Q R γ S).toBlocks₂₂⁻¹ *ᵥ
        ((outputFeedbackStageHessian M Q R γ S).toBlocks₂₁ *ᵥ Sum.elim xhat u)) =
        M.C *ᵥ ((S - Q)⁻¹ *ᵥ (S *ᵥ xhat)) := by
    rw [outputFeedbackStageHessian_def]
    dsimp only [toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁]
    change -((-Ψ⁻¹)⁻¹ *ᵥ
        (fromCols (γ ^ 2 • (S * (riccatiX M Q γ S)⁻¹ * M.Cᵀ * (M.D * M.Dᵀ)⁻¹))ᵀ 0 *ᵥ
          Sum.elim xhat u)) = _
    rw [hinv_inv, neg_mulVec, neg_neg, fromCols_mulVec_sumElim, Matrix.zero_mulVec, add_zero,
      mulVec_mulVec, hΨQxyT, mulVec_mulVec, mulVec_mulVec]
  have h22 : -(outputFeedbackStageHessian M Q R γ S).toBlocks₂₂ = Ψ⁻¹ := by
    rw [outputFeedbackStageHessian_def]
    simp [Ψ]
  rw [hdiag, hdStar, h22]

end StageHessianAdmissibility

end Papers.arxiv_2409_04115
