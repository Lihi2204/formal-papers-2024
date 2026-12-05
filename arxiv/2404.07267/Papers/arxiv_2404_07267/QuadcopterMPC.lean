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

public import Papers.arxiv_2404_07267.QuadcopterDiscretization
public import PaperLib.Optimization.Control.SteadyStateMPC.Stability
public import PaperLib.Optimization.Control.SteadyStateMPC.TerminalSet
public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Steady-State-Aware Model Predictive Control for the Parrot Bebop 2 Quadcopter

Formalization of Sections 3.2–3.6 of Mohsen Amiri and Mehdi Hosseinzadeh, *"Closed-Loop Model
Identification and MPC-based Navigation of Quadcopters: A Case Study of Parrot Bebop 2"*,
`arXiv:2404.07267v1`, under standard Lean axioms.

## Main declarations

- **Steady-state target parametrization (Section 3.2)**: `bebop2M`, `bebop2L`, `bebop2W`,
  `bebop2DesiredState`, `bebop2Ad_mul_bebop2M`, `bebop2Ad_mul_bebop2M_add_bebop2Bd_mul_bebop2W`,
  `bebop2Cd_mul_bebop2M`, `quadcopterZOHStateMat_mul_bebop2M`, `outputMatrixCc_mul_bebop2M`,
  `existsUnique_steadyState_bebop2`, and `exists_steadyState_of_parametrization`.
- **MPC horizon, quadratic cost weights, and stabilizing DARE (Sections 3.3 and 3.6)**:
  `bebop2Horizon`, `bebop2Qx`, `bebop2Qu`, `bebop2Qr`, `bebop2Qfx`, `bebop2Qfu`, `bebop2QN`,
  `isStabilizingDARE_bebop2QN`, `posDef_bebop2QN`, and `existsUnique_isStabilizingDARE_bebop2`.
- **Terminal control law, closed-loop observability, and Gilbert–Tan finite determination
  (Section 3.4)**: `bebop2BasePlant`, `isWellPosed_bebop2BasePlant`,
  `isObservable_bebop2Base_terminalClosedLoopMat_gain`, `bebop2OmegaStar`,
  `bebop2OmegaStar_pos`, `bebop2BaseTerminalSet_succ_eq`, `bebop2TerminalSet`, `bebop2MPCPlant`,
  `bebop2TerminalGain`, `bebop2TerminalClosedLoopMat`, `isWellPosed_bebop2MPCPlant`,
  `isSchurStable_bebop2TerminalClosedLoopMat`, `isObservable_bebop2TerminalClosedLoopMat_gain`,
  `convex_bebop2TerminalSet`, `isClosed_bebop2TerminalSet`,
  `isPositiveInvariantSet_bebop2TerminalSet`, `terminalControl_mem_of_mem_bebop2TerminalSet`, and
  `steady_state_mem_interior_bebop2TerminalSet`.
- **Recursive feasibility, existence of minimizers, and closed-loop stability (Section 3.5)**:
  `bebop2MPC_recursive_feasibility`, `bebop2MPC_exists_closedLoopFeasibleSeq`,
  `bebop2MPC_exists_isOptimal`, `bebop2MPC_closedLoop_stability`, and
  `bebop2MPC_exists_closedLoopOptimalSeq`.

## Source correspondence

Corresponds to Section 3 (`sec:Control`, Subsections 3.2–3.6) of `arXiv:2404.07267v1`:

- Steady-state manifold parametrization `(10)` and Footnote 1: `bebop2M`, `bebop2L`, `bebop2W`,
  `bebop2DesiredState`, `bebop2Ad_mul_bebop2M`, `bebop2Cd_mul_bebop2M`,
  `existsUnique_steadyState_bebop2`, and `exists_steadyState_of_parametrization`.
- MPC optimization problem `(9a)`–`(9d)` and experimental tuning parameters (Section 3.6):
  `bebop2Horizon`, `bebop2Qx`, `bebop2Qu`, `bebop2Qr`, `bebop2Qfx`, `bebop2Qfu`, and
  `bebop2MPCPlant`.
- Stabilizing DARE terminal weight `Q_N` (Section 3.3): `bebop2QN`,
  `isStabilizingDARE_bebop2QN`, `posDef_bebop2QN`, and `existsUnique_isStabilizingDARE_bebop2`.
- Terminal control law and Gilbert–Tan finite-determination terminal set `Omega` `(11)`–`(12)`
  (Section 3.4): `bebop2TerminalGain`, `bebop2TerminalClosedLoopMat`,
  `isObservable_bebop2TerminalClosedLoopMat_gain`, `bebop2OmegaStar`, `bebop2TerminalSet`,
  `convex_bebop2TerminalSet`, `isClosed_bebop2TerminalSet`,
  `isPositiveInvariantSet_bebop2TerminalSet`, and `steady_state_mem_interior_bebop2TerminalSet`.
- Recursive feasibility (Theorem 3.1) and closed-loop asymptotic tracking stability (Theorem 3.2)
  (Section 3.5): `bebop2MPC_recursive_feasibility`, `bebop2MPC_exists_closedLoopFeasibleSeq`,
  `bebop2MPC_exists_isOptimal`, `bebop2MPC_closedLoop_stability`, and
  `bebop2MPC_exists_closedLoopOptimalSeq`.

## Formalization Notes

1. **Steady-state output existence under controllability alone (`arXiv:2404.07267v1`, Section 3.2,
   Footnote 1)**: Footnote 1 states that controllability of `(A_d, B_d)` alone guarantees that for
   every reference `r` there exist `x_f` and `u_f` satisfying `x_f = A_d x_f + B_d u_f` and
   `r = C_d x_f`. While this holds for the position output matrix `bebop2Cd`, controllability of
   `(A_d, B_d)` without a surjectivity condition on the equilibrium output map is insufficient in
   general: `bebop2_controllable_not_surjective_steadyOutput` exhibits a full-row-rank velocity
   output matrix `C_vel` paired with the controllable Parrot Bebop 2 pair `(bebop2Ad, bebop2Bd)`
   for which every equilibrium satisfies `C_vel *ᵥ x_f = 0`, and
   `exists_steadyState_of_parametrization` provides the sharp sufficient condition via an
   invariant-subspace parametrization `(M, L, W)` with `L.mulVec` surjective.
2. **Terminal rollout constant term and stability perturbation (`arXiv:2404.07267v1`, Sections 3.4
   and 3.5)**: Equation `(12)` and the recursive-feasibility proof write the constant offset in the
   predicted terminal control `u_hat(omega | x, theta)` as `- B_d K M theta` (in `R^6`) instead of
   `- K M theta` (in `R^3`), and the proof of Theorem 3.2 substitutes `theta = r` globally in
   `(18)` rather than using a local convex combination `(1 - eps) * theta^*(k) + eps * r` inside
   the interior of `Omega`. Both are handled rigorously via `SteadyStateMPC.terminalPredControl` and
   `SteadyStateMPC.tendsto_closedLoop_of_isOptimal`.
-/

@[expose] public section

namespace Papers.arxiv_2404_07267

open Filter Matrix Topology

/-! ### Section 3.2: Steady-State Parametrization and Target Manifold -/

/-- Steady-state state parametrization matrix $M \in \mathbb{R}^{6 \times 3}$ mapping a position
parameter $\theta = [\theta_1, \theta_2, \theta_3]^\top$ to the zero-velocity equilibrium state
$[\theta_1, 0, \theta_2, 0, \theta_3, 0]^\top$. -/
def bebop2M : Matrix (Fin 6) (Fin 3) ℝ :=
  ![![1, 0, 0],
    ![0, 0, 0],
    ![0, 1, 0],
    ![0, 0, 0],
    ![0, 0, 1],
    ![0, 0, 0]]

/-- Definitional entrywise formula for `bebop2M`. -/
lemma bebop2M_def :
    bebop2M =
      ![![1, 0, 0],
        ![0, 0, 0],
        ![0, 1, 0],
        ![0, 0, 0],
        ![0, 0, 1],
        ![0, 0, 0]] :=
  rfl

/-- Component-wise evaluation of `bebop2M *ᵥ θ`. -/
@[simp, grind =]
lemma bebop2M_mulVec (θ : Fin 3 → ℝ) :
    bebop2M *ᵥ θ = ![θ 0, 0, θ 1, 0, θ 2, 0] := by
  ext i
  rw [bebop2M_def]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Injectivity of the steady-state state parametrization map `θ ↦ bebop2M *ᵥ θ`. -/
theorem injective_bebop2M_mulVec : Function.Injective bebop2M.mulVec := by
  intro θ₁ θ₂ h
  rw [bebop2M_mulVec, bebop2M_mulVec] at h
  ext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 4

/-- Steady-state output parametrization matrix $L = I_3 \in \mathbb{R}^{3 \times 3}$. -/
def bebop2L : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Definitional formula `bebop2L = 1`. -/
lemma bebop2L_def : bebop2L = 1 := rfl

/-- Component-wise evaluation of `bebop2L *ᵥ θ`. -/
@[simp, grind =]
lemma bebop2L_mulVec (θ : Fin 3 → ℝ) : bebop2L *ᵥ θ = θ := by
  rw [bebop2L_def, Matrix.one_mulVec]

/-- Injectivity of `θ ↦ bebop2L *ᵥ θ`. -/
theorem injective_bebop2L_mulVec : Function.Injective bebop2L.mulVec := by
  intro θ₁ θ₂ h
  simpa using h

/-- Surjectivity of `θ ↦ bebop2L *ᵥ θ`. -/
theorem surjective_bebop2L_mulVec : Function.Surjective bebop2L.mulVec :=
  fun r ↦ ⟨r, bebop2L_mulVec r⟩

/-- Steady-state input parametrization matrix $W = 0 \in \mathbb{R}^{3 \times 3}$. -/
def bebop2W : Matrix (Fin 3) (Fin 3) ℝ := 0

/-- Definitional formula `bebop2W = 0`. -/
lemma bebop2W_def : bebop2W = 0 := rfl

/-- Component-wise evaluation of `bebop2W *ᵥ θ`. -/
@[simp, grind =]
lemma bebop2W_mulVec (θ : Fin 3 → ℝ) : bebop2W *ᵥ θ = 0 := by
  rw [bebop2W_def, Matrix.zero_mulVec]

/-- Desired zero-velocity equilibrium state $x_{\mathrm{des}} = [r_1, 0, r_2, 0, r_3, 0]^\top$
associated with a 3D target position $r \in \mathbb{R}^3$. -/
def bebop2DesiredState (r : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![r 0, 0, r 1, 0, r 2, 0]

/-- Definitional formula for `bebop2DesiredState`. -/
lemma bebop2DesiredState_def (r : Fin 3 → ℝ) :
    bebop2DesiredState r = ![r 0, 0, r 1, 0, r 2, 0] :=
  rfl

/-- Equivalence between `bebop2DesiredState r` and `bebop2M *ᵥ r`. -/
@[simp, grind =]
lemma bebop2DesiredState_eq_mulVec (r : Fin 3 → ℝ) :
    bebop2DesiredState r = bebop2M *ᵥ r :=
  (bebop2M_mulVec r).symm

/-- Equilibrium invariance $A_d M = M$ for the discretized Parrot Bebop 2 state matrix. -/
theorem bebop2Ad_mul_bebop2M : bebop2Ad * bebop2M = bebop2M := by
  ext i j
  have hij := congrFun (show (bebop2Ad * bebop2M) *ᵥ Pi.single j 1 =
      bebop2M *ᵥ Pi.single j 1 by
    rw [← Matrix.mulVec_mulVec, bebop2M_mulVec, bebop2Ad_mulVec]
    simp) i
  simpa [Matrix.mulVec_single] using hij

/-- Full steady-state invariance $A_d M + B_d W = M$ for the Parrot Bebop 2 model. -/
theorem bebop2Ad_mul_bebop2M_add_bebop2Bd_mul_bebop2W :
    bebop2Ad * bebop2M + bebop2Bd * bebop2W = bebop2M := by
  rw [bebop2W_def, Matrix.mul_zero, add_zero, bebop2Ad_mul_bebop2M]

/-- Output parametrization identity $C_d M = L$ for the discretized Parrot Bebop 2 model. -/
theorem bebop2Cd_mul_bebop2M : bebop2Cd * bebop2M = bebop2L := by
  ext i j
  have hij := congrFun (show (bebop2Cd * bebop2M) *ᵥ Pi.single j 1 =
      bebop2L *ᵥ Pi.single j 1 by
    rw [← Matrix.mulVec_mulVec, bebop2M_mulVec, bebop2Cd_mulVec, bebop2L_mulVec]
    ext k
    fin_cases k <;> rfl) i
  simpa [Matrix.mulVec_single] using hij

/-- Parametric ZOH equilibrium invariance $A_d(p, h) M = M$ for all quadcopter parameters `p` and
sampling periods `h`. -/
theorem quadcopterZOHStateMat_mul_bebop2M (p : QuadcopterParams) (h : ℝ) :
    quadcopterZOHStateMat p h * bebop2M = bebop2M := by
  ext i j
  have hij := congrFun (show (quadcopterZOHStateMat p h * bebop2M) *ᵥ Pi.single j 1 =
      bebop2M *ᵥ Pi.single j 1 by
    rw [← Matrix.mulVec_mulVec, bebop2M_mulVec, quadcopterZOHStateMat_mulVec]
    simp) i
  simpa [Matrix.mulVec_single] using hij

/-- Continuous-time output parametrization identity $C_c M = L$. -/
theorem outputMatrixCc_mul_bebop2M : outputMatrixCc * bebop2M = bebop2L :=
  bebop2Cd_mul_bebop2M

/-- Existence and uniqueness of the equilibrium state-input pair `(bebop2M *ᵥ r, 0)` achieving
steady output `r` for the discretized Parrot Bebop 2 model. -/
theorem existsUnique_steadyState_bebop2 (r : Fin 3 → ℝ) :
    ∃! p : (Fin 6 → ℝ) × (Fin 3 → ℝ),
      p.1 = bebop2Ad *ᵥ p.1 + bebop2Bd *ᵥ p.2 ∧ r = bebop2Cd *ᵥ p.1 := by
  refine ⟨(bebop2M *ᵥ r, 0), ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec, bebop2Ad_mul_bebop2M]
  · rw [Matrix.mulVec_mulVec, bebop2Cd_mul_bebop2M, bebop2L_mulVec]
  · rintro ⟨x, u⟩ ⟨hx, hr⟩
    have hx0 : x 0 = (bebop2Ad *ᵥ x + bebop2Bd *ᵥ u) 0 := congrFun hx 0
    have hx1 : x 1 = (bebop2Ad *ᵥ x + bebop2Bd *ᵥ u) 1 := congrFun hx 1
    have hx2 : x 2 = (bebop2Ad *ᵥ x + bebop2Bd *ᵥ u) 2 := congrFun hx 2
    have hx3 : x 3 = (bebop2Ad *ᵥ x + bebop2Bd *ᵥ u) 3 := congrFun hx 3
    have hx4 : x 4 = (bebop2Ad *ᵥ x + bebop2Bd *ᵥ u) 4 := congrFun hx 4
    have hx5 : x 5 = (bebop2Ad *ᵥ x + bebop2Bd *ᵥ u) 5 := congrFun hx 5
    rw [Pi.add_apply, bebop2Ad_mulVec, bebop2Bd_mulVec] at hx0 hx1 hx2 hx3 hx4 hx5
    dsimp at hx0 hx1 hx2 hx3 hx4 hx5
    have hvx : x 1 = 0 ∧ u 0 = 0 := ⟨by linarith, by linarith⟩
    have hvy : x 3 = 0 ∧ u 1 = 0 := ⟨by linarith, by linarith⟩
    have hvz : x 5 = 0 ∧ u 2 = 0 := ⟨by linarith, by linarith⟩
    have hr0 : r 0 = (bebop2Cd *ᵥ x) 0 := congrFun hr 0
    have hr1 : r 1 = (bebop2Cd *ᵥ x) 1 := congrFun hr 1
    have hr2 : r 2 = (bebop2Cd *ᵥ x) 2 := congrFun hr 2
    rw [bebop2Cd_mulVec] at hr0 hr1 hr2
    dsimp at hr0 hr1 hr2
    ext i
    · fin_cases i
      · simp [← hr0]
      · simp [hvx.1]
      · simp [← hr1]
      · simp [hvy.1]
      · simp [← hr2]
      · simp [hvz.1]
    · fin_cases i
      · exact hvx.2
      · exact hvy.2
      · exact hvz.2

/-- **General steady-state existence via invariant-subspace parametrization**: if
$A M + B W = M$, $C M = L$, and $L$ acts surjectively on $\mathbb{R}^{n_y}$, then every reference
$r \in \mathbb{R}^{n_y}$ admits an equilibrium pair $(x_f, u_f)$ with $x_f = A x_f + B u_f$ and
$r = C x_f$. -/
theorem exists_steadyState_of_parametrization {n_x n_u n_y n_θ : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_θ]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {C : Matrix n_y n_x ℝ}
    {M : Matrix n_x n_θ ℝ} {L : Matrix n_y n_θ ℝ} {W : Matrix n_u n_θ ℝ}
    (hss : A * M + B * W = M) (hout : C * M = L) (hL : Function.Surjective L.mulVec)
    (r : n_y → ℝ) :
    ∃ x_f u_f, x_f = A *ᵥ x_f + B *ᵥ u_f ∧ r = C *ᵥ x_f := by
  obtain ⟨θ, hθ⟩ := hL r
  refine ⟨M *ᵥ θ, W *ᵥ θ, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hss]
  · rw [Matrix.mulVec_mulVec, hout, hθ]

/-- Counterexample illustrating why controllability of `(A_d, B_d)` alone (Footnote 1) does not
guarantee steady-state output reachability without a compatible output map: pairing the controllable
Parrot Bebop 2 pair `(bebop2Ad, bebop2Bd)` with the velocity output matrix `C_vel` leaves
`r = ![1, 0, 0]` unreachable at steady state because every equilibrium has zero velocity. -/
theorem bebop2_controllable_not_surjective_steadyOutput :
    let C_vel : Matrix (Fin 3) (Fin 6) ℝ :=
      ![![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1]]
    Matrix.IsControllable bebop2Ad bebop2Bd ∧
      ¬ ∃ x_f u_f, x_f = bebop2Ad *ᵥ x_f + bebop2Bd *ᵥ u_f ∧ ![1, 0, 0] = C_vel *ᵥ x_f := by
  intro C_vel
  refine ⟨isControllable_bebop2, ?_⟩
  rintro ⟨x_f, u_f, hx, hr⟩
  have hx0 : x_f 0 = (bebop2Ad *ᵥ x_f + bebop2Bd *ᵥ u_f) 0 := congrFun hx 0
  have hx1 : x_f 1 = (bebop2Ad *ᵥ x_f + bebop2Bd *ᵥ u_f) 1 := congrFun hx 1
  rw [Pi.add_apply, bebop2Ad_mulVec, bebop2Bd_mulVec] at hx0 hx1
  dsimp at hx0 hx1
  have hvx : x_f 1 = 0 := by linarith
  have h0 : (1 : ℝ) = (C_vel *ᵥ x_f) 0 := congrFun hr 0
  have hC0 : (C_vel *ᵥ x_f) 0 = x_f 1 := by
    simp [C_vel, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  linarith

/-! ### Sections 3.3 & 3.6: Cost Weightings and Stabilizing DARE Solution `bebop2QN` -/

/-- MPC prediction horizon $N = 10$ (corresponding to $2.0\text{ s}$ at $T_s = 0.2\text{ s}$). -/
def bebop2Horizon : ℕ := 10

/-- Definitional equality `bebop2Horizon = 10`. -/
lemma bebop2Horizon_def : bebop2Horizon = 10 := rfl

/-- Positivity `0 < bebop2Horizon` of the MPC prediction horizon. -/
lemma bebop2Horizon_pos : 0 < bebop2Horizon := by decide

/-- `NeZero` instance for the positive prediction horizon `bebop2Horizon = 10`. -/
instance instNeZeroBebop2Horizon : NeZero bebop2Horizon := ⟨by decide⟩

/-- Stage state deviation weighting matrix $Q_x = 5 I_6 \in \mathbb{R}^{6 \times 6}$. -/
def bebop2Qx : Matrix (Fin 6) (Fin 6) ℝ := (5 : ℝ) • 1

/-- Definitional formula `bebop2Qx = (5 : ℝ) • 1`. -/
lemma bebop2Qx_def : bebop2Qx = (5 : ℝ) • 1 := rfl

/-- Diagonal representation $Q_x = \mathrm{diag}(5, 5, 5, 5, 5, 5)$ for `bebop2Qx`. -/
theorem bebop2Qx_eq_diagonal : bebop2Qx = Matrix.diagonal ![5, 5, 5, 5, 5, 5] := by
  ext i j
  rw [bebop2Qx_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Strict positive definiteness `bebop2Qx.PosDef`. -/
theorem posDef_bebop2Qx : bebop2Qx.PosDef := by
  rw [bebop2Qx_def]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- Positive semidefiniteness `bebop2Qx.PosSemidef`. -/
theorem posSemidef_bebop2Qx : bebop2Qx.PosSemidef :=
  posDef_bebop2Qx.posSemidef

/-- Stage control effort weighting matrix $Q_u = \mathrm{diag}(35, 20, 1)$. -/
def bebop2Qu : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![35, 20, 1]

/-- Definitional formula `bebop2Qu = Matrix.diagonal ![35, 20, 1]`. -/
lemma bebop2Qu_def : bebop2Qu = Matrix.diagonal ![35, 20, 1] := rfl

/-- Strict positive definiteness `bebop2Qu.PosDef`. -/
theorem posDef_bebop2Qu : bebop2Qu.PosDef := by
  rw [bebop2Qu_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- Reference output tracking weighting matrix $Q_r = 500 I_3 \in \mathbb{R}^{3 \times 3}$. -/
def bebop2Qr : Matrix (Fin 3) (Fin 3) ℝ := (500 : ℝ) • 1

/-- Definitional formula `bebop2Qr = (500 : ℝ) • 1`. -/
lemma bebop2Qr_def : bebop2Qr = (500 : ℝ) • 1 := rfl

/-- Diagonal representation $Q_r = \mathrm{diag}(500, 500, 500)$ for `bebop2Qr`. -/
theorem bebop2Qr_eq_diagonal : bebop2Qr = Matrix.diagonal ![500, 500, 500] := by
  ext i j
  rw [bebop2Qr_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Strict positive definiteness `bebop2Qr.PosDef`. -/
theorem posDef_bebop2Qr : bebop2Qr.PosDef := by
  rw [bebop2Qr_def]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- Desired steady-state deviation weighting matrix $Q_{fx} = I_6 \in \mathbb{R}^{6 \times 6}$. -/
def bebop2Qfx : Matrix (Fin 6) (Fin 6) ℝ := 1

/-- Definitional formula `bebop2Qfx = 1`. -/
lemma bebop2Qfx_def : bebop2Qfx = 1 := rfl

/-- Strict positive definiteness `bebop2Qfx.PosDef`. -/
theorem posDef_bebop2Qfx : bebop2Qfx.PosDef := by
  rw [bebop2Qfx_def]
  exact Matrix.PosDef.one

/-- Positive semidefiniteness `bebop2Qfx.PosSemidef`. -/
theorem posSemidef_bebop2Qfx : bebop2Qfx.PosSemidef :=
  posDef_bebop2Qfx.posSemidef

/-- Desired steady-state input deviation weighting matrix
$Q_{fu} = 0 \in \mathbb{R}^{3 \times 3}$. -/
def bebop2Qfu : Matrix (Fin 3) (Fin 3) ℝ := 0

/-- Definitional formula `bebop2Qfu = 0`. -/
lemma bebop2Qfu_def : bebop2Qfu = 0 := rfl

/-- Positive semidefiniteness `bebop2Qfu.PosSemidef`. -/
theorem posSemidef_bebop2Qfu : bebop2Qfu.PosSemidef := by
  rw [bebop2Qfu_def]
  exact Matrix.PosSemidef.zero

/-- Terminal state weighting matrix $Q_N \in \mathbb{R}^{6 \times 6}$ defined as the Loewner
monotone limit of zero-initialized Riccati value iteration for `(bebop2Ad, bebop2Bd, bebop2Qx,
bebop2Qu)`. -/
noncomputable def bebop2QN : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.loewnerLim (Matrix.riccatiIter bebop2Ad bebop2Bd bebop2Qx bebop2Qu 0)

/-- Definitional formula for `bebop2QN`. -/
lemma bebop2QN_def :
    bebop2QN =
      Matrix.loewnerLim (Matrix.riccatiIter bebop2Ad bebop2Bd bebop2Qx bebop2Qu 0) :=
  rfl

private noncomputable def bebop2Cqx : Matrix (Fin 6) (Fin 6) ℝ := (√5 : ℝ) • 1

private lemma bebop2Cqx_transpose_mul : bebop2Cqxᵀ * bebop2Cqx = bebop2Qx := by
  rw [bebop2Cqx, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt (by norm_num),
    ← bebop2Qx_def]

private lemma isObservable_bebop2Ad_Cqx : Matrix.IsObservable bebop2Ad bebop2Cqx := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 := hx 0
  rw [pow_zero, Matrix.mul_one, bebop2Cqx, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
  exact (smul_eq_zero.mp h0).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- `bebop2QN` is a stabilizing solution of the discrete-time algebraic Riccati equation for
`(bebop2Ad, bebop2Bd, bebop2Qx, bebop2Qu)`. -/
theorem isStabilizingDARE_bebop2QN :
    Matrix.IsStabilizingDARE bebop2Ad bebop2Bd bebop2Qx bebop2Qu bebop2QN := by
  rw [bebop2QN_def, ← bebop2Cqx_transpose_mul]
  exact Matrix.isStabilizingDARE_loewnerLim_riccatiIter posDef_bebop2Qu
    isControllable_bebop2.isStabilizable isObservable_bebop2Ad_Cqx.isDetectable

/-- Strict positive definiteness `bebop2QN.PosDef` of the stabilizing DARE solution. -/
theorem posDef_bebop2QN : bebop2QN.PosDef := by
  rw [bebop2QN_def, ← bebop2Cqx_transpose_mul]
  exact Matrix.posDef_loewnerLim_riccatiIter_of_isObservable posDef_bebop2Qu
    isControllable_bebop2.isStabilizable isObservable_bebop2Ad_Cqx

/-- Existence and uniqueness of the stabilizing DARE solution for `(bebop2Ad, bebop2Bd, bebop2Qx,
bebop2Qu)`. -/
theorem existsUnique_isStabilizingDARE_bebop2 :
    ∃! P, Matrix.IsStabilizingDARE bebop2Ad bebop2Bd bebop2Qx bebop2Qu P :=
  ⟨bebop2QN, isStabilizingDARE_bebop2QN, fun _ hP ↦
    Matrix.eq_of_isStabilizingDARE posSemidef_bebop2Qx posDef_bebop2Qu hP
      isStabilizingDARE_bebop2QN⟩

/-! ### Section 3.4: Terminal Control Law, Closed-Loop Observability, and Terminal Set -/

/-- Auxiliary Parrot Bebop 2 tracking plant with unconstrained terminal set `Set.univ` used to
construct the Gilbert–Tan finite-determination terminal constraint set `bebop2TerminalSet`. -/
noncomputable def bebop2BasePlant :
    SteadyStateMPC.TrackingPlant (Fin 6) (Fin 3) (Fin 3) (Fin 3) where
  A := bebop2Ad
  B := bebop2Bd
  C := bebop2Cd
  M := bebop2M
  L := bebop2L
  W := bebop2W
  N := bebop2Horizon
  Qx := bebop2Qx
  Qu := bebop2Qu
  QN := bebop2QN
  Qr := bebop2Qr
  Qfx := bebop2Qfx
  Qfu := bebop2Qfu
  U := quadcopterInputSet
  Omega := Set.univ

/-- Well-posedness of `bebop2BasePlant`. -/
theorem isWellPosed_bebop2BasePlant : bebop2BasePlant.IsWellPosed := by
  rw [SteadyStateMPC.TrackingPlant.isWellPosed_iff]
  exact ⟨bebop2Horizon_pos, bebop2Ad_mul_bebop2M_add_bebop2Bd_mul_bebop2W, bebop2Cd_mul_bebop2M,
    posSemidef_bebop2Qx, posDef_bebop2Qu, posDef_bebop2QN.posSemidef, posDef_bebop2Qr,
    posSemidef_bebop2Qfx, posSemidef_bebop2Qfu, isStabilizingDARE_bebop2QN⟩

private lemma eq_neg_div_of_tendsto_geom {p v a e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1)
    (hlim : Tendsto (fun k : ℕ ↦ p + a * ((1 - e ^ k) / (1 - e)) * v) atTop (𝓝 0)) :
    p = -(a / (1 - e)) * v := by
  have hpow : Tendsto (fun k : ℕ ↦ e ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one he0 he1
  have hlim' : Tendsto (fun k : ℕ ↦ p + a * ((1 - e ^ k) / (1 - e)) * v)
      atTop (𝓝 (p + a * ((1 - 0) / (1 - e)) * v)) :=
    tendsto_const_nhds.add
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub hpow).div_const (1 - e))).mul_const v)
  have heq := tendsto_nhds_unique hlim hlim'
  rw [sub_zero, mul_one_div] at heq
  linarith

private lemma bebop2Ad_transpose_mulVec (w : Fin 6 → ℝ) :
    bebop2Adᵀ *ᵥ w =
      ![w 0, 0.19895 * w 0 + 0.98952 * w 1,
        w 2, 0.19963 * w 2 + 0.99627 * w 3,
        w 4, 0.16816 * w 4 + 0.69946 * w 5] := by
  rw [Matrix.mulVec_transpose, bebop2Ad_def]
  ext i
  fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six] <;> ring

private lemma bebop2Bd_transpose_mulVec (w : Fin 6 → ℝ) :
    bebop2Bdᵀ *ᵥ w =
      ![-0.10917348 * w 0 - 1.08982035 * w 1,
        -0.141040918 * w 2 - 1.409531141 * w 3,
        -0.030967224 * w 4 - 0.292295416 * w 5] := by
  rw [Matrix.mulVec_transpose, bebop2Bd_def]
  ext i
  fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six] <;> ring

private lemma eigenvector_dare_system {u : Fin 6 → ℝ} {e : ℝ} (he : e ≠ 0)
    (hu_eig : bebop2Ad *ᵥ u = e • u)
    (hu_K : SteadyStateMPC.terminalGain bebop2BasePlant *ᵥ u = 0) :
    let w := bebop2QN *ᵥ u
    bebop2Bdᵀ *ᵥ w = 0 ∧ w - e • (bebop2Adᵀ *ᵥ w) = (5 : ℝ) • u := by
  intro w
  have hgain_u : Matrix.lqrGain bebop2Ad bebop2Bd bebop2Qu bebop2QN *ᵥ u = 0 := by
    rw [SteadyStateMPC.terminalGain_def] at hu_K
    change (-Matrix.lqrGain bebop2Ad bebop2Bd bebop2Qu bebop2QN) *ᵥ u = 0 at hu_K
    rwa [Matrix.neg_mulVec, neg_eq_zero] at hu_K
  have hS : IsUnit (Matrix.lqrControlHessian bebop2Bd bebop2Qu bebop2QN) :=
    Matrix.isUnit_lqrControlHessian bebop2Bd posDef_bebop2Qu isStabilizingDARE_bebop2QN.1
  have hmul := congrArg (· *ᵥ u) (Matrix.lqrControlHessian_mul_lqrGain bebop2Ad bebop2Bd hS)
  rw [← Matrix.mulVec_mulVec, hgain_u, Matrix.mulVec_zero, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu_eig, Matrix.mulVec_smul,
    Matrix.mulVec_smul] at hmul
  have hBdw : bebop2Bdᵀ *ᵥ w = 0 := (smul_eq_zero.mp hmul.symm).resolve_left he
  refine ⟨hBdw, ?_⟩
  have hdare := congrArg (· *ᵥ u)
    (Matrix.isStabilizingDARE_iff.mp isStabilizingDARE_bebop2QN).2.1
  have h1 : (bebop2Adᵀ * bebop2QN * bebop2Ad) *ᵥ u = e • (bebop2Adᵀ *ᵥ w) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu_eig,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  have h0 : (bebop2Bdᵀ * bebop2QN * bebop2Ad) *ᵥ u = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu_eig,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hBdw, smul_zero]
  have h2 :
      (bebop2Adᵀ * bebop2QN * bebop2Bd *
          (Matrix.lqrControlHessian bebop2Bd bebop2Qu bebop2QN)⁻¹ *
          (bebop2Bdᵀ * bebop2QN * bebop2Ad)) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have h3 : bebop2Qx *ᵥ u = (5 : ℝ) • u := by
    rw [bebop2Qx_def, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Matrix.riccatiStep_def, Matrix.sub_mulVec, Matrix.add_mulVec, h1, h2, h3, sub_zero] at hdare
  exact sub_eq_of_eq_add hdare.symm

/-- Kalman observability of the closed-loop terminal pair `(A_d + B_d K, K)` for the Parrot Bebop 2
MPC design. -/
theorem isObservable_bebop2Base_terminalClosedLoopMat_gain :
    Matrix.IsObservable
      (SteadyStateMPC.terminalClosedLoopMat bebop2BasePlant)
      (SteadyStateMPC.terminalGain bebop2BasePlant) := by
  let K := SteadyStateMPC.terminalGain bebop2BasePlant
  let Acl := SteadyStateMPC.terminalClosedLoopMat bebop2BasePlant
  have hAcl_eq : Acl = bebop2Ad + bebop2Bd * K :=
    SteadyStateMPC.terminalClosedLoopMat_def bebop2BasePlant
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have hKx : ∀ k : ℕ, K *ᵥ ((Acl ^ k) *ᵥ x) = 0 := fun k ↦ by
    simpa only [Matrix.mulVec_mulVec] using hx k
  have hpow_Acl : ∀ k : ℕ, (Acl ^ k) *ᵥ x = (bebop2Ad ^ k) *ᵥ x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hBK : (bebop2Bd * K) *ᵥ ((Acl ^ k) *ᵥ x) = 0 := by
        rw [← Matrix.mulVec_mulVec, hKx k, Matrix.mulVec_zero]
      have hstep : Acl *ᵥ ((Acl ^ k) *ᵥ x) = bebop2Ad *ᵥ ((Acl ^ k) *ᵥ x) := by
        nth_rw 1 [hAcl_eq]
        rw [Matrix.add_mulVec, hBK, add_zero]
      rw [pow_succ', ← Matrix.mulVec_mulVec, hstep, ih, Matrix.mulVec_mulVec, ← pow_succ']
  have hstab : Acl.IsSchurStable :=
    SteadyStateMPC.isSchurStable_terminalClosedLoopMat isWellPosed_bebop2BasePlant
  have hlim : Tendsto (fun k : ℕ ↦ (bebop2Ad ^ k) *ᵥ x) atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ M *ᵥ x) := by fun_prop
    have hAcl_lim : Tendsto (fun k : ℕ ↦ (Acl ^ k) *ᵥ x) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hstab)
    exact hAcl_lim.congr hpow_Acl
  have hpow_Ad : ∀ k : ℕ, (bebop2Ad ^ k) *ᵥ x =
      ![x 0 + 0.19895 * ((1 - 0.98952 ^ k) / (1 - 0.98952)) * x 1,
        0.98952 ^ k * x 1,
        x 2 + 0.19963 * ((1 - 0.99627 ^ k) / (1 - 0.99627)) * x 3,
        0.99627 ^ k * x 3,
        x 4 + 0.16816 * ((1 - 0.69946 ^ k) / (1 - 0.69946)) * x 5,
        0.69946 ^ k * x 5] := fun k ↦ by
    induction k with
    | zero => ext i; fin_cases i <;> simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, bebop2Ad_mulVec]
      ext i
      fin_cases i
      · dsimp; field_simp; ring
      · dsimp; ring
      · dsimp; field_simp; ring
      · dsimp; ring
      · dsimp; field_simp; ring
      · dsimp; ring
  have hlim0 : Tendsto
      (fun k : ℕ ↦ x 0 + 0.19895 * ((1 - 0.98952 ^ k) / (1 - 0.98952)) * x 1)
      atTop (𝓝 0) :=
    (tendsto_pi_nhds.mp hlim 0).congr fun k ↦ by rw [hpow_Ad k]; rfl
  have hlim2 : Tendsto
      (fun k : ℕ ↦ x 2 + 0.19963 * ((1 - 0.99627 ^ k) / (1 - 0.99627)) * x 3)
      atTop (𝓝 0) :=
    (tendsto_pi_nhds.mp hlim 2).congr fun k ↦ by rw [hpow_Ad k]; rfl
  have hlim4 : Tendsto
      (fun k : ℕ ↦ x 4 + 0.16816 * ((1 - 0.69946 ^ k) / (1 - 0.69946)) * x 5)
      atTop (𝓝 0) :=
    (tendsto_pi_nhds.mp hlim 4).congr fun k ↦ by rw [hpow_Ad k]; rfl
  have hx0 := eq_neg_div_of_tendsto_geom (by norm_num) (by norm_num) hlim0
  have hx2 := eq_neg_div_of_tendsto_geom (by norm_num) (by norm_num) hlim2
  have hx4 := eq_neg_div_of_tendsto_geom (by norm_num) (by norm_num) hlim4
  let vx : Fin 6 → ℝ := ![-(0.19895 / (1 - 0.98952)), 1, 0, 0, 0, 0]
  let vy : Fin 6 → ℝ := ![0, 0, -(0.19963 / (1 - 0.99627)), 1, 0, 0]
  let vz : Fin 6 → ℝ := ![0, 0, 0, 0, -(0.16816 / (1 - 0.69946)), 1]
  have hvx : bebop2Ad *ᵥ vx = (0.98952 : ℝ) • vx := by
    rw [bebop2Ad_mulVec]
    ext i
    fin_cases i <;> simp [vx]
    norm_num
  have hvy : bebop2Ad *ᵥ vy = (0.99627 : ℝ) • vy := by
    rw [bebop2Ad_mulVec]
    ext i
    fin_cases i <;> simp [vy]
    norm_num
  have hvz : bebop2Ad *ᵥ vz = (0.69946 : ℝ) • vz := by
    rw [bebop2Ad_mulVec]
    ext i
    fin_cases i <;> simp [vz]
    norm_num
  have hx_decomp : x = x 1 • vx + x 3 • vy + x 5 • vz := by
    ext i
    fin_cases i <;> simp [vx, vy, vz, hx0, hx2, hx4] <;> ring
  have hpow_eig : ∀ (v : Fin 6 → ℝ) (e : ℝ), bebop2Ad *ᵥ v = e • v →
      ∀ k : ℕ, (bebop2Ad ^ k) *ᵥ v = (e ^ k) • v := fun v e hv k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, ← pow_succ]
  let ux := K *ᵥ (x 1 • vx)
  let uy := K *ᵥ (x 3 • vy)
  let uz := K *ᵥ (x 5 • vz)
  have hcomb : ∀ k : ℕ,
      (0.98952 : ℝ) ^ k • ux + (0.99627 : ℝ) ^ k • uy + (0.69946 : ℝ) ^ k • uz = 0 := by
    intro k
    have hk : K *ᵥ ((bebop2Ad ^ k) *ᵥ x) = 0 := by rw [← hpow_Acl k]; exact hKx k
    have hpow_x : (bebop2Ad ^ k) *ᵥ x =
        (0.98952 : ℝ) ^ k • (x 1 • vx) + (0.99627 : ℝ) ^ k • (x 3 • vy) +
          (0.69946 : ℝ) ^ k • (x 5 • vz) := by
      conv_lhs => rw [hx_decomp]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hpow_eig vx 0.98952 hvx k, hpow_eig vy 0.99627 hvy k,
        hpow_eig vz 0.69946 hvz k, smul_comm (x 1) ((0.98952 : ℝ) ^ k),
        smul_comm (x 3) ((0.99627 : ℝ) ^ k), smul_comm (x 5) ((0.69946 : ℝ) ^ k)]
    have hK_smul : ∀ (c : ℝ) (v : Fin 6 → ℝ), K *ᵥ (c • v) = c • (K *ᵥ v) :=
      fun c v ↦ Matrix.mulVec_smul K c v
    rw [hpow_x, Matrix.mulVec_add, Matrix.mulVec_add,
      hK_smul ((0.98952 : ℝ) ^ k), hK_smul ((0.99627 : ℝ) ^ k),
      hK_smul ((0.69946 : ℝ) ^ k)] at hk
    exact hk
  have hux : K *ᵥ (x 1 • vx) = 0 := by
    ext j
    have c0 := congrFun (hcomb 0) j
    have c1 := congrFun (hcomb 1) j
    have c2 := congrFun (hcomb 2) j
    dsimp only [ux, uy, uz] at c0 c1 c2
    simp only [Pi.zero_apply]
    norm_num at c0 c1 c2
    linarith
  have huy : K *ᵥ (x 3 • vy) = 0 := by
    ext j
    have c0 := congrFun (hcomb 0) j
    have c1 := congrFun (hcomb 1) j
    have c2 := congrFun (hcomb 2) j
    dsimp only [ux, uy, uz] at c0 c1 c2
    simp only [Pi.zero_apply]
    norm_num at c0 c1 c2
    linarith
  have huz : K *ᵥ (x 5 • vz) = 0 := by
    ext j
    have c0 := congrFun (hcomb 0) j
    have c1 := congrFun (hcomb 1) j
    have c2 := congrFun (hcomb 2) j
    dsimp only [ux, uy, uz] at c0 c1 c2
    simp only [Pi.zero_apply]
    norm_num at c0 c1 c2
    linarith
  obtain ⟨hBdw1, hdare1⟩ := eigenvector_dare_system (u := x 1 • vx) (e := 0.98952)
    (by norm_num) (by rw [Matrix.mulVec_smul, hvx, smul_comm]) hux
  have hx1_zero : x 1 = 0 := by
    have hb0 := congrFun hBdw1 0
    have hd0 := congrFun hdare1 0
    have hd1 := congrFun hdare1 1
    rw [bebop2Bd_transpose_mulVec] at hb0
    rw [Pi.sub_apply, Pi.smul_apply, bebop2Ad_transpose_mulVec] at hd0 hd1
    dsimp [vx] at hb0 hd0 hd1
    linarith
  obtain ⟨hBdw3, hdare3⟩ := eigenvector_dare_system (u := x 3 • vy) (e := 0.99627)
    (by norm_num) (by rw [Matrix.mulVec_smul, hvy, smul_comm]) huy
  have hx3_zero : x 3 = 0 := by
    have hb1 := congrFun hBdw3 1
    have hd2 := congrFun hdare3 2
    have hd3 := congrFun hdare3 3
    rw [bebop2Bd_transpose_mulVec] at hb1
    rw [Pi.sub_apply, Pi.smul_apply, bebop2Ad_transpose_mulVec] at hd2 hd3
    dsimp [vy] at hb1 hd2 hd3
    linarith
  obtain ⟨hBdw5, hdare5⟩ := eigenvector_dare_system (u := x 5 • vz) (e := 0.69946)
    (by norm_num) (by rw [Matrix.mulVec_smul, hvz, smul_comm]) huz
  have hx5_zero : x 5 = 0 := by
    have hb2 := congrFun hBdw5 2
    have hd4 := congrFun hdare5 4
    have hd5 := congrFun hdare5 5
    rw [bebop2Bd_transpose_mulVec] at hb2
    rw [Pi.sub_apply, Pi.smul_apply, bebop2Ad_transpose_mulVec] at hd4 hd5
    dsimp [vz] at hb2 hd4 hd5
    linarith
  rw [hx_decomp, hx1_zero, hx3_zero, hx5_zero]
  simp

/-- Existence of a positive Gilbert–Tan finite-determination horizon for `bebop2BasePlant`. -/
theorem exists_pos_bebop2BaseTerminalSet_succ_eq :
    ∃ ω_star : ℕ, 0 < ω_star ∧
      SteadyStateMPC.terminalSet bebop2BasePlant (ω_star + 1) =
        SteadyStateMPC.terminalSet bebop2BasePlant ω_star :=
  SteadyStateMPC.exists_pos_terminalSet_succ_eq rfl bebop2Ad_mul_bebop2M
    (SteadyStateMPC.isSchurStable_terminalClosedLoopMat isWellPosed_bebop2BasePlant)
    isObservable_bebop2Base_terminalClosedLoopMat_gain
    isCompact_quadcopterInputSet.isBounded zero_mem_interior_quadcopterInputSet

/-- Finite-determination horizon $\omega^\star \in \mathbb{Z}_{>0}$ for the Parrot Bebop 2
terminal constraint set via the Gilbert–Tan maximal output admissible set theorem. -/
noncomputable def bebop2OmegaStar : ℕ :=
  Classical.choose exists_pos_bebop2BaseTerminalSet_succ_eq

/-- Strict positivity $0 < \omega^\star$ of `bebop2OmegaStar`. -/
theorem bebop2OmegaStar_pos : 0 < bebop2OmegaStar :=
  (Classical.choose_spec exists_pos_bebop2BaseTerminalSet_succ_eq).1

/-- Finite-determination fixed-point equality
$\Omega_{\omega^\star + 1} = \Omega_{\omega^\star}$ on `bebop2BasePlant`. -/
theorem bebop2BaseTerminalSet_succ_eq :
    SteadyStateMPC.terminalSet bebop2BasePlant (bebop2OmegaStar + 1) =
      SteadyStateMPC.terminalSet bebop2BasePlant bebop2OmegaStar :=
  (Classical.choose_spec exists_pos_bebop2BaseTerminalSet_succ_eq).2

/-- Positively invariant admissible terminal constraint set $\Omega = \Omega_{\omega^\star}
\subseteq \mathbb{R}^6 \times \mathbb{R}^3$ for the Parrot Bebop 2 steady-state-aware MPC. -/
noncomputable def bebop2TerminalSet : Set ((Fin 6 → ℝ) × (Fin 3 → ℝ)) :=
  SteadyStateMPC.terminalSet bebop2BasePlant bebop2OmegaStar

/-- Definitional characterization of `bebop2TerminalSet`. -/
lemma bebop2TerminalSet_def :
    bebop2TerminalSet = SteadyStateMPC.terminalSet bebop2BasePlant bebop2OmegaStar :=
  rfl

/-- Full Parrot Bebop 2 steady-state-aware MPC tracking plant `bebop2MPCPlant`. -/
noncomputable def bebop2MPCPlant :
    SteadyStateMPC.TrackingPlant (Fin 6) (Fin 3) (Fin 3) (Fin 3) where
  A := bebop2Ad
  B := bebop2Bd
  C := bebop2Cd
  M := bebop2M
  L := bebop2L
  W := bebop2W
  N := bebop2Horizon
  Qx := bebop2Qx
  Qu := bebop2Qu
  QN := bebop2QN
  Qr := bebop2Qr
  Qfx := bebop2Qfx
  Qfu := bebop2Qfu
  U := quadcopterInputSet
  Omega := bebop2TerminalSet

/-- Membership characterization of `bebop2TerminalSet` in terms of `bebop2MPCPlant`. -/
@[simp, grind =]
lemma mem_bebop2TerminalSet_iff {p : (Fin 6 → ℝ) × (Fin 3 → ℝ)} :
    p ∈ bebop2TerminalSet ↔
      ∀ ω ≤ bebop2OmegaStar, SteadyStateMPC.terminalPredControl bebop2MPCPlant ω p.1 p.2 ∈
        quadcopterInputSet := by
  rw [bebop2TerminalSet_def, SteadyStateMPC.mem_terminalSet_iff]
  simp only [SteadyStateMPC.terminalPredControl_def, SteadyStateMPC.terminalControl_def,
    SteadyStateMPC.terminalRollout_def, SteadyStateMPC.terminalGain_def]
  rfl

/-- Terminal LQR state-feedback gain $K = -(Q_u + B_d^\top Q_N B_d)^{-1} B_d^\top Q_N A_d$ for
the Parrot Bebop 2 MPC controller. -/
noncomputable def bebop2TerminalGain : Matrix (Fin 3) (Fin 6) ℝ :=
  SteadyStateMPC.terminalGain bebop2MPCPlant

/-- Definitional formula for `bebop2TerminalGain`. -/
lemma bebop2TerminalGain_def :
    bebop2TerminalGain = SteadyStateMPC.terminalGain bebop2MPCPlant :=
  rfl

/-- Closed-loop terminal state transition matrix $A_d + B_d K$ for the Parrot Bebop 2 MPC
controller. -/
noncomputable def bebop2TerminalClosedLoopMat : Matrix (Fin 6) (Fin 6) ℝ :=
  SteadyStateMPC.terminalClosedLoopMat bebop2MPCPlant

/-- Definitional formula for `bebop2TerminalClosedLoopMat`. -/
lemma bebop2TerminalClosedLoopMat_def :
    bebop2TerminalClosedLoopMat = SteadyStateMPC.terminalClosedLoopMat bebop2MPCPlant :=
  rfl

/-- Well-posedness of `bebop2MPCPlant`. -/
theorem isWellPosed_bebop2MPCPlant : bebop2MPCPlant.IsWellPosed :=
  isWellPosed_bebop2BasePlant

/-- Schur stability of `bebop2TerminalClosedLoopMat`. -/
theorem isSchurStable_bebop2TerminalClosedLoopMat : bebop2TerminalClosedLoopMat.IsSchurStable :=
  SteadyStateMPC.isSchurStable_terminalClosedLoopMat isWellPosed_bebop2MPCPlant

/-- Kalman observability of `(bebop2TerminalClosedLoopMat, bebop2TerminalGain)`. -/
theorem isObservable_bebop2TerminalClosedLoopMat_gain :
    Matrix.IsObservable bebop2TerminalClosedLoopMat bebop2TerminalGain :=
  isObservable_bebop2Base_terminalClosedLoopMat_gain

/-- Convexity of the terminal constraint set `bebop2TerminalSet`. -/
theorem convex_bebop2TerminalSet : Convex ℝ bebop2TerminalSet :=
  SteadyStateMPC.convex_terminalSet convex_quadcopterInputSet bebop2OmegaStar

/-- Topological closedness of the terminal constraint set `bebop2TerminalSet`. -/
theorem isClosed_bebop2TerminalSet : IsClosed bebop2TerminalSet :=
  SteadyStateMPC.isClosed_terminalSet isClosed_quadcopterInputSet bebop2OmegaStar

/-- Positive invariance of `bebop2TerminalSet` under `SteadyStateMPC.terminalStep bebop2MPCPlant`.
-/
theorem isPositiveInvariantSet_bebop2TerminalSet :
    Dynamics.IsPositiveInvariantSet (SteadyStateMPC.terminalStep bebop2MPCPlant) Set.univ
      bebop2TerminalSet :=
  SteadyStateMPC.isPositiveInvariantSet_terminalSet_of_succ_eq bebop2BaseTerminalSet_succ_eq

/-- Every `(x, θ) ∈ bebop2TerminalSet` produces an admissible terminal control input in
`quadcopterInputSet`. -/
theorem terminalControl_mem_of_mem_bebop2TerminalSet :
    ∀ p ∈ bebop2TerminalSet,
      SteadyStateMPC.terminalControl bebop2MPCPlant p.1 p.2 ∈ quadcopterInputSet :=
  fun _ hp ↦ SteadyStateMPC.terminalControl_mem_of_mem_terminalSet hp

/-- Every steady-state pair `(bebop2M *ᵥ θ, θ)` belongs to the topological interior of
`bebop2TerminalSet`. -/
theorem steady_state_mem_interior_bebop2TerminalSet (θ : Fin 3 → ℝ) :
    (bebop2M *ᵥ θ, θ) ∈ interior bebop2TerminalSet :=
  SteadyStateMPC.steady_state_mem_interior_terminalSet rfl bebop2Ad_mul_bebop2M
    zero_mem_interior_quadcopterInputSet θ bebop2OmegaStar

/-! ### Section 3.5: Recursive Feasibility and Closed-Loop Asymptotic Stability -/

/-- **One-step recursive feasibility (Theorem 3.1)**: any feasible MPC plan `(θ, u)` at state `x`
yields a shifted feasible plan at the successor state `bebop2Ad *ᵥ x + bebop2Bd *ᵥ u 0`. -/
theorem bebop2MPC_recursive_feasibility {x : Fin 6 → ℝ} {θ : Fin 3 → ℝ}
    {u : Fin bebop2Horizon → (Fin 3 → ℝ)}
    (hfeas : SteadyStateMPC.IsFeasible bebop2MPCPlant x θ u) :
    SteadyStateMPC.IsFeasible bebop2MPCPlant
      (bebop2Ad *ᵥ x + bebop2Bd *ᵥ u 0) θ
      (SteadyStateMPC.shiftControl u
        (SteadyStateMPC.terminalControl bebop2MPCPlant
          (SteadyStateMPC.predState bebop2MPCPlant x u bebop2Horizon) θ)) :=
  SteadyStateMPC.isFeasible_shiftControl bebop2Horizon_pos hfeas
    terminalControl_mem_of_mem_bebop2TerminalSet
    isPositiveInvariantSet_bebop2TerminalSet

/-- **Infinite-horizon recursive feasibility (Theorem 3.1)**: from any initially feasible plan
`(x₀, θ₀, u₀)` at `k = 0`, there exists an infinite-horizon closed-loop trajectory `(x, θ, u)`
with `x 0 = x₀` that remains feasible for all `k : ℕ`. -/
theorem bebop2MPC_exists_closedLoopFeasibleSeq {x₀ : Fin 6 → ℝ} {θ₀ : Fin 3 → ℝ}
    {u₀ : Fin bebop2Horizon → (Fin 3 → ℝ)}
    (hfeas : SteadyStateMPC.IsFeasible bebop2MPCPlant x₀ θ₀ u₀) :
    ∃ (x : ℕ → Fin 6 → ℝ) (θ : ℕ → Fin 3 → ℝ) (u : ℕ → Fin bebop2Horizon → (Fin 3 → ℝ)),
      x 0 = x₀ ∧ SteadyStateMPC.IsClosedLoopFeasibleSeq bebop2MPCPlant bebop2Horizon_pos x θ u :=
  SteadyStateMPC.exists_closedLoopFeasibleSeq_of_init bebop2Horizon_pos hfeas
    terminalControl_mem_of_mem_bebop2TerminalSet
    isPositiveInvariantSet_bebop2TerminalSet

/-- **Existence of global optimal MPC solutions**: for every target position `r : Fin 3 → ℝ` and
every state `x : Fin 6 → ℝ` admitting at least one feasible plan, the Parrot Bebop 2 MPC problem
attains a global minimum `(θ, u)`. -/
theorem bebop2MPC_exists_isOptimal (r : Fin 3 → ℝ) {x : Fin 6 → ℝ}
    (hfeas : ∃ θ u, SteadyStateMPC.IsFeasible bebop2MPCPlant x θ u) :
    ∃ θ u, SteadyStateMPC.IsOptimal bebop2MPCPlant r (bebop2DesiredState r) 0 x θ u :=
  SteadyStateMPC.exists_isOptimal_of_isFeasible isWellPosed_bebop2MPCPlant
    injective_bebop2L_mulVec isClosed_quadcopterInputSet isClosed_bebop2TerminalSet hfeas

/-- **Closed-loop asymptotic stability and constraint satisfaction (Theorem 3.2)**: for any
target position `r : Fin 3 → ℝ` and any closed-loop sequence `(x, θ, u)` of global optimal MPC
solutions evolving under `x (k + 1) = bebop2Ad *ᵥ x k + bebop2Bd *ᵥ u k 0`, we have
`x k → bebop2DesiredState r`, `u k 0 → 0`, and `bebop2Cd *ᵥ x k → r` as `k → ∞`, while
satisfying the input constraints `u k s ∈ quadcopterInputSet` for all `k` and `s`. -/
theorem bebop2MPC_closedLoop_stability (r : Fin 3 → ℝ)
    {x : ℕ → Fin 6 → ℝ} {θ : ℕ → Fin 3 → ℝ} {u : ℕ → Fin bebop2Horizon → (Fin 3 → ℝ)}
    (hopt : ∀ k, SteadyStateMPC.IsOptimal bebop2MPCPlant r (bebop2DesiredState r) 0
      (x k) (θ k) (u k))
    (hdyn : ∀ k, x (k + 1) = bebop2Ad *ᵥ x k + bebop2Bd *ᵥ u k 0) :
    Tendsto x atTop (𝓝 (bebop2DesiredState r)) ∧
      Tendsto (fun k ↦ u k 0) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ bebop2Cd *ᵥ x k) atTop (𝓝 r) ∧
      ∀ k s, u k s ∈ quadcopterInputSet := by
  have hstab := SteadyStateMPC.tendsto_closedLoop_of_isOptimal isWellPosed_bebop2MPCPlant
    posDef_bebop2Qx injective_bebop2L_mulVec rfl rfl
    ⟨r, (bebop2L_mulVec r).symm, bebop2DesiredState_eq_mulVec r⟩
    zero_mem_interior_quadcopterInputSet terminalControl_mem_of_mem_bebop2TerminalSet
    isPositiveInvariantSet_bebop2TerminalSet steady_state_mem_interior_bebop2TerminalSet
    hopt hdyn
  exact ⟨hstab.1, hstab.2.1, hstab.2.2, fun k s ↦ (hopt k).isFeasible.control_mem s⟩

/-- Every steady state `bebop2M *ᵥ θ₀` is initially feasible for `bebop2MPCPlant` with parameter
`θ₀` and zero control sequence (in particular, the origin `0` is feasible). -/
theorem isFeasible_bebop2MPCPlant_steady_state (θ₀ : Fin 3 → ℝ) :
    SteadyStateMPC.IsFeasible bebop2MPCPlant (bebop2M *ᵥ θ₀) θ₀ 0 := by
  refine (SteadyStateMPC.isFeasible_iff).mpr ⟨fun _ ↦ zero_mem_quadcopterInputSet, ?_⟩
  have hzero : (fun _ : Fin bebop2MPCPlant.N ↦ bebop2MPCPlant.W *ᵥ θ₀) = 0 := by
    ext s i
    change (bebop2W *ᵥ θ₀) i = 0
    simp [bebop2W_mulVec]
  have hss :=
    SteadyStateMPC.predState_steady_state isWellPosed_bebop2MPCPlant.steady_state_eq θ₀ le_rfl
  rw [hzero] at hss
  change (SteadyStateMPC.predState bebop2MPCPlant (bebop2MPCPlant.M *ᵥ θ₀) 0 bebop2MPCPlant.N,
    θ₀) ∈ bebop2TerminalSet
  rw [hss]
  exact interior_subset (steady_state_mem_interior_bebop2TerminalSet θ₀)

/-- Existence and closed-loop convergence of an infinite-horizon optimal MPC trajectory from any
initially feasible state `x₀` (such as `x₀ = 0`) to any target position `r : Fin 3 → ℝ`. -/
theorem bebop2MPC_exists_closedLoopOptimalSeq (r : Fin 3 → ℝ) {x₀ : Fin 6 → ℝ}
    (hfeas : ∃ θ₀ u₀, SteadyStateMPC.IsFeasible bebop2MPCPlant x₀ θ₀ u₀) :
    ∃ (x : ℕ → Fin 6 → ℝ) (θ : ℕ → Fin 3 → ℝ) (u : ℕ → Fin bebop2Horizon → (Fin 3 → ℝ)),
      x 0 = x₀ ∧
      (∀ k, SteadyStateMPC.IsOptimal bebop2MPCPlant r (bebop2DesiredState r) 0
        (x k) (θ k) (u k)) ∧
      (∀ k, x (k + 1) = bebop2Ad *ᵥ x k + bebop2Bd *ᵥ u k 0) ∧
      Tendsto x atTop (𝓝 (bebop2DesiredState r)) ∧
      Tendsto (fun k ↦ u k 0) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ bebop2Cd *ᵥ x k) atTop (𝓝 r) ∧
      ∀ k s, u k s ∈ quadcopterInputSet := by
  let P : (Fin 6 → ℝ) → Prop :=
    fun z ↦ ∃ θ u, SteadyStateMPC.IsFeasible bebop2MPCPlant z θ u
  let optChoice : ∀ z : Fin 6 → ℝ, P z →
      (Fin 3 → ℝ) × (Fin bebop2Horizon → (Fin 3 → ℝ)) := fun z hz ↦
    ⟨Classical.choose (bebop2MPC_exists_isOptimal r hz),
      Classical.choose (Classical.choose_spec (bebop2MPC_exists_isOptimal r hz))⟩
  have hoptChoice : ∀ z (hz : P z),
      SteadyStateMPC.IsOptimal bebop2MPCPlant r (bebop2DesiredState r) 0 z
        (optChoice z hz).1 (optChoice z hz).2 := fun z hz ↦
    Classical.choose_spec (Classical.choose_spec (bebop2MPC_exists_isOptimal r hz))
  let step : {z : Fin 6 → ℝ // P z} → {z : Fin 6 → ℝ // P z} := fun ⟨z, hz⟩ ↦
    ⟨bebop2Ad *ᵥ z + bebop2Bd *ᵥ (optChoice z hz).2 0,
      ⟨(optChoice z hz).1, _,
        bebop2MPC_recursive_feasibility (hoptChoice z hz).isFeasible⟩⟩
  let seq : ℕ → {z : Fin 6 → ℝ // P z} := fun k ↦ step^[k] ⟨x₀, hfeas⟩
  let x : ℕ → Fin 6 → ℝ := fun k ↦ (seq k).1
  let θ : ℕ → Fin 3 → ℝ := fun k ↦ (optChoice (seq k).1 (seq k).2).1
  let u : ℕ → Fin bebop2Horizon → (Fin 3 → ℝ) := fun k ↦ (optChoice (seq k).1 (seq k).2).2
  have hopt : ∀ k, SteadyStateMPC.IsOptimal bebop2MPCPlant r (bebop2DesiredState r) 0
      (x k) (θ k) (u k) := fun k ↦ hoptChoice (seq k).1 (seq k).2
  have hdyn : ∀ k, x (k + 1) = bebop2Ad *ᵥ x k + bebop2Bd *ᵥ u k 0 := fun k ↦ by
    change (step^[k + 1] ⟨x₀, hfeas⟩).1 = _
    rw [Function.iterate_succ_apply']
  obtain ⟨hx, hu0, hy, huU⟩ := bebop2MPC_closedLoop_stability r hopt hdyn
  exact ⟨x, θ, u, rfl, hopt, hdyn, hx, hu0, hy, huU⟩

end Papers.arxiv_2404_07267
