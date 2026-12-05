module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, "Model Predictive Control for
   T-S Fuzzy Markovian Jump Systems Using Dynamic Prediction Optimization", arXiv:2408.14759
   (v1), https://arxiv.org/abs/2408.14759. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14759.OnlineOptimization

/-!
# Offline-to-Online DPO-MPC Synthesis and Stochastic Stability Analysis (Section 4.3)

This module formalizes Section 4.3 of the paper under standard Lean axioms: the two-part
offline-to-online Dynamic Prediction Optimization Model Predictive Control (DPO-MPC) synthesis
bundle (Algorithm 1, deriving $L_{\imath,\upsilon} - M_{\imath,\upsilon} > 0$, invertibility of
$E_{\imath,\upsilon}, F_{\imath,\upsilon}$, and $\mathcal{P}_{\imath,\upsilon} > 0$ automatically
from **OP3**), the online switching control law (Algorithm 2), the genuine stochastic closed-loop
DPO Markov-chain trajectory on the canonical path measure `sys.modeLaw i₀`, and all parts of
Theorem 1 (initial and recursive feasibility of **OP5**, inductive mean-square invariance and
mean-square hard constraint satisfaction, inductive pathwise recursive feasibility under
reachable-transition contractivity, hard constraint satisfaction under Algorithm 2, terminal set
inclusion $\Sigma_{x,\imath} \subseteq \Sigma_{x\xi,\imath}$, stochastic Lyapunov decrease
producing `SatisfiesLyapunovDecrease` directly from `DPOMPCSynthesis`, finite-time steering into
the terminal constraint set in mean square and in probability, and infinite-horizon mean-square
stability).

## Main declarations

* `DPOMPCSynthesis`, `DPOMPCSynthesis.terminalP`, `DPOMPCSynthesis.calP`,
  `DPOMPCSynthesis.calPInv`, `DPOMPCSynthesis.hLM`, `DPOMPCSynthesis.hE_unit`,
  `DPOMPCSynthesis.hF_unit`, `DPOMPCSynthesis.calP_posDef`, `DPOMPCSynthesis.blendedCalP_posDef`,
  `DPOMPCSynthesis.terminalP_posDef`, `DPOMPCSynthesis.calP_mul_calPInv`,
  `DPOMPCSynthesis.recoveredC_eq`, `DPOMPCSynthesis.recoveredAEta_eq`,
  `DPOMPCSynthesis.perturbation_design_guarantees`: Offline DPO-MPC synthesis (Algorithm 1).
* `algorithm2ControlInput`, `algorithm2ControlInput_of_mem_terminalSet`,
  `algorithm2ControlInput_of_not_mem_terminalSet`, `algorithm2ControlInput_eq_controlInput_ite`:
  Online switching control law (Algorithm 2).
* `dpoTrajectoryPrefix`, `dpoTrajectory`, `dpoStateTrajectory`, `dpoEtaTrajectory`,
  `dpoControlTrajectory`, `dpoExpectedLyapunov`, `dpoExpectedStageCost`, `dpoExpectedEllipsoid`,
  `dpoTrajectory_satisfiesLyapunovDecrease`: Genuine stochastic closed-loop DPO trajectory on
  `sys.modeLaw i₀` and direct producer of `SatisfiesLyapunovDecrease`.
* `theorem1_initial_op5_feasibility`, `theorem1_initial_op5_feasibility_of_rule_const`,
  `theorem1_recursive_feasibility_step`, `theorem1_mean_square_invariance_trajectory`,
  `theorem1_pathwise_recursive_feasibility_trajectory`,
  `theorem1_pathwise_op5_feasibility_counterexample`, `theorem1_algorithm2_hard_constraints`,
  `theorem1_terminal_subset_initial_feasible`, `theorem1_dpo_lyapunov_decrease`,
  `theorem1_terminal_lyapunov_decrease`, `theorem1_dpo_cost_and_mean_square_stability`,
  `theorem1_dpo_steers_into_terminalConstraintSet`,
  `theorem1_terminal_cost_and_mean_square_stability`: Full stochastic Theorem 1.

## Source correspondence

* Section 4.3, Theorem 1 (`\label{sec:4-3}`, lines 571–580): `theorem1_initial_op5_feasibility`,
  `theorem1_initial_op5_feasibility_of_rule_const`, `theorem1_recursive_feasibility_step`,
  `theorem1_mean_square_invariance_trajectory`,
  `theorem1_pathwise_recursive_feasibility_trajectory`,
  `theorem1_pathwise_op5_feasibility_counterexample`, `theorem1_algorithm2_hard_constraints`,
  `theorem1_terminal_subset_initial_feasible`, `theorem1_dpo_lyapunov_decrease`,
  `theorem1_terminal_lyapunov_decrease`, `theorem1_dpo_cost_and_mean_square_stability`,
  `theorem1_dpo_steers_into_terminalConstraintSet`,
  `theorem1_terminal_cost_and_mean_square_stability`.
* Section 4.3, Algorithms 1 and 2 (`\label{Alg1}`, lines 583–608): `DPOMPCSynthesis`,
  `algorithm2ControlInput`.
-/

@[expose] public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators MeasureTheory

/-! ### 1. Offline-to-Online DPO-MPC Synthesis (Algorithms 1 & 2) -/

/-- Complete offline DPO-MPC synthesis bundle (Algorithm 1) for a discrete-time T-S fuzzy Markovian
jump system `sys` with `v` controller rules, combining feasible solutions of **OP2**, **OP3** with
matrix factorization $E_{\imath,\upsilon} F_{\imath,\upsilon}^T = M_{\imath,\upsilon} -
L_{\imath,\upsilon}$, the recovered dynamic prediction controller gains, and **OP4**. Positive
definiteness of $L_{\imath,\upsilon} - M_{\imath,\upsilon}$ and $\mathcal{P}_{\imath,\upsilon}$,
as well as invertibility of $E_{\imath,\upsilon}$ and $F_{\imath,\upsilon}$, are derived
automatically from the strict **OP3** dynamic LMI rather than assumed as extra fields. -/
structure DPOMPCSynthesis {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (v : ℕ) where
  /-- State stage-cost weighting matrix $S \in \mathbb{R}^{n_x \times n_x}$. -/
  S : SqMat n_x
  /-- Control input stage-cost weighting matrix $R \in \mathbb{R}^{n_u \times n_u}$. -/
  R : SqMat n_u
  /-- Linear state constraint matrix $\Phi \in \mathbb{R}^{n_x \times n_x}$. -/
  Φ : SqMat n_x
  /-- Elementwise control input amplitude bounds $\breve{u} \in \mathbb{R}^{n_u}$. -/
  u_max : Fin n_u → ℝ
  /-- Elementwise linear state amplitude bounds $\breve{x} \in \mathbb{R}^{n_x}$. -/
  x_max : Fin n_x → ℝ
  /-- Terminal cost upper-bound level parameter $\sigma > 0$. -/
  σ : ℝ
  /-- Slack terminal Lyapunov matrices $W_{\imath, \hbar} \in \mathbb{R}^{n_x \times n_x}$. -/
  W : Fin N → Fin t → SqMat n_x
  /-- Invertible slack matrices $G_{\imath, \upsilon} \in \mathbb{R}^{n_x \times n_x}$. -/
  G : Fin N → Fin v → SqMat n_x
  /-- Pre-multiplied feedback gain variables
  $\tilde{K}_{\imath, \upsilon} \in \mathbb{R}^{n_u \times n_x}$. -/
  K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ
  /-- Terminal input constraint slack matrix $\mathcal{U} \in \mathbb{R}^{n_u \times n_u}$. -/
  U_mat : SqMat n_u
  /-- Terminal state constraint slack matrix $\mathcal{X} \in \mathbb{R}^{n_x \times n_x}$. -/
  X_mat : SqMat n_x
  /-- Feasibility of the offline terminal optimization problem **OP2**. -/
  h_op2 : OP2Feasible sys S R Φ u_max x_max σ W G K_tilde U_mat X_mat
  /-- Perturbation-design block matrices $M_{\imath, \upsilon} \in \mathbb{R}^{n_x \times n_x}$. -/
  M : Fin N → Fin v → SqMat n_x
  /-- Projected feasible-region matrices $L_{\imath, \upsilon} \in \mathbb{R}^{n_x \times n_x}$. -/
  L : Fin N → Fin v → SqMat n_x
  /-- Left factorization matrices $E_{\imath, \upsilon} \in \mathbb{R}^{n_x \times n_x}$. -/
  E : Fin N → Fin v → SqMat n_x
  /-- Right factorization matrices $F_{\imath, \upsilon} \in \mathbb{R}^{n_x \times n_x}$. -/
  F : Fin N → Fin v → SqMat n_x
  /-- Transformed perturbation gain variables
  $X_{\imath, \upsilon} \in \mathbb{R}^{n_u \times n_x}$. -/
  X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ
  /-- Transformed controller transition variables
  $Y_{\imath\jmath, \upsilon\omega} \in \mathbb{R}^{n_x \times n_x}$. -/
  Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x
  /-- Augmented input constraint slack matrix $\mathbf{U} \in \mathbb{R}^{n_u \times n_u}$. -/
  U_bold : SqMat n_u
  /-- Augmented state constraint slack matrix $\mathbf{X} \in \mathbb{R}^{n_x \times n_x}$. -/
  X_bold : SqMat n_x
  /-- Feasibility of the offline initial feasible region optimization problem **OP3**. -/
  h_op3 : OP3Feasible sys (recoveredGain K_tilde G) M L X Y U_bold u_max X_bold Φ x_max
  /-- Matrix factorization condition
  $E_{\imath, \upsilon} F_{\imath, \upsilon}^T = M_{\imath, \upsilon} - L_{\imath, \upsilon}$. -/
  hEF : ∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ
  /-- Recovered mode-dependent fuzzy dynamic predictive controller. -/
  ctrl : DPOController N v n_x n_u
  /-- Consistency of the controller feedback gains with
  $K_{\imath, \upsilon} = \tilde{K}_{\imath, \upsilon} G_{\imath, \upsilon}^{-1}$. -/
  hK : ctrl.K = recoveredGain K_tilde G
  /-- Variable substitution relation
  $X_{\imath, \upsilon} = \mathcal{C}_{\imath, \upsilon} F_{\imath, \upsilon}^T$. -/
  hX : ∀ i υ, X i υ = ctrl.C i υ * (F i υ)ᵀ
  /-- Variable substitution relation
  $Y_{\imath\jmath, \upsilon\omega} =
  E_{\jmath, \omega} \mathcal{A}_{\imath, \upsilon} F_{\imath, \upsilon}^T$. -/
  hY : ∀ i j υ ω, Y i j υ ω = E j ω * ctrl.A_eta i υ * (F i υ)ᵀ
  /-- State block of the augmented Lyapunov matrix
  $\Psi_{\imath xx, \upsilon} \in \mathbb{R}^{n_x \times n_x}$. -/
  Psi_xx : Fin N → Fin v → SqMat n_x
  /-- Controller-state block of the augmented Lyapunov matrix
  $\Psi_{\imath\eta\eta, \upsilon} \in \mathbb{R}^{n_x \times n_x}$. -/
  Psi_eta : Fin N → Fin v → SqMat n_x
  /-- Feasibility of the offline augmented Lyapunov optimization problem **OP4**. -/
  h_op4 : OP4Feasible sys ctrl Psi_xx Psi_eta S R

/-- Derived terminal Lyapunov matrices $P_{\imath, \hbar} = \sigma W_{\imath, \hbar}^{-1}$ from
Algorithm 1 Step 2. -/
noncomputable def DPOMPCSynthesis.terminalP {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (ħ : Fin t) : SqMat n_x :=
  syn.σ • (syn.W i ħ)⁻¹

theorem DPOMPCSynthesis.terminalP_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (ħ : Fin t) :
    syn.terminalP i ħ = syn.σ • (syn.W i ħ)⁻¹ := rfl

/-- Factorized augmented ellipsoid matrices $\mathcal{P}_{\imath, \upsilon}$ from Algorithm 1
Step 5. -/
noncomputable def DPOMPCSynthesis.calP {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) : AugMat n_x :=
  factorizedCalP (syn.M i υ) (syn.L i υ) (syn.E i υ) (syn.F i υ)

theorem DPOMPCSynthesis.calP_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) :
    syn.calP i υ = factorizedCalP (syn.M i υ) (syn.L i υ) (syn.E i υ) (syn.F i υ) := rfl

/-- Factorized inverse augmented ellipsoid matrices $\mathcal{P}_{\imath, \upsilon}^{-1}$ from
Algorithm 1 Step 5. -/
noncomputable def DPOMPCSynthesis.calPInv {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) : AugMat n_x :=
  factorizedCalPInv (syn.L i υ) (syn.E i υ) (syn.F i υ)

theorem DPOMPCSynthesis.calPInv_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) :
    syn.calPInv i υ = factorizedCalPInv (syn.L i υ) (syn.E i υ) (syn.F i υ) := rfl

/-- Automatic derivation of $L_{\imath,\upsilon} - M_{\imath,\upsilon} > 0$, invertibility of
$E_{\imath,\upsilon}$ and $F_{\imath,\upsilon}$, and $\mathcal{P}_{\imath,\upsilon} > 0$ from
the strict **OP3** dynamic LMI. -/
theorem DPOMPCSynthesis.hLM_and_units {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) :
    (syn.L i υ - syn.M i υ).PosDef ∧ IsUnit (syn.E i υ).det ∧ IsUnit (syn.F i υ).det ∧
      (syn.calP i υ).PosDef :=
  factorizedCalP_posDef_of_lemma3DynLMI (syn.h_op3.1 i υ) (syn.hEF i υ)
    (syn.h_op3.2.2.2.2.1 i 0 υ υ)

theorem DPOMPCSynthesis.hLM {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) : (syn.L i υ - syn.M i υ).PosDef :=
  (syn.hLM_and_units i υ).1

theorem DPOMPCSynthesis.hE_unit {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) : IsUnit (syn.E i υ).det :=
  (syn.hLM_and_units i υ).2.1

theorem DPOMPCSynthesis.hF_unit {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) : IsUnit (syn.F i υ).det :=
  (syn.hLM_and_units i υ).2.2.1

theorem DPOMPCSynthesis.calP_posDef {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) : (syn.calP i υ).PosDef :=
  (syn.hLM_and_units i υ).2.2.2

theorem DPOMPCSynthesis.blendedCalP_posDef {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) {ϑ : Fin v → ℝ} (hϑ : IsMembershipWeight ϑ) :
    (blendedCalP syn.calP i ϑ).PosDef :=
  Papers.arxiv_2408_14759.blendedCalP_posDef hϑ (syn.calP_posDef i)

theorem DPOMPCSynthesis.terminalP_posDef {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (ħ : Fin t) : (syn.terminalP i ħ).PosDef :=
  (syn.h_op2.hW i ħ).inv.smul syn.h_op2.hσ

/-- Product identity $\mathcal{P}_{\imath, \upsilon} \mathcal{P}_{\imath, \upsilon}^{-1} = I$ in
Algorithm 1 Step 5. -/
theorem DPOMPCSynthesis.calP_mul_calPInv {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) :
    syn.calP i υ * syn.calPInv i υ = 1 := by
  have hM_symm : (syn.M i υ)ᵀ = syn.M i υ := by
    have h := (syn.h_op3.1 i υ).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hL_symm : (syn.L i υ)ᵀ = syn.L i υ := by
    have h := (syn.h_op3.2.1 i υ).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hM_unit : IsUnit (syn.M i υ).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (syn.h_op3.1 i υ).det_pos)
  exact factorizedCalP_mul_factorizedCalPInv hM_symm hL_symm (syn.hEF i υ) hM_unit
    (syn.hE_unit i υ) (syn.hF_unit i υ)

/-- Recovery of the perturbation gain matrix
$\mathcal{C}_{\imath, \upsilon} = X_{\imath, \upsilon} F_{\imath, \upsilon}^{-T}$ in Algorithm 1
Step 5. -/
theorem DPOMPCSynthesis.recoveredC_eq {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) :
    syn.X i υ * ((syn.F i υ)⁻¹)ᵀ = syn.ctrl.C i υ :=
  Papers.arxiv_2408_14759.recoveredC_eq syn.ctrl syn.F syn.X i υ (syn.hX i υ) (syn.hF_unit i υ)

/-- Recovery of the dynamic controller matrix
$\mathcal{A}_{\imath, \upsilon} = \sum_{\jmath=1}^N p_{\imath\jmath} E_{\jmath, \upsilon}^{-1}
Y_{\imath\jmath, \upsilon\upsilon} F_{\imath, \upsilon}^{-T}$ in Algorithm 1 Step 5. -/
theorem DPOMPCSynthesis.recoveredAEta_eq {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) (υ : Fin v) :
    (∑ j : Fin N, sys.P i j • ((syn.E j υ)⁻¹ * syn.Y i j υ υ * ((syn.F i υ)⁻¹)ᵀ)) =
      syn.ctrl.A_eta i υ :=
  Papers.arxiv_2408_14759.recoveredAEta_eq sys syn.ctrl syn.E syn.F syn.Y i υ
    (fun j => syn.hY i j υ υ) (fun j => syn.hE_unit j υ) (syn.hF_unit i υ)

/-- Online receding-horizon switching control law of Algorithm 2: at each time step $s$, if
$x_s \in \Sigma_{x, \imath}$, apply the terminal state-feedback law
$u_s = K_{\imath\vartheta} x_s$; otherwise apply the DPO predictive control law
$u_s = K_{\imath\vartheta} x_s + \mathcal{C}_{\imath\vartheta} \eta_s$. -/
noncomputable def algorithm2ControlInput {N t v n_x n_u : ℕ}
    (P : Fin N → Fin t → SqMat n_x) (σ : ℝ) (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) (ϑ : Fin v → ℝ) (x η : Fin n_x → ℝ) : Fin n_u → ℝ := by
  classical
  exact if x ∈ terminalConstraintSet P σ i θ then terminalControlInput ctrl.K i ϑ x
  else ctrl.controlInput i ϑ x η

theorem algorithm2ControlInput_of_mem_terminalSet {N t v n_x n_u : ℕ}
    (P : Fin N → Fin t → SqMat n_x) (σ : ℝ) (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) (ϑ : Fin v → ℝ) {x : Fin n_x → ℝ} (η : Fin n_x → ℝ)
    (hx : x ∈ terminalConstraintSet P σ i θ) :
    algorithm2ControlInput P σ ctrl i θ ϑ x η = terminalControlInput ctrl.K i ϑ x := by
  classical
  simp [algorithm2ControlInput, hx]

theorem algorithm2ControlInput_of_not_mem_terminalSet {N t v n_x n_u : ℕ}
    (P : Fin N → Fin t → SqMat n_x) (σ : ℝ) (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) (ϑ : Fin v → ℝ) {x : Fin n_x → ℝ} (η : Fin n_x → ℝ)
    (hx : x ∉ terminalConstraintSet P σ i θ) :
    algorithm2ControlInput P σ ctrl i θ ϑ x η = ctrl.controlInput i ϑ x η := by
  classical
  simp [algorithm2ControlInput, hx]

theorem algorithm2ControlInput_eq_controlInput_ite {N t v n_x n_u : ℕ}
    (P : Fin N → Fin t → SqMat n_x) (σ : ℝ) (ctrl : DPOController N v n_x n_u)
    (i : Fin N) (θ : Fin t → ℝ) (ϑ : Fin v → ℝ) (x η : Fin n_x → ℝ) :
    algorithm2ControlInput P σ ctrl i θ ϑ x η =
      ctrl.controlInput i ϑ x
        (by classical exact if x ∈ terminalConstraintSet P σ i θ then 0 else η) := by
  classical
  by_cases hx : x ∈ terminalConstraintSet P σ i θ
  · simp [algorithm2ControlInput, hx, ctrl.controlInput_zero_eta_eq_terminalControlInput]
  · simp [algorithm2ControlInput, hx]

/-! ### 2. Genuine Stochastic Closed-Loop DPO Trajectory on `sys.modeLaw i₀` -/

/-- Closed-loop augmented DPO trajectory evaluated from a finite mode prefix
$p : \mathrm{Fin}(s + 1) \to \mathcal{I}_N$, capturing causal dependence of $\xi_s = (x_s, \eta_s)$
on $(\zeta_0, \dots, \zeta_{s-1})$. -/
def dpoTrajectoryPrefix {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ η₀ : Fin n_x → ℝ) :
    ∀ s : ℕ, (Fin (s + 1) → Fin N) → AugVec n_x
  | 0, _ => augState x₀ η₀
  | s + 1, p =>
    let ξ_curr := dpoTrajectoryPrefix sys ctrl θ_fn ϑ_fn x₀ η₀ s (fun k => p k.castSucc)
    let x_curr := ξ_curr ∘ Sum.inl
    let i_curr := p (Fin.last s).castSucc
    blendedAugXi sys ctrl i_curr (θ_fn x_curr) (ϑ_fn x_curr) *ᵥ ξ_curr

/-- Closed-loop augmented DPO trajectory $\xi_s(\zeta) = (x_s(\zeta), \eta_s(\zeta))$ along an
infinite Markov mode path $\zeta : \mathbb{N} \to \mathcal{I}_N$. -/
def dpoTrajectory {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x n_u)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ η₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) : AugVec n_x :=
  dpoTrajectoryPrefix sys ctrl θ_fn ϑ_fn x₀ η₀ s (fun k : Fin (s + 1) => ζ k)

/-- Plant state component $x_s(\zeta)$ of the closed-loop augmented DPO trajectory. -/
def dpoStateTrajectory {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ η₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) : Fin n_x → ℝ :=
  dpoTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s ∘ Sum.inl

theorem dpoStateTrajectory_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ η₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    dpoStateTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s =
      dpoTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s ∘ Sum.inl := rfl

/-- Dynamic controller state component $\eta_s(\zeta)$ of the closed-loop DPO trajectory. -/
def dpoEtaTrajectory {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ η₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) : Fin n_x → ℝ :=
  dpoTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s ∘ Sum.inr

/-- DPO control input $u_s(\zeta) = K_{\zeta_s\vartheta} x_s + \mathcal{C}_{\zeta_s\vartheta}
\eta_s$ along the closed-loop trajectory. -/
def dpoControlTrajectory {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ η₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) : Fin n_u → ℝ :=
  let x_s := dpoStateTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s
  let η_s := dpoEtaTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s
  ctrl.controlInput (ζ s) (ϑ_fn x_s) x_s η_s

theorem dpoTrajectory_eq_augState {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ η₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    dpoTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s =
      augState (dpoStateTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s)
        (dpoEtaTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s) := by
  ext (r | r) <;> rfl

@[simp]
theorem dpoTrajectory_zero {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ η₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) :
    dpoTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ 0 = augState x₀ η₀ := rfl

@[simp]
theorem dpoStateTrajectory_zero {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ η₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) :
    dpoStateTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ 0 = x₀ := rfl

@[simp]
theorem dpoEtaTrajectory_zero {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ η₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) :
    dpoEtaTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ 0 = η₀ := rfl

theorem dpoTrajectory_succ {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ η₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    dpoTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ (s + 1) =
      let ξ := dpoTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s
      let x := dpoStateTrajectory sys ctrl θ_fn ϑ_fn x₀ η₀ ζ s
      blendedAugXi sys ctrl (ζ s) (θ_fn x) (ϑ_fn x) *ᵥ ξ := rfl

/-- Expected augmented Lyapunov value
$\mathbb{E}_{\xi_0, i_0}\{\xi_s^T \Psi_{\zeta_s\vartheta(x_s)} \xi_s\}$ under `sys.modeLaw i₀`. -/
noncomputable def dpoExpectedLyapunov {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ η₀ : Fin n_x → ℝ) (s : ℕ) : ℝ :=
  ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
    (ϑ_fn (dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s))
    (dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s) ∂(sys.modeLaw i₀)

/-- Expected stage cost $\mathbb{E}_{\xi_0, i_0}\{\|x_s\|_S^2 + \|u_s\|_R^2\}$ along the closed-loop
DPO trajectory under `sys.modeLaw i₀`. -/
noncomputable def dpoExpectedStageCost {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ η₀ : Fin n_x → ℝ) (s : ℕ) : ℝ :=
  ∫ ζ, stageCost syn.S syn.R
    (dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s)
    (dpoControlTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s) ∂(sys.modeLaw i₀)

/-- Expected augmented ellipsoid quadratic value
$\mathbb{E}_{\xi_0, i_0}\{\xi_s^T \mathcal{P}_{\zeta_s\vartheta(x_s)} \xi_s\}$ along the
closed-loop DPO trajectory under `sys.modeLaw i₀`. -/
noncomputable def dpoExpectedEllipsoid {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ η₀ : Fin n_x → ℝ) (s : ℕ) : ℝ :=
  ∫ ζ, augQuadNormSq
    (blendedCalP syn.calP (ζ s) (ϑ_fn (dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s)))
    (dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s) ∂(sys.modeLaw i₀)

theorem dpoExpectedLyapunov_zero {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ η₀ : Fin n_x → ℝ) :
    dpoExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ η₀ 0 =
      augLyapunov syn.Psi_xx syn.Psi_eta i₀ (ϑ_fn x₀) (augState x₀ η₀) :=
  sys.integral_modeLaw_zero i₀ (fun i => augLyapunov syn.Psi_xx syn.Psi_eta i (ϑ_fn x₀)
    (augState x₀ η₀))

theorem dpoExpectedEllipsoid_zero {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ η₀ : Fin n_x → ℝ) :
    dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ 0 =
      augQuadNormSq (blendedCalP syn.calP i₀ (ϑ_fn x₀)) (augState x₀ η₀) :=
  sys.integral_modeLaw_zero i₀ (fun i => augQuadNormSq (blendedCalP syn.calP i (ϑ_fn x₀))
    (augState x₀ η₀))

/-- Direct producer of `SatisfiesLyapunovDecrease` for the genuine stochastic DPO trajectory from
`DPOMPCSynthesis` (Lemma 5 + Markov tower law `sys.integral_modeLaw_step`). -/
theorem dpoTrajectory_satisfiesLyapunovDecrease {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ}
    {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (i₀ : Fin N) (x₀ η₀ : Fin n_x → ℝ) :
    SatisfiesLyapunovDecrease
      (dpoExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ η₀)
      (dpoExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ η₀) := by
  intro s
  let ξ_pref : (Fin (s + 1) → Fin N) → AugVec n_x :=
    dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s
  let ξ_next_pref : (Fin (s + 1) → Fin N) → AugVec n_x := fun q =>
    let ξ_c := ξ_pref q
    let x_c := ξ_c ∘ Sum.inl
    blendedAugXi sys syn.ctrl (q (Fin.last s)) (θ_fn x_c) (ϑ_fn x_c) *ᵥ ξ_c
  let H : (Fin (s + 1) → Fin N) → Fin N → ℝ := fun q j =>
    augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn (ξ_next_pref q ∘ Sum.inl)) (ξ_next_pref q)
  have h_step :
      dpoExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ η₀ (s + 1) =
        ∫ ζ, (∑ j : Fin N, sys.P (ζ s) j * H (fun k : Fin (s + 1) => ζ k) j)
          ∂(sys.modeLaw i₀) := by
    have h_eq : dpoExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ η₀ (s + 1) =
        ∫ ζ, H (fun k : Fin (s + 1) => ζ k) (ζ (s + 1)) ∂(sys.modeLaw i₀) := rfl
    rw [h_eq, sys.integral_modeLaw_step i₀ s H]
  rw [h_step]
  have h_int₁ :
      Integrable (fun ζ => ∑ j : Fin N, sys.P (ζ s) j * H (fun k : Fin (s + 1) => ζ k) j)
        (sys.modeLaw i₀) :=
    sys.integrable_modeLaw_prefix i₀ s (fun q => ∑ j : Fin N, sys.P (q (Fin.last s)) j * H q j)
  have h_int₂ :
      Integrable
        (fun ζ => augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
          (ϑ_fn (dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s))
          (dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s))
        (sys.modeLaw i₀) :=
    sys.integrable_modeLaw_prefix i₀ s
      (fun q => augLyapunov syn.Psi_xx syn.Psi_eta (q (Fin.last s))
        (ϑ_fn (ξ_pref q ∘ Sum.inl)) (ξ_pref q))
  have h_int₃ :
      Integrable
        (fun ζ => -stageCost syn.S syn.R
          (dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s)
          (dpoControlTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s))
        (sys.modeLaw i₀) :=
    sys.integrable_modeLaw_prefix i₀ s
      (fun q => -stageCost syn.S syn.R (ξ_pref q ∘ Sum.inl)
        (syn.ctrl.controlInput (q (Fin.last s)) (ϑ_fn (ξ_pref q ∘ Sum.inl))
          (ξ_pref q ∘ Sum.inl) (ξ_pref q ∘ Sum.inr)))
  rw [dpoExpectedLyapunov, dpoExpectedStageCost, ← integral_sub h_int₁ h_int₂, ← integral_neg]
  refine integral_mono (h_int₁.sub h_int₂) h_int₃ fun ζ => ?_
  let x_c := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
  let η_c := dpoEtaTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
  let x_n := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ (s + 1)
  have h_aug : dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s = augState x_c η_c :=
    dpoTrajectory_eq_augState sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
  have h_l5 := lemma5_augmented_lyapunov_decrease syn.h_op4.1 syn.h_op4.2.1
    syn.h_op2.hR.posSemidef syn.h_op4.2.2 (ζ s) (hθ x_c) (hϑ x_c) (hϑ x_n) x_c η_c
  rw [← h_aug] at h_l5
  exact h_l5

/-! ### 3. Theorem 1: Recursive Feasibility, Hard Constraints, Steering & Mean-Square Stability -/

/-- Under a feasible offline synthesis `syn : DPOMPCSynthesis sys v`, all rule-level and blended
attracting-domain and hard-constraint LMI conditions of Lemma 3 hold. -/
theorem DPOMPCSynthesis.perturbation_design_guarantees {N t v n_x n_u : ℕ} [NeZero t]
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v) :
    (∀ j υ, (syn.calP j υ).PosDef) ∧
    (∀ i ħ υ ω, ruleAttractingCond sys syn.ctrl syn.calP i ħ υ ω) ∧
    (∀ i υ, ruleInputLMICond syn.ctrl syn.calP syn.U_bold syn.u_max i υ) ∧
    (∀ i υ, ruleStateLMICond syn.calP syn.X_bold syn.Φ syn.x_max i υ) ∧
    (∀ i (θ : Fin t → ℝ) (ϑ ϑ_next : Fin v → ℝ),
      IsMembershipWeight θ → IsMembershipWeight ϑ → IsMembershipWeight ϑ_next →
        blendedAttractingCond sys syn.ctrl syn.calP i θ ϑ ϑ_next ∧
        blendedInputLMICond syn.ctrl syn.calP syn.U_bold syn.u_max i ϑ ∧
        blendedStateLMICond syn.calP syn.X_bold syn.Φ syn.x_max i ϑ) := by
  have h_dyn :
      ∀ i ħ υ ω, (-lemma3DynLMI sys syn.ctrl.K syn.L syn.M syn.X syn.Y i ħ υ ω).PosDef := by
    rw [syn.hK]; exact syn.h_op3.2.2.2.2.1
  have h_in :
      ∀ i υ,
        (-lemma3InputLMI syn.U_bold (syn.ctrl.K i υ) (syn.L i υ) (syn.M i υ)
          (syn.X i υ)).PosSemidef := by
    rw [syn.hK]; exact syn.h_op3.2.2.2.2.2.1
  exact lemma3_perturbation_design sys syn.ctrl syn.M syn.L syn.E syn.F syn.X syn.Y
    syn.U_bold syn.u_max syn.X_bold syn.Φ syn.x_max
    syn.h_op3.1 syn.h_op3.2.1 syn.hEF syn.hX syn.hY
    h_dyn h_in syn.h_op3.2.2.2.2.2.2.1 syn.h_op3.2.2.2.2.2.2.2.1 syn.h_op3.2.2.2.2.2.2.2.2

/-- **Theorem 1 (Part 1a — Rule-Level Initial Feasibility of OP5)**: Given `syn : DPOMPCSynthesis`,
mode $i_0$, rule $\upsilon_0$, and $x_0^T L_{i_0,\upsilon_0}^{-1} x_0 \le 1$, the explicit initial
controller state $\eta_0 = F_{i_0,\upsilon_0}^T L_{i_0,\upsilon_0}^{-1} x_0$ satisfies exact
projection equality and the **OP5** LMI. -/
theorem theorem1_initial_op5_feasibility {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i₀ : Fin N) (υ₀ : Fin v) {x₀ : Fin n_x → ℝ}
    (hx₀ : quadNormSq (syn.L i₀ υ₀)⁻¹ x₀ ≤ 1) :
    let η₀ : Fin n_x → ℝ := ((syn.F i₀ υ₀)ᵀ * (syn.L i₀ υ₀)⁻¹) *ᵥ x₀
    augQuadNormSq (syn.calP i₀ υ₀) (augState x₀ η₀) = quadNormSq (syn.L i₀ υ₀)⁻¹ x₀ ∧
      augQuadNormSq (syn.calP i₀ υ₀) (augState x₀ η₀) ≤ 1 ∧
      (-op5LMI (syn.calP i₀ υ₀) (augState x₀ η₀)).PosSemidef ∧
      ∀ ϑ₀ : Fin v → ℝ, IsMembershipWeight ϑ₀ →
        (augState x₀ η₀ ∈ augmentedEllipsoid syn.calP i₀ ϑ₀ ↔
          (-op5LMI (blendedCalP syn.calP i₀ ϑ₀) (augState x₀ η₀)).PosSemidef) := by
  intro η₀
  have hM_unit : IsUnit (syn.M i₀ υ₀).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (syn.h_op3.1 i₀ υ₀).det_pos)
  have hL_unit : IsUnit (syn.L i₀ υ₀).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt (syn.h_op3.2.1 i₀ υ₀).det_pos)
  have h_eq : augQuadNormSq (syn.calP i₀ υ₀) (augState x₀ η₀) = quadNormSq (syn.L i₀ υ₀)⁻¹ x₀ :=
    augQuadNormSq_factorizedCalP_optimal_eta (syn.hEF i₀ υ₀) hM_unit hL_unit
      (syn.hF_unit i₀ υ₀) x₀
  have h_le : augQuadNormSq (syn.calP i₀ υ₀) (augState x₀ η₀) ≤ 1 := h_eq.le.trans hx₀
  have h_op5 : (-op5LMI (syn.calP i₀ υ₀) (augState x₀ η₀)).PosSemidef :=
    (op5_lmi_iff_mem_augmentedEllipsoid (syn.calP_posDef i₀ υ₀) (augState x₀ η₀)).mpr h_le
  refine ⟨h_eq, h_le, h_op5, fun ϑ₀ hϑ₀ => ?_⟩
  exact (op5_lmi_iff_mem_augmentedEllipsoid (syn.blendedCalP_posDef i₀ hϑ₀) (augState x₀ η₀)).symm

/-- **Theorem 1 (Part 1b — Blended Initial Feasibility of OP5 from $\Sigma_{x\xi, i_0}$)**: When
the factorization matrices $(M, L, E, F)$ are rule-independent at mode $i_0$, any initial state
$x_0 \in \Sigma_{x\xi, i_0}$ lifts directly via $\eta_0 = F_{i_0, 0}^T L_{i_0, 0}^{-1} x_0$ to a
feasible point of the blended online problem **OP5**. -/
theorem theorem1_initial_op5_feasibility_of_rule_const {N t v n_x n_u : ℕ} [NeZero t] [NeZero v]
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v) (i₀ : Fin N) {ϑ₀ : Fin v → ℝ}
    (hM_const : ∀ υ, syn.M i₀ υ = syn.M i₀ 0) (hL_const : ∀ υ, syn.L i₀ υ = syn.L i₀ 0)
    (hE_const : ∀ υ, syn.E i₀ υ = syn.E i₀ 0) (hF_const : ∀ υ, syn.F i₀ υ = syn.F i₀ 0)
    (hϑ₀ : IsMembershipWeight ϑ₀) {x₀ : Fin n_x → ℝ}
    (hx₀ : x₀ ∈ projectedFeasibleRegion syn.L i₀ ϑ₀) :
    let η₀ : Fin n_x → ℝ := ((syn.F i₀ 0)ᵀ * (syn.L i₀ 0)⁻¹) *ᵥ x₀
    augState x₀ η₀ ∈ augmentedEllipsoid syn.calP i₀ ϑ₀ ∧
      (-op5LMI (blendedCalP syn.calP i₀ ϑ₀) (augState x₀ η₀)).PosSemidef := by
  intro η₀
  have h_mem : augState x₀ η₀ ∈ augmentedEllipsoid syn.calP i₀ ϑ₀ :=
    exists_eta_mem_augmentedEllipsoid_of_rule_const hM_const hL_const hE_const hF_const
      (syn.h_op3.1 i₀ 0) (syn.h_op3.2.1 i₀ 0) (syn.hEF i₀ 0) (syn.hF_unit i₀ 0) hϑ₀ hx₀
  exact ⟨h_mem,
    (op5_lmi_iff_mem_augmentedEllipsoid (syn.blendedCalP_posDef i₀ hϑ₀) (augState x₀ η₀)).mpr h_mem⟩

/-- **Theorem 1 (Part 2 — One-Step Mean-Square Invariance, Hard Constraints, and Recursive
Feasibility)**: Whenever $\xi_s$ satisfies the online **OP5** LMI at mode $\imath$, the expected
next-step augmented ellipsoid value strictly contracts (for $\xi_s \ne 0$) and stays $\le 1$, and
the hard input and state amplitude constraints hold. -/
theorem theorem1_recursive_feasibility_step {N t v n_x n_u : ℕ} [NeZero t]
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v) (i : Fin N)
    {θ : Fin t → ℝ} {ϑ ϑ_next : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ) (hϑ_next : IsMembershipWeight ϑ_next)
    {x η : Fin n_x → ℝ}
    (h_op5 : (-op5LMI (blendedCalP syn.calP i ϑ) (augState x η)).PosSemidef) :
    augState x η ∈ augmentedEllipsoid syn.calP i ϑ ∧
      (∑ j : Fin N, sys.P i j * augQuadNormSq (blendedCalP syn.calP j ϑ_next)
        (blendedAugXi sys syn.ctrl i θ ϑ *ᵥ augState x η)) ≤
        augQuadNormSq (blendedCalP syn.calP i ϑ) (augState x η) ∧
      (∑ j : Fin N, sys.P i j * augQuadNormSq (blendedCalP syn.calP j ϑ_next)
        (blendedAugXi sys syn.ctrl i θ ϑ *ᵥ augState x η)) ≤ 1 ∧
      (augState x η ≠ 0 →
        (∑ j : Fin N, sys.P i j * augQuadNormSq (blendedCalP syn.calP j ϑ_next)
          (blendedAugXi sys syn.ctrl i θ ϑ *ᵥ augState x η)) < 1) ∧
      satisfiesInputConstraint syn.u_max (syn.ctrl.controlInput i ϑ x η) ∧
      satisfiesStateConstraint syn.Φ syn.x_max x := by
  have hξ : augState x η ∈ augmentedEllipsoid syn.calP i ϑ :=
    (op5_lmi_iff_mem_augmentedEllipsoid (syn.blendedCalP_posDef i hϑ) (augState x η)).mp h_op5
  have h_blended := syn.perturbation_design_guarantees.2.2.2.2 i θ ϑ ϑ_next hθ hϑ hϑ_next
  rcases h_blended with ⟨h_attr, h_in, h_st⟩
  have h_contract := expected_contractivity_of_blendedAttractingCond h_attr (augState x η)
  have h_le_one := expected_next_le_one_of_mem_augmentedEllipsoid h_attr hξ
  have h_lt_one : augState x η ≠ 0 →
      (∑ j : Fin N, sys.P i j * augQuadNormSq (blendedCalP syn.calP j ϑ_next)
        (blendedAugXi sys syn.ctrl i θ ϑ *ᵥ augState x η)) < 1 := by
    intro hne
    have h_pos := augQuadNormSq_pos h_attr hne
    rw [neg_sub, augQuadNormSq_sub_matrix, ← augQuadNormSq_mulVec,
      augQuadNormSq_sum_matrix] at h_pos
    simp only [augQuadNormSq_smul_matrix] at h_pos
    have hξ_le : augQuadNormSq (blendedCalP syn.calP i ϑ) (augState x η) ≤ 1 := hξ
    linarith
  exact ⟨hξ, h_contract, h_le_one, h_lt_one,
    satisfiesInputConstraint_of_blendedInputLMICond syn.h_op2.hu_nonneg h_in hξ,
    satisfiesStateConstraint_of_blendedStateLMICond syn.h_op2.hx_nonneg h_st hξ⟩

private theorem sq_control_le_of_blendedInputLMICond {N v n_x n_u : ℕ}
    {ctrl : DPOController N v n_x n_u} {calP_fam : Fin N → Fin v → AugMat n_x}
    {U_bold : SqMat n_u} {u_max : Fin n_u → ℝ} {i : Fin N} {ϑ : Fin v → ℝ}
    (hU : U_bold.PosDef) (h_in : blendedInputLMICond ctrl calP_fam U_bold u_max i ϑ)
    (x η : Fin n_x → ℝ) (e : Fin n_u) :
    (ctrl.controlInput i ϑ x η e) ^ 2 ≤
      (u_max e) ^ 2 * augQuadNormSq (blendedCalP calP_fam i ϑ) (augState x η) := by
  let ξ := augState x η
  let a : ℝ := U_bold e e
  let b : ℝ := ctrl.controlInput i ϑ x η e
  have ha_pos : 0 < a := hU.diag_pos
  let y : Fin n_u → ℝ := b • Pi.single e 1
  let z : Fin n_u ⊕ (Fin n_x ⊕ Fin n_x) → ℝ := Sum.elim y (a • ξ)
  have h_psd := (posSemidef_iff_dotProduct_mulVec.mp h_in.1).2 z
  have h_neg :
      -Matrix.fromBlocks (-U_bold) (blendedAugControlGain ctrl i ϑ)
          (blendedAugControlGain ctrl i ϑ)ᵀ (-blendedCalP calP_fam i ϑ) =
        Matrix.fromBlocks U_bold (-blendedAugControlGain ctrl i ϑ)
          (-(blendedAugControlGain ctrl i ϑ)ᵀ) (blendedCalP calP_fam i ϑ) := by
    rw [fromBlocks_neg, neg_neg, neg_neg]
  rw [star_trivial, h_neg] at h_psd
  dsimp only [z] at h_psd
  rw [fromBlocks_mulVec, dotProduct_block] at h_psd
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, neg_mulVec, dotProduct_neg]
    at h_psd
  have hy_U : y ⬝ᵥ (U_bold *ᵥ y) = a * b ^ 2 := by
    simp [y, a, smul_dotProduct, mulVec_smul, single_dotProduct, mulVec_single]; ring
  have h_bu : blendedAugControlGain ctrl i ϑ *ᵥ (a • ξ) = a • ctrl.controlInput i ϑ x η := by
    rw [mulVec_smul, blendedAugControlGain_mulVec_augState]
  have hy_B : y ⬝ᵥ (blendedAugControlGain ctrl i ϑ *ᵥ (a • ξ)) = a * b ^ 2 := by
    rw [h_bu, dotProduct_smul, smul_eq_mul]
    simp only [y, b, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
    ring
  have hξ_BT : (a • ξ) ⬝ᵥ ((blendedAugControlGain ctrl i ϑ)ᵀ *ᵥ y) = a * b ^ 2 := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hy_B]
  have hξ_P : (a • ξ) ⬝ᵥ (blendedCalP calP_fam i ϑ *ᵥ (a • ξ)) =
      a ^ 2 * augQuadNormSq (blendedCalP calP_fam i ϑ) ξ := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← augQuadNormSq_def]
    ring
  rw [hy_U, hy_B, hξ_BT, hξ_P] at h_psd
  have h_b2_le_aP : b ^ 2 ≤ a * augQuadNormSq (blendedCalP calP_fam i ϑ) ξ := by nlinarith
  have h_nonneg_P : 0 ≤ augQuadNormSq (blendedCalP calP_fam i ϑ) ξ := by
    have h_psd_P := (posSemidef_iff_dotProduct_mulVec.mp h_in.1).2 (Sum.elim 0 ξ)
    rw [star_trivial, h_neg, fromBlocks_mulVec, dotProduct_block] at h_psd_P
    simpa [augQuadNormSq_def] using h_psd_P
  exact h_b2_le_aP.trans (mul_le_mul_of_nonneg_right (h_in.2 e) h_nonneg_P)

private theorem sq_state_le_of_blendedStateLMICond {N v n_x : ℕ}
    {calP_fam : Fin N → Fin v → AugMat n_x} {X_bold Φ : SqMat n_x} {x_max : Fin n_x → ℝ}
    {i : Fin N} {ϑ : Fin v → ℝ} (hX : X_bold.PosDef)
    (h_st : blendedStateLMICond calP_fam X_bold Φ x_max i ϑ) (x η : Fin n_x → ℝ) (f : Fin n_x) :
    ((Φ *ᵥ x) f) ^ 2 ≤
      (x_max f) ^ 2 * augQuadNormSq (blendedCalP calP_fam i ϑ) (augState x η) := by
  let ξ := augState x η
  let a : ℝ := X_bold f f
  let b : ℝ := (Φ *ᵥ x) f
  have ha_pos : 0 < a := hX.diag_pos
  let y : Fin n_x → ℝ := b • Pi.single f 1
  let z : Fin n_x ⊕ (Fin n_x ⊕ Fin n_x) → ℝ := Sum.elim y (a • ξ)
  have h_psd := (posSemidef_iff_dotProduct_mulVec.mp h_st.1).2 z
  have h_neg :
      -Matrix.fromBlocks (-X_bold) (Φ * augStateProj) (Φ * augStateProj)ᵀ
          (-blendedCalP calP_fam i ϑ) =
        Matrix.fromBlocks X_bold (-(Φ * augStateProj)) (-(Φ * augStateProj)ᵀ)
          (blendedCalP calP_fam i ϑ) := by
    rw [fromBlocks_neg, neg_neg, neg_neg]
  rw [star_trivial, h_neg] at h_psd
  dsimp only [z] at h_psd
  rw [fromBlocks_mulVec, dotProduct_block] at h_psd
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, neg_mulVec, dotProduct_neg]
    at h_psd
  have hy_X : y ⬝ᵥ (X_bold *ᵥ y) = a * b ^ 2 := by
    simp [y, a, smul_dotProduct, mulVec_smul, single_dotProduct, mulVec_single]; ring
  have h_bx : (Φ * augStateProj) *ᵥ (a • ξ) = a • (Φ *ᵥ x) := by
    rw [mulVec_smul, ← mulVec_mulVec, augStateProj_mulVec_augState]
  have hy_B : y ⬝ᵥ ((Φ * augStateProj) *ᵥ (a • ξ)) = a * b ^ 2 := by
    rw [h_bx, dotProduct_smul, smul_eq_mul]
    simp only [y, b, smul_dotProduct, single_dotProduct, smul_eq_mul, one_mul]
    ring
  have hξ_BT : (a • ξ) ⬝ᵥ ((Φ * augStateProj)ᵀ *ᵥ y) = a * b ^ 2 := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hy_B]
  have hξ_P : (a • ξ) ⬝ᵥ (blendedCalP calP_fam i ϑ *ᵥ (a • ξ)) =
      a ^ 2 * augQuadNormSq (blendedCalP calP_fam i ϑ) ξ := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← augQuadNormSq_def]
    ring
  rw [hy_X, hy_B, hξ_BT, hξ_P] at h_psd
  have h_b2_le_aP : b ^ 2 ≤ a * augQuadNormSq (blendedCalP calP_fam i ϑ) ξ := by nlinarith
  have h_nonneg_P : 0 ≤ augQuadNormSq (blendedCalP calP_fam i ϑ) ξ := by
    have h_psd_P := (posSemidef_iff_dotProduct_mulVec.mp h_st.1).2 (Sum.elim 0 ξ)
    rw [star_trivial, h_neg, fromBlocks_mulVec, dotProduct_block] at h_psd_P
    simpa [augQuadNormSq_def] using h_psd_P
  exact h_b2_le_aP.trans (mul_le_mul_of_nonneg_right (h_st.2 f) h_nonneg_P)

/-- **Theorem 1 (Part 3a — Non-Circular Inductive Mean-Square Invariance & Mean-Square Hard
Constraints)**: Starting solely from initial **OP5** feasibility at $s = 0$
($\xi_0 \in \Sigma_{\xi, i_0}$), the genuine stochastic closed-loop DPO trajectory on
`sys.modeLaw i₀` satisfies for all $s \in \mathbb{N}$:
1. Monotone contraction of the expected ellipsoid value:
   $\mathbb{E}\{\xi_{s+1}^T \mathcal{P}_{\zeta_{s+1}\vartheta(x_{s+1})} \xi_{s+1}\} \le
   \mathbb{E}\{\xi_s^T \mathcal{P}_{\zeta_s\vartheta(x_s)} \xi_s\}$;
2. Mean-square invariance $\mathbb{E}\{\xi_s^T \mathcal{P}_{\zeta_s\vartheta(x_s)} \xi_s\} \le 1$;
3. Mean-square hard input constraints
   $\mathbb{E}\{[u_s]_e^2\} \le [\breve{u}]_e^2$ for all $e$;
4. Mean-square hard state constraints
   $\mathbb{E}\{([\Phi]_f x_s)^2\} \le [\breve{x}]_f^2$ for all $f$. -/
theorem theorem1_mean_square_invariance_trajectory {N t v n_x n_u : ℕ} [NeZero t]
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (i₀ : Fin N) {x₀ η₀ : Fin n_x → ℝ}
    (h_op5_0 : (-op5LMI (blendedCalP syn.calP i₀ (ϑ_fn x₀)) (augState x₀ η₀)).PosSemidef) :
    (∀ s : ℕ, dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ (s + 1) ≤
      dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ s) ∧
    (∀ s : ℕ, dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ s ≤ 1) ∧
    (∀ (s : ℕ) (e : Fin n_u),
      ∫ ζ, (dpoControlTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s e) ^ 2 ∂(sys.modeLaw i₀) ≤
        (syn.u_max e) ^ 2) ∧
    (∀ (s : ℕ) (f : Fin n_x),
      ∫ ζ, ((syn.Φ *ᵥ dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s) f) ^ 2
        ∂(sys.modeLaw i₀) ≤ (syn.x_max f) ^ 2) := by
  have h_mono : ∀ s : ℕ, dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ (s + 1) ≤
      dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ s := by
    intro s
    let ξ_pref : (Fin (s + 1) → Fin N) → AugVec n_x :=
      dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s
    let ξ_next_pref : (Fin (s + 1) → Fin N) → AugVec n_x := fun q =>
      let ξ_c := ξ_pref q
      let x_c := ξ_c ∘ Sum.inl
      blendedAugXi sys syn.ctrl (q (Fin.last s)) (θ_fn x_c) (ϑ_fn x_c) *ᵥ ξ_c
    let H : (Fin (s + 1) → Fin N) → Fin N → ℝ := fun q j =>
      augQuadNormSq (blendedCalP syn.calP j (ϑ_fn (ξ_next_pref q ∘ Sum.inl))) (ξ_next_pref q)
    have h_step : dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ (s + 1) =
        ∫ ζ, (∑ j : Fin N, sys.P (ζ s) j * H (fun k : Fin (s + 1) => ζ k) j)
          ∂(sys.modeLaw i₀) := by
      have h_eq : dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ (s + 1) =
          ∫ ζ, H (fun k : Fin (s + 1) => ζ k) (ζ (s + 1)) ∂(sys.modeLaw i₀) := rfl
      rw [h_eq, sys.integral_modeLaw_step i₀ s H]
    rw [h_step, dpoExpectedEllipsoid]
    have h_int₁ := sys.integrable_modeLaw_prefix i₀ s
      (fun q => ∑ j : Fin N, sys.P (q (Fin.last s)) j * H q j)
    have h_int₂ := sys.integrable_modeLaw_prefix i₀ s
      (fun q => augQuadNormSq (blendedCalP syn.calP (q (Fin.last s))
        (ϑ_fn (ξ_pref q ∘ Sum.inl))) (ξ_pref q))
    refine integral_mono h_int₁ h_int₂ fun ζ => ?_
    let x_c := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
    let x_n := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ (s + 1)
    have h_attr := (syn.perturbation_design_guarantees.2.2.2.2 (ζ s) (θ_fn x_c) (ϑ_fn x_c)
      (ϑ_fn x_n) (hθ x_c) (hϑ x_c) (hϑ x_n)).1
    exact expected_contractivity_of_blendedAttractingCond h_attr
      (dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s)
  have h_le_one : ∀ s : ℕ, dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ s ≤ 1 := by
    intro s
    induction s with
    | zero =>
      rw [dpoExpectedEllipsoid_zero]
      exact (op5_lmi_iff_mem_augmentedEllipsoid (syn.blendedCalP_posDef i₀ (hϑ x₀))
        (augState x₀ η₀)).mp h_op5_0
    | succ s ih => exact (h_mono s).trans ih
  refine ⟨h_mono, h_le_one, ?_, ?_⟩
  · intro s e
    let ξ_pref := dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s
    have h_int_u : Integrable
        (fun ζ => (dpoControlTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s e) ^ 2)
        (sys.modeLaw i₀) :=
      sys.integrable_modeLaw_prefix i₀ s (fun q =>
        (syn.ctrl.controlInput (q (Fin.last s)) (ϑ_fn (ξ_pref q ∘ Sum.inl))
          (ξ_pref q ∘ Sum.inl) (ξ_pref q ∘ Sum.inr) e) ^ 2)
    have h_int_E : Integrable
        (fun ζ => (syn.u_max e) ^ 2 * augQuadNormSq
          (blendedCalP syn.calP (ζ s)
            (ϑ_fn (dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s)))
          (dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s))
        (sys.modeLaw i₀) :=
      (sys.integrable_modeLaw_prefix i₀ s (fun q => augQuadNormSq
        (blendedCalP syn.calP (q (Fin.last s)) (ϑ_fn (ξ_pref q ∘ Sum.inl))) (ξ_pref q))).const_mul
        ((syn.u_max e) ^ 2)
    have h_mono_u :
        ∫ ζ, (dpoControlTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s e) ^ 2 ∂(sys.modeLaw i₀) ≤
          (syn.u_max e) ^ 2 * dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ s := by
      rw [dpoExpectedEllipsoid, ← integral_const_mul]
      refine integral_mono h_int_u h_int_E fun ζ => ?_
      let x_c := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
      let η_c := dpoEtaTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
      have h_in := (syn.perturbation_design_guarantees.2.2.2.2 (ζ s) (θ_fn x_c) (ϑ_fn x_c)
        (ϑ_fn x_c) (hθ x_c) (hϑ x_c) (hϑ x_c)).2.1
      rw [dpoTrajectory_eq_augState]
      exact sq_control_le_of_blendedInputLMICond syn.h_op3.2.2.1 h_in x_c η_c e
    exact h_mono_u.trans (by nlinarith [h_le_one s, sq_nonneg (syn.u_max e)])
  · intro s f
    let ξ_pref := dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s
    have h_int_x : Integrable
        (fun ζ => ((syn.Φ *ᵥ dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s) f) ^ 2)
        (sys.modeLaw i₀) :=
      sys.integrable_modeLaw_prefix i₀ s (fun q => ((syn.Φ *ᵥ (ξ_pref q ∘ Sum.inl)) f) ^ 2)
    have h_int_E : Integrable
        (fun ζ => (syn.x_max f) ^ 2 * augQuadNormSq
          (blendedCalP syn.calP (ζ s)
            (ϑ_fn (dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s)))
          (dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s))
        (sys.modeLaw i₀) :=
      (sys.integrable_modeLaw_prefix i₀ s (fun q => augQuadNormSq
        (blendedCalP syn.calP (q (Fin.last s)) (ϑ_fn (ξ_pref q ∘ Sum.inl))) (ξ_pref q))).const_mul
        ((syn.x_max f) ^ 2)
    have h_mono_x :
        ∫ ζ, ((syn.Φ *ᵥ dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s) f) ^ 2
            ∂(sys.modeLaw i₀) ≤
          (syn.x_max f) ^ 2 * dpoExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ η₀ s := by
      rw [dpoExpectedEllipsoid, ← integral_const_mul]
      refine integral_mono h_int_x h_int_E fun ζ => ?_
      let x_c := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
      let η_c := dpoEtaTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
      have h_st := (syn.perturbation_design_guarantees.2.2.2.2 (ζ s) (θ_fn x_c) (ϑ_fn x_c)
        (ϑ_fn x_c) (hθ x_c) (hϑ x_c) (hϑ x_c)).2.2
      rw [dpoTrajectory_eq_augState]
      exact sq_state_le_of_blendedStateLMICond syn.h_op3.2.2.2.1 h_st x_c η_c f
    exact h_mono_x.trans (by nlinarith [h_le_one s, sq_nonneg (syn.x_max f)])

/-- **Theorem 1 (Part 3b — Non-Circular Pathwise Recursive Feasibility along Reachable Paths)**:
When every reachable mode transition ($p_{\imath\jmath} > 0$) contracts $\mathcal{P}$ pathwise,
initial **OP5** feasibility at $s = 0$ inductively guarantees pathwise membership in
$\Sigma_{\xi,\zeta_s}$, **OP5** LMI feasibility, and hard input and state constraints at every
future time $s \in \mathbb{N}$ along every reachable mode path $\zeta$. -/
theorem theorem1_pathwise_recursive_feasibility_trajectory {N t v n_x n_u : ℕ} [NeZero t]
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (h_path_contract : ∀ i j ħ υ ω, 0 < sys.P i j →
      (-((augRuleXi sys syn.ctrl i ħ υ)ᵀ * syn.calP j ω * augRuleXi sys syn.ctrl i ħ υ -
        syn.calP i υ)).PosSemidef)
    {ζ : ℕ → Fin N} (h_reach : ∀ s : ℕ, 0 < sys.P (ζ s) (ζ (s + 1)))
    {x₀ η₀ : Fin n_x → ℝ}
    (h_op5_0 : (-op5LMI (blendedCalP syn.calP (ζ 0) (ϑ_fn x₀)) (augState x₀ η₀)).PosSemidef)
    (s : ℕ) :
    let ξ_s := dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
    let x_s := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
    let u_s := dpoControlTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
    ξ_s ∈ augmentedEllipsoid syn.calP (ζ s) (ϑ_fn x_s) ∧
      (-op5LMI (blendedCalP syn.calP (ζ s) (ϑ_fn x_s)) ξ_s).PosSemidef ∧
      satisfiesInputConstraint syn.u_max u_s ∧
      satisfiesStateConstraint syn.Φ syn.x_max x_s := by
  have h_inv : ∀ k : ℕ,
      dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ k ∈
        augmentedEllipsoid syn.calP (ζ k)
          (ϑ_fn (dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ k)) := by
    intro k
    induction k with
    | zero =>
      exact (op5_lmi_iff_mem_augmentedEllipsoid (syn.blendedCalP_posDef (ζ 0) (hϑ x₀))
        (augState x₀ η₀)).mp h_op5_0
    | succ k ih =>
      let ξ_k := dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ k
      let x_k := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ k
      let x_next := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ (k + 1)
      let θ := θ_fn x_k
      let ϑ := ϑ_fn x_k
      let ϑ_next := ϑ_fn x_next
      have hθk := hθ x_k; have hϑk := hϑ x_k; have hϑn := hϑ x_next
      rw [mem_augmentedEllipsoid_iff, dpoTrajectory_succ]
      change augQuadNormSq (blendedCalP syn.calP (ζ (k + 1)) ϑ_next)
        (blendedAugXi sys syn.ctrl (ζ k) θ ϑ *ᵥ ξ_k) ≤ 1
      have h_psd_next : (blendedCalP syn.calP (ζ (k + 1)) ϑ_next).PosSemidef :=
        (syn.blendedCalP_posDef (ζ (k + 1)) hϑn).posSemidef
      let w : Fin t × Fin v → ℝ := fun p => θ p.1 * ϑ p.2
      have hw_nn : ∀ p, 0 ≤ w p := fun p => mul_nonneg (hθk.nonneg p.1) (hϑk.nonneg p.2)
      have hw_sum : ∑ p : Fin t × Fin v, w p = 1 := by
        rw [Fintype.sum_prod_type]; exact hθk.sum_mul_eq_one hϑk
      have h_xi_sum : blendedAugXi sys syn.ctrl (ζ k) θ ϑ *ᵥ ξ_k =
          ∑ p : Fin t × Fin v, w p • (augRuleXi sys syn.ctrl (ζ k) p.1 p.2 *ᵥ ξ_k) := by
        have h_mat : blendedAugXi sys syn.ctrl (ζ k) θ ϑ =
            ∑ p : Fin t × Fin v, w p • augRuleXi sys syn.ctrl (ζ k) p.1 p.2 := by
          rw [blendedAugXi_def, Fintype.sum_prod_type]
        rw [h_mat, sum_smul_matrix_mulVec]
      have h_jensen : augQuadNormSq (blendedCalP syn.calP (ζ (k + 1)) ϑ_next)
          (blendedAugXi sys syn.ctrl (ζ k) θ ϑ *ᵥ ξ_k) ≤
          ∑ p : Fin t × Fin v, w p * augQuadNormSq (blendedCalP syn.calP (ζ (k + 1)) ϑ_next)
            (augRuleXi sys syn.ctrl (ζ k) p.1 p.2 *ᵥ ξ_k) := by
        rw [h_xi_sum, augQuadNormSq_def]
        exact dotProduct_mulVec_convex_sum_le h_psd_next hw_nn hw_sum
          (fun p => augRuleXi sys syn.ctrl (ζ k) p.1 p.2 *ᵥ ξ_k)
      have h_expand :
          (∑ p : Fin t × Fin v, w p * augQuadNormSq (blendedCalP syn.calP (ζ (k + 1)) ϑ_next)
            (augRuleXi sys syn.ctrl (ζ k) p.1 p.2 *ᵥ ξ_k)) ≤
          augQuadNormSq (blendedCalP syn.calP (ζ k) ϑ) ξ_k := by
        rw [Fintype.sum_prod_type]
        have h_term : ∀ ħ υ, augQuadNormSq (blendedCalP syn.calP (ζ (k + 1)) ϑ_next)
            (augRuleXi sys syn.ctrl (ζ k) ħ υ *ᵥ ξ_k) ≤
            augQuadNormSq (syn.calP (ζ k) υ) ξ_k := fun ħ υ => by
          rw [blendedCalP_def, augQuadNormSq_sum_matrix]
          simp_rw [augQuadNormSq_smul_matrix]
          have h_le_ω : ∀ ω : Fin v,
              augQuadNormSq (syn.calP (ζ (k + 1)) ω) (augRuleXi sys syn.ctrl (ζ k) ħ υ *ᵥ ξ_k) ≤
                augQuadNormSq (syn.calP (ζ k) υ) ξ_k := fun ω => by
            have h1 := augQuadNormSq_nonneg (h_path_contract (ζ k) (ζ (k + 1)) ħ υ ω (h_reach k))
              ξ_k
            rw [augQuadNormSq_neg_matrix, augQuadNormSq_sub_matrix, ← augQuadNormSq_mulVec] at h1
            linarith
          calc ∑ ω : Fin v, ϑ_next ω * augQuadNormSq (syn.calP (ζ (k + 1)) ω)
                (augRuleXi sys syn.ctrl (ζ k) ħ υ *ᵥ ξ_k)
              ≤ ∑ ω : Fin v, ϑ_next ω * augQuadNormSq (syn.calP (ζ k) υ) ξ_k :=
                Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h_le_ω ω) (hϑn.nonneg ω)
            _ = augQuadNormSq (syn.calP (ζ k) υ) ξ_k := by
                rw [← Finset.sum_mul, hϑn.sum_eq_one, one_mul]
        calc ∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) *
              augQuadNormSq (blendedCalP syn.calP (ζ (k + 1)) ϑ_next)
                (augRuleXi sys syn.ctrl (ζ k) ħ υ *ᵥ ξ_k)
            ≤ ∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) * augQuadNormSq (syn.calP (ζ k) υ) ξ_k := by
              refine Finset.sum_le_sum fun ħ _ => Finset.sum_le_sum fun υ _ =>
                mul_le_mul_of_nonneg_left (h_term ħ υ) (mul_nonneg (hθk.nonneg ħ) (hϑk.nonneg υ))
          _ = augQuadNormSq (blendedCalP syn.calP (ζ k) ϑ) ξ_k := by
              rw [blendedCalP_def, augQuadNormSq_sum_matrix]
              simp_rw [augQuadNormSq_smul_matrix]
              have h_inner : ∀ ħ : Fin t,
                  (∑ υ : Fin v, (θ ħ * ϑ υ) * augQuadNormSq (syn.calP (ζ k) υ) ξ_k) =
                    θ ħ * ∑ υ : Fin v, ϑ υ * augQuadNormSq (syn.calP (ζ k) υ) ξ_k := fun ħ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun υ _ => by ring
              simp_rw [h_inner]
              rw [← Finset.sum_mul, hθk.sum_eq_one, one_mul]
      exact (h_jensen.trans h_expand).trans ih
  have hξ_s := h_inv s
  let x_s := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
  let η_s := dpoEtaTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s
  have h_op5_s :
      (-op5LMI (blendedCalP syn.calP (ζ s) (ϑ_fn x_s))
        (dpoTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀ ζ s)).PosSemidef :=
    (op5_lmi_iff_mem_augmentedEllipsoid (syn.blendedCalP_posDef (ζ s) (hϑ x_s)) _).mpr hξ_s
  have h_op5_aug :
      (-op5LMI (blendedCalP syn.calP (ζ s) (ϑ_fn x_s)) (augState x_s η_s)).PosSemidef := by
    rwa [← dpoTrajectory_eq_augState]
  have h_step := theorem1_recursive_feasibility_step syn (ζ s) (hθ x_s) (hϑ x_s) (hϑ x_s) h_op5_aug
  exact ⟨hξ_s, h_op5_s, h_step.2.2.2.2.1, h_step.2.2.2.2.2⟩

/-- **Theorem 1 (Part 4 — Hard Constraint Satisfaction under Algorithm 2 Switching)**: Whenever
either $x_s \in \Sigma_{x, \imath}$ or $\xi_s$ satisfies the **OP5** LMI, Algorithm 2 satisfies the
hard input and state constraints. -/
theorem theorem1_algorithm2_hard_constraints {N t v n_x n_u : ℕ} [NeZero t]
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v) (i : Fin N)
    {θ : Fin t → ℝ} {ϑ : Fin v → ℝ} (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ)
    (x_s η_s : Fin n_x → ℝ)
    (h_feas : x_s ∈ terminalConstraintSet syn.terminalP syn.σ i θ ∨
      (-op5LMI (blendedCalP syn.calP i ϑ) (augState x_s η_s)).PosSemidef) :
    satisfiesInputConstraint syn.u_max
        (algorithm2ControlInput syn.terminalP syn.σ syn.ctrl i θ ϑ x_s η_s) ∧
      satisfiesStateConstraint syn.Φ syn.x_max x_s := by
  classical
  by_cases hx : x_s ∈ terminalConstraintSet syn.terminalP syn.σ i θ
  · rw [algorithm2ControlInput_of_mem_terminalSet syn.terminalP syn.σ syn.ctrl i θ ϑ η_s hx,
      syn.hK]
    exact syn.h_op2.hard_constraints i hθ hϑ hx
  · rcases h_feas with h_in_term | h_op5
    · exact (hx h_in_term).elim
    · rw [algorithm2ControlInput_of_not_mem_terminalSet syn.terminalP syn.σ syn.ctrl i θ ϑ η_s hx]
      exact (theorem1_recursive_feasibility_step syn i hθ hϑ hϑ h_op5).2.2.2.2

/-- **Theorem 1 (Part 5 — Terminal Constraint Set Inclusion
$\Sigma_{x, \imath} \subseteq \Sigma_{x\xi, \imath}$)**. -/
theorem theorem1_terminal_subset_initial_feasible {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) {θ : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ)
    (h_dom : ∀ i ħ υ, ((syn.W i ħ)⁻¹ - (syn.L i υ)⁻¹).PosSemidef) :
    terminalConstraintSet syn.terminalP syn.σ i θ ⊆ projectedFeasibleRegion syn.L i ϑ := by
  intro x hx
  rw [mem_terminalConstraintSet_iff] at hx
  rw [mem_projectedFeasibleRegion_iff]
  have h1 : syn.σ * (∑ υ : Fin v, ϑ υ * quadNormSq (syn.L i υ)⁻¹ x) ≤
      quadNormSq (blendedP syn.terminalP i θ) x := by
    rw [blendedP_def, quadNormSq_sum_matrix]
    simp_rw [quadNormSq_smul_matrix, DPOMPCSynthesis.terminalP_def, quadNormSq_smul_matrix]
    have h_lhs : syn.σ * (∑ υ : Fin v, ϑ υ * quadNormSq (syn.L i υ)⁻¹ x) =
        ∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) * (syn.σ * quadNormSq (syn.L i υ)⁻¹ x) := by
      rw [Finset.mul_sum]
      calc ∑ υ : Fin v, syn.σ * (ϑ υ * quadNormSq (syn.L i υ)⁻¹ x)
          = (∑ ħ : Fin t, θ ħ) * ∑ υ : Fin v, ϑ υ * (syn.σ * quadNormSq (syn.L i υ)⁻¹ x) := by
            rw [hθ.sum_eq_one, one_mul]; exact Finset.sum_congr rfl fun υ _ => by ring
        _ = ∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) * (syn.σ * quadNormSq (syn.L i υ)⁻¹ x) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ħ _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun υ _ => by ring
    have h_rhs : (∑ ħ : Fin t, θ ħ * (syn.σ * quadNormSq (syn.W i ħ)⁻¹ x)) =
        ∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) * (syn.σ * quadNormSq (syn.W i ħ)⁻¹ x) := by
      refine Finset.sum_congr rfl fun ħ _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ υ : Fin v, θ ħ * ϑ υ) = θ ħ := by
        rw [← Finset.mul_sum, hϑ.sum_eq_one, mul_one]
      rw [this]
    rw [h_lhs, h_rhs]
    refine Finset.sum_le_sum fun ħ _ => Finset.sum_le_sum fun υ _ => ?_
    have h_dom_x := quadNormSq_nonneg (h_dom i ħ υ) x
    rw [quadNormSq_sub_matrix] at h_dom_x
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt syn.h_op2.hσ))
      (mul_nonneg (hθ.nonneg ħ) (hϑ.nonneg υ))
  have h2 : quadNormSq (blendedL syn.L i ϑ)⁻¹ x ≤ ∑ υ : Fin v, ϑ υ * quadNormSq (syn.L i υ)⁻¹ x :=
    quadNormSq_blendedL_inv_le_sum_inv (syn.h_op3.2.1 i) hϑ x
  have h3 : syn.σ * quadNormSq (blendedL syn.L i ϑ)⁻¹ x ≤ syn.σ * 1 := by
    have h2' := mul_le_mul_of_nonneg_left h2 (le_of_lt syn.h_op2.hσ)
    linarith
  exact le_of_mul_le_mul_left h3 syn.h_op2.hσ

/-- **Theorem 1 (Part 6a — One-Step DPO Augmented Lyapunov Decrease)**. -/
theorem theorem1_dpo_lyapunov_decrease {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) {θ : Fin t → ℝ} {ϑ ϑ_next : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ) (hϑ_next : IsMembershipWeight ϑ_next)
    (x η : Fin n_x → ℝ) :
    (∑ j : Fin N, sys.P i j * augLyapunov syn.Psi_xx syn.Psi_eta j ϑ_next
      (blendedAugXi sys syn.ctrl i θ ϑ *ᵥ augState x η)) -
      augLyapunov syn.Psi_xx syn.Psi_eta i ϑ (augState x η) ≤
    -stageCost syn.S syn.R x (syn.ctrl.controlInput i ϑ x η) :=
  lemma5_augmented_lyapunov_decrease syn.h_op4.1 syn.h_op4.2.1 syn.h_op2.hR.posSemidef
    syn.h_op4.2.2 i hθ hϑ hϑ_next x η

/-- **Theorem 1 (Part 6b — One-Step Terminal Lyapunov Decrease)**. -/
theorem theorem1_terminal_lyapunov_decrease {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (i : Fin N) {θ θ_next : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hθ_next : IsMembershipWeight θ_next)
    (hϑ : IsMembershipWeight ϑ) (x : Fin n_x → ℝ) :
    expectedTerminalLyapunovDiff sys syn.terminalP syn.ctrl.K i θ θ_next ϑ x ≤
      -stageCost syn.S syn.R x (terminalControlInput syn.ctrl.K i ϑ x) := by
  rw [syn.hK]; exact syn.h_op2.terminal_cost_condition i hθ hθ_next hϑ x

/-- Coercivity lower bound on the quadratic stage cost: if $S \ge \alpha I_{n_x}$ and $R \ge 0$,
then $\alpha x^T x \le \|x\|_S^2 + \|u\|_R^2$. -/
theorem coercive_stageCost_of_posSemidef {n_x n_u : ℕ} {S : SqMat n_x} {R : SqMat n_u}
    {α : ℝ} (hS_coercive : (S - α • (1 : SqMat n_x)).PosSemidef) (hR : R.PosSemidef)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    α * (x ⬝ᵥ x) ≤ stageCost S R x u := by
  have hS_diff := quadNormSq_nonneg hS_coercive x
  rw [quadNormSq_sub_matrix, quadNormSq_smul_matrix, quadNormSq_one_eq_dotProduct_self] at hS_diff
  have hR_nonneg := quadNormSq_nonneg hR u
  rw [stageCost_def]; linarith

/-- **Theorem 1 (Part 7a — Stochastic DPO Cost Bound & Mean-Square Stability)**: Directly from
`syn : DPOMPCSynthesis sys v` (with zero abstract Lyapunov or coercivity hypotheses), the
closed-loop DPO trajectory on `sys.modeLaw i₀` satisfies `SatisfiesLyapunovDecrease`,
infinite-horizon expected cost bound $\le V_0(\xi_0)$, `IsMeanSquareStable` across all initial
modes and states, Tonelli pathwise $\ell^2$ integrability, and
$\lim_{s \to \infty} \mathbb{E}\{\|x_s\|^2\} = 0$. -/
theorem theorem1_dpo_cost_and_mean_square_stability {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ}
    {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (i₀ : Fin N) (x₀ η₀ : Fin n_x → ℝ) :
    let x_fam := fun x => dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x η₀
    SatisfiesLyapunovDecrease
      (dpoExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ η₀)
      (dpoExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ η₀) ∧
    Summable (dpoExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ η₀) ∧
    ∑' s : ℕ, dpoExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ η₀ s ≤
      augLyapunov syn.Psi_xx syn.Psi_eta i₀ (ϑ_fn x₀) (augState x₀ η₀) ∧
    IsMeanSquareStable sys (fun _ => Set.univ) x_fam ∧
    (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal (x_fam x₀ ζ s ⬝ᵥ x_fam x₀ ζ s) ∂(sys.modeLaw i₀) < ⊤) ∧
    Filter.Tendsto (expectedStateNormSq sys x_fam x₀ i₀) Filter.atTop (nhds 0) := by
  intro x_fam
  obtain ⟨α, hα_pos, hα_psd⟩ := posDef_exists_coercivity syn.h_op2.hS
  have hV_nonneg : ∀ (i : Fin N) (x : Fin n_x → ℝ) (s : ℕ),
      0 ≤ dpoExpectedLyapunov syn θ_fn ϑ_fn i x η₀ s := fun i x s =>
    integral_nonneg fun ζ => by
      rw [augLyapunov_def, blendedAugPsi_def, augQuadNormSq_sum_matrix]
      refine Finset.sum_nonneg fun υ _ => ?_
      rw [augQuadNormSq_smul_matrix]
      exact mul_nonneg ((hϑ _).nonneg υ)
        (augQuadNormSq_nonneg
          (augPsi_posDef (syn.h_op4.1 (ζ s) υ) (syn.h_op4.2.1 (ζ s) υ)).posSemidef _)
  have hcost_nonneg : ∀ (i : Fin N) (x : Fin n_x → ℝ) (s : ℕ),
      0 ≤ dpoExpectedStageCost syn θ_fn ϑ_fn i x η₀ s := fun i x s =>
    integral_nonneg fun ζ => stageCost_nonneg syn.h_op2.hS.posSemidef syn.h_op2.hR.posSemidef _ _
  have h_coercive : ∀ (i : Fin N) (x : Fin n_x → ℝ) (s : ℕ),
      α * expectedStateNormSq sys x_fam x i s ≤ dpoExpectedStageCost syn θ_fn ϑ_fn i x η₀ s := by
    intro i x s
    let ξ_pref := dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x η₀ s
    have h_int_x : Integrable (fun ζ => α * (x_fam x ζ s ⬝ᵥ x_fam x ζ s)) (sys.modeLaw i) :=
      (sys.integrable_modeLaw_prefix i s
        (fun q => (ξ_pref q ∘ Sum.inl) ⬝ᵥ (ξ_pref q ∘ Sum.inl))).const_mul α
    have h_int_c : Integrable
        (fun ζ => stageCost syn.S syn.R (x_fam x ζ s)
          (dpoControlTrajectory sys syn.ctrl θ_fn ϑ_fn x η₀ ζ s))
        (sys.modeLaw i) :=
      sys.integrable_modeLaw_prefix i s (fun q => stageCost syn.S syn.R (ξ_pref q ∘ Sum.inl)
        (syn.ctrl.controlInput (q (Fin.last s)) (ϑ_fn (ξ_pref q ∘ Sum.inl))
          (ξ_pref q ∘ Sum.inl) (ξ_pref q ∘ Sum.inr)))
    rw [expectedStateNormSq_def, dpoExpectedStageCost, ← integral_const_mul]
    exact integral_mono h_int_x h_int_c fun ζ =>
      coercive_stageCost_of_posSemidef hα_psd syn.h_op2.hR.posSemidef _ _
  have h_mss : IsMeanSquareStable sys (fun _ => Set.univ) x_fam := by
    intro i x _
    have h_dec_i := dpoTrajectory_satisfiesLyapunovDecrease syn hθ hϑ i x η₀
    refine summable_of_sum_range_le
      (c := augLyapunov syn.Psi_xx syn.Psi_eta i (ϑ_fn x) (augState x η₀) / α)
      (expectedStateNormSq_nonneg sys x_fam x i) fun M => ?_
    have h_range := sum_range_le_of_satisfiesLyapunovDecrease h_dec_i (hV_nonneg i x) M
    rw [dpoExpectedLyapunov_zero] at h_range
    have h_mul : α * ∑ s ∈ Finset.range M, expectedStateNormSq sys x_fam x i s ≤
        ∑ s ∈ Finset.range M, dpoExpectedStageCost syn θ_fn ϑ_fn i x η₀ s := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s _ => h_coercive i x s
    exact (le_div_iff₀' hα_pos).mpr (h_mul.trans h_range)
  have h_dec := dpoTrajectory_satisfiesLyapunovDecrease syn hθ hϑ i₀ x₀ η₀
  have h_sum_cost := summable_and_tsum_le_of_satisfiesLyapunovDecrease h_dec
    (hV_nonneg i₀ x₀) (hcost_nonneg i₀ x₀)
  rw [dpoExpectedLyapunov_zero] at h_sum_cost
  have h_tonelli :
      ∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal (x_fam x₀ ζ s ⬝ᵥ x_fam x₀ ζ s) ∂(sys.modeLaw i₀) < ⊤ := by
    refine (sys.lintegral_tsum_lt_top_iff_summable_integral i₀
      (fun s ζ => x_fam x₀ ζ s ⬝ᵥ x_fam x₀ ζ s)
      (fun s => (Measurable.of_discrete (f := fun q : Fin (s + 1) → Fin N =>
        (dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s q ∘ Sum.inl) ⬝ᵥ
          (dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s q ∘ Sum.inl))).comp
        (Measurable.of_eval fun k => measurable_pi_apply (k : ℕ)))
      (fun s => sys.integrable_modeLaw_prefix i₀ s
        (fun q => (dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s q ∘ Sum.inl) ⬝ᵥ
          (dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s q ∘ Sum.inl)))
      (fun s ζ => Finset.sum_nonneg fun k _ => mul_self_nonneg _)).mpr ?_
    exact h_mss i₀ x₀ (Set.mem_univ x₀)
  exact ⟨h_dec, h_sum_cost.1, h_sum_cost.2, h_mss, h_tonelli,
    tendsto_zero_of_isMeanSquareStable h_mss i₀ (Set.mem_univ x₀)⟩

/-- **Theorem 1 (Part 7b — Steering into the Terminal Constraint Set $\Sigma_{x,\imath}$)**:
Along the stochastic closed-loop DPO trajectory, the expected terminal Lyapunov value converges to
$0$, enters the terminal level $\le \sigma$ in finite time, and the probability that $x_s$ lies
inside $\Sigma_{x,\zeta_s}$ converges to $1$ as $s \to \infty$. -/
theorem theorem1_dpo_steers_into_terminalConstraintSet {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ}
    {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (i₀ : Fin N) (x₀ η₀ : Fin n_x → ℝ) :
    let x_traj := dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x₀ η₀
    let expTermLyap : ℕ → ℝ := fun s =>
      ∫ ζ, terminalLyapunov syn.terminalP (ζ s) (θ_fn (x_traj ζ s)) (x_traj ζ s) ∂(sys.modeLaw i₀)
    Filter.Tendsto expTermLyap Filter.atTop (nhds 0) ∧
    (∃ s₀ : ℕ, ∀ s ≥ s₀, expTermLyap s ≤ syn.σ) ∧
    Filter.Tendsto
      (fun s => (sys.modeLaw i₀).real
        {ζ | x_traj ζ s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))})
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun s => (sys.modeLaw i₀).real
        {ζ | x_traj ζ s ∈ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))})
      Filter.atTop (nhds 1) := by
  intro x_traj expTermLyap
  let x_fam := fun x => dpoStateTrajectory sys syn.ctrl θ_fn ϑ_fn x η₀
  have h_stab := theorem1_dpo_cost_and_mean_square_stability syn hθ hϑ i₀ x₀ η₀
  have h_tend_x : Filter.Tendsto (expectedStateNormSq sys x_fam x₀ i₀) Filter.atTop (nhds 0) :=
    h_stab.2.2.2.2.2
  let C : ℝ := 1 + ∑ i : Fin N, ∑ ħ : Fin t, (syn.terminalP i ħ).trace
  have hC_pos : 0 < C := by
    have h_nn : 0 ≤ ∑ i : Fin N, ∑ ħ : Fin t, (syn.terminalP i ħ).trace :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ħ _ =>
        (syn.terminalP_posDef i ħ).posSemidef.trace_nonneg
    linarith
  have h_term_le : ∀ (i : Fin N) (θ : Fin t → ℝ) (x : Fin n_x → ℝ),
      IsMembershipWeight θ → terminalLyapunov syn.terminalP i θ x ≤ C * (x ⬝ᵥ x) := by
    intro i θ x hθ_x
    rw [terminalLyapunov_def, blendedP_def, quadNormSq_sum_matrix]
    simp_rw [quadNormSq_smul_matrix]
    have h_xx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)
    have h_each : ∀ ħ : Fin t, quadNormSq (syn.terminalP i ħ) x ≤ C * (x ⬝ᵥ x) := fun ħ => by
      have h1 := quadNormSq_nonneg
        (posSemidef_trace_smul_one_sub (syn.terminalP_posDef i ħ).posSemidef) x
      rw [quadNormSq_sub_matrix, quadNormSq_smul_matrix, quadNormSq_one_eq_dotProduct_self] at h1
      have h_tr1 : (syn.terminalP i ħ).trace ≤ ∑ ħ' : Fin t, (syn.terminalP i ħ').trace :=
        Finset.single_le_sum (fun ħ' _ => (syn.terminalP_posDef i ħ').posSemidef.trace_nonneg)
          (Finset.mem_univ ħ)
      have h_tr2 : (∑ ħ' : Fin t, (syn.terminalP i ħ').trace) ≤
          ∑ i' : Fin N, ∑ ħ' : Fin t, (syn.terminalP i' ħ').trace :=
        Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun ħ' _ =>
          (syn.terminalP_posDef i' ħ').posSemidef.trace_nonneg) (Finset.mem_univ i)
      nlinarith
    calc ∑ ħ : Fin t, θ ħ * quadNormSq (syn.terminalP i ħ) x
        ≤ ∑ ħ : Fin t, θ ħ * (C * (x ⬝ᵥ x)) :=
          Finset.sum_le_sum fun ħ _ => mul_le_mul_of_nonneg_left (h_each ħ) (hθ_x.nonneg ħ)
      _ = C * (x ⬝ᵥ x) := by rw [← Finset.sum_mul, hθ_x.sum_eq_one, one_mul]
  have h_exp_nn : ∀ s : ℕ, 0 ≤ expTermLyap s := fun s =>
    integral_nonneg fun ζ => terminalLyapunov_nonneg (hθ _) (fun ħ =>
      (syn.terminalP_posDef (ζ s) ħ).posSemidef) _
  have h_exp_ub : ∀ s : ℕ, expTermLyap s ≤ C * expectedStateNormSq sys x_fam x₀ i₀ s := fun s => by
    let ξ_pref := dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s
    have h_int₁ := sys.integrable_modeLaw_prefix i₀ s (fun q =>
      terminalLyapunov syn.terminalP (q (Fin.last s)) (θ_fn (ξ_pref q ∘ Sum.inl))
        (ξ_pref q ∘ Sum.inl))
    have h_int₂ := (sys.integrable_modeLaw_prefix i₀ s
      (fun q => (ξ_pref q ∘ Sum.inl) ⬝ᵥ (ξ_pref q ∘ Sum.inl))).const_mul C
    dsimp only [expTermLyap]
    rw [expectedStateNormSq_def, ← integral_const_mul]
    exact integral_mono h_int₁ h_int₂ fun ζ => h_term_le (ζ s) (θ_fn (x_traj ζ s)) (x_traj ζ s)
      (hθ _)
  have h_tend_term : Filter.Tendsto expTermLyap Filter.atTop (nhds 0) := by
    have h_top : Filter.Tendsto (fun s => C * expectedStateNormSq sys x_fam x₀ i₀ s) Filter.atTop
        (nhds 0) := by
      simpa [mul_zero] using h_tend_x.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_top h_exp_nn h_exp_ub
  have h_fin_time : ∃ s₀ : ℕ, ∀ s ≥ s₀, expTermLyap s ≤ syn.σ := by
    have h_ev := (Metric.tendsto_atTop.mp h_tend_term) syn.σ syn.h_op2.hσ
    obtain ⟨s₀, hs₀⟩ := h_ev
    refine ⟨s₀, fun s hs => ?_⟩
    have h_dist := hs₀ s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h_exp_nn s)] at h_dist
    exact le_of_lt h_dist
  have h_meas_out : ∀ s : ℕ, MeasurableSet
      {ζ | x_traj ζ s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))} := by
    intro s
    let proj : (ℕ → Fin N) → (Fin (s + 1) → Fin N) := fun ζ k => ζ k
    have hproj : Measurable proj := Measurable.of_eval fun k => measurable_pi_apply (k : ℕ)
    exact hproj (MeasurableSet.of_discrete (s := {q : Fin (s + 1) → Fin N |
      (dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s q ∘ Sum.inl) ∉
        terminalConstraintSet syn.terminalP syn.σ (q (Fin.last s))
          (θ_fn (dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s q ∘ Sum.inl))}))
  have h_markov : ∀ s : ℕ,
      (sys.modeLaw i₀).real
        {ζ | x_traj ζ s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))} ≤
        expTermLyap s / syn.σ := by
    intro s
    let E : Set (ℕ → Fin N) :=
      {ζ | x_traj ζ s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))}
    have hE_meas : MeasurableSet E := h_meas_out s
    let ξ_pref := dpoTrajectoryPrefix sys syn.ctrl θ_fn ϑ_fn x₀ η₀ s
    have h_int_ind : Integrable (E.indicator fun _ : ℕ → Fin N => syn.σ) (sys.modeLaw i₀) :=
      (integrable_const syn.σ).indicator hE_meas
    have h_int_V := sys.integrable_modeLaw_prefix i₀ s (fun q =>
      terminalLyapunov syn.terminalP (q (Fin.last s)) (θ_fn (ξ_pref q ∘ Sum.inl))
        (ξ_pref q ∘ Sum.inl))
    have h_mono : ∫ ζ, E.indicator (fun _ => syn.σ) ζ ∂(sys.modeLaw i₀) ≤ expTermLyap s := by
      refine integral_mono h_int_ind h_int_V fun ζ => ?_
      by_cases hζ : ζ ∈ E
      · rw [Set.indicator_of_mem hζ]
        have h_gt : syn.σ < terminalLyapunov syn.terminalP (ζ s) (θ_fn (x_traj ζ s)) (x_traj ζ s) :=
          by simpa [E, mem_terminalConstraintSet_iff, terminalLyapunov_def] using hζ
        exact le_of_lt h_gt
      · rw [Set.indicator_of_notMem hζ]
        exact terminalLyapunov_nonneg (hθ _)
          (fun ħ => (syn.terminalP_posDef (ζ s) ħ).posSemidef) _
    rw [integral_indicator_const syn.σ hE_meas, smul_eq_mul] at h_mono
    exact (le_div_iff₀ syn.h_op2.hσ).mpr h_mono
  have h_tend_out : Filter.Tendsto
      (fun s => (sys.modeLaw i₀).real
        {ζ | x_traj ζ s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))})
      Filter.atTop (nhds 0) := by
    have h_top : Filter.Tendsto (fun s => expTermLyap s / syn.σ) Filter.atTop (nhds 0) := by
      simpa [zero_div] using h_tend_term.div_const syn.σ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_top
      (fun s => ENNReal.toReal_nonneg) h_markov
  have h_tend_in : Filter.Tendsto
      (fun s => (sys.modeLaw i₀).real
        {ζ | x_traj ζ s ∈ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))})
      Filter.atTop (nhds 1) := by
    have h_compl : ∀ s : ℕ,
        (sys.modeLaw i₀).real
          {ζ | x_traj ζ s ∈ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))} =
          1 - (sys.modeLaw i₀).real
            {ζ | x_traj ζ s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s)
              (θ_fn (x_traj ζ s))} := fun s => by
      have h_eq : {ζ | x_traj ζ s ∈
            terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))} =
          ({ζ | x_traj ζ s ∉
            terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))})ᶜ := by
        ext ζ; simp
      rw [h_eq, probReal_compl_eq_one_sub (h_meas_out s)]
    simp_rw [h_compl]
    simpa [sub_zero] using tendsto_const_nhds.sub h_tend_out
  exact ⟨h_tend_term, h_fin_time, h_tend_out, h_tend_in⟩

/-- **Theorem 1 (Part 7c — Stochastic Terminal Cost Bound & Mean-Square Stability)**: Directly from
`syn : DPOMPCSynthesis sys v` and $x_0 \in \Sigma_{x, i_0}$, the closed-loop terminal trajectory on
`sys.modeLaw i₀` satisfies `SatisfiesLyapunovDecrease`, infinite-horizon expected cost bound
$\le \sigma$, `IsMeanSquareStable`, and $\lim_{s \to \infty} \mathbb{E}\{\|x_s\|^2\} = 0$. -/
theorem theorem1_terminal_cost_and_mean_square_stability {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (i₀ : Fin N) {x₀ : Fin n_x → ℝ}
    (hx₀ : x₀ ∈ terminalConstraintSet syn.terminalP syn.σ i₀ (θ_fn x₀)) :
    let x_fam := terminalTrajectory sys syn.ctrl.K θ_fn ϑ_fn
    SatisfiesLyapunovDecrease
      (terminalExpectedLyapunov sys syn.terminalP syn.ctrl.K θ_fn ϑ_fn x₀ i₀)
      (terminalExpectedStageCost sys syn.ctrl.K syn.S syn.R θ_fn ϑ_fn x₀ i₀) ∧
    (∀ s : ℕ, terminalExpectedLyapunov sys syn.terminalP syn.ctrl.K θ_fn ϑ_fn x₀ i₀ s ≤ syn.σ) ∧
    Summable (terminalExpectedStageCost sys syn.ctrl.K syn.S syn.R θ_fn ϑ_fn x₀ i₀) ∧
    ∑' s : ℕ, terminalExpectedStageCost sys syn.ctrl.K syn.S syn.R θ_fn ϑ_fn x₀ i₀ s ≤ syn.σ ∧
    IsMeanSquareStable sys (fun _ => Set.univ) x_fam ∧
    Filter.Tendsto (expectedStateNormSq sys x_fam x₀ i₀) Filter.atTop (nhds 0) := by
  intro x_fam
  have h_term : ∀ i θ θ_next ϑ, IsMembershipWeight θ → IsMembershipWeight θ_next →
      IsMembershipWeight ϑ →
      SatisfiesTerminalCostCondition sys syn.terminalP syn.ctrl.K syn.S syn.R i θ θ_next ϑ :=
    fun i _ _ _ h1 h2 h3 => theorem1_terminal_lyapunov_decrease syn i h1 h2 h3
  have h_dec := terminalTrajectory_satisfiesLyapunovDecrease sys hθ hϑ h_term x₀ i₀
  have h_bound := terminalTrajectory_cost_bound sys syn.h_op2.hS.posSemidef syn.h_op2.hR.posSemidef
    (fun i ħ => (syn.terminalP_posDef i ħ).posSemidef) hθ hϑ h_term i₀ hx₀
  obtain ⟨α, hα_pos, hα_psd⟩ := posDef_exists_coercivity syn.h_op2.hS
  have h_coercive : ∀ (i : Fin N) (x : Fin n_x → ℝ) (s : ℕ),
      α * expectedStateNormSq sys x_fam x i s ≤
        terminalExpectedStageCost sys syn.ctrl.K syn.S syn.R θ_fn ϑ_fn x i s := by
    intro i x s
    let x_pref := terminalTrajectoryPrefix sys syn.ctrl.K θ_fn ϑ_fn x s
    have h_int_x : Integrable (fun ζ => α * (x_fam x ζ s ⬝ᵥ x_fam x ζ s)) (sys.modeLaw i) :=
      (sys.integrable_modeLaw_prefix i s (fun q => x_pref q ⬝ᵥ x_pref q)).const_mul α
    have h_int_c : Integrable
        (fun ζ => stageCost syn.S syn.R (x_fam x ζ s)
          (terminalControlInput syn.ctrl.K (ζ s) (ϑ_fn (x_fam x ζ s)) (x_fam x ζ s)))
        (sys.modeLaw i) :=
      sys.integrable_modeLaw_prefix i s (fun q => stageCost syn.S syn.R (x_pref q)
        (terminalControlInput syn.ctrl.K (q (Fin.last s)) (ϑ_fn (x_pref q)) (x_pref q)))
    rw [expectedStateNormSq_def, ← integral_const_mul]
    exact integral_mono h_int_x h_int_c fun ζ =>
      coercive_stageCost_of_posSemidef hα_psd syn.h_op2.hR.posSemidef _ _
  have hV_nonneg : ∀ (i : Fin N) (x : Fin n_x → ℝ) (s : ℕ),
      0 ≤ terminalExpectedLyapunov sys syn.terminalP syn.ctrl.K θ_fn ϑ_fn x i s := fun i x s =>
    integral_nonneg fun ζ => terminalLyapunov_nonneg (hθ _)
      (fun ħ => (syn.terminalP_posDef (ζ s) ħ).posSemidef) _
  have h_mss : IsMeanSquareStable sys (fun _ => Set.univ) x_fam := by
    intro i x _
    have h_dec_i := terminalTrajectory_satisfiesLyapunovDecrease sys hθ hϑ h_term x i
    refine summable_of_sum_range_le
      (c := terminalLyapunov syn.terminalP i (θ_fn x) x / α)
      (expectedStateNormSq_nonneg sys x_fam x i) fun M => ?_
    have h_range := sum_range_le_of_satisfiesLyapunovDecrease h_dec_i (hV_nonneg i x) M
    rw [terminalExpectedLyapunov_zero] at h_range
    have h_mul : α * ∑ s ∈ Finset.range M, expectedStateNormSq sys x_fam x i s ≤
        ∑ s ∈ Finset.range M,
          terminalExpectedStageCost sys syn.ctrl.K syn.S syn.R θ_fn ϑ_fn x i s := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s _ => h_coercive i x s
    exact (le_div_iff₀' hα_pos).mpr (h_mul.trans h_range)
  exact ⟨h_dec, h_bound.1, h_bound.2.1, h_bound.2.2.2, h_mss,
    tendsto_zero_of_isMeanSquareStable h_mss i₀ (Set.mem_univ x₀)⟩

end Papers.arxiv_2408_14759
