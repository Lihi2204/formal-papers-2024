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

public import Papers.arxiv_2408_14759.TerminalSet

/-!
# Performance Optimization, Hard Constraints, and OP2 in the Terminal Constraint Set

This module formalizes Section 3.3 of Bin Zhang (2024), `arXiv:2408.14759v1`: the stochastic
closed-loop terminal FMJS trajectory under the canonical Markov chain path measure `sys.modeLaw`,
proof of the **OP1** Lyapunov decrease property `SatisfiesLyapunovDecrease` from Lemma 1,
mean-square invariance of the terminal constraint set $\Sigma_{x, \imath}$ and infinite-horizon
terminal cost bound $\hat{J}_s \le x_s^T P_{\imath\theta} x_s \le \sigma$ (eqs. (26)–(28)),
Lemma 2 (hard input and state constraint LMI conditions, eqs. (29)–(30)), and the offline terminal
optimization problem **OP2**.

## Main declarations

* `terminalTrajectoryPrefix`, `terminalTrajectory`, `terminalExpectedLyapunov`,
  `terminalExpectedStageCost`: Stochastic closed-loop terminal trajectory and Markov-chain
  expectations under `sys.modeLaw`.
* `terminalTrajectory_satisfiesLyapunovDecrease`: Proof of `SatisfiesLyapunovDecrease` for the
  closed-loop stochastic terminal trajectory from Lemma 1.
* `terminalTrajectory_cost_bound`: Mean-square invariance of $\Sigma_{x, \imath}$ and
  infinite-horizon terminal cost bounds $\hat{J}_0 \le x_0^T P_{i_0 \theta(x_0)} x_0 \le \sigma$.
* `lemma2InputLMI`, `lemma2StateLMI`, `lemma2_hard_constraints_satisfied`: Block LMI carriers and
  proof of Lemma 2 guaranteeing hard input and state constraints inside $\Sigma_{x, \imath}$.
* `OP2Feasible`, `OP2Feasible.terminal_cost_condition`, `OP2Feasible.hard_constraints`:
  Feasibility bundle and combined guarantees for offline optimization problem **OP2**.

## Source correspondence

* Section 3.3, equations (26)–(30) (`\label{eq:3-19}`–`\label{eq:3-22}`), Lemma 2,
  and **OP2**: `terminalTrajectory`, `terminalExpectedLyapunov`, `terminalExpectedStageCost`,
  `terminalTrajectory_satisfiesLyapunovDecrease`, `terminalTrajectory_cost_bound`,
  `lemma2InputLMI`, `lemma2StateLMI`, `lemma2_hard_constraints_satisfied`, `OP2Feasible`.
-/

@[expose] public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators MeasureTheory

/-! ### 1. Stochastic Terminal Trajectory and Infinite-Horizon Performance Bound -/

/-- Closed-loop terminal FMJS state trajectory evaluated from a finite mode prefix
$p : \mathrm{Fin}(s + 1) \to \mathcal{I}_N$, capturing causal dependence of $x_s$ on
$(\zeta_0, \dots, \zeta_{s-1})$. -/
def terminalTrajectoryPrefix {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) : ∀ s : ℕ, (Fin (s + 1) → Fin N) → (Fin n_x → ℝ)
  | 0, _ => x₀
  | s + 1, p =>
    let x_curr := terminalTrajectoryPrefix sys K θ_fn ϑ_fn x₀ s (fun k => p k.castSucc)
    let i_curr := p (Fin.last s).castSucc
    sys.stepState i_curr (θ_fn x_curr) x_curr (terminalControlInput K i_curr (ϑ_fn x_curr) x_curr)

/-- Closed-loop terminal FMJS state trajectory along an infinite Markov mode path
$\zeta : \mathbb{N} \to \mathcal{I}_N$. -/
def terminalTrajectory {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) : Fin n_x → ℝ :=
  terminalTrajectoryPrefix sys K θ_fn ϑ_fn x₀ s (fun k : Fin (s + 1) => ζ k)

@[simp]
theorem terminalTrajectory_zero {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) :
    terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ 0 = x₀ :=
  rfl

theorem terminalTrajectory_succ {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ (s + 1) =
      let x_curr := terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s
      sys.stepState (ζ s) (θ_fn x_curr) x_curr
        (terminalControlInput K (ζ s) (ϑ_fn x_curr) x_curr) :=
  rfl

/-- Expected terminal Lyapunov value $\mathbb{E}_{x_0, i_0}\{V(x_s, \zeta_s)\}$ under the canonical
Markov chain path measure `sys.modeLaw i₀`. -/
noncomputable def terminalExpectedLyapunov {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) (i₀ : Fin N) (s : ℕ) : ℝ :=
  ∫ ζ,
    terminalLyapunov P (ζ s) (θ_fn (terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s))
      (terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀)

/-- Expected terminal stage cost $\mathbb{E}_{x_0, i_0}\{\|x_s\|_S^2 + \|u^*_s\|_R^2\}$ under the
canonical Markov chain path measure `sys.modeLaw i₀`. -/
noncomputable def terminalExpectedStageCost {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) (i₀ : Fin N) (s : ℕ) : ℝ :=
  ∫ ζ,
    stageCost S R (terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s)
      (terminalControlInput K (ζ s) (ϑ_fn (terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s))
        (terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s)) ∂(sys.modeLaw i₀)

theorem terminalExpectedLyapunov_zero {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) (i₀ : Fin N) :
    terminalExpectedLyapunov sys P K θ_fn ϑ_fn x₀ i₀ 0 =
      terminalLyapunov P i₀ (θ_fn x₀) x₀ :=
  sys.integral_modeLaw_zero i₀ (fun i => terminalLyapunov P i (θ_fn x₀) x₀)

/-- The closed-loop stochastic terminal FMJS trajectory satisfies the **OP1** Lyapunov decrease
condition `SatisfiesLyapunovDecrease` whenever the one-step terminal cost condition holds for all
modes and fuzzy membership weights. -/
theorem terminalTrajectory_satisfiesLyapunovDecrease {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {S : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (h_term : ∀ i θ θ_next ϑ,
      IsMembershipWeight θ → IsMembershipWeight θ_next → IsMembershipWeight ϑ →
        SatisfiesTerminalCostCondition sys P K S R i θ θ_next ϑ)
    (x₀ : Fin n_x → ℝ) (i₀ : Fin N) :
    SatisfiesLyapunovDecrease
      (terminalExpectedLyapunov sys P K θ_fn ϑ_fn x₀ i₀)
      (terminalExpectedStageCost sys K S R θ_fn ϑ_fn x₀ i₀) := by
  intro s
  let x_pref : (Fin (s + 1) → Fin N) → (Fin n_x → ℝ) :=
    terminalTrajectoryPrefix sys K θ_fn ϑ_fn x₀ s
  let x_next_pref : (Fin (s + 1) → Fin N) → (Fin n_x → ℝ) := fun q =>
    let x_c := x_pref q
    let i_c := q (Fin.last s)
    sys.stepState i_c (θ_fn x_c) x_c (terminalControlInput K i_c (ϑ_fn x_c) x_c)
  let H : (Fin (s + 1) → Fin N) → Fin N → ℝ := fun q j =>
    terminalLyapunov P j (θ_fn (x_next_pref q)) (x_next_pref q)
  have h_step :
      terminalExpectedLyapunov sys P K θ_fn ϑ_fn x₀ i₀ (s + 1) =
        ∫ ζ, (∑ j : Fin N, sys.P (ζ s) j * H (fun k : Fin (s + 1) => ζ k) j)
          ∂(sys.modeLaw i₀) := by
    have h_eq :
        terminalExpectedLyapunov sys P K θ_fn ϑ_fn x₀ i₀ (s + 1) =
          ∫ ζ, H (fun k : Fin (s + 1) => ζ k) (ζ (s + 1)) ∂(sys.modeLaw i₀) := rfl
    rw [h_eq, sys.integral_modeLaw_step i₀ s H]
  rw [h_step]
  have h_int₁ :
      Integrable
        (fun ζ => ∑ j : Fin N, sys.P (ζ s) j * H (fun k : Fin (s + 1) => ζ k) j)
        (sys.modeLaw i₀) :=
    sys.integrable_modeLaw_prefix i₀ s (fun q => ∑ j : Fin N, sys.P (q (Fin.last s)) j * H q j)
  have h_int₂ :
      Integrable
        (fun ζ =>
          terminalLyapunov P (ζ s) (θ_fn (terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s))
            (terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s))
        (sys.modeLaw i₀) :=
    sys.integrable_modeLaw_prefix i₀ s
      (fun q => terminalLyapunov P (q (Fin.last s)) (θ_fn (x_pref q)) (x_pref q))
  have h_int₃ :
      Integrable
        (fun ζ =>
          -stageCost S R (terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s)
            (terminalControlInput K (ζ s) (ϑ_fn (terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s))
              (terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s)))
        (sys.modeLaw i₀) :=
    sys.integrable_modeLaw_prefix i₀ s
      (fun q => -stageCost S R (x_pref q)
        (terminalControlInput K (q (Fin.last s)) (ϑ_fn (x_pref q)) (x_pref q)))
  rw [terminalExpectedLyapunov, terminalExpectedStageCost, ← integral_sub h_int₁ h_int₂,
    ← integral_neg]
  refine integral_mono (h_int₁.sub h_int₂) h_int₃ fun ζ => ?_
  let x_c := terminalTrajectory sys K θ_fn ϑ_fn x₀ ζ s
  let x_n := sys.stepState (ζ s) (θ_fn x_c) x_c (terminalControlInput K (ζ s) (ϑ_fn x_c) x_c)
  exact h_term (ζ s) (θ_fn x_c) (θ_fn x_n) (ϑ_fn x_c) (hθ x_c) (hθ x_n) (hϑ x_c) x_c

/-- Mean-square invariance of the terminal constraint set $\Sigma_{x, \imath}$ and infinite-horizon
terminal cost upper bound $\hat{J}_0 \le x_0^T P_{i_0 \theta(x_0)} x_0 \le \sigma$ along the
stochastic closed-loop terminal FMJS trajectory (eqs. (26)–(28)). -/
theorem terminalTrajectory_cost_bound {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    {P : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {S : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ} {σ : ℝ}
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hS : S.PosSemidef) (hR : R.PosSemidef) (hP : ∀ i ħ, (P i ħ).PosSemidef)
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (h_term : ∀ i θ θ_next ϑ,
      IsMembershipWeight θ → IsMembershipWeight θ_next → IsMembershipWeight ϑ →
        SatisfiesTerminalCostCondition sys P K S R i θ θ_next ϑ)
    (i₀ : Fin N) {x₀ : Fin n_x → ℝ}
    (hx₀ : x₀ ∈ terminalConstraintSet P σ i₀ (θ_fn x₀)) :
    (∀ s : ℕ, terminalExpectedLyapunov sys P K θ_fn ϑ_fn x₀ i₀ s ≤ σ) ∧
      Summable (terminalExpectedStageCost sys K S R θ_fn ϑ_fn x₀ i₀) ∧
      ∑' s : ℕ, terminalExpectedStageCost sys K S R θ_fn ϑ_fn x₀ i₀ s ≤
        terminalLyapunov P i₀ (θ_fn x₀) x₀ ∧
      ∑' s : ℕ, terminalExpectedStageCost sys K S R θ_fn ϑ_fn x₀ i₀ s ≤ σ := by
  have h_dec := terminalTrajectory_satisfiesLyapunovDecrease sys hθ hϑ h_term x₀ i₀
  have hV_nonneg : ∀ s : ℕ, 0 ≤ terminalExpectedLyapunov sys P K θ_fn ϑ_fn x₀ i₀ s := fun s =>
    integral_nonneg fun ζ => terminalLyapunov_nonneg (hθ _) (hP (ζ s)) _
  have hcost_nonneg : ∀ s : ℕ, 0 ≤ terminalExpectedStageCost sys K S R θ_fn ϑ_fn x₀ i₀ s :=
    fun s => integral_nonneg fun ζ => stageCost_nonneg hS hR _ _
  have hV0 := terminalExpectedLyapunov_zero sys P K θ_fn ϑ_fn x₀ i₀
  have h_sum := summable_and_tsum_le_of_satisfiesLyapunovDecrease h_dec hV_nonneg hcost_nonneg
  rw [hV0] at h_sum
  refine ⟨fun s => ?_, h_sum.1, h_sum.2, h_sum.2.trans hx₀⟩
  have hle := lyapunov_le_zero_of_satisfiesLyapunovDecrease h_dec hcost_nonneg s
  rw [hV0] at hle
  exact hle.trans hx₀

/-! ### 2. Lemma 2 (Hard Input and State Constraints) and OP2 -/

/-- $2 \times 2$ block LMI matrix
$\begin{bmatrix} -\mathcal{U} & \tilde{K}_{\imath, \upsilon} \\
\tilde{K}_{\imath, \upsilon}^T & -\mathbb{G}_{\imath, \hbar\upsilon} \end{bmatrix}$
for the hard input constraint in Lemma 2. -/
def lemma2InputLMI {n_x n_u : ℕ} (U_mat : Matrix (Fin n_u) (Fin n_u) ℝ)
    (K_tilde : Matrix (Fin n_u) (Fin n_x) ℝ) (G W : Matrix (Fin n_x) (Fin n_x) ℝ) :
    Matrix (Fin n_u ⊕ Fin n_x) (Fin n_u ⊕ Fin n_x) ℝ :=
  Matrix.fromBlocks (-U_mat) K_tilde K_tildeᵀ (-matrixG G W)

theorem lemma2InputLMI_def {n_x n_u : ℕ} (U_mat : Matrix (Fin n_u) (Fin n_u) ℝ)
    (K_tilde : Matrix (Fin n_u) (Fin n_x) ℝ) (G W : Matrix (Fin n_x) (Fin n_x) ℝ) :
    lemma2InputLMI U_mat K_tilde G W =
      Matrix.fromBlocks (-U_mat) K_tilde K_tildeᵀ (-matrixG G W) :=
  rfl

/-- $2 \times 2$ block LMI matrix
$\begin{bmatrix} -\mathcal{X} & \Phi W_{\imath, \hbar} \\
(\Phi W_{\imath, \hbar})^T & -W_{\imath, \hbar} \end{bmatrix}$
for the hard state constraint in Lemma 2. -/
def lemma2StateLMI {n_x : ℕ} (X_mat Φ W : Matrix (Fin n_x) (Fin n_x) ℝ) :
    Matrix (Fin n_x ⊕ Fin n_x) (Fin n_x ⊕ Fin n_x) ℝ :=
  Matrix.fromBlocks (-X_mat) (Φ * W) (Φ * W)ᵀ (-W)

theorem lemma2StateLMI_def {n_x : ℕ} (X_mat Φ W : Matrix (Fin n_x) (Fin n_x) ℝ) :
    lemma2StateLMI X_mat Φ W = Matrix.fromBlocks (-X_mat) (Φ * W) (Φ * W)ᵀ (-W) :=
  rfl

/-- **Lemma 2**: If $\mathcal{U} > 0$, $\mathcal{X} > 0$, $W_{\imath, \hbar} > 0$,
$G_{\imath, \upsilon}$ is invertible, $\sigma > 0$, the input LMI `lemma2InputLMI` is negative
semidefinite with $[\mathcal{U}]_{ee} \le [\breve{u}]_e^2$, and the state LMI `lemma2StateLMI` is
negative semidefinite with $[\mathcal{X}]_{ff} \le [\breve{x}]_f^2$, then for every state
$x_s \in \Sigma_{x, \imath}$ (where $P_{\imath, \hbar} = \sigma W_{\imath, \hbar}^{-1}$) and all
fuzzy membership weight distributions $\theta, \vartheta$, the terminal control input
$u^*_s = K_{\imath\vartheta} x_s$ satisfies the hard input constraint
$|[u^*_s]_e| \le [\breve{u}]_e$ and $x_s$ satisfies the hard state constraint
$|[\Phi]_f x_s| \le [\breve{x}]_f$. -/
theorem lemma2_hard_constraints_satisfied {N t v n_x n_u : ℕ}
    {U_mat : Matrix (Fin n_u) (Fin n_u) ℝ} {X_mat Φ : Matrix (Fin n_x) (Fin n_x) ℝ}
    {W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {u_max : Fin n_u → ℝ} {x_max : Fin n_x → ℝ} {σ : ℝ}
    (hU : U_mat.PosDef) (hX : X_mat.PosDef)
    (hW : ∀ i ħ, (W i ħ).PosDef) (hG : ∀ i υ, IsUnit (G i υ).det) (hσ : 0 < σ)
    (h_input_lmi : ∀ i ħ υ, (-lemma2InputLMI U_mat (K_tilde i υ) (G i υ) (W i ħ)).PosSemidef)
    (h_input_diag : ∀ e : Fin n_u, U_mat e e ≤ (u_max e) ^ 2)
    (h_state_lmi : ∀ i ħ, (-lemma2StateLMI X_mat Φ (W i ħ)).PosSemidef)
    (h_state_diag : ∀ f : Fin n_x, X_mat f f ≤ (x_max f) ^ 2)
    (hu_nonneg : ∀ e : Fin n_u, 0 ≤ u_max e) (hx_nonneg : ∀ f : Fin n_x, 0 ≤ x_max f)
    (i : Fin N) {θ : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ)
    {x_s : Fin n_x → ℝ}
    (hx_s : x_s ∈ terminalConstraintSet (fun j ħ => σ • (W j ħ)⁻¹) σ i θ) :
    let K := recoveredGain K_tilde G
    satisfiesInputConstraint u_max (terminalControlInput K i ϑ x_s) ∧
      satisfiesStateConstraint Φ x_max x_s := by
  intro K
  have h_ellipsoid : ∑ ħ : Fin t, θ ħ * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)) ≤ 1 := by
    rw [mem_terminalConstraintSet_iff, quadNormSq_blendedP] at hx_s
    have h_eq :
        (∑ ħ : Fin t, θ ħ * quadNormSq (σ • (W i ħ)⁻¹) x_s) =
          σ * ∑ ħ : Fin t, θ ħ * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ħ _ => ?_
      rw [quadNormSq_smul_matrix, quadNormSq_def]; ring
    rw [h_eq] at hx_s
    exact le_of_mul_le_mul_left (by linarith) hσ
  refine ⟨fun e => ?_, fun f => ?_⟩
  · let a : ℝ := U_mat e e
    let b : ℝ := (terminalControlInput K i ϑ x_s) e
    have ha_pos : 0 < a := hU.diag_pos
    let y : Fin n_u → ℝ := b • Pi.single e 1
    have hy_U : y ⬝ᵥ (U_mat *ᵥ y) = a * b ^ 2 := by
      simp [y, a, smul_dotProduct, mulVec_smul, single_dotProduct, mulVec_single]; ring
    have h_rule_ineq : ∀ ħ : Fin t, ∀ υ : Fin v,
        0 ≤ a * b ^ 2 - 2 * a * b * ((K i υ *ᵥ x_s) e) +
          a ^ 2 * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)) := by
      intro ħ υ
      let x' : Fin n_x → ℝ := (G i υ)⁻¹ *ᵥ (a • x_s)
      let z : Fin n_u ⊕ Fin n_x → ℝ := Sum.elim y x'
      have h_psd := (posSemidef_iff_dotProduct_mulVec.mp (h_input_lmi i ħ υ)).2 z
      change 0 ≤ z ⬝ᵥ ((-lemma2InputLMI U_mat (K_tilde i υ) (G i υ) (W i ħ)) *ᵥ z) at h_psd
      have h_lmi_eq :
          -lemma2InputLMI U_mat (K_tilde i υ) (G i υ) (W i ħ) =
            -Matrix.fromBlocks (-U_mat) ((K_tilde i υ)ᵀ)ᵀ (K_tilde i υ)ᵀ
              (-matrixG (G i υ) (W i ħ)) := by simp [lemma2InputLMI]
      rw [h_lmi_eq] at h_psd
      simp only [z] at h_psd
      rw [dotProduct_neg_fromBlocks_mulVec] at h_psd
      have h_cross : x' ⬝ᵥ ((K_tilde i υ)ᵀ *ᵥ y) = a * b * ((K i υ *ᵥ x_s) e) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
        have h_Kx : K_tilde i υ *ᵥ x' = a • (K i υ *ᵥ x_s) := by
          simp only [x', mulVec_smul, mulVec_mulVec]; rfl
        rw [h_Kx]
        simp [y, smul_dotProduct, dotProduct_smul, single_dotProduct]; ring
      have h_slack := quadNormSq_nonneg
        (posSemidef_inv_sub_congruence_matrixG (hW i ħ) (hG i υ)) (a • x_s)
      rw [quadNormSq_sub_matrix, ← quadNormSq_mulVec] at h_slack
      have h_quad_W :
          quadNormSq (W i ħ)⁻¹ (a • x_s) = a ^ 2 * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)) := by
        simp only [quadNormSq_def, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [h_quad_W] at h_slack
      change 0 ≤ a ^ 2 * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)) -
        x' ⬝ᵥ (matrixG (G i υ) (W i ħ) *ᵥ x') at h_slack
      linarith
    have h_sum_ineq :
        0 ≤ ∑ ħ : Fin t, ∑ υ : Fin v,
          (θ ħ * ϑ υ) *
            (a * b ^ 2 - 2 * a * b * ((K i υ *ᵥ x_s) e) +
              a ^ 2 * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s))) :=
      Finset.sum_nonneg fun ħ _ => Finset.sum_nonneg fun υ _ =>
        mul_nonneg (mul_nonneg (hθ.nonneg ħ) (hϑ.nonneg υ)) (h_rule_ineq ħ υ)
    have h_sum_eval :
        (∑ ħ : Fin t, ∑ υ : Fin v,
          (θ ħ * ϑ υ) *
            (a * b ^ 2 - 2 * a * b * ((K i υ *ᵥ x_s) e) +
              a ^ 2 * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)))) =
        a * b ^ 2 - 2 * a * b ^ 2 +
          a ^ 2 * ∑ ħ : Fin t, θ ħ * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        · simp_rw [← Finset.sum_mul]; rw [hθ.sum_mul_eq_one hϑ, one_mul]
        · have hb_eq : b = ∑ υ : Fin v, ϑ υ * ((K i υ *ᵥ x_s) e) := by
            simp only [b, terminalControlInput_def, sum_smul_matrix_mulVec, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
          calc
            ∑ ħ : Fin t, ∑ υ : Fin v, (θ ħ * ϑ υ) * (2 * a * b * (K i υ *ᵥ x_s) e)
              = (∑ ħ : Fin t, θ ħ) *
                  (2 * a * b * ∑ υ : Fin v, ϑ υ * (K i υ *ᵥ x_s) e) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun ħ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun υ _ => by ring
            _ = 2 * a * b ^ 2 := by rw [hθ.sum_eq_one, one_mul, ← hb_eq]; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ħ _ => ?_
        have : (∑ υ : Fin v, (θ ħ * ϑ υ) * (a ^ 2 * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)))) =
            (∑ υ : Fin v, ϑ υ) * (a ^ 2 * (θ ħ * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun υ _ => by ring
        rw [this, hϑ.sum_eq_one, one_mul]
    rw [h_sum_eval] at h_sum_ineq
    have ha2_bound :
        a ^ 2 * (∑ ħ : Fin t, θ ħ * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s))) ≤ a ^ 2 := by
      nlinarith [sq_nonneg a]
    have hb2_le_a : b ^ 2 ≤ a := by nlinarith
    have hb2_le_umax : b ^ 2 ≤ (u_max e) ^ 2 := hb2_le_a.trans (h_input_diag e)
    exact abs_le.mpr (abs_le_of_sq_le_sq' hb2_le_umax (hu_nonneg e))
  · let a : ℝ := X_mat f f
    let b : ℝ := (Φ *ᵥ x_s) f
    have ha_pos : 0 < a := hX.diag_pos
    let y : Fin n_x → ℝ := b • Pi.single f 1
    have hy_X : y ⬝ᵥ (X_mat *ᵥ y) = a * b ^ 2 := by
      simp [y, a, smul_dotProduct, mulVec_smul, single_dotProduct, mulVec_single]; ring
    have h_rule_ineq : ∀ ħ : Fin t,
        0 ≤ a * b ^ 2 - 2 * a * b ^ 2 + a ^ 2 * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)) := by
      intro ħ
      let x' : Fin n_x → ℝ := (W i ħ)⁻¹ *ᵥ (a • x_s)
      let z : Fin n_x ⊕ Fin n_x → ℝ := Sum.elim y x'
      have h_psd := (posSemidef_iff_dotProduct_mulVec.mp (h_state_lmi i ħ)).2 z
      change 0 ≤ z ⬝ᵥ ((-lemma2StateLMI X_mat Φ (W i ħ)) *ᵥ z) at h_psd
      have h_lmi_eq :
          -lemma2StateLMI X_mat Φ (W i ħ) =
            -Matrix.fromBlocks (-X_mat) ((Φ * W i ħ)ᵀ)ᵀ (Φ * W i ħ)ᵀ (-W i ħ) := by
        simp [lemma2StateLMI]
      rw [h_lmi_eq] at h_psd
      simp only [z] at h_psd
      rw [dotProduct_neg_fromBlocks_mulVec] at h_psd
      have hW_det : IsUnit (W i ħ).det := (isUnit_iff_isUnit_det (W i ħ)).mp (hW i ħ).isUnit
      have hW_x' : W i ħ *ᵥ x' = a • x_s := by
        simp only [x', mulVec_mulVec, mul_nonsing_inv (W i ħ) hW_det, one_mulVec]
      have h_cross : x' ⬝ᵥ ((Φ * W i ħ)ᵀ *ᵥ y) = a * b ^ 2 := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, ← mulVec_mulVec, hW_x',
          mulVec_smul]
        simp only [y, smul_dotProduct, dotProduct_smul, single_dotProduct, smul_eq_mul, one_mul]
        change a * (b * b) = a * b ^ 2
        ring
      have h_bot : x' ⬝ᵥ (W i ħ *ᵥ x') = a ^ 2 * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)) := by
        rw [hW_x']
        change ((W i ħ)⁻¹ *ᵥ (a • x_s)) ⬝ᵥ (a • x_s) = _
        rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm]
        ring
      linarith
    have h_sum_ineq :
        0 ≤ ∑ ħ : Fin t,
          θ ħ * (a * b ^ 2 - 2 * a * b ^ 2 + a ^ 2 * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s))) :=
      Finset.sum_nonneg fun ħ _ => mul_nonneg (hθ.nonneg ħ) (h_rule_ineq ħ)
    have h_sum_eval :
        (∑ ħ : Fin t,
          θ ħ * (a * b ^ 2 - 2 * a * b ^ 2 + a ^ 2 * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)))) =
        a * b ^ 2 - 2 * a * b ^ 2 +
          a ^ 2 * ∑ ħ : Fin t, θ ħ * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s)) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hθ.sum_eq_one, one_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ħ _ => by ring
    rw [h_sum_eval] at h_sum_ineq
    have ha2_bound :
        a ^ 2 * (∑ ħ : Fin t, θ ħ * (x_s ⬝ᵥ ((W i ħ)⁻¹ *ᵥ x_s))) ≤ a ^ 2 := by
      nlinarith [sq_nonneg a]
    have hb2_le_a : b ^ 2 ≤ a := by nlinarith
    have hb2_le_xmax : b ^ 2 ≤ (x_max f) ^ 2 := hb2_le_a.trans (h_state_diag f)
    exact abs_le.mpr (abs_le_of_sq_le_sq' hb2_le_xmax (hx_nonneg f))

/-- Feasibility predicate for offline optimization problem **OP2** in the terminal constraint set,
bundling the Lemma 1 terminal cost decrease LMI and the Lemma 2 hard input and state constraint
LMIs. -/
structure OP2Feasible {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (S : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (Φ : Matrix (Fin n_x) (Fin n_x) ℝ) (u_max : Fin n_u → ℝ) (x_max : Fin n_x → ℝ) (σ : ℝ)
    (W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ)
    (G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (U_mat : Matrix (Fin n_u) (Fin n_u) ℝ) (X_mat : Matrix (Fin n_x) (Fin n_x) ℝ) : Prop where
  /-- Weighting matrix $S > 0$. -/
  hS : S.PosDef
  /-- Weighting matrix $R > 0$. -/
  hR : R.PosDef
  /-- Terminal level bound $\sigma > 0$. -/
  hσ : 0 < σ
  /-- Slack Lyapunov matrices $W_{\imath, \hbar} > 0$. -/
  hW : ∀ i ħ, (W i ħ).PosDef
  /-- Invertibility of slack matrices $G_{\imath, \upsilon}$. -/
  hG : ∀ i υ, IsUnit (G i υ).det
  /-- Auxiliary input constraint matrix $\mathcal{U} > 0$. -/
  hU : U_mat.PosDef
  /-- Auxiliary state constraint matrix $\mathcal{X} > 0$. -/
  hX : X_mat.PosDef
  /-- Nonnegativity of input bounds $[\breve{u}]_e \ge 0$. -/
  hu_nonneg : ∀ e : Fin n_u, 0 ≤ u_max e
  /-- Nonnegativity of state bounds $[\breve{x}]_f \ge 0$. -/
  hx_nonneg : ∀ f : Fin n_x, 0 ≤ x_max f
  /-- Terminal cost decrease LMI condition from Lemma 1. -/
  h_lemma1_lmi : ∀ i ħ υ lam, (-lemma1RepairedLMI sys W S R σ G K_tilde i ħ υ lam).PosDef
  /-- Hard input constraint LMI condition from Lemma 2. -/
  h_input_lmi : ∀ i ħ υ, (-lemma2InputLMI U_mat (K_tilde i υ) (G i υ) (W i ħ)).PosSemidef
  /-- Elementwise diagonal bound $[\mathcal{U}]_{ee} \le [\breve{u}]_e^2$. -/
  h_input_diag : ∀ e : Fin n_u, U_mat e e ≤ (u_max e) ^ 2
  /-- Hard state constraint LMI condition from Lemma 2. -/
  h_state_lmi : ∀ i ħ, (-lemma2StateLMI X_mat Φ (W i ħ)).PosSemidef
  /-- Elementwise diagonal bound $[\mathcal{X}]_{ff} \le [\breve{x}]_f^2$. -/
  h_state_diag : ∀ f : Fin n_x, X_mat f f ≤ (x_max f) ^ 2

/-- Any feasible solution of **OP2** satisfies the terminal cost decrease condition of Lemma 1. -/
theorem OP2Feasible.terminal_cost_condition {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} {S : Matrix (Fin n_x) (Fin n_x) ℝ}
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} {Φ : Matrix (Fin n_x) (Fin n_x) ℝ}
    {u_max : Fin n_u → ℝ} {x_max : Fin n_x → ℝ} {σ : ℝ}
    {W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {U_mat : Matrix (Fin n_u) (Fin n_u) ℝ} {X_mat : Matrix (Fin n_x) (Fin n_x) ℝ}
    (h_op2 : OP2Feasible sys S R Φ u_max x_max σ W G K_tilde U_mat X_mat)
    (i : Fin N) {θ θ_next : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hθ_next : IsMembershipWeight θ_next)
    (hϑ : IsMembershipWeight ϑ) :
    SatisfiesTerminalCostCondition sys (fun j ħ => σ • (W j ħ)⁻¹)
      (recoveredGain K_tilde G) S R i θ θ_next ϑ :=
  (lemma1_terminal_cost_condition sys h_op2.hS h_op2.hR h_op2.hσ h_op2.hW h_op2.hG
    h_op2.h_lemma1_lmi i hθ hθ_next hϑ).2

/-- Any feasible solution of **OP2** satisfies the hard input and state constraints of Lemma 2 on
the terminal constraint set $\Sigma_{x, \imath}$. -/
theorem OP2Feasible.hard_constraints {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} {S : Matrix (Fin n_x) (Fin n_x) ℝ}
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} {Φ : Matrix (Fin n_x) (Fin n_x) ℝ}
    {u_max : Fin n_u → ℝ} {x_max : Fin n_x → ℝ} {σ : ℝ}
    {W : Fin N → Fin t → Matrix (Fin n_x) (Fin n_x) ℝ}
    {G : Fin N → Fin v → Matrix (Fin n_x) (Fin n_x) ℝ}
    {K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {U_mat : Matrix (Fin n_u) (Fin n_u) ℝ} {X_mat : Matrix (Fin n_x) (Fin n_x) ℝ}
    (h_op2 : OP2Feasible sys S R Φ u_max x_max σ W G K_tilde U_mat X_mat)
    (i : Fin N) {θ : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ)
    {x_s : Fin n_x → ℝ}
    (hx_s : x_s ∈ terminalConstraintSet (fun j ħ => σ • (W j ħ)⁻¹) σ i θ) :
    satisfiesInputConstraint u_max (terminalControlInput (recoveredGain K_tilde G) i ϑ x_s) ∧
      satisfiesStateConstraint Φ x_max x_s :=
  lemma2_hard_constraints_satisfied h_op2.hU h_op2.hX h_op2.hW h_op2.hG h_op2.hσ
    h_op2.h_input_lmi h_op2.h_input_diag h_op2.h_state_lmi h_op2.h_state_diag
    h_op2.hu_nonneg h_op2.hx_nonneg i hθ hϑ hx_s

end Papers.arxiv_2408_14759
