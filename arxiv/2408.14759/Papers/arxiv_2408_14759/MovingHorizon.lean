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

public import Papers.arxiv_2408_14759.Stability

import Mathlib.Topology.Order.Compact

/-!
# Moving-Horizon OP5 Optimization and Lemma 3 Coupling

This module formalizes the offline **OP1**/**OP2** objectives, positive control invariance of
the terminal constraint set, Lemma 3 perturbation factorization coupling, and online **OP5**
moving-horizon optimization and Lyapunov decrease for `arXiv:2408.14759v1` under standard Lean
axioms (see `MovingHorizonStability.lean` for pathwise **OP5** feasibility, mean-square
stability, worst-case **OP1** optimality, and Algorithm 2 trajectories):

1. **OP1 & OP2 Objectives and Positive Control Invariance (`IsPositiveControlInvariantSet`)**:
   - `op1Objective`, `op1Objective_def`, `op1Objective_le_of_satisfiesLyapunovDecrease`,
     `op1WorstCaseObjective`, `op1WorstCaseObjective_def`, `op1WorstCaseObjective_eq_sup'`,
     `op1Objective_le_op1WorstCaseObjective`, `op2Objective`, `op2Objective_def`,
     `isPositiveControlInvariantSet_of_lyapunov_noninc`, and
     `terminalConstraintSet_isPositiveControlInvariantSet` establishing positive control invariance
     of $\Sigma_x$ when $P_{\imath,\hbar} = P_0$ is mode- and rule-independent.
2. **Lemma 3 Factorization Coupling (`eq:4-8` vs `eq:4-17`)**:
   - `lemma3_perturbation_design_of_single_mode_rule` ($N = v = 1$),
     `lemma3_perturbation_design_of_common_factorization` (common $M_0, L_0$ and
     $(j, \omega)$-independent $Y_0$), and `lemma3_perturbation_design_of_op3_rule_varying`
     (Algorithm 1 Steps 3–5 factorization for arbitrary rule-varying $M_{\imath,\upsilon},
     L_{\imath,\upsilon}$ when $Y_{\imath\jmath,\upsilon\omega} = Y_0(\imath,\upsilon)$), plus
     `lemma3_gain_recovery_coupling_counterexample` ($N = 1, t = 1, v = 2, n_x = 1, n_u = 1$)
     showing that $\omega$-dependent $Y_{\imath\jmath,\upsilon\omega}$ can violate both `eq:4-8`
     and `ruleAttractingCond`.
3. **Online Optimization OP5 Global Minimizer Existence & Moving-Horizon Trajectory**:
   - `op5FeasibleSet`, `OP5Feasible`, `exists_op5_minimizer`, `selectOP5Eta`,
     `movingHorizonOP5Prefix`, `movingHorizonOP5Trajectory`, `movingHorizonOP5State`,
     `movingHorizonOP5Eta`, `movingHorizonOP5Control`, `movingHorizonOP5ExpectedLyapunov`,
     `movingHorizonOP5ExpectedStageCost`, `movingHorizonOP5ExpectedEllipsoid`, and
     `movingHorizonOP5Trajectory_satisfiesLyapunovDecrease`.
-/

public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators MeasureTheory

/-! ### 1. OP1 & OP2 Objectives and Positive Control Invariance -/

/-- Infinite-horizon expected quadratic objective $J_s^\infty$ of optimization problem
**OP1**. -/
@[expose] noncomputable def op1Objective {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (S : SqMat n_x) (R : SqMat n_u)
    (x_traj : (ℕ → Fin N) → ℕ → (Fin n_x → ℝ))
    (u_traj : (ℕ → Fin N) → ℕ → (Fin n_u → ℝ)) (i₀ : Fin N) : ℝ :=
  ∑' s : ℕ, ∫ ζ, stageCost S R (x_traj ζ s) (u_traj ζ s) ∂(sys.modeLaw i₀)

theorem op1Objective_def {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (S : SqMat n_x) (R : SqMat n_u)
    (x_traj : (ℕ → Fin N) → ℕ → (Fin n_x → ℝ))
    (u_traj : (ℕ → Fin N) → ℕ → (Fin n_u → ℝ)) (i₀ : Fin N) :
    op1Objective sys S R x_traj u_traj i₀ =
      ∑' s : ℕ, ∫ ζ, stageCost S R (x_traj ζ s) (u_traj ζ s) ∂(sys.modeLaw i₀) :=
  rfl

/-- Under the **OP1** Lyapunov decrease condition `SatisfiesLyapunovDecrease` with $S \ge 0$,
$R \ge 0$, and $V_{\mathrm{exp}}(s) \ge 0$, the infinite-horizon expected quadratic objective
$J_{i_0}^\infty$ (`op1Objective`) is bounded above by $V_{\mathrm{exp}}(0)$. -/
theorem op1Objective_le_of_satisfiesLyapunovDecrease {N t n_x n_u : ℕ}
    (sys : FMJS N t n_x n_u) {S : SqMat n_x} {R : SqMat n_u}
    (hS : S.PosSemidef) (hR : R.PosSemidef)
    {x_traj : (ℕ → Fin N) → ℕ → (Fin n_x → ℝ)}
    {u_traj : (ℕ → Fin N) → ℕ → (Fin n_u → ℝ)}
    {V_exp : ℕ → ℝ} (i₀ : Fin N)
    (h_dec : SatisfiesLyapunovDecrease V_exp
      (fun s => ∫ ζ, stageCost S R (x_traj ζ s) (u_traj ζ s) ∂(sys.modeLaw i₀)))
    (hV_nonneg : ∀ s : ℕ, 0 ≤ V_exp s) :
    op1Objective sys S R x_traj u_traj i₀ ≤ V_exp 0 :=
  (summable_and_tsum_le_of_satisfiesLyapunovDecrease h_dec hV_nonneg fun _ =>
    integral_nonneg fun _ => stageCost_nonneg hS hR _ _).2

/-- Worst-case infinite-horizon **OP1** objective $\sup_{i_0 \in \mathcal{I}_N} J_{i_0}^\infty$
over initial Markovian modes $i_0 \in \mathcal{I}_N$. -/
@[expose] noncomputable def op1WorstCaseObjective {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (S : SqMat n_x) (R : SqMat n_u)
    (x_traj : (ℕ → Fin N) → ℕ → (Fin n_x → ℝ))
    (u_traj : (ℕ → Fin N) → ℕ → (Fin n_u → ℝ)) : ℝ :=
  ⨆ i₀ : Fin N, op1Objective sys S R x_traj u_traj i₀

theorem op1WorstCaseObjective_def {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (S : SqMat n_x) (R : SqMat n_u)
    (x_traj : (ℕ → Fin N) → ℕ → (Fin n_x → ℝ))
    (u_traj : (ℕ → Fin N) → ℕ → (Fin n_u → ℝ)) :
    op1WorstCaseObjective sys S R x_traj u_traj =
      ⨆ i₀ : Fin N, op1Objective sys S R x_traj u_traj i₀ :=
  rfl

theorem op1WorstCaseObjective_eq_sup' {N t n_x n_u : ℕ} [NeZero N] (sys : FMJS N t n_x n_u)
    (S : SqMat n_x) (R : SqMat n_u)
    (x_traj : (ℕ → Fin N) → ℕ → (Fin n_x → ℝ))
    (u_traj : (ℕ → Fin N) → ℕ → (Fin n_u → ℝ)) :
    op1WorstCaseObjective sys S R x_traj u_traj =
      Finset.univ.sup' Finset.univ_nonempty (op1Objective sys S R x_traj u_traj) :=
  (Finset.sup'_univ_eq_ciSup (op1Objective sys S R x_traj u_traj)).symm

theorem op1Objective_le_op1WorstCaseObjective {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (S : SqMat n_x) (R : SqMat n_u)
    (x_traj : (ℕ → Fin N) → ℕ → (Fin n_x → ℝ))
    (u_traj : (ℕ → Fin N) → ℕ → (Fin n_u → ℝ)) (i₀ : Fin N) :
    op1Objective sys S R x_traj u_traj i₀ ≤ op1WorstCaseObjective sys S R x_traj u_traj :=
  Finite.le_ciSup (op1Objective sys S R x_traj u_traj) i₀

/-- Objective function $\sigma$ of the offline terminal optimization problem **OP2**. -/
@[expose] def op2Objective (σ : ℝ) : ℝ := σ

theorem op2Objective_def (σ : ℝ) : op2Objective σ = σ := rfl

/-- General Lyapunov criterion for positive control invariance (`IsPositiveControlInvariantSet`):
any sublevel set $\{x \mid V(x) \le \sigma\}$ along which $V(x_{s+1}) \le V(x_s)$ for all modes
$\imath \in \mathcal{I}_N$ and all fuzzy membership weights $\theta$ is positively control
invariant. -/
theorem isPositiveControlInvariantSet_of_lyapunov_noninc {N t n_x n_u : ℕ}
    (sys : FMJS N t n_x n_u) (V : (Fin n_x → ℝ) → ℝ) (σ : ℝ)
    (u_law : Fin N → (Fin t → ℝ) → (Fin n_x → ℝ) → (Fin n_u → ℝ))
    (h_noninc : ∀ x ∈ ({x | V x ≤ σ} : Set (Fin n_x → ℝ)), ∀ i : Fin N, ∀ θ : Fin t → ℝ,
      IsMembershipWeight θ → V (sys.stepState i θ x (u_law i θ x)) ≤ V x) :
    IsPositiveControlInvariantSet sys {x | V x ≤ σ} u_law :=
  fun x hx i θ hθ => (h_noninc x hx i θ hθ).trans hx

theorem blendedP_eq_of_const {N t n_x : ℕ}
    {P : Fin N → Fin t → SqMat n_x} {P₀ : SqMat n_x}
    (hP_const : ∀ i ħ, P i ħ = P₀) (i : Fin N) {θ : Fin t → ℝ}
    (hθ : IsMembershipWeight θ) :
    blendedP P i θ = P₀ := by
  rw [blendedP_def, Finset.sum_congr rfl fun ħ _ => by rw [hP_const i ħ],
    ← Finset.sum_smul, hθ.sum_eq_one, one_smul]

theorem terminalConstraintSet_pci_aux {N t v n_x n_u : ℕ}
    (sys : FMJS N t n_x n_u) {P : Fin N → Fin t → SqMat n_x} {P₀ : SqMat n_x}
    (hP_const : ∀ i ħ, P i ħ = P₀)
    {K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {S : SqMat n_x} {R : SqMat n_u} (hS : S.PosSemidef) (hR : R.PosSemidef)
    (h_term : ∀ i θ θ' ϑ,
      IsMembershipWeight θ → IsMembershipWeight θ' → IsMembershipWeight ϑ →
        SatisfiesTerminalCostCondition sys P K S R i θ θ' ϑ)
    (σ : ℝ) (i₀ : Fin N) {θ_fn : Fin N → Fin t → ℝ}
    (hθ : ∀ i, IsMembershipWeight (θ_fn i))
    (ϑ_map : Fin N → (Fin t → ℝ) → (Fin n_x → ℝ) → Fin v → ℝ)
    (hϑ_map : ∀ i θ x, IsMembershipWeight θ → IsMembershipWeight (ϑ_map i θ x)) :
    IsPositiveControlInvariantSet sys (terminalConstraintSet P σ i₀ (θ_fn i₀))
      (fun i θ x => terminalControlInput K i (ϑ_map i θ x) x) := by
  rw [show terminalConstraintSet P σ i₀ (θ_fn i₀) = {x | quadNormSq P₀ x ≤ σ} from by
    ext x; rw [mem_terminalConstraintSet_iff, blendedP_eq_of_const hP_const i₀ (hθ i₀)]; rfl]
  refine isPositiveControlInvariantSet_of_lyapunov_noninc sys (quadNormSq P₀) σ
    (fun i θ x => terminalControlInput K i (ϑ_map i θ x) x) fun x _ i θ hθ_step => ?_
  have h_tc := h_term i θ (θ_fn i₀) (ϑ_map i θ x) hθ_step (hθ i₀) (hϑ_map i θ x hθ_step) x
  rw [expectedTerminalLyapunovDiff_def] at h_tc
  simp only [terminalLyapunov_def, blendedP_eq_of_const hP_const _ (hθ i₀),
    blendedP_eq_of_const hP_const i hθ_step, ← Finset.sum_mul, sys.row_sum_eq_one i, one_mul]
    at h_tc
  linarith [stageCost_nonneg hS hR x (terminalControlInput K i (ϑ_map i θ x) x)]

/-- When $P_{\imath,\hbar} = P_0$ is mode- and rule-independent and `SatisfiesTerminalCostCondition`
holds with $S \ge 0, R \ge 0$, the terminal constraint set $\Sigma_{x, i_0}$ is positively control
invariant under the imperfect-premise-matching terminal state-feedback law
$u = K_{\imath\vartheta(x)} x$. -/
theorem terminalConstraintSet_isPositiveControlInvariantSet {N t v n_x n_u : ℕ}
    (sys : FMJS N t n_x n_u) {P : Fin N → Fin t → SqMat n_x} {P₀ : SqMat n_x}
    (hP_const : ∀ i ħ, P i ħ = P₀)
    {K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {S : SqMat n_x} {R : SqMat n_u} (hS : S.PosSemidef) (hR : R.PosSemidef)
    (h_term : ∀ i θ θ' ϑ,
      IsMembershipWeight θ → IsMembershipWeight θ' → IsMembershipWeight ϑ →
        SatisfiesTerminalCostCondition sys P K S R i θ θ' ϑ)
    (σ : ℝ) (i₀ : Fin N) {θ_fn : Fin N → Fin t → ℝ}
    (hθ : ∀ i, IsMembershipWeight (θ_fn i))
    {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x)) :
    IsPositiveControlInvariantSet sys (terminalConstraintSet P σ i₀ (θ_fn i₀))
      (fun i _ x => terminalControlInput K i (ϑ_fn x) x) :=
  terminalConstraintSet_pci_aux sys hP_const hS hR h_term σ i₀ hθ
    (fun _ _ x => ϑ_fn x) (fun _ _ x _ => hϑ x)

/-! ### 2. Lemma 3 Factorization Coupling (`eq:4-8` vs `eq:4-17`) -/

private theorem inv_transpose_mul_transpose_mh {n_x : ℕ} {F : SqMat n_x} (hF : IsUnit F.det) :
    (F⁻¹)ᵀ * Fᵀ = 1 := by
  rw [← transpose_mul, mul_nonsing_inv F hF, transpose_one]

private lemma lemma3_ef_unit_mh {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    {K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {G M L E F : Fin N → Fin v → SqMat n_x}
    {X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x}
    {U_bold : SqMat n_u} {u_max : Fin n_u → ℝ} {X_bold Φ : SqMat n_x} {x_max : Fin n_x → ℝ}
    (h_op3 : OP3Feasible sys (recoveredGain K_tilde G) M L X Y U_bold u_max X_bold Φ x_max)
    (hEF : ∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ) (j : Fin N) (υ : Fin v) :
    IsUnit (E j υ).det ∧ IsUnit (F j υ).det :=
  let h := factorizedCalP_posDef_of_lemma3DynLMI (h_op3.1 j υ) (hEF j υ)
    (h_op3.2.2.2.2.1 j 0 υ υ)
  ⟨h.2.1, h.2.2.1⟩

private lemma lemma3_op3_concl_mh {N t v n_x n_u : ℕ} [NeZero t] {sys : FMJS N t n_x n_u}
    {K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {G M L E F : Fin N → Fin v → SqMat n_x}
    {X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ}
    {Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x}
    {U_bold : SqMat n_u} {u_max : Fin n_u → ℝ} {X_bold Φ : SqMat n_x} {x_max : Fin n_x → ℝ}
    (h_op3 : OP3Feasible sys (recoveredGain K_tilde G) M L X Y U_bold u_max X_bold Φ x_max)
    (hEF : ∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ)
    (ctrl : DPOController N v n_x n_u) (hK : ctrl.K = recoveredGain K_tilde G)
    (hC : ctrl.C = fun i υ => X i υ * ((F i υ)⁻¹)ᵀ)
    (hY : ∀ i j υ ω, Y i j υ ω = E j ω * ctrl.A_eta i υ * (F i υ)ᵀ) :
    let P_fam := fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)
    (∀ j υ, IsUnit (E j υ).det ∧ IsUnit (F j υ).det) ∧
    (∀ j υ, X j υ = ctrl.C j υ * (F j υ)ᵀ) ∧
    (∀ i j υ ω, Y i j υ ω = E j ω * ctrl.A_eta i υ * (F i υ)ᵀ) ∧
    (∀ j υ, (P_fam j υ).PosDef) ∧ (∀ i ħ υ ω, ruleAttractingCond sys ctrl P_fam i ħ υ ω) ∧
    (∀ i υ, ruleInputLMICond ctrl P_fam U_bold u_max i υ) ∧
    (∀ i υ, ruleStateLMICond P_fam X_bold Φ x_max i υ) ∧
    (∀ i (θ : Fin t → ℝ) (ϑ ϑ_next : Fin v → ℝ), IsMembershipWeight θ → IsMembershipWeight ϑ →
      IsMembershipWeight ϑ_next → blendedAttractingCond sys ctrl P_fam i θ ϑ ϑ_next ∧
      blendedInputLMICond ctrl P_fam U_bold u_max i ϑ ∧
      blendedStateLMICond P_fam X_bold Φ x_max i ϑ) := by
  have h_rec : ∀ j υ, IsUnit (E j υ).det ∧ IsUnit (F j υ).det := lemma3_ef_unit_mh h_op3 hEF
  have hX : ∀ j υ, X j υ = ctrl.C j υ * (F j υ)ᵀ := fun j υ => by
    rw [hC, Matrix.mul_assoc, inv_transpose_mul_transpose_mh (h_rec j υ).2, Matrix.mul_one]
  exact ⟨h_rec, hX, hY,
    lemma3_perturbation_design sys ctrl M L E F X Y U_bold u_max X_bold Φ x_max
      h_op3.1 h_op3.2.1 hEF hX hY (by rw [hK]; exact h_op3.2.2.2.2.1)
      (by rw [hK]; exact h_op3.2.2.2.2.2.1) h_op3.2.2.2.2.2.2.1 h_op3.2.2.2.2.2.2.2.1
      h_op3.2.2.2.2.2.2.2.2⟩

/-- When $N = 1$ and $v = 1$, any **OP3** feasible solution together with ANY factorization
$E_{\imath,\upsilon} F_{\imath,\upsilon}^T = M_{\imath,\upsilon} - L_{\imath,\upsilon}$ and
recovered controller `ctrl` via `eq:4-17` automatically satisfies `hX`, `hY` (`eq:4-8`), and all
conclusions of `lemma3_perturbation_design`. -/
theorem lemma3_perturbation_design_of_single_mode_rule {t n_x n_u : ℕ} [NeZero t]
    (sys : FMJS 1 t n_x n_u)
    (K_tilde : Fin 1 → Fin 1 → Matrix (Fin n_u) (Fin n_x) ℝ)
    (G M L E F : Fin 1 → Fin 1 → SqMat n_x)
    (X : Fin 1 → Fin 1 → Matrix (Fin n_u) (Fin n_x) ℝ)
    (Y : Fin 1 → Fin 1 → Fin 1 → Fin 1 → SqMat n_x)
    (U_bold : SqMat n_u) (u_max : Fin n_u → ℝ)
    (X_bold Φ : SqMat n_x) (x_max : Fin n_x → ℝ)
    (h_op3 : OP3Feasible sys (recoveredGain K_tilde G) M L X Y U_bold u_max X_bold Φ x_max)
    (hEF : ∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ) :
    let ctrl : DPOController 1 1 n_x n_u :=
      { K := recoveredGain K_tilde G
        C := fun i υ => X i υ * ((F i υ)⁻¹)ᵀ
        A_eta := fun i υ => ∑ j : Fin 1, sys.P i j • ((E j υ)⁻¹ * Y i j υ υ * ((F i υ)⁻¹)ᵀ) }
    let calP_fam := fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)
    (∀ j υ, IsUnit (E j υ).det ∧ IsUnit (F j υ).det) ∧
    (∀ j υ, X j υ = ctrl.C j υ * (F j υ)ᵀ) ∧
    (∀ i j υ ω, Y i j υ ω = E j ω * ctrl.A_eta i υ * (F i υ)ᵀ) ∧
    (∀ j υ, (calP_fam j υ).PosDef) ∧
    (∀ i ħ υ ω, ruleAttractingCond sys ctrl calP_fam i ħ υ ω) ∧
    (∀ i υ, ruleInputLMICond ctrl calP_fam U_bold u_max i υ) ∧
    (∀ i υ, ruleStateLMICond calP_fam X_bold Φ x_max i υ) ∧
    (∀ i (θ : Fin t → ℝ) (ϑ ϑ_next : Fin 1 → ℝ),
      IsMembershipWeight θ → IsMembershipWeight ϑ → IsMembershipWeight ϑ_next →
        blendedAttractingCond sys ctrl calP_fam i θ ϑ ϑ_next ∧
        blendedInputLMICond ctrl calP_fam U_bold u_max i ϑ ∧
        blendedStateLMICond calP_fam X_bold Φ x_max i ϑ) := by
  intro ctrl _
  refine lemma3_op3_concl_mh h_op3 hEF ctrl rfl rfl fun i j υ ω => by
    obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
    obtain rfl := Subsingleton.elim υ 0; obtain rfl := Subsingleton.elim ω 0
    have h_unit := lemma3_ef_unit_mh h_op3 hEF 0 0
    dsimp [ctrl]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      show sys.P 0 0 = 1 from by simpa using sys.row_sum_eq_one 0, one_smul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv (E 0 0) h_unit.1,
      Matrix.one_mul, Matrix.mul_assoc, inv_transpose_mul_transpose_mh h_unit.2, Matrix.mul_one]

/-- When $M, L$ are mode- and rule-independent ($M_{\imath,\upsilon} = M_0$,
$L_{\imath,\upsilon} = L_0$) and $Y_{\imath\jmath,\upsilon\omega} = Y_0(\imath,\upsilon)$ is
independent of $(\jmath, \omega)$, choosing $E_{\imath,\upsilon} = M_0 - L_0$,
$F_{\imath,\upsilon} = I$, and recovering `ctrl` via `eq:4-17` automatically satisfies `hX`,
`hY` (`eq:4-8`), and all conclusions of `lemma3_perturbation_design`. -/
theorem lemma3_perturbation_design_of_common_factorization {N t v n_x n_u : ℕ} [NeZero t]
    (sys : FMJS N t n_x n_u)
    (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (G : Fin N → Fin v → SqMat n_x)
    (M L : Fin N → Fin v → SqMat n_x) (M₀ L₀ : SqMat n_x)
    (X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x)
    (Y₀ : Fin N → Fin v → SqMat n_x)
    (U_bold : SqMat n_u) (u_max : Fin n_u → ℝ)
    (X_bold Φ : SqMat n_x) (x_max : Fin n_x → ℝ)
    (h_op3 : OP3Feasible sys (recoveredGain K_tilde G) M L X Y U_bold u_max X_bold Φ x_max)
    (hM_const : ∀ i υ, M i υ = M₀) (hL_const : ∀ i υ, L i υ = L₀)
    (hY_const : ∀ i j υ ω, Y i j υ ω = Y₀ i υ) :
    let E : Fin N → Fin v → SqMat n_x := fun _ _ => M₀ - L₀
    let F : Fin N → Fin v → SqMat n_x := fun _ _ => 1
    let ctrl : DPOController N v n_x n_u :=
      { K := recoveredGain K_tilde G
        C := fun i υ => X i υ * ((F i υ)⁻¹)ᵀ
        A_eta := fun i υ => ∑ j : Fin N, sys.P i j • ((E j υ)⁻¹ * Y i j υ υ * ((F i υ)⁻¹)ᵀ) }
    let calP_fam := fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)
    (∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ) ∧
    (∀ j υ, IsUnit (E j υ).det ∧ IsUnit (F j υ).det) ∧
    (∀ j υ, X j υ = ctrl.C j υ * (F j υ)ᵀ) ∧
    (∀ i j υ ω, Y i j υ ω = E j ω * ctrl.A_eta i υ * (F i υ)ᵀ) ∧
    (∀ j υ, (calP_fam j υ).PosDef) ∧
    (∀ i ħ υ ω, ruleAttractingCond sys ctrl calP_fam i ħ υ ω) ∧
    (∀ i υ, ruleInputLMICond ctrl calP_fam U_bold u_max i υ) ∧
    (∀ i υ, ruleStateLMICond calP_fam X_bold Φ x_max i υ) ∧
    (∀ i (θ : Fin t → ℝ) (ϑ ϑ_next : Fin v → ℝ),
      IsMembershipWeight θ → IsMembershipWeight ϑ → IsMembershipWeight ϑ_next →
        blendedAttractingCond sys ctrl calP_fam i θ ϑ ϑ_next ∧
        blendedInputLMICond ctrl calP_fam U_bold u_max i ϑ ∧
        blendedStateLMICond calP_fam X_bold Φ x_max i ϑ) := by
  intro E F ctrl _
  have hEF : ∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ :=
    fun i υ => by simp [E, F, hM_const, hL_const]
  refine ⟨hEF, lemma3_op3_concl_mh h_op3 hEF ctrl rfl rfl fun i j υ ω => by
    rw [show ctrl.A_eta i υ = (M₀ - L₀)⁻¹ * Y₀ i υ from by
        dsimp [ctrl, E, F]; simp_rw [hY_const i _ υ υ, inv_one, transpose_one, Matrix.mul_one,
          ← Finset.sum_smul, sys.row_sum_eq_one i, one_smul],
      hY_const i j υ ω]; dsimp [E, F]
    rw [transpose_one, Matrix.mul_one, ← Matrix.mul_assoc,
      mul_nonsing_inv (M₀ - L₀) (lemma3_ef_unit_mh h_op3 hEF j ω).1, Matrix.one_mul]⟩

/-- For arbitrary mode- and rule-varying $M_{\imath,\upsilon}$ and $L_{\imath,\upsilon}$ in an
**OP3** feasible solution with $(\jmath,\omega)$-independent $Y_{\imath\jmath,\upsilon\omega} =
Y_0(\imath,\upsilon)$, the Algorithm 1 Steps 3–5 factorization $E_{\imath,\upsilon} = I$,
$F_{\imath,\upsilon} = M_{\imath,\upsilon} - L_{\imath,\upsilon}$ recovers
$\mathcal{C}_{\imath,\upsilon} = X_{\imath,\upsilon} (M_{\imath,\upsilon} -
L_{\imath,\upsilon})^{-1}$, $\mathcal{A}_{\imath,\upsilon} = Y_0(\imath,\upsilon)
(M_{\imath,\upsilon} - L_{\imath,\upsilon})^{-1}$, and all Schur/Lyapunov factorization and
blended constraint guarantees of Lemma 3 (`lemma3_perturbation_design`). -/
theorem lemma3_perturbation_design_of_op3_rule_varying {N t v n_x n_u : ℕ} [NeZero t]
    (sys : FMJS N t n_x n_u) (K_tilde : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (G M L : Fin N → Fin v → SqMat n_x) (X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x) (Y₀ : Fin N → Fin v → SqMat n_x)
    (U_bold : SqMat n_u) (u_max : Fin n_u → ℝ) (X_bold Φ : SqMat n_x) (x_max : Fin n_x → ℝ)
    (h_op3 : OP3Feasible sys (recoveredGain K_tilde G) M L X Y U_bold u_max X_bold Φ x_max)
    (hY_const : ∀ i j υ ω, Y i j υ ω = Y₀ i υ) :
    let E : Fin N → Fin v → SqMat n_x := fun _ _ => 1
    let F : Fin N → Fin v → SqMat n_x := fun i υ => M i υ - L i υ
    let ctrl : DPOController N v n_x n_u :=
      { K := recoveredGain K_tilde G, C := fun i υ => X i υ * ((F i υ)⁻¹)ᵀ
        A_eta := fun i υ => ∑ j : Fin N, sys.P i j • ((E j υ)⁻¹ * Y i j υ υ * ((F i υ)⁻¹)ᵀ) }
    let calP_fam := fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)
    (∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ) ∧
    (∀ j υ, ctrl.C j υ = X j υ * (M j υ - L j υ)⁻¹ ∧ ctrl.A_eta j υ = Y₀ j υ * (M j υ - L j υ)⁻¹) ∧
    (∀ j υ, IsUnit (E j υ).det ∧ IsUnit (F j υ).det) ∧ (∀ j υ, X j υ = ctrl.C j υ * (F j υ)ᵀ) ∧
    (∀ i j υ ω, Y i j υ ω = E j ω * ctrl.A_eta i υ * (F i υ)ᵀ) ∧
    (∀ j υ, (calP_fam j υ).PosDef) ∧ (∀ i ħ υ ω, ruleAttractingCond sys ctrl calP_fam i ħ υ ω) ∧
    (∀ i υ, ruleInputLMICond ctrl calP_fam U_bold u_max i υ) ∧
    (∀ i υ, ruleStateLMICond calP_fam X_bold Φ x_max i υ) ∧
    (∀ i (θ : Fin t → ℝ) (ϑ ϑ_next : Fin v → ℝ),
      IsMembershipWeight θ → IsMembershipWeight ϑ → IsMembershipWeight ϑ_next →
        blendedAttractingCond sys ctrl calP_fam i θ ϑ ϑ_next ∧
        blendedInputLMICond ctrl calP_fam U_bold u_max i ϑ ∧
        blendedStateLMICond calP_fam X_bold Φ x_max i ϑ) := by
  intro E F ctrl _
  have hFT : ∀ j υ, (F j υ)ᵀ = M j υ - L j υ := fun j υ => by
    have hM := (h_op3.1 j υ).isHermitian.eq; have hL := (h_op3.2.1 j υ).isHermitian.eq
    rw [conjTranspose_eq_transpose_of_trivial] at hM hL; simp [F, transpose_sub, hM, hL]
  have hEF : ∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ := fun i υ => by simp [E, hFT i υ]
  have hFinvT : ∀ j υ, ((F j υ)⁻¹)ᵀ = (M j υ - L j υ)⁻¹ := fun j υ => by
    rw [Matrix.transpose_nonsing_inv, hFT j υ]
  have hA : ∀ i υ, ctrl.A_eta i υ = Y₀ i υ * (M i υ - L i υ)⁻¹ := fun i υ => by
    dsimp [ctrl, E]; simp_rw [hY_const i _ υ υ, inv_one, Matrix.one_mul, hFinvT i υ,
      ← Finset.sum_smul, sys.row_sum_eq_one i, one_smul]
  exact ⟨hEF, fun j υ => ⟨by dsimp [ctrl]; rw [hFinvT j υ], hA j υ⟩,
    lemma3_op3_concl_mh h_op3 hEF ctrl rfl rfl fun i j υ ω => by
      rw [show ctrl.A_eta i υ = Y₀ i υ * ((F i υ)⁻¹)ᵀ from by rw [hA i υ, hFinvT i υ],
        hY_const i j υ ω]; dsimp [E]
      rw [Matrix.one_mul, Matrix.mul_assoc,
        inv_transpose_mul_transpose_mh (lemma3_ef_unit_mh h_op3 hEF i υ).2, Matrix.mul_one]⟩

private theorem four_sq_pos_mh {p q r s : ℝ} (h : ¬ (p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0)) :
    0 < p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  by_contra hle; apply h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg r, sq_nonneg s]

private theorem counterexample_dynLMI_posDef (sys : FMJS 1 1 1 1)
    (hA : sys.A = fun _ _ => 0) (hB : sys.B = fun _ _ => 0) (hP : sys.P = 1)
    (i ħ : Fin 1) (υ ω : Fin 2) :
    (-lemma3DynLMI sys 0 (fun _ υ => (if υ = 0 then (2 : ℝ) else 5) • (1 : SqMat 1))
      (fun _ _ => 1) 0
      (fun _ _ υ ω => (if υ = 0 ∧ ω = 0 then (1 / 2 : ℝ) else 0) • (1 : SqMat 1))
      i ħ υ ω).PosDef := by
  obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim ħ 0
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, lemma3DynLMI_def]
             simp_rw [matrixDelta_def, matrixGamma_def, FMJS.tildePi_def]
             ext (r | ⟨j₁, r⟩) (c | ⟨j₂, c⟩) <;>
               [skip; obtain rfl := Subsingleton.elim j₂ 0; obtain rfl := Subsingleton.elim j₁ 0;
                 (obtain rfl := Subsingleton.elim j₁ 0; obtain rfl := Subsingleton.elim j₂ 0)] <;>
               fin_cases r <;> fin_cases c <;>
               simp [modeBlockCol_apply, modeBlockDiag_apply, hA, hB, hP], fun z hz => ?_⟩
  let x₁ := z (Sum.inl (Sum.inl 0)); let η₁ := z (Sum.inl (Sum.inr 0))
  let x₂ := z (Sum.inr (0, Sum.inl 0)); let η₂ := z (Sum.inr (0, Sum.inr 0))
  have hz0 : ¬ (x₁ = 0 ∧ η₁ = 0 ∧ x₂ = 0 ∧ η₂ = 0) := fun h => hz (by
    ext (r | ⟨j, r⟩) <;> [fin_cases r; (obtain rfl := Subsingleton.elim j 0; fin_cases r)] <;>
      simp [x₁, η₁, x₂, η₂] at h ⊢ <;> tauto)
  have h_eval : ∀ υ ω : Fin 2, star z ⬝ᵥ ((-lemma3DynLMI sys 0
      (fun _ υ => (if υ = 0 then (2 : ℝ) else 5) • (1 : SqMat 1)) (fun _ _ => 1) 0
      (fun _ _ υ ω => (if υ = 0 ∧ ω = 0 then (1 / 2 : ℝ) else 0) • (1 : SqMat 1))
      0 0 υ ω) *ᵥ z) =
      ((if υ = 0 then (2 : ℝ) else 5) * x₁ ^ 2 + 2 * x₁ * η₁ + η₁ ^ 2) +
      ((if ω = 0 then (2 : ℝ) else 5) * x₂ ^ 2 + 2 * x₂ * η₂ + η₂ ^ 2) -
      2 * (if υ = 0 ∧ ω = 0 then (1 / 2 : ℝ) else 0) * x₁ * η₂ := fun υ ω => by
    rw [lemma3DynLMI_def]; simp_rw [matrixDelta_def, matrixGamma_def, FMJS.tildePi_def]
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.neg_apply,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.transpose_apply, modeBlockCol_apply, modeBlockDiag_apply, hA, hB, hP, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, add_zero, zero_mul]
    dsimp [x₁, η₁, x₂, η₂]; fin_cases υ <;> fin_cases ω <;> simp <;> ring
  have h_base : ∀ a b : ℝ, 2 ≤ a → 2 ≤ b →
      0 < (a * x₁ ^ 2 + 2 * x₁ * η₁ + η₁ ^ 2) + (b * x₂ ^ 2 + 2 * x₂ * η₂ + η₂ ^ 2) :=
        fun a b ha hb =>
    by have := four_sq_pos_mh (p := x₁ + η₁) (q := x₁) (r := x₂ + η₂) (s := x₂) fun ⟨_, _, _, _⟩ =>
         hz0 ⟨by linarith, by linarith, by linarith, by linarith⟩
       nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg x₁),
         mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg x₂)]
  fin_cases υ <;> fin_cases ω <;> rw [h_eval] <;> norm_num
  · have := four_sq_pos_mh (p := x₁ + η₁) (q := x₁ - (1 / 2 : ℝ) * η₂)
      (r := x₂ + (1 / 2 : ℝ) * η₂) (s := (1 / 2 : ℝ) * η₂) fun ⟨_, _, _, _⟩ =>
      hz0 ⟨by linarith, by linarith, by linarith, by linarith⟩
    have h_id :
        2 * x₁ ^ 2 + 2 * x₁ * η₁ + η₁ ^ 2 + (2 * x₂ ^ 2 + 2 * x₂ * η₂ + η₂ ^ 2) - x₁ * η₂ =
          (x₁ + η₁) ^ 2 + (x₁ - (1 / 2 : ℝ) * η₂) ^ 2 + (x₂ + (1 / 2 : ℝ) * η₂) ^ 2 +
            ((1 / 2 : ℝ) * η₂) ^ 2 + (x₂ + (1 / 2 : ℝ) * η₂) ^ 2 := by ring
    linarith [sq_nonneg (x₂ + (1 / 2 : ℝ) * η₂)]
  · convert h_base 2 5 le_rfl (by norm_num) using 1
  · convert h_base 5 2 (by norm_num) le_rfl using 1
  · convert h_base 5 5 (by norm_num) (by norm_num) using 1

private theorem counterexample_op2Feasible (sys : FMJS 1 1 1 1)
    (hA : sys.A = fun _ _ => 0) (hB : sys.B = fun _ _ => 0) (hP : sys.P = 1) :
    OP2Feasible (v := 2) sys ((1 / 2 : ℝ) • 1) 1 1 (fun _ => 1) (fun _ => 5) 1
      (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 0) 1 1 := by
  have hG1 : matrixG (1 : SqMat 1) 1 = 1 := by
    rw [matrixG_def]; ext r c; fin_cases r; fin_cases c; simp
  refine ⟨PosDef.one.smul (by norm_num), PosDef.one, by norm_num, fun _ _ => PosDef.one,
    fun _ _ => by simp, PosDef.one, PosDef.one, fun _ => by norm_num, fun _ => by norm_num,
    ?_, ?_, fun e => by fin_cases e; norm_num, ?_, fun f => by fin_cases f; norm_num⟩
  · intro i ħ υ lam; obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim ħ 0; obtain rfl := Subsingleton.elim lam 0
    have hD1 : (modeDiagBlock (fun (_ : Fin 1) (_ : Fin 1) => (1 : SqMat 1)) 0 :
        Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) = 1 := by
      ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩; obtain rfl := Subsingleton.elim j₁ 0
      obtain rfl := Subsingleton.elim j₂ 0; fin_cases r₁; fin_cases r₂; rfl
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by
      rw [lemma1RepairedLMI_def, isHermitian_neg_iff, isHermitian_fromBlocks_iff]
      refine ⟨(matrixG_isHermitian _ isHermitian_one).neg,
        by simp [conjTranspose_eq_transpose_of_trivial],
        by simp [conjTranspose_eq_transpose_of_trivial], ?_⟩
      rw [isHermitian_neg_iff]; change (Matrix.fromBlocks (modeDiagBlock _ 0) 0 0
        (Matrix.fromBlocks ((1 : ℝ) • ((1 / 2 : ℝ) • 1)) 0 0 ((1 : ℝ) • 1))).IsHermitian
      rw [hD1]; simp only [one_smul]; rw [isHermitian_fromBlocks_iff]
      exact ⟨isHermitian_one, by simp, by simp, isHermitian_fromBlocks_iff.mpr
        ⟨(PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)).isHermitian, by simp, by simp,
          isHermitian_one⟩⟩,
      fun z hz => ?_⟩
    let x := z ∘ Sum.inl; let y₁ := fun p => z (Sum.inr (Sum.inl p))
    let y₂ := fun r => z (Sum.inr (Sum.inr (Sum.inl r)))
    let y₃ := fun e => z (Sum.inr (Sum.inr (Sum.inr e)))
    have hz0 : ¬ (x 0 = 0 ∧ y₁ (0, 0) = 0 ∧ y₂ 0 = 0 ∧ y₃ 0 = 0) := fun h => hz (by
      ext (r | (⟨j, r⟩ | (r | e))) <;> simp only [Fin.eq_zero]
      exacts [h.1, by obtain rfl := Subsingleton.elim j 0; exact h.2.1, h.2.2.1, h.2.2.2])
    have hB_mv : lemma1RepairedBottomLeft sys (fun _ _ => 1) (fun _ _ => 0)
        ((1 / 2 : ℝ) • 1) 1 0 0 υ *ᵥ x =
        Sum.elim (0 : Fin 1 × Fin 1 → ℝ) (Sum.elim ((1 / 2 : ℝ) • x) 0) := by
      ext (⟨j, r⟩ | (r | e)) <;> simp only [Fin.eq_zero]
      · obtain rfl := Subsingleton.elim j 0
        change ((Real.sqrt (sys.P 0 0) • sys.matrixPi _ _ 0 0 υ) *ᵥ x) 0 = 0
        rw [FMJS.matrixPi_def]; simp [hA, hB, hP]
      · change ((((1 / 2 : ℝ) • (1 : SqMat 1)) * 1) *ᵥ x) 0 = _; simp [smul_mulVec]
      · change (((1 : SqMat 1) * 0) *ᵥ x) 0 = 0; simp
    rw [star_trivial, show z = Sum.elim x (Sum.elim y₁ (Sum.elim y₂ y₃)) from by
        ext (r | (⟨j, r⟩ | (r | e))) <;> rfl,
      lemma1RepairedLMI_def, dotProduct_neg_fromBlocks_mulVec,
      dotProduct_terminalLMIDiagBlock_mulVec, hB_mv, sumElim_dotProduct_sumElim,
      sumElim_dotProduct_sumElim, hG1]
    simp only [one_mulVec, smul_mulVec, one_mul, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fintype.sum_prod_type, Pi.zero_apply, mul_zero,
      zero_add, add_zero, Pi.smul_apply, smul_eq_mul]
    rw [show x 0 * x 0 - 2 * (y₂ 0 * ((1 / 2 : ℝ) * x 0)) +
        (y₁ (0, 0) * y₁ (0, 0) + y₂ 0 * ((1 / 2 : ℝ) * y₂ 0) + y₃ 0 * y₃ 0) =
        (x 0 - (1 / 2 : ℝ) * y₂ 0) ^ 2 + y₁ (0, 0) ^ 2 + ((1 / 2 : ℝ) * y₂ 0) ^ 2 +
          y₃ 0 ^ 2 by ring]
    exact four_sq_pos_mh fun ⟨_, _, _, _⟩ => hz0 ⟨by linarith, ‹_›, by linarith, ‹_›⟩
  · intro _ _ _
    exact (show -lemma2InputLMI (1 : SqMat 1) (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 = 1 by
      rw [lemma2InputLMI_def, hG1, transpose_zero, fromBlocks_neg, neg_neg, neg_zero,
        fromBlocks_one]) ▸ PosDef.one.posSemidef
  · intro _ _
    let M₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks (1 : SqMat 1) (-1) 0 0
    exact (show -lemma2StateLMI (1 : SqMat 1) 1 1 = M₀ᴴ * 1 * M₀ by
      rw [lemma2StateLMI_def, mul_one, transpose_one, fromBlocks_neg, neg_neg]
      simp [M₀, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_multiply])
      ▸ PosDef.one.posSemidef.conjTranspose_mul_mul_same M₀

/-- Counterexample in dimension $N = 1, t = 1, v = 2, n_x = 1, n_u = 1$ proving that when
$Y_{\imath\jmath,\upsilon\omega}$ varies with $\omega$, an `OP3Feasible` solution with
controller gains recovered from an `OP2Feasible` solution via `eq:4-17` need not satisfy `eq:4-8`
or `ruleAttractingCond`. -/
theorem lemma3_gain_recovery_coupling_counterexample :
    ∃ (sys : FMJS 1 1 1 1) (S R U_mat X_mat U_bold X_bold Φ : SqMat 1) (σ : ℝ)
      (W : Fin 1 → Fin 1 → SqMat 1) (G M L E F : Fin 1 → Fin 2 → SqMat 1)
      (K_tilde X : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (Y : Fin 1 → Fin 1 → Fin 2 → Fin 2 → SqMat 1) (u_max x_max : Fin 1 → ℝ),
      OP2Feasible sys S R Φ u_max x_max σ W G K_tilde U_mat X_mat ∧
      OP3Feasible sys (recoveredGain K_tilde G) M L X Y U_bold u_max X_bold Φ x_max ∧
      (∀ i υ, E i υ * (F i υ)ᵀ = M i υ - L i υ) ∧
      (∀ i υ, IsUnit (E i υ).det ∧ IsUnit (F i υ).det) ∧ (Y 0 0 0 0 ≠ Y 0 0 0 1) ∧
      let ctrl : DPOController 1 2 1 1 :=
        { K := recoveredGain K_tilde G
          C := fun i υ => X i υ * ((F i υ)⁻¹)ᵀ
          A_eta := fun i υ =>
            ∑ j : Fin 1, sys.P i j • ((E j υ)⁻¹ * Y i j υ υ * ((F i υ)⁻¹)ᵀ) }
      let calP_fam := fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)
      ¬ (∀ i j υ ω, Y i j υ ω = E j ω * ctrl.A_eta i υ * (F i υ)ᵀ) ∧
      ¬ ruleAttractingCond sys ctrl calP_fam 0 0 0 1 := by
  let sys : FMJS 1 1 1 1 :=
    { A := fun _ _ => 0, B := fun _ _ => 0, P := 1, isTransition := OneMemClass.one_mem _ }
  let L : Fin 1 → Fin 2 → SqMat 1 := fun _ υ => (if υ = 0 then (2 : ℝ) else 5) • (1 : SqMat 1)
  let E : Fin 1 → Fin 2 → SqMat 1 := fun _ υ => (if υ = 0 then (-1 : ℝ) else -4) • (1 : SqMat 1)
  let Y : Fin 1 → Fin 1 → Fin 2 → Fin 2 → SqMat 1 := fun _ _ υ ω =>
    (if υ = 0 ∧ ω = 0 then (1 / 2 : ℝ) else 0) • (1 : SqMat 1)
  have hK_rec : recoveredGain (0 : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) 1 = 0 := by
    ext i υ r c; rw [recoveredGain_def]; simp
  have h_in : ∀ i υ, (-lemma3InputLMI 1 (recoveredGain (0 : Fin 1 → Fin 2 → SqMat 1) 1 i υ)
      (L i υ) 1 0).PosSemidef := fun i υ => by
    obtain rfl := Subsingleton.elim i 0
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, lemma3InputLMI_def,
        matrixDelta_def]; ext (r | (r | r)) (c | (c | c)) <;> fin_cases r <;> fin_cases c <;>
        simp [hK_rec, L], fun z => ?_⟩
    rw [star_trivial,
      show z ⬝ᵥ ((-lemma3InputLMI 1 (recoveredGain 0 1 0 υ) (L 0 υ) 1 0) *ᵥ z) =
        z (Sum.inl 0) ^ 2 + (z (Sum.inr (Sum.inl 0)) + z (Sum.inr (Sum.inr 0))) ^ 2 +
          ((if υ = 0 then (2 : ℝ) else 5) - 1) * z (Sum.inr (Sum.inl 0)) ^ 2 from by
      rw [lemma3InputLMI_def, matrixDelta_def]
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.neg_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, rowBlocks_apply_inl, rowBlocks_apply_inr,
        Matrix.transpose_apply, hK_rec, L, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
      fin_cases υ <;> simp <;> ring]
    fin_cases υ <;> norm_num <;> positivity
  have h_st : ∀ i υ, (-lemma3StateLMI ((5 : ℝ) • 1) 1 (L i υ) 1).PosSemidef := fun i υ => by
    obtain rfl := Subsingleton.elim i 0
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, lemma3StateLMI_def,
        matrixDelta_def]; ext (r | (r | r)) (c | (c | c)) <;> fin_cases r <;> fin_cases c <;>
        simp [L], fun z => ?_⟩
    rw [star_trivial, show z ⬝ᵥ ((-lemma3StateLMI ((5 : ℝ) • 1) 1 (L 0 υ) 1) *ᵥ z) =
        ((if υ = 0 then (5 : ℝ) else 2) - 2) * z (Sum.inl 0) ^ 2 +
          (if υ = 0 then (1 : ℝ) else 4) * (z (Sum.inl 0) - z (Sum.inr (Sum.inl 0))) ^ 2 +
          (z (Sum.inl 0) - z (Sum.inr (Sum.inl 0)) - z (Sum.inr (Sum.inr 0))) ^ 2 from by
      rw [lemma3StateLMI_def, matrixDelta_def]
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.neg_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, rowBlocks_apply_inl, rowBlocks_apply_inr,
        Matrix.transpose_apply, L, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_mul]
      fin_cases υ <;> simp <;> ring]
    fin_cases υ <;> norm_num <;> positivity
  refine ⟨sys, (1 / 2 : ℝ) • 1, 1, 1, 1, 1, (5 : ℝ) • 1, 1, 1, 1, 1, 1, L, E, 1, 0, 0, Y,
    fun _ => 1, fun _ => 5, counterexample_op2Feasible sys rfl rfl rfl,
    ⟨fun _ _ => PosDef.one, fun _ υ => by fin_cases υ <;> exact PosDef.one.smul (by norm_num),
      PosDef.one, PosDef.one.smul (by norm_num : (0 : ℝ) < 5),
      fun i ħ υ ω => by rw [hK_rec]; exact counterexample_dynLMI_posDef sys rfl rfl rfl i ħ υ ω,
      h_in, fun e => by fin_cases e; norm_num, h_st, fun f => by fin_cases f; norm_num⟩,
    fun i υ => by obtain rfl := Subsingleton.elim i 0
                  fin_cases υ <;> ext r c <;> fin_cases r <;> fin_cases c <;> simp [E,
                    L] <;> norm_num,
    fun i υ => ⟨by obtain rfl := Subsingleton.elim i 0; fin_cases υ <;>
        exact isUnit_iff_ne_zero.mpr (by simp [E]), by simp⟩,
    fun heq => by have h00 := congr_fun (congr_fun heq 0) 0; norm_num [Y] at h00, ?_, ?_⟩
  · intro hY
    have h_eval : (E 0 1 * (∑ j : Fin 1, sys.P 0 j • ((E j 0)⁻¹ * Y 0 j 0 0 * ((1 : SqMat 1)⁻¹)ᵀ)) *
        (1 : SqMat 1)ᵀ) 0 0 = 2 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.inv_eq_right_inv (by simp [E] : E 0 0 * (-1 : SqMat 1) = 1)]
      norm_num [sys, E, Y]
    have h_lhs : (Y 0 0 0 1) 0 0 = 0 := by simp [Y]
    have h00 := congr_fun (congr_fun (hY 0 0 0 1) 0) 0
    simp only [Pi.one_apply] at h00
    linarith
  · intro h_attr
    let ξ : AugVec 1 := augState (fun _ => 1) (fun _ => 1)
    have h_pos := augQuadNormSq_pos h_attr (ξ := ξ) fun h => by
      have h0 := congr_fun h (Sum.inl 0); simp [ξ] at h0
    simp only [Pi.one_apply, Pi.zero_apply] at h_pos
    let ctrl : DPOController 1 2 1 1 :=
      { K := recoveredGain 0 1, C := fun _ _ => 0 * ((1 : SqMat 1)⁻¹)ᵀ
        A_eta := fun i υ => ∑ j : Fin 1, sys.P i j • ((E j υ)⁻¹ * Y i j υ υ * ((1 : SqMat 1)⁻¹)ᵀ) }
    have h_val : augQuadNormSq (-((augRuleXi sys ctrl 0 0 0)ᵀ *
        (∑ j : Fin 1, sys.P 0 j • factorizedCalP 1 (L j 1) (E j 1) 1) *
        augRuleXi sys ctrl 0 0 0 - factorizedCalP 1 (L 0 0) (E 0 0) 1)) ξ = -4 := by
      rw [augQuadNormSq_def]; simp_rw [augRuleXi_def, factorizedCalP_def, FMJS.tildePi_def]
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Matrix.neg_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, sys, ctrl, hK_rec, L, E, Y, ξ,
        augState_inl, augState_inr, inv_one]
      norm_num
    linarith

/-! ### 3. Online Optimization OP5 Global Minimizer Existence and Moving-Horizon Trajectory -/

/-- Feasible set of controller states $\eta \in \mathbb{R}^{n_x}$ for the online optimization
problem **OP5** at plant state $x$ and blended augmented ellipsoid matrix $\mathcal{P}$. -/
@[expose] def op5FeasibleSet {n_x : ℕ} (calP_mat : AugMat n_x) (x : Fin n_x → ℝ) :
    Set (Fin n_x → ℝ) :=
  {η | (-op5LMI calP_mat (augState x η)).PosSemidef}

@[simp, grind =]
theorem mem_op5FeasibleSet_iff {n_x : ℕ} {calP_mat : AugMat n_x} {x η : Fin n_x → ℝ} :
    η ∈ op5FeasibleSet calP_mat x ↔ (-op5LMI calP_mat (augState x η)).PosSemidef :=
  Iff.rfl

theorem mem_op5FeasibleSet_iff_augQuadNormSq_le {n_x : ℕ} {calP_mat : AugMat n_x}
    (hP : calP_mat.PosDef) (x η : Fin n_x → ℝ) :
    η ∈ op5FeasibleSet calP_mat x ↔ augQuadNormSq calP_mat (augState x η) ≤ 1 :=
  op5_lmi_iff_mem_augmentedEllipsoid hP (augState x η)

/-- Online optimization problem **OP5** is feasible at plant state $x$ and augmented ellipsoid
matrix $\mathcal{P}$ when `op5FeasibleSet calP_mat x` is nonempty. -/
@[expose] def OP5Feasible {n_x : ℕ} (calP_mat : AugMat n_x) (x : Fin n_x → ℝ) : Prop :=
  (op5FeasibleSet calP_mat x).Nonempty

@[simp, grind =]
theorem op5Feasible_iff {n_x : ℕ} {calP_mat : AugMat n_x} {x : Fin n_x → ℝ} :
    OP5Feasible calP_mat x ↔ (op5FeasibleSet calP_mat x).Nonempty :=
  Iff.rfl

private theorem continuous_augQuadNormSq_augState {n_x : ℕ} (P : AugMat n_x) (x : Fin n_x → ℝ) :
    Continuous (fun η : Fin n_x → ℝ => augQuadNormSq P (augState x η)) := by
  have h_app : ∀ r, Continuous (fun η : Fin n_x → ℝ => augState x η r) := by
    rintro (r | r) <;> [exact continuous_const; exact continuous_apply r]
  simp only [augQuadNormSq_def, dotProduct, mulVec]
  fun_prop

private theorem continuous_quadNormSq {n_x : ℕ} (S : SqMat n_x) :
    Continuous (fun η : Fin n_x → ℝ => quadNormSq S η) := by
  simp only [quadNormSq_def, dotProduct, mulVec]
  fun_prop

/-- Whenever $\mathcal{P} > 0$, $\Psi_{\eta\eta} > 0$, and the online **OP5** feasible set at state
$x$ is nonempty, **OP5** attains a global minimizer $\eta_{\mathrm{opt}}$ over
`op5FeasibleSet calP_mat x`. -/
theorem exists_op5_minimizer {n_x : ℕ} {calP_mat : AugMat n_x} {Psi_eta_mat : SqMat n_x}
    (hP : calP_mat.PosDef) (hPsi : Psi_eta_mat.PosDef) (x : Fin n_x → ℝ)
    (hne : (op5FeasibleSet calP_mat x).Nonempty) :
    ∃ η_opt ∈ op5FeasibleSet calP_mat x,
      IsMinOn (fun η => quadNormSq Psi_eta_mat η) (op5FeasibleSet calP_mat x) η_opt := by
  obtain ⟨η₀, hη₀⟩ := hne
  let M₀ : ℝ := quadNormSq Psi_eta_mat η₀
  let S₀ : Set (Fin n_x → ℝ) := op5FeasibleSet calP_mat x ∩ {η | quadNormSq Psi_eta_mat η ≤ M₀}
  have h_closed : IsClosed (op5FeasibleSet calP_mat x) := by
    rw [show op5FeasibleSet calP_mat x =
        (fun η : Fin n_x → ℝ => augQuadNormSq calP_mat (augState x η)) ⁻¹' Set.Iic 1 from
      Set.ext fun η => mem_op5FeasibleSet_iff_augQuadNormSq_le hP x η]
    exact isClosed_Iic.preimage (continuous_augQuadNormSq_augState calP_mat x)
  obtain ⟨α, hα_pos, hα_psd⟩ := posDef_exists_coercivity hPsi
  let B : ℝ := 1 + M₀ / α
  have hB_pos : 0 < B := by have := quadNormSq_nonneg hPsi.posSemidef η₀; positivity
  have hS₀_compact : IsCompact S₀ := IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_Icc)
    (h_closed.inter (isClosed_Iic.preimage (continuous_quadNormSq Psi_eta_mat)))
    fun η ⟨_, hη_le⟩ i _ => by
      have h1 := quadNormSq_nonneg hα_psd η
      rw [quadNormSq_sub_matrix, quadNormSq_smul_matrix, quadNormSq_one_eq_dotProduct_self] at h1
      have h_i : (η i) ^ 2 ≤ η ⬝ᵥ η := by
        rw [sq]; exact Finset.single_le_sum (fun k _ => mul_self_nonneg (η k)) (Finset.mem_univ i)
      have h_dot : η ⬝ᵥ η ≤ M₀ / α :=
        (le_div_iff₀' hα_pos).mpr (by linarith [show quadNormSq Psi_eta_mat η ≤ M₀ from hη_le])
      have h_div : M₀ / α ≤ B ^ 2 := by
        have := div_nonneg (quadNormSq_nonneg hPsi.posSemidef η₀) hα_pos.le; dsimp [B]; nlinarith
      exact abs_le_of_sq_le_sq' (h_i.trans (h_dot.trans h_div)) hB_pos.le
  obtain ⟨η_opt, ⟨hη_feas, _⟩, hmin⟩ := hS₀_compact.exists_isMinOn ⟨η₀, ⟨hη₀, le_refl M₀⟩⟩
    (continuous_quadNormSq Psi_eta_mat).continuousOn
  refine ⟨η_opt, hη_feas, fun η hη => ?_⟩
  by_cases hle : quadNormSq Psi_eta_mat η ≤ M₀
  · exact hmin ⟨hη, hle⟩
  · exact (hmin ⟨hη₀, le_refl M₀⟩).trans (le_of_not_ge hle)

/-- Selector returning a global minimizer of the online **OP5** quadratic objective over
`op5FeasibleSet calP_mat x` whenever one exists (and `0` otherwise). -/
noncomputable def selectOP5Eta {n_x : ℕ} (calP_mat : AugMat n_x) (Psi_eta_mat : SqMat n_x)
    (x : Fin n_x → ℝ) : Fin n_x → ℝ := by
  classical
  exact if h : ∃ η_opt ∈ op5FeasibleSet calP_mat x,
      IsMinOn (fun η => quadNormSq Psi_eta_mat η) (op5FeasibleSet calP_mat x) η_opt then
    Classical.choose h
  else 0

theorem selectOP5Eta_mem_of_posDef {n_x : ℕ} {calP_mat : AugMat n_x} {Psi_eta_mat : SqMat n_x}
    (hP : calP_mat.PosDef) (hPsi : Psi_eta_mat.PosDef) (x : Fin n_x → ℝ)
    (hne : (op5FeasibleSet calP_mat x).Nonempty) :
    selectOP5Eta calP_mat Psi_eta_mat x ∈ op5FeasibleSet calP_mat x := by
  classical
  have hex := exists_op5_minimizer hP hPsi x hne
  rw [selectOP5Eta, dite_eq_left hex]; exact (Classical.choose_spec hex).1

theorem selectOP5Eta_isMinOn_of_posDef {n_x : ℕ} {calP_mat : AugMat n_x}
    {Psi_eta_mat : SqMat n_x} (hP : calP_mat.PosDef) (hPsi : Psi_eta_mat.PosDef)
    (x : Fin n_x → ℝ) (hne : (op5FeasibleSet calP_mat x).Nonempty) :
    IsMinOn (fun η => quadNormSq Psi_eta_mat η) (op5FeasibleSet calP_mat x)
      (selectOP5Eta calP_mat Psi_eta_mat x) := by
  classical
  have hex := exists_op5_minimizer hP hPsi x hne
  rw [selectOP5Eta, dite_eq_left hex]; exact (Classical.choose_spec hex).2

theorem selectOP5Eta_quadNormSq_le_of_posDef {n_x : ℕ} {calP_mat : AugMat n_x}
    {Psi_eta_mat : SqMat n_x} (hP : calP_mat.PosDef) (hPsi : Psi_eta_mat.PosDef)
    (x : Fin n_x → ℝ) {η : Fin n_x → ℝ} (hη : η ∈ op5FeasibleSet calP_mat x) :
    quadNormSq Psi_eta_mat (selectOP5Eta calP_mat Psi_eta_mat x) ≤ quadNormSq Psi_eta_mat η :=
  selectOP5Eta_isMinOn_of_posDef hP hPsi x ⟨η, hη⟩ hη

/-- Moving-horizon **OP5** closed-loop trajectory prefix on `Fin (s + 1) → Fin N`. -/
@[expose] noncomputable def movingHorizonOP5Prefix {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) : ∀ s : ℕ, (Fin (s + 1) → Fin N) → AugVec n_x
  | 0, p => augState x₀ (selectOP5Eta (blendedCalP syn.calP (p 0) (ϑ_fn x₀))
      (∑ υ : Fin v, ϑ_fn x₀ υ • syn.Psi_eta (p 0) υ) x₀)
  | s + 1, p => by
    classical
    let ξ_curr := movingHorizonOP5Prefix syn θ_fn ϑ_fn x₀ s (fun k => p k.castSucc)
    let x_curr := ξ_curr ∘ Sum.inl
    let ξ_pred := blendedAugXi sys syn.ctrl (p (Fin.last s).castSucc)
      (θ_fn x_curr) (ϑ_fn x_curr) *ᵥ ξ_curr
    let x_next := ξ_pred ∘ Sum.inl; let η_pred := ξ_pred ∘ Sum.inr
    let calP_next := blendedCalP syn.calP (p (Fin.last (s + 1))) (ϑ_fn x_next)
    exact augState x_next (if η_pred ∈ op5FeasibleSet calP_next x_next then
      selectOP5Eta calP_next (∑ υ : Fin v, ϑ_fn x_next υ •
        syn.Psi_eta (p (Fin.last (s + 1))) υ) x_next else η_pred)

/-- Moving-horizon **OP5** augmented closed-loop trajectory $\xi_s(\zeta)$. -/
@[expose] noncomputable def movingHorizonOP5Trajectory {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) : AugVec n_x :=
  movingHorizonOP5Prefix syn θ_fn ϑ_fn x₀ s (fun k : Fin (s + 1) => ζ k)

theorem movingHorizonOP5Trajectory_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s =
      movingHorizonOP5Prefix syn θ_fn ϑ_fn x₀ s (fun k : Fin (s + 1) => ζ k) := rfl

/-- Plant state trajectory $x_s(\zeta)$ of the moving-horizon **OP5** closed-loop system. -/
@[expose] noncomputable def movingHorizonOP5State {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) : Fin n_x → ℝ :=
  movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s ∘ Sum.inl

theorem movingHorizonOP5State_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s =
      movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s ∘ Sum.inl := rfl

/-- Dynamic controller state trajectory $\eta_s(\zeta)$ of the moving-horizon **OP5**
closed-loop system. -/
@[expose] noncomputable def movingHorizonOP5Eta {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) : Fin n_x → ℝ :=
  movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s ∘ Sum.inr

theorem movingHorizonOP5Eta_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ s =
      movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s ∘ Sum.inr := rfl

/-- Control input trajectory $u_s(\zeta)$ of the moving-horizon **OP5** closed-loop system. -/
@[expose] noncomputable def movingHorizonOP5Control {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) : Fin n_u → ℝ :=
  let x_s := movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s
  syn.ctrl.controlInput (ζ s) (ϑ_fn x_s) x_s (movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ s)

theorem movingHorizonOP5Control_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    movingHorizonOP5Control syn θ_fn ϑ_fn x₀ ζ s =
      let x_s := movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s
      syn.ctrl.controlInput (ζ s) (ϑ_fn x_s) x_s
        (movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ s) := rfl

/-- Expected augmented Lyapunov value along the moving-horizon **OP5** trajectory. -/
@[expose] noncomputable def movingHorizonOP5ExpectedLyapunov {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) : ℝ :=
  ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
    (ϑ_fn (movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s))
    (movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀)

theorem movingHorizonOP5ExpectedLyapunov_def {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) :
    movingHorizonOP5ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ s =
      ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
        (ϑ_fn (movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s))
        (movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀) := rfl

/-- Expected stage cost along the moving-horizon **OP5** trajectory. -/
@[expose] noncomputable def movingHorizonOP5ExpectedStageCost {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) : ℝ :=
  ∫ ζ, stageCost syn.S syn.R
    (movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s)
    (movingHorizonOP5Control syn θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀)

theorem movingHorizonOP5ExpectedStageCost_def {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) :
    movingHorizonOP5ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ s =
      ∫ ζ, stageCost syn.S syn.R
        (movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s)
        (movingHorizonOP5Control syn θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀) := rfl

/-- Expected augmented ellipsoid quadratic value along the moving-horizon **OP5** trajectory. -/
@[expose] noncomputable def movingHorizonOP5ExpectedEllipsoid {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) : ℝ :=
  ∫ ζ, augQuadNormSq
    (blendedCalP syn.calP (ζ s) (ϑ_fn (movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s)))
    (movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀)

theorem movingHorizonOP5ExpectedEllipsoid_def {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) :
    movingHorizonOP5ExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ s =
      ∫ ζ, augQuadNormSq
        (blendedCalP syn.calP (ζ s) (ϑ_fn (movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s)))
        (movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀) := rfl

theorem movingHorizonOP5Trajectory_eq_augState {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) :
    movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s =
      augState (movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s)
        (movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ s) := by
  ext (r | r) <;> rfl

@[simp]
theorem movingHorizonOP5State_zero {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) :
    movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ 0 = x₀ := rfl

@[simp]
theorem movingHorizonOP5Eta_zero {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) :
    movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ 0 =
      selectOP5Eta (blendedCalP syn.calP (ζ 0) (ϑ_fn x₀))
        (∑ υ : Fin v, ϑ_fn x₀ υ • syn.Psi_eta (ζ 0) υ) x₀ := rfl

theorem movingHorizonOP5State_succ {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ}
    {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    let x_s := movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s
    let u_s := movingHorizonOP5Control syn θ_fn ϑ_fn x₀ ζ s
    movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ (s + 1) = sys.stepState (ζ s) (θ_fn x_s) x_s u_s := by
  intro x_s u_s
  change (blendedAugXi sys syn.ctrl (ζ s) (θ_fn x_s) (ϑ_fn x_s) *ᵥ
      movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s) ∘ Sum.inl = _
  rw [movingHorizonOP5Trajectory_eq_augState,
    blendedAugXi_mulVec_augState sys syn.ctrl (ζ s) (hθ x_s) (hϑ x_s)]; rfl

theorem movingHorizonOP5Eta_succ {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    let ξ_s := movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s
    let x_s := movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s
    let ξ_pred := blendedAugXi sys syn.ctrl (ζ s) (θ_fn x_s) (ϑ_fn x_s) *ᵥ ξ_s
    let x_next := ξ_pred ∘ Sum.inl
    let η_pred := ξ_pred ∘ Sum.inr
    let calP_next := blendedCalP syn.calP (ζ (s + 1)) (ϑ_fn x_next)
    movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ (s + 1) =
      (by
        classical
        exact if η_pred ∈ op5FeasibleSet calP_next x_next then
          selectOP5Eta calP_next
            (∑ υ : Fin v, ϑ_fn x_next υ • syn.Psi_eta (ζ (s + 1)) υ) x_next
        else η_pred) := rfl

theorem movingHorizonOP5ExpectedLyapunov_zero {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ : Fin n_x → ℝ) :
    movingHorizonOP5ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ 0 =
      augLyapunov syn.Psi_xx syn.Psi_eta i₀ (ϑ_fn x₀)
        (augState x₀ (selectOP5Eta (blendedCalP syn.calP i₀ (ϑ_fn x₀))
          (∑ υ : Fin v, ϑ_fn x₀ υ • syn.Psi_eta i₀ υ) x₀)) :=
  sys.integral_modeLaw_zero i₀ (fun i => augLyapunov syn.Psi_xx syn.Psi_eta i (ϑ_fn x₀)
    (augState x₀ (selectOP5Eta (blendedCalP syn.calP i (ϑ_fn x₀))
      (∑ υ : Fin v, ϑ_fn x₀ υ • syn.Psi_eta i υ) x₀)))

theorem trajectoryPrefix_satisfiesLyapunovDecrease {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (ξ_pref : ∀ s : ℕ, (Fin (s + 1) → Fin N) → AugVec n_x)
    (u_pref : ∀ s : ℕ, (Fin (s + 1) → Fin N) → (Fin n_u → ℝ))
    (h_u : ∀ s (q : Fin (s + 1) → Fin N),
      u_pref s q = syn.ctrl.controlInput (q (Fin.last s))
        (ϑ_fn (ξ_pref s q ∘ Sum.inl)) (ξ_pref s q ∘ Sum.inl) (ξ_pref s q ∘ Sum.inr))
    (h_succ : ∀ s (p : Fin (s + 2) → Fin N),
      let q : Fin (s + 1) → Fin N := fun k => p k.castSucc
      let ξ_p := blendedAugXi sys syn.ctrl (q (Fin.last s))
        (θ_fn (ξ_pref s q ∘ Sum.inl)) (ϑ_fn (ξ_pref s q ∘ Sum.inl)) *ᵥ ξ_pref s q
      let x_n := ξ_p ∘ Sum.inl; let η_p := ξ_p ∘ Sum.inr; let j := p (Fin.last (s + 1))
      ∃ η_n, ξ_pref (s + 1) p = augState x_n η_n ∧
        quadNormSq (∑ υ : Fin v, ϑ_fn x_n υ • syn.Psi_eta j υ) η_n ≤
          quadNormSq (∑ υ : Fin v, ϑ_fn x_n υ • syn.Psi_eta j υ) η_p)
    (i₀ : Fin N) :
    SatisfiesLyapunovDecrease
      (fun s => ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
        (ϑ_fn (ξ_pref s (fun k => ζ k) ∘ Sum.inl))
        (ξ_pref s (fun k => ζ k)) ∂(sys.modeLaw i₀))
      (fun s => ∫ ζ, stageCost syn.S syn.R
        (ξ_pref s (fun k => ζ k) ∘ Sum.inl)
        (u_pref s (fun k => ζ k)) ∂(sys.modeLaw i₀)) := by
  classical
  have h_ne0 : NeZero t := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos_iff_nonempty.mpr (hθ 0).nonempty)⟩
  intro s; dsimp only
  let ξ_pred : (Fin (s + 1) → Fin N) → AugVec n_x := fun q =>
    blendedAugXi sys syn.ctrl (q (Fin.last s))
      (θ_fn (ξ_pref s q ∘ Sum.inl)) (ϑ_fn (ξ_pref s q ∘ Sum.inl)) *ᵥ ξ_pref s q
  let η_opt : (Fin (s + 1) → Fin N) → Fin N → (Fin n_x → ℝ) := fun q j =>
    Classical.choose (h_succ s (Fin.snoc (α := fun _ => Fin N) q j))
  let H : (Fin (s + 1) → Fin N) → Fin N → ℝ := fun q j =>
    augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn (ξ_pred q ∘ Sum.inl))
      (augState (ξ_pred q ∘ Sum.inl) (η_opt q j))
  rw [show (∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ (s + 1))
      (ϑ_fn (ξ_pref (s + 1) (fun k => ζ k) ∘ Sum.inl)) (ξ_pref (s + 1) (fun k => ζ k))
      ∂(sys.modeLaw i₀)) = ∫ ζ, (∑ j, sys.P (ζ s) j * H (fun k : Fin (s + 1) => ζ k) j)
      ∂(sys.modeLaw i₀) from by
    rw [← sys.integral_modeLaw_step i₀ s H]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    let q : Fin (s + 1) → Fin N := fun k => ζ k
    have hp_eq : Fin.snoc (α := fun _ => Fin N) q (ζ (s + 1)) = (fun k : Fin (s + 2) => ζ k) := by
      ext ⟨k, hk⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl <;> simp [Fin.snoc, hk, q]
    have h_spec :=
      (Classical.choose_spec (h_succ s (Fin.snoc (α := fun _ => Fin N) q (ζ (s + 1))))).1
    rw [hp_eq] at h_spec; dsimp only [H, η_opt, ξ_pred]; rw [hp_eq]
    exact congrArg (fun ξ : AugVec n_x =>
      augLyapunov syn.Psi_xx syn.Psi_eta (ζ (s + 1)) (ϑ_fn (ξ ∘ Sum.inl)) ξ) h_spec]
  have h_int₁ : Integrable
      (fun ζ => ∑ j : Fin N, sys.P (ζ s) j * H (fun k : Fin (s + 1) => ζ k) j) (sys.modeLaw i₀) :=
    sys.integrable_modeLaw_prefix i₀ s (fun q => ∑ j : Fin N, sys.P (q (Fin.last s)) j * H q j)
  have h_int₂ : Integrable
      (fun ζ => augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
        (ϑ_fn (ξ_pref s (fun k : Fin (s + 1) => ζ k) ∘ Sum.inl))
        (ξ_pref s (fun k : Fin (s + 1) => ζ k))) (sys.modeLaw i₀) :=
    sys.integrable_modeLaw_prefix i₀ s (fun q =>
      augLyapunov syn.Psi_xx syn.Psi_eta (q (Fin.last s)) (ϑ_fn (ξ_pref s q ∘ Sum.inl))
        (ξ_pref s q))
  rw [← integral_sub h_int₁ h_int₂, ← integral_neg]
  refine integral_mono (h_int₁.sub h_int₂) (sys.integrable_modeLaw_prefix i₀ s
    (fun q => -stageCost syn.S syn.R (ξ_pref s q ∘ Sum.inl) (u_pref s q))) fun ζ => ?_
  let q : Fin (s + 1) → Fin N := fun k => ζ k
  let x_c := ξ_pref s q ∘ Sum.inl; let η_c := ξ_pref s q ∘ Sum.inr
  let ξ_p := ξ_pred q; let x_n := ξ_p ∘ Sum.inl
  have h_aug_c : ξ_pref s q = augState x_c η_c := by ext (r | r) <;> rfl
  have h_H_le : ∀ j, H q j ≤ augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn x_n) ξ_p := fun j => by
    have h_spec2 := (Classical.choose_spec (h_succ s (Fin.snoc (α := fun _ => Fin N) q j))).2
    change quadNormSq (∑ υ : Fin v, ϑ_fn (ξ_pred _ ∘ Sum.inl) υ • syn.Psi_eta _ υ) (η_opt q j) ≤
      quadNormSq (∑ υ : Fin v, ϑ_fn (ξ_pred _ ∘ Sum.inl) υ • syn.Psi_eta _ υ)
        (ξ_pred _ ∘ Sum.inr) at h_spec2
    rw [show (fun k : Fin (s + 1) => Fin.snoc (α := fun _ => Fin N) q j k.castSucc) = q from
      by ext k; simp, Fin.snoc_last] at h_spec2
    change augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn x_n) (augState x_n (η_opt q j)) ≤
      augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn x_n) ξ_p
    rw [augLyapunov_eq_add, show ξ_p = augState x_n (ξ_p ∘ Sum.inr) from by ext (r | r) <;> rfl,
      augLyapunov_eq_add]; exact add_le_add_right h_spec2 _
  have h_l5 := lemma5_augmented_lyapunov_decrease syn.h_op4.1 syn.h_op4.2.1
    syn.h_op2.hR.posSemidef syn.h_op4.2.2 (ζ s) (hθ x_c) (hϑ x_c) (hϑ x_n) x_c η_c
  rw [show blendedAugXi sys syn.ctrl (ζ s) (θ_fn x_c) (ϑ_fn x_c) *ᵥ augState x_c η_c = ξ_p from by
      dsimp [ξ_p, ξ_pred, q]; rw [← h_aug_c],
    ← h_aug_c,
    show syn.ctrl.controlInput (ζ s) (ϑ_fn x_c) x_c η_c = u_pref s q from by rw [h_u s q]; rfl]
    at h_l5
  exact (sub_le_sub_right (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h_H_le j) (sys.entry_nonneg (ζ s) j)) _).trans h_l5

/-- Unconditional stochastic Lyapunov decrease (`SatisfiesLyapunovDecrease`) for the
moving-horizon **OP5** trajectory for any $N \ge 1$ (`i₀ : Fin N`) and any $x_0$. -/
theorem movingHorizonOP5Trajectory_satisfiesLyapunovDecrease {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (i₀ : Fin N) (x₀ : Fin n_x → ℝ) :
    SatisfiesLyapunovDecrease
      (movingHorizonOP5ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀)
      (movingHorizonOP5ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀) := by
  classical
  have : NeZero t := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos_iff_nonempty.mpr (hθ x₀).nonempty)⟩
  refine trajectoryPrefix_satisfiesLyapunovDecrease syn hθ hϑ
    (movingHorizonOP5Prefix syn θ_fn ϑ_fn x₀)
    (fun s q => let ξ := movingHorizonOP5Prefix syn θ_fn ϑ_fn x₀ s q
      syn.ctrl.controlInput (q (Fin.last s)) (ϑ_fn (ξ ∘ Sum.inl)) (ξ ∘ Sum.inl) (ξ ∘ Sum.inr))
    (fun _ _ => rfl) (fun s p => ?_) i₀
  let q : Fin (s + 1) → Fin N := fun k => p k.castSucc
  let ξ_p := blendedAugXi sys syn.ctrl (q (Fin.last s))
    (θ_fn (movingHorizonOP5Prefix syn θ_fn ϑ_fn x₀ s q ∘ Sum.inl))
    (ϑ_fn (movingHorizonOP5Prefix syn θ_fn ϑ_fn x₀ s q ∘ Sum.inl)) *ᵥ
    movingHorizonOP5Prefix syn θ_fn ϑ_fn x₀ s q
  let x_n := ξ_p ∘ Sum.inl; let η_p := ξ_p ∘ Sum.inr; let j := p (Fin.last (s + 1))
  refine ⟨if η_p ∈ op5FeasibleSet (blendedCalP syn.calP j (ϑ_fn x_n)) x_n then
    selectOP5Eta (blendedCalP syn.calP j (ϑ_fn x_n))
      (∑ υ : Fin v, ϑ_fn x_n υ • syn.Psi_eta j υ) x_n else η_p, rfl, ?_⟩
  split_ifs with h_feas
  · exact selectOP5Eta_quadNormSq_le_of_posDef (syn.blendedCalP_posDef j (hϑ x_n))
      (blendedP_posDef (hϑ x_n) (syn.h_op4.2.1 j)) x_n h_feas
  · exact le_rfl

end Papers.arxiv_2408_14759
