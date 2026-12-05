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

public import Papers.arxiv_2408_14759.MovingHorizon

/-!
# Moving-Horizon OP5 Stability, Optimality, and Algorithm 2 Trajectories

This module formalizes pathwise recursive **OP5** feasibility, stochastic mean-square stability,
finite-time steering into the terminal constraint set, worst-case **OP1** performance bounds, and
Algorithm 2 closed-loop switching trajectories for `arXiv:2408.14759v1` under
standard Lean axioms:

1. **Pathwise Recursive OP5 Feasibility and Mean-Square Stability (`Theorem 1`)**:
   - `blendedCalP_contract_of_path_contract` and
     `theorem1_movingHorizon_op5_pathwise_feasibility`: Pathwise recursive **OP5** feasibility,
     global **OP5** optimality, augmented ellipsoid invariance, and hard input/state constraints
     along reachable mode paths under `h_path_contract`.
   - `meanSquareStable_and_steering_of_lyapunovDecrease` and
     `theorem1_movingHorizon_op5_feasibility_and_stability`: Unconditional expected stage-cost
     summability, `IsMeanSquareStable` on `Set.univ`, Tonelli pathwise $\ell^2$ integrability,
     and finite-time steering into $\Sigma_{x,\zeta_s}$, combined with expected and pathwise
     **OP5** feasibility under `h_path_contract`.
2. **Worst-Case OP1 Optimality and Algorithm 2 Switching Trajectory**:
   - `op1WorstCaseObjective_movingHorizon_op5_bound_and_optimality`: Worst-case infinite-horizon
     **OP1** upper bound and pointwise/worst-case optimality of `selectOP5Eta`.
   - `algorithm2Prefix`, `algorithm2Trajectory`, `algorithm2State`, `algorithm2Eta`,
     `algorithm2Control`, `algorithm2ExpectedLyapunov`, `algorithm2ExpectedStageCost`,
     `algorithm2Trajectory_recursive_feasibility_and_hard_constraints`,
     `algorithm2Trajectory_op5_feasible_and_hard_constraints_of_common_W`,
     `algorithm2Trajectory_satisfiesLyapunovDecrease`, and
     `algorithm2Trajectory_feasibility_and_stability`.
-/

public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators MeasureTheory

/-! ### 1. Pathwise Recursive OP5 Feasibility and Mean-Square Stability -/

theorem blendedCalP_contract_of_path_contract {N t v n_x n_u : ℕ} [NeZero t]
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (h_path_contract : ∀ i j ħ υ ω, 0 < sys.P i j →
      (-((augRuleXi sys syn.ctrl i ħ υ)ᵀ * syn.calP j ω * augRuleXi sys syn.ctrl i ħ υ -
        syn.calP i υ)).PosSemidef)
    {i j : Fin N} (hij : 0 < sys.P i j) {θ : Fin t → ℝ} {ϑ ϑ_next : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ) (hϑ_next : IsMembershipWeight ϑ_next)
    {ξ : AugVec n_x} (hξ : ξ ∈ augmentedEllipsoid syn.calP i ϑ) :
    augQuadNormSq (blendedCalP syn.calP j ϑ_next)
      (blendedAugXi sys syn.ctrl i θ ϑ *ᵥ ξ) ≤ 1 := by
  let calP_next := blendedCalP syn.calP j ϑ_next
  let w : Fin t × Fin v → ℝ := fun p => θ p.1 * ϑ p.2
  have h_jensen : augQuadNormSq calP_next (blendedAugXi sys syn.ctrl i θ ϑ *ᵥ ξ) ≤
      ∑ p : Fin t × Fin v,
        w p * augQuadNormSq calP_next (augRuleXi sys syn.ctrl i p.1 p.2 *ᵥ ξ) := by
    rw [show blendedAugXi sys syn.ctrl i θ ϑ *ᵥ ξ =
        ∑ p : Fin t × Fin v, w p • (augRuleXi sys syn.ctrl i p.1 p.2 *ᵥ ξ) from by
      rw [← sum_smul_matrix_mulVec, Fintype.sum_prod_type]; rfl, augQuadNormSq_def]
    exact dotProduct_mulVec_convex_sum_le (syn.blendedCalP_posDef j hϑ_next).posSemidef
      (fun p : Fin t × Fin v => mul_nonneg (hθ.nonneg p.1) (hϑ.nonneg p.2))
      (by rw [Fintype.sum_prod_type]; exact hθ.sum_mul_eq_one hϑ) _
  have h_term : ∀ ħ υ, augQuadNormSq calP_next (augRuleXi sys syn.ctrl i ħ υ *ᵥ ξ) ≤
      augQuadNormSq (syn.calP i υ) ξ := fun ħ υ => by
    dsimp [calP_next]; rw [blendedCalP_def,
      augQuadNormSq_sum_matrix]; simp_rw [augQuadNormSq_smul_matrix]
    have h_le : ∀ ω, augQuadNormSq (syn.calP j ω) (augRuleXi sys syn.ctrl i ħ υ *ᵥ ξ) ≤
        augQuadNormSq (syn.calP i υ) ξ := fun ω => by
      have h1 := augQuadNormSq_nonneg (h_path_contract i j ħ υ ω hij) ξ
      rw [augQuadNormSq_neg_matrix, augQuadNormSq_sub_matrix,
        ← augQuadNormSq_mulVec] at h1; linarith
    exact (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h_le ω)
      (hϑ_next.nonneg ω)).trans_eq (by rw [← Finset.sum_mul, hϑ_next.sum_eq_one, one_mul])
  refine (h_jensen.trans ?_).trans hξ
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun ħ _ => Finset.sum_le_sum fun υ _ => mul_le_mul_of_nonneg_left
    (h_term ħ υ) (mul_nonneg (hθ.nonneg ħ) (hϑ.nonneg υ))).trans_eq ?_
  rw [blendedCalP_def, augQuadNormSq_sum_matrix]; simp_rw [augQuadNormSq_smul_matrix]
  simp_rw [show ∀ ħ, (∑ υ, (θ ħ * ϑ υ) * augQuadNormSq (syn.calP i υ) ξ) =
      θ ħ * ∑ υ, ϑ υ * augQuadNormSq (syn.calP i υ) ξ from fun ħ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun υ _ => by ring]
  rw [← Finset.sum_mul, hθ.sum_eq_one, one_mul]

private theorem selectOP5Eta_pair_mh {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    [NeZero t] (syn : DPOMPCSynthesis sys v) {ϑ : Fin v → ℝ} (hϑ : IsMembershipWeight ϑ)
    (i : Fin N) (x : Fin n_x → ℝ) (hne : (op5FeasibleSet (blendedCalP syn.calP i ϑ) x).Nonempty) :
    let calP := blendedCalP syn.calP i ϑ; let Psi := ∑ υ : Fin v, ϑ υ • syn.Psi_eta i υ
    selectOP5Eta calP Psi x ∈ op5FeasibleSet calP x ∧
      IsMinOn (fun η => quadNormSq Psi η) (op5FeasibleSet calP x) (selectOP5Eta calP Psi x) :=
  ⟨selectOP5Eta_mem_of_posDef (syn.blendedCalP_posDef i hϑ) (blendedP_posDef hϑ (syn.h_op4.2.1 i))
      x hne, selectOP5Eta_isMinOn_of_posDef (syn.blendedCalP_posDef i hϑ)
      (blendedP_posDef hϑ (syn.h_op4.2.1 i)) x hne⟩

/-- Pathwise recursive **OP5** feasibility, global **OP5** optimality, augmented ellipsoid
invariance, and hard input and state constraints along any reachable mode path $\zeta$ under
`h_path_contract`. -/
theorem theorem1_movingHorizon_op5_pathwise_feasibility {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (h_path_contract : ∀ i j ħ υ ω, 0 < sys.P i j →
      (-((augRuleXi sys syn.ctrl i ħ υ)ᵀ * syn.calP j ω * augRuleXi sys syn.ctrl i ħ υ -
        syn.calP i υ)).PosSemidef)
    {ζ : ℕ → Fin N} (h_reach : ∀ s : ℕ, 0 < sys.P (ζ s) (ζ (s + 1)))
    {x₀ : Fin n_x → ℝ}
    (h_init : (op5FeasibleSet (blendedCalP syn.calP (ζ 0) (ϑ_fn x₀)) x₀).Nonempty)
    (s : ℕ) :
    let ξ_s := movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s
    let x_s := movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s
    let η_s := movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ s
    let u_s := movingHorizonOP5Control syn θ_fn ϑ_fn x₀ ζ s
    let calP_s := blendedCalP syn.calP (ζ s) (ϑ_fn x_s)
    let Psi_eta_s := ∑ υ : Fin v, ϑ_fn x_s υ • syn.Psi_eta (ζ s) υ
    η_s ∈ op5FeasibleSet calP_s x_s ∧
      IsMinOn (fun η => quadNormSq Psi_eta_s η) (op5FeasibleSet calP_s x_s) η_s ∧
      ξ_s ∈ augmentedEllipsoid syn.calP (ζ s) (ϑ_fn x_s) ∧
      satisfiesInputConstraint syn.u_max u_s ∧
      satisfiesStateConstraint syn.Φ syn.x_max x_s := by
  classical
  have : NeZero t := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos_iff_nonempty.mpr (hθ x₀).nonempty)⟩
  have h_inv : ∀ k : ℕ, let x_k := movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ k
      let calP_k := blendedCalP syn.calP (ζ k) (ϑ_fn x_k)
      movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ k ∈ op5FeasibleSet calP_k x_k ∧
        IsMinOn (fun η => quadNormSq (∑ υ : Fin v, ϑ_fn x_k υ • syn.Psi_eta (ζ k) υ) η)
          (op5FeasibleSet calP_k x_k) (movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ k) := by
    intro k; induction k with
    | zero => exact selectOP5Eta_pair_mh syn (hϑ x₀) (ζ 0) x₀ h_init
    | succ k ih =>
      let ξ_k := movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ k
      let x_k := movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ k
      let ξ_pred := blendedAugXi sys syn.ctrl (ζ k) (θ_fn x_k) (ϑ_fn x_k) *ᵥ ξ_k
      let x_next := ξ_pred ∘ Sum.inl; let η_pred := ξ_pred ∘ Sum.inr
      let calP_next := blendedCalP syn.calP (ζ (k + 1)) (ϑ_fn x_next)
      let Psi_eta_next := ∑ υ : Fin v, ϑ_fn x_next υ • syn.Psi_eta (ζ (k + 1)) υ
      have h_pred : η_pred ∈ op5FeasibleSet calP_next x_next := by
        rw [mem_op5FeasibleSet_iff_augQuadNormSq_le
          (syn.blendedCalP_posDef (ζ (k + 1)) (hϑ x_next)),
          show augState x_next η_pred = ξ_pred from by ext (r | r) <;> rfl]
        exact blendedCalP_contract_of_path_contract syn h_path_contract (h_reach k)
          (hθ x_k) (hϑ x_k) (hϑ x_next) ((op5_lmi_iff_mem_augmentedEllipsoid
            (syn.blendedCalP_posDef (ζ k) (hϑ x_k)) _).mp
            (by rw [show ξ_k = augState x_k (movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ k) from
              movingHorizonOP5Trajectory_eq_augState ..]; exact ih.1))
      change movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ (k + 1) ∈ op5FeasibleSet calP_next x_next ∧
        IsMinOn (fun η => quadNormSq Psi_eta_next η) (op5FeasibleSet calP_next x_next)
          (movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ (k + 1))
      rw [show movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ (k + 1) =
          selectOP5Eta calP_next Psi_eta_next x_next from by
        rw [movingHorizonOP5Eta_succ]
        exact ite_eq_left_iff.mpr fun h => (h h_pred).elim]
      exact selectOP5Eta_pair_mh syn (hϑ x_next) (ζ (k + 1)) x_next ⟨η_pred, h_pred⟩
  obtain ⟨h_feas_s, h_min_s⟩ := h_inv s
  let x_s := movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ s
  have hξ_s : movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s ∈
      augmentedEllipsoid syn.calP (ζ s) (ϑ_fn x_s) := by
    rw [movingHorizonOP5Trajectory_eq_augState]
    exact (op5_lmi_iff_mem_augmentedEllipsoid (syn.blendedCalP_posDef (ζ s) (hϑ x_s)) _).mp h_feas_s
  have h_step := theorem1_recursive_feasibility_step syn (ζ s) (hθ x_s) (hϑ x_s) (hϑ x_s) h_feas_s
  exact ⟨h_feas_s, h_min_s, hξ_s, h_step.2.2.2.2.1, h_step.2.2.2.2.2⟩

private theorem augLyapunov_nonneg_mh {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) {ϑ : Fin v → ℝ} (hϑ : IsMembershipWeight ϑ)
    (i : Fin N) (ξ : AugVec n_x) : 0 ≤ augLyapunov syn.Psi_xx syn.Psi_eta i ϑ ξ := by
  rw [augLyapunov_def, blendedAugPsi_def, augQuadNormSq_sum_matrix]
  exact Finset.sum_nonneg fun υ _ => by
    rw [augQuadNormSq_smul_matrix]; exact mul_nonneg (hϑ.nonneg υ)
      (augQuadNormSq_nonneg (augPsi_posDef (syn.h_op4.1 i υ) (syn.h_op4.2.1 i υ)).posSemidef _)

private theorem mss_and_cost_of_lyapunovDecrease_on {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ} (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (Sigma_init : Fin N → Set (Fin n_x → ℝ))
    (ξ_pref : (Fin n_x → ℝ) → ∀ s : ℕ, (Fin (s + 1) → Fin N) → AugVec n_x)
    (u_pref : (Fin n_x → ℝ) → ∀ s : ℕ, (Fin (s + 1) → Fin N) → (Fin n_u → ℝ))
    (h_dec : ∀ i, ∀ x ∈ Sigma_init i, SatisfiesLyapunovDecrease
      (fun s => ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
        (ϑ_fn (ξ_pref x s (fun k => ζ k) ∘ Sum.inl))
        (ξ_pref x s (fun k => ζ k)) ∂(sys.modeLaw i))
      (fun s => ∫ ζ, stageCost syn.S syn.R
        (ξ_pref x s (fun k => ζ k) ∘ Sum.inl)
        (u_pref x s (fun k => ζ k)) ∂(sys.modeLaw i)))
    (i₀ : Fin N) {x₀ : Fin n_x → ℝ} (hx₀ : x₀ ∈ Sigma_init i₀) :
    let x_fam : (Fin n_x → ℝ) → (ℕ → Fin N) → ℕ → (Fin n_x → ℝ) :=
      fun x ζ s => ξ_pref x s (fun k => ζ k) ∘ Sum.inl
    let V_exp : Fin N → (Fin n_x → ℝ) → ℕ → ℝ := fun i x s =>
      ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
        (ϑ_fn (x_fam x ζ s)) (ξ_pref x s (fun k => ζ k)) ∂(sys.modeLaw i)
    let cost_exp : Fin N → (Fin n_x → ℝ) → ℕ → ℝ := fun i x s =>
      ∫ ζ, stageCost syn.S syn.R (x_fam x ζ s) (u_pref x s (fun k => ζ k)) ∂(sys.modeLaw i)
    Summable (cost_exp i₀ x₀) ∧
    ∑' s : ℕ, cost_exp i₀ x₀ s ≤ V_exp i₀ x₀ 0 ∧
    IsMeanSquareStable sys Sigma_init x_fam ∧
    (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal (x_fam x₀ ζ s ⬝ᵥ x_fam x₀ ζ s) ∂(sys.modeLaw i₀) < ⊤) ∧
    Filter.Tendsto (expectedStateNormSq sys x_fam x₀ i₀) Filter.atTop (nhds 0) := by
  intro x_fam V_exp cost_exp
  obtain ⟨α, hα_pos, hα_psd⟩ := posDef_exists_coercivity syn.h_op2.hS
  have hV_nn : ∀ i x s, 0 ≤ V_exp i x s := fun i x s =>
    integral_nonneg fun ζ => augLyapunov_nonneg_mh syn (hϑ _) (ζ s) _
  have h_coerc : ∀ i x s, α * expectedStateNormSq sys x_fam x i s ≤ cost_exp i x s :=
    fun i x s => by
    rw [expectedStateNormSq_def, ← integral_const_mul]
    exact integral_mono ((sys.integrable_modeLaw_prefix i s
      (fun q => (ξ_pref x s q ∘ Sum.inl) ⬝ᵥ (ξ_pref x s q ∘ Sum.inl))).const_mul α)
      (sys.integrable_modeLaw_prefix i s
        (fun q => stageCost syn.S syn.R (ξ_pref x s q ∘ Sum.inl) (u_pref x s q)))
      fun ζ => coercive_stageCost_of_posSemidef hα_psd syn.h_op2.hR.posSemidef _ _
  have h_mss : IsMeanSquareStable sys Sigma_init x_fam := fun i x hx =>
    summable_of_sum_range_le (c := V_exp i x 0 / α) (expectedStateNormSq_nonneg sys x_fam x i)
      fun M => (le_div_iff₀' hα_pos).mpr <| by
        rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun s _ => h_coerc i x s).trans
          (sum_range_le_of_satisfiesLyapunovDecrease (h_dec i x hx) (hV_nn i x) M)
  have h_sum_cost := summable_and_tsum_le_of_satisfiesLyapunovDecrease (h_dec i₀ x₀ hx₀)
    (hV_nn i₀ x₀) fun _ => integral_nonneg fun _ =>
      stageCost_nonneg syn.h_op2.hS.posSemidef syn.h_op2.hR.posSemidef _ _
  have h_tend_x := tendsto_zero_of_isMeanSquareStable h_mss i₀ hx₀
  exact ⟨h_sum_cost.1, h_sum_cost.2, h_mss,
    (sys.lintegral_tsum_lt_top_iff_summable_integral i₀
      (fun s ζ => x_fam x₀ ζ s ⬝ᵥ x_fam x₀ ζ s)
      (fun s => (Measurable.of_discrete (f := fun q : Fin (s + 1) → Fin N =>
        (ξ_pref x₀ s q ∘ Sum.inl) ⬝ᵥ (ξ_pref x₀ s q ∘ Sum.inl))).comp
        (Measurable.of_eval fun k => measurable_pi_apply (k : ℕ)))
      (fun s => sys.integrable_modeLaw_prefix i₀ s
        (fun q => (ξ_pref x₀ s q ∘ Sum.inl) ⬝ᵥ (ξ_pref x₀ s q ∘ Sum.inl)))
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).mpr
      (h_mss i₀ x₀ hx₀),
    h_tend_x⟩

private theorem terminalSteering_of_tendsto_expectedStateNormSq {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} (hθ : ∀ x, IsMembershipWeight (θ_fn x))
    (x_pref : ∀ s : ℕ, (Fin (s + 1) → Fin N) → (Fin n_x → ℝ)) (i₀ : Fin N)
    (h_tend_x : Filter.Tendsto
      (fun s => ∫ ζ, (x_pref s (fun k => ζ k)) ⬝ᵥ (x_pref s (fun k => ζ k)) ∂(sys.modeLaw i₀))
      Filter.atTop (nhds 0)) :
    let x_traj : (ℕ → Fin N) → ℕ → (Fin n_x → ℝ) := fun ζ s => x_pref s (fun k => ζ k)
    let expTermLyap : ℕ → ℝ := fun s =>
      ∫ ζ, terminalLyapunov syn.terminalP (ζ s) (θ_fn (x_traj ζ s)) (x_traj ζ s)
        ∂(sys.modeLaw i₀)
    Filter.Tendsto expTermLyap Filter.atTop (nhds 0) ∧
    (∃ s₀ : ℕ, ∀ s ≥ s₀, expTermLyap s ≤ syn.σ) ∧
    Filter.Tendsto (fun s => (sys.modeLaw i₀).real
      {ζ | x_traj ζ s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))})
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun s => (sys.modeLaw i₀).real
      {ζ | x_traj ζ s ∈ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))})
      Filter.atTop (nhds 1) := by
  intro x_traj expTermLyap
  let C : ℝ := 1 + ∑ i : Fin N, ∑ ħ : Fin t, (syn.terminalP i ħ).trace
  have h_term_le : ∀ (i : Fin N) (θ : Fin t → ℝ) (x : Fin n_x → ℝ),
      IsMembershipWeight θ → terminalLyapunov syn.terminalP i θ x ≤ C * (x ⬝ᵥ x) := by
    intro i θ x hθ_x; rw [terminalLyapunov_def, blendedP_def, quadNormSq_sum_matrix]
    simp_rw [quadNormSq_smul_matrix]
    have h_xx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)
    refine (Finset.sum_le_sum fun ħ _ => mul_le_mul_of_nonneg_left ?_ (hθ_x.nonneg ħ)).trans_eq
      (by rw [← Finset.sum_mul, hθ_x.sum_eq_one, one_mul])
    have h1 := quadNormSq_nonneg
      (posSemidef_trace_smul_one_sub (syn.terminalP_posDef i ħ).posSemidef) x
    rw [quadNormSq_sub_matrix, quadNormSq_smul_matrix, quadNormSq_one_eq_dotProduct_self] at h1
    have h_tr1 := Finset.single_le_sum (f := fun ħ' => (syn.terminalP i ħ').trace)
      (fun ħ' _ => (syn.terminalP_posDef i ħ').posSemidef.trace_nonneg) (Finset.mem_univ ħ)
    have h_tr2 := Finset.single_le_sum (f := fun i' => ∑ ħ' : Fin t, (syn.terminalP i' ħ').trace)
      (fun i' _ => Finset.sum_nonneg fun ħ' _ =>
        (syn.terminalP_posDef i' ħ').posSemidef.trace_nonneg)
      (Finset.mem_univ i)
    nlinarith
  have h_exp_nn : ∀ s : ℕ, 0 ≤ expTermLyap s := fun s => integral_nonneg fun ζ =>
    terminalLyapunov_nonneg (hθ _) (fun ħ => (syn.terminalP_posDef (ζ s) ħ).posSemidef) _
  have h_tend_term : Filter.Tendsto expTermLyap Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [mul_zero] using h_tend_x.const_mul C) h_exp_nn fun s => by
        dsimp only [expTermLyap]; rw [← integral_const_mul]
        exact integral_mono (sys.integrable_modeLaw_prefix i₀ s (fun q => terminalLyapunov
            syn.terminalP (q (Fin.last s)) (θ_fn (x_pref s q)) (x_pref s q)))
          ((sys.integrable_modeLaw_prefix i₀ s (fun q => x_pref s q ⬝ᵥ x_pref s q)).const_mul C)
          fun ζ => h_term_le (ζ s) (θ_fn (x_traj ζ s)) (x_traj ζ s) (hθ _)
  let outSet : ℕ → Set (ℕ → Fin N) := fun s =>
    {ζ | x_traj ζ s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))}
  have h_meas_out : ∀ s : ℕ, MeasurableSet (outSet s) := fun s =>
    (Measurable.of_eval (f := fun (ζ : ℕ → Fin N) (k : Fin (s + 1)) => ζ k)
      fun k => measurable_pi_apply (k : ℕ))
      (MeasurableSet.of_discrete (s := {q : Fin (s + 1) → Fin N | x_pref s q ∉
        terminalConstraintSet syn.terminalP syn.σ (q (Fin.last s)) (θ_fn (x_pref s q))}))
  have h_tend_out : Filter.Tendsto (fun s => (sys.modeLaw i₀).real (outSet s))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [zero_div] using h_tend_term.div_const syn.σ) (fun _ => ENNReal.toReal_nonneg)
      fun s => (le_div_iff₀ syn.h_op2.hσ).mpr <| by
        rw [← smul_eq_mul, ← integral_indicator_const syn.σ (h_meas_out s)]
        exact integral_mono ((integrable_const syn.σ).indicator (h_meas_out s))
          (sys.integrable_modeLaw_prefix i₀ s (fun q => terminalLyapunov syn.terminalP
            (q (Fin.last s)) (θ_fn (x_pref s q)) (x_pref s q)))
          fun ζ => by
            by_cases hζ : ζ ∈ outSet s
            · rw [Set.indicator_of_mem hζ]; exact le_of_lt (by
                simpa [outSet, mem_terminalConstraintSet_iff, terminalLyapunov_def] using hζ)
            · rw [Set.indicator_of_notMem hζ]; exact terminalLyapunov_nonneg (hθ _)
                (fun ħ => (syn.terminalP_posDef (ζ s) ħ).posSemidef) _
  refine ⟨h_tend_term,
    let ⟨s₀, hs₀⟩ := (Metric.tendsto_atTop.mp h_tend_term) syn.σ syn.h_op2.hσ
    ⟨s₀, fun s hs => le_of_lt (by simpa [Real.dist_eq, abs_of_nonneg (h_exp_nn s)] using hs₀ s hs)⟩,
    h_tend_out, ?_⟩
  simp_rw [show ∀ s, (sys.modeLaw i₀).real {ζ | x_traj ζ s ∈ terminalConstraintSet syn.terminalP
      syn.σ (ζ s) (θ_fn (x_traj ζ s))} = 1 - (sys.modeLaw i₀).real (outSet s) from fun s => by
    rw [show {ζ | x_traj ζ s ∈ terminalConstraintSet syn.terminalP syn.σ (ζ s)
          (θ_fn (x_traj ζ s))} = (outSet s)ᶜ from by ext ζ; simp [outSet],
      probReal_compl_eq_one_sub (μ := sys.modeLaw i₀) (h_meas_out s)]]
  simpa [sub_zero] using tendsto_const_nhds.sub h_tend_out

theorem meanSquareStable_and_steering_of_lyapunovDecrease {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (ξ_pref : (Fin n_x → ℝ) → ∀ s : ℕ, (Fin (s + 1) → Fin N) → AugVec n_x)
    (u_pref : (Fin n_x → ℝ) → ∀ s : ℕ, (Fin (s + 1) → Fin N) → (Fin n_u → ℝ))
    (h_dec : ∀ i x, SatisfiesLyapunovDecrease
      (fun s => ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
        (ϑ_fn (ξ_pref x s (fun k => ζ k) ∘ Sum.inl))
        (ξ_pref x s (fun k => ζ k)) ∂(sys.modeLaw i))
      (fun s => ∫ ζ, stageCost syn.S syn.R
        (ξ_pref x s (fun k => ζ k) ∘ Sum.inl)
        (u_pref x s (fun k => ζ k)) ∂(sys.modeLaw i)))
    (i₀ : Fin N) (x₀ : Fin n_x → ℝ) :
    let x_fam : (Fin n_x → ℝ) → (ℕ → Fin N) → ℕ → (Fin n_x → ℝ) :=
      fun x ζ s => ξ_pref x s (fun k => ζ k) ∘ Sum.inl
    let V_exp : Fin N → (Fin n_x → ℝ) → ℕ → ℝ := fun i x s =>
      ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
        (ϑ_fn (x_fam x ζ s)) (ξ_pref x s (fun k => ζ k)) ∂(sys.modeLaw i)
    let cost_exp : Fin N → (Fin n_x → ℝ) → ℕ → ℝ := fun i x s =>
      ∫ ζ, stageCost syn.S syn.R (x_fam x ζ s) (u_pref x s (fun k => ζ k)) ∂(sys.modeLaw i)
    let expTermLyap : ℕ → ℝ := fun s =>
      ∫ ζ, terminalLyapunov syn.terminalP (ζ s) (θ_fn (x_fam x₀ ζ s)) (x_fam x₀ ζ s)
        ∂(sys.modeLaw i₀)
    Summable (cost_exp i₀ x₀) ∧
    ∑' s : ℕ, cost_exp i₀ x₀ s ≤ V_exp i₀ x₀ 0 ∧
    IsMeanSquareStable sys (fun _ => Set.univ) x_fam ∧
    (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal (x_fam x₀ ζ s ⬝ᵥ x_fam x₀ ζ s) ∂(sys.modeLaw i₀) < ⊤) ∧
    Filter.Tendsto (expectedStateNormSq sys x_fam x₀ i₀) Filter.atTop (nhds 0) ∧
    (Filter.Tendsto expTermLyap Filter.atTop (nhds 0) ∧
      (∃ s₀ : ℕ, ∀ s ≥ s₀, expTermLyap s ≤ syn.σ) ∧
      Filter.Tendsto
        (fun s => (sys.modeLaw i₀).real
          {ζ | x_fam x₀ ζ s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s)
            (θ_fn (x_fam x₀ ζ s))})
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s => (sys.modeLaw i₀).real
          {ζ | x_fam x₀ ζ s ∈ terminalConstraintSet syn.terminalP syn.σ (ζ s)
            (θ_fn (x_fam x₀ ζ s))})
        Filter.atTop (nhds 1)) :=
  let h_core := mss_and_cost_of_lyapunovDecrease_on syn hϑ (fun _ => Set.univ) ξ_pref u_pref
    (fun i x _ => h_dec i x) i₀ (Set.mem_univ x₀)
  ⟨h_core.1, h_core.2.1, h_core.2.2.1, h_core.2.2.2.1, h_core.2.2.2.2,
    terminalSteering_of_tendsto_expectedStateNormSq syn hθ (fun s q => ξ_pref x₀ s q ∘ Sum.inl) i₀
      h_core.2.2.2.2⟩

private noncomputable def extendPrefix {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u) :
    ∀ s : ℕ, (Fin (s + 1) → Fin N) → ℕ → Fin N
  | s, p, m => if hm : m < s + 1 then p ⟨m, hm⟩
    else Classical.choose (isMembershipWeight_row_of_mem_rowStochastic sys.isTransition
      (extendPrefix sys s p (m - 1))).exists_pos

private theorem extendPrefix_cast {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (s : ℕ) (p : Fin (s + 1) → Fin N) (k : Fin (s + 1)) : extendPrefix sys s p k.1 = p k := by
  rw [extendPrefix]; split_ifs with h
  · rfl
  · exact (h k.isLt).elim

private theorem extendPrefix_reach {N t n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (s : ℕ) (p : Fin (s + 1) → Fin N)
    (h_edge : ∀ k : Fin s, 0 < sys.P (p k.castSucc) (p k.succ)) (m : ℕ) :
    0 < sys.P (extendPrefix sys s p m) (extendPrefix sys s p (m + 1)) := by
  by_cases hm1 : m + 1 < s + 1
  · have hm : m < s + 1 := Nat.lt_of_succ_lt hm1
    have h1 : extendPrefix sys s p m = p ⟨m, hm⟩ := by rw [extendPrefix, dite_eq_left hm]
    have h2 : extendPrefix sys s p (m + 1) = p ⟨m + 1, hm1⟩ := by
      rw [extendPrefix, dite_eq_left hm1]
    rw [h1, h2]
    exact h_edge ⟨m, Nat.succ_lt_succ_iff.mp hm1⟩
  · have h_unfold : extendPrefix sys s p (m + 1) =
        Classical.choose (isMembershipWeight_row_of_mem_rowStochastic sys.isTransition
          (extendPrefix sys s p m)).exists_pos := by
      rw [extendPrefix, dite_eq_right hm1]
    rw [h_unfold]
    exact Classical.choose_spec (isMembershipWeight_row_of_mem_rowStochastic sys.isTransition
      (extendPrefix sys s p m)).exists_pos

/-- **Theorem 1 for Moving-Horizon OP5**: Combines unconditional `SatisfiesLyapunovDecrease`,
infinite-horizon expected stage-cost summability and upper bound, `IsMeanSquareStable` on
`Set.univ`, Tonelli pathwise $\ell^2$ integrability, convergence and finite-time steering into the
terminal constraint set $\Sigma_{x,\zeta_s}$, and (under `h_path_contract`) expected ellipsoid
invariance, pathwise recursive **OP5** feasibility, global **OP5** optimality, and hard input and
state constraint satisfaction. -/
theorem theorem1_movingHorizon_op5_feasibility_and_stability {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (i₀ : Fin N) (x₀ : Fin n_x → ℝ) :
    let x_fam := movingHorizonOP5State syn θ_fn ϑ_fn
    let expTermLyap : ℕ → ℝ := fun s =>
      ∫ ζ, terminalLyapunov syn.terminalP (ζ s) (θ_fn (x_fam x₀ ζ s)) (x_fam x₀ ζ s)
        ∂(sys.modeLaw i₀)
    SatisfiesLyapunovDecrease
      (movingHorizonOP5ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀)
      (movingHorizonOP5ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀) ∧
    Summable (movingHorizonOP5ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀) ∧
    ∑' s : ℕ, movingHorizonOP5ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ s ≤
      movingHorizonOP5ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ 0 ∧
    IsMeanSquareStable sys (fun _ => Set.univ) x_fam ∧
    (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal (x_fam x₀ ζ s ⬝ᵥ x_fam x₀ ζ s) ∂(sys.modeLaw i₀) < ⊤) ∧
    Filter.Tendsto (expectedStateNormSq sys x_fam x₀ i₀) Filter.atTop (nhds 0) ∧
    (Filter.Tendsto expTermLyap Filter.atTop (nhds 0) ∧
      (∃ s₀ : ℕ, ∀ s ≥ s₀, expTermLyap s ≤ syn.σ) ∧
      Filter.Tendsto
        (fun s => (sys.modeLaw i₀).real
          {ζ | x_fam x₀ ζ s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s)
            (θ_fn (x_fam x₀ ζ s))})
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun s => (sys.modeLaw i₀).real
          {ζ | x_fam x₀ ζ s ∈ terminalConstraintSet syn.terminalP syn.σ (ζ s)
            (θ_fn (x_fam x₀ ζ s))})
        Filter.atTop (nhds 1)) ∧
    (∀ (_ : ∀ i j ħ υ ω, 0 < sys.P i j →
        (-((augRuleXi sys syn.ctrl i ħ υ)ᵀ * syn.calP j ω * augRuleXi sys syn.ctrl i ħ υ -
          syn.calP i υ)).PosSemidef),
      ((op5FeasibleSet (blendedCalP syn.calP i₀ (ϑ_fn x₀)) x₀).Nonempty →
        ∀ s : ℕ, movingHorizonOP5ExpectedEllipsoid syn θ_fn ϑ_fn i₀ x₀ s ≤ 1) ∧
      (∀ (ζ : ℕ → Fin N), (∀ s : ℕ, 0 < sys.P (ζ s) (ζ (s + 1))) →
        (op5FeasibleSet (blendedCalP syn.calP (ζ 0) (ϑ_fn x₀)) x₀).Nonempty →
        ∀ s : ℕ,
          let ξ_s := movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ s
          let x_s := x_fam x₀ ζ s
          let η_s := movingHorizonOP5Eta syn θ_fn ϑ_fn x₀ ζ s
          let u_s := movingHorizonOP5Control syn θ_fn ϑ_fn x₀ ζ s
          let calP_s := blendedCalP syn.calP (ζ s) (ϑ_fn x_s)
          let Psi_eta_s := ∑ υ : Fin v, ϑ_fn x_s υ • syn.Psi_eta (ζ s) υ
          η_s ∈ op5FeasibleSet calP_s x_s ∧
          IsMinOn (fun η => quadNormSq Psi_eta_s η) (op5FeasibleSet calP_s x_s) η_s ∧
          ξ_s ∈ augmentedEllipsoid syn.calP (ζ s) (ϑ_fn x_s) ∧
          satisfiesInputConstraint syn.u_max u_s ∧
          satisfiesStateConstraint syn.Φ syn.x_max x_s)) := by
  intro x_fam expTermLyap
  have h_core := meanSquareStable_and_steering_of_lyapunovDecrease syn hθ hϑ
    (movingHorizonOP5Prefix syn θ_fn ϑ_fn)
    (fun x s q => let ξ := movingHorizonOP5Prefix syn θ_fn ϑ_fn x s q
      syn.ctrl.controlInput (q (Fin.last s)) (ϑ_fn (ξ ∘ Sum.inl)) (ξ ∘ Sum.inl) (ξ ∘ Sum.inr))
    (movingHorizonOP5Trajectory_satisfiesLyapunovDecrease syn hθ hϑ) i₀ x₀
  refine ⟨movingHorizonOP5Trajectory_satisfiesLyapunovDecrease syn hθ hϑ i₀ x₀, h_core.1,
    h_core.2.1, h_core.2.2.1, h_core.2.2.2.1, h_core.2.2.2.2.1, h_core.2.2.2.2.2,
    fun h_path_contract => ⟨fun h_init s => ?_, fun ζ h_r h_i s =>
      theorem1_movingHorizon_op5_pathwise_feasibility syn hθ hϑ h_path_contract h_r h_i s⟩⟩
  let ξ_pref := movingHorizonOP5Prefix syn θ_fn ϑ_fn x₀ s
  rw [movingHorizonOP5ExpectedEllipsoid_def]
  have h_pref := sys.integral_modeLaw_prefix i₀ s (fun q => augQuadNormSq
    (blendedCalP syn.calP (q (Fin.last s)) (ϑ_fn (ξ_pref q ∘ Sum.inl))) (ξ_pref q))
  simp_rw [movingHorizonOP5State_def, movingHorizonOP5Trajectory_def, Fin.val_last] at h_pref ⊢
  rw [h_pref]
  refine (Finset.sum_le_sum fun p _ => ?_).trans_eq (by
    simpa [← Finset.sum_mul] using (sys.integral_modeLaw_prefix i₀ s (fun _ => (1 : ℝ))).symm :
      (∑ p : Fin (s + 1) → Fin N, sys.prefixWeight i₀ s p * 1) = 1)
  by_cases hw : sys.prefixWeight i₀ s p = 0
  · rw [hw, zero_mul, zero_mul]
  · have hw_pos : 0 < (if p 0 = i₀ then (1 : ℝ) else 0) *
        ∏ k : Fin s, sys.P (p k.castSucc) (p k.succ) :=
      lt_of_le_of_ne (sys.prefixWeight_nonneg i₀ s p) (Ne.symm hw)
    have hp0 : p 0 = i₀ := by by_contra hne; simp [hne] at hw_pos
    have h_edge_pos : ∀ k : Fin s, 0 < sys.P (p k.castSucc) (p k.succ) := fun k => by
      by_contra hle
      have h0 : sys.P (p k.castSucc) (p k.succ) = 0 :=
        le_antisymm (not_lt.mp hle) (sys.entry_nonneg (p k.castSucc) (p k.succ))
      have h_prod0 : (∏ j : Fin s, sys.P (p j.castSucc) (p j.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) h0
      simp [hp0, h_prod0] at hw_pos
    let ζ_p := extendPrefix sys s p
    have hζ_eq : (fun k : Fin (s + 1) => ζ_p k) = p := funext (extendPrefix_cast sys s p)
    have h_mem := (theorem1_movingHorizon_op5_pathwise_feasibility syn hθ hϑ h_path_contract
      (extendPrefix_reach sys s p h_edge_pos) (x₀ := x₀) (by
        rwa [show extendPrefix sys s p 0 = i₀ from by
          change extendPrefix sys s p (0 : Fin (s + 1)).1 =
            i₀; rw [extendPrefix_cast, hp0]]) s).2.2.1
    rw [show movingHorizonOP5Trajectory syn θ_fn ϑ_fn x₀ ζ_p s = ξ_pref p from by
          rw [movingHorizonOP5Trajectory_def, hζ_eq],
      show movingHorizonOP5State syn θ_fn ϑ_fn x₀ ζ_p s = ξ_pref p ∘ Sum.inl from by
          rw [movingHorizonOP5State_def, movingHorizonOP5Trajectory_def, hζ_eq],
      show extendPrefix sys s p s = p (Fin.last s) from
        extendPrefix_cast sys s p (Fin.last s)] at h_mem
    exact mul_le_mul_of_nonneg_left h_mem (sys.prefixWeight_nonneg i₀ s p)

/-! ### 2. Worst-Case OP1 Optimality and Algorithm 2 Switching Trajectory -/

/-- **Worst-case OP1 bound and OP5 optimality**: along the moving-horizon **OP5** closed-loop
trajectory, `op1WorstCaseObjective` is bounded above by the supremum over $i_0 \in \mathcal{I}_N$
of the time-0 augmented Lyapunov upper bound $V_{0|0}(x_0, \eta_{\mathrm{opt}, i_0})$, and
`selectOP5Eta` minimizes this augmented quadratic upper bound pointwise for every initial mode
$i_0$ (and in worst case over $i_0 \in \mathcal{I}_N$) across all **OP5**-feasible initial
perturbation assignments $\eta_0 : \mathcal{I}_N \to \mathbb{R}^{n_x}$. -/
theorem op1WorstCaseObjective_movingHorizon_op5_bound_and_optimality {N t v n_x n_u : ℕ}
    [NeZero N] {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (x₀ : Fin n_x → ℝ) :
    let x_traj := movingHorizonOP5State syn θ_fn ϑ_fn x₀
    let u_traj := movingHorizonOP5Control syn θ_fn ϑ_fn x₀
    let V₀ := fun i₀ : Fin N => movingHorizonOP5ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ 0
    (∀ i₀ : Fin N, op1Objective sys syn.S syn.R x_traj u_traj i₀ ≤ V₀ i₀) ∧
    op1WorstCaseObjective sys syn.S syn.R x_traj u_traj ≤ ⨆ i₀ : Fin N, V₀ i₀ ∧
    (∀ (i₀ : Fin N) {η : Fin n_x → ℝ},
      η ∈ op5FeasibleSet (blendedCalP syn.calP i₀ (ϑ_fn x₀)) x₀ →
      V₀ i₀ ≤ augLyapunov syn.Psi_xx syn.Psi_eta i₀ (ϑ_fn x₀) (augState x₀ η)) ∧
    (∀ η_fn : Fin N → (Fin n_x → ℝ),
      (∀ i₀ : Fin N, η_fn i₀ ∈ op5FeasibleSet (blendedCalP syn.calP i₀ (ϑ_fn x₀)) x₀) →
      op1WorstCaseObjective sys syn.S syn.R x_traj u_traj ≤
        ⨆ i₀ : Fin N, augLyapunov syn.Psi_xx syn.Psi_eta i₀ (ϑ_fn x₀) (augState x₀ (η_fn i₀)) ∧
      (⨆ i₀ : Fin N, V₀ i₀) ≤
        ⨆ i₀ : Fin N, augLyapunov syn.Psi_xx syn.Psi_eta i₀ (ϑ_fn x₀) (augState x₀ (η_fn i₀))) := by
  intro x_traj u_traj V₀
  have : NeZero t := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos_iff_nonempty.mpr (hθ x₀).nonempty)⟩
  have h_pt : ∀ i₀ : Fin N, op1Objective sys syn.S syn.R x_traj u_traj i₀ ≤ V₀ i₀ := fun i₀ =>
    op1Objective_le_of_satisfiesLyapunovDecrease sys syn.h_op2.hS.posSemidef syn.h_op2.hR.posSemidef
      i₀ (movingHorizonOP5Trajectory_satisfiesLyapunovDecrease syn hθ hϑ i₀ x₀)
      (fun _ => integral_nonneg fun _ => augLyapunov_nonneg_mh syn (hϑ _) _ _)
  have h_wc : op1WorstCaseObjective sys syn.S syn.R x_traj u_traj ≤ ⨆ i₀ : Fin N, V₀ i₀ := by
    rw [op1WorstCaseObjective_def]
    exact ciSup_le fun i₀ => (h_pt i₀).trans (Finite.le_ciSup V₀ i₀)
  have h_opt : ∀ (i₀ : Fin N) {η : Fin n_x → ℝ},
      η ∈ op5FeasibleSet (blendedCalP syn.calP i₀ (ϑ_fn x₀)) x₀ →
      V₀ i₀ ≤ augLyapunov syn.Psi_xx syn.Psi_eta i₀ (ϑ_fn x₀) (augState x₀ η) := fun i₀ η hη => by
    dsimp only [V₀]
    rw [movingHorizonOP5ExpectedLyapunov_zero, augLyapunov_eq_add, augLyapunov_eq_add]
    exact add_le_add_right (selectOP5Eta_quadNormSq_le_of_posDef
      (syn.blendedCalP_posDef i₀ (hϑ x₀)) (blendedP_posDef (hϑ x₀) (syn.h_op4.2.1 i₀)) x₀ hη) _
  exact ⟨h_pt, h_wc, h_opt, fun η_fn hη_fn =>
    let h_sup := Finite.ciSup_mono fun i₀ => h_opt i₀ (hη_fn i₀)
    ⟨h_wc.trans h_sup, h_sup⟩⟩

/-- Finite-prefix closed-loop augmented trajectory $\xi_s(p) = (x_s(p), \eta_s(p))$ generated by
Algorithm 2 on mode prefix $p : \mathrm{Fin}(s + 1) \to \mathcal{I}_N$. -/
noncomputable def algorithm2Prefix {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) :
    ∀ s : ℕ, (Fin (s + 1) → Fin N) → AugVec n_x
  | 0, p => by
    classical
    exact augState x₀ (if x₀ ∈ terminalConstraintSet syn.terminalP syn.σ (p 0) (θ_fn x₀) then 0
      else selectOP5Eta (blendedCalP syn.calP (p 0) (ϑ_fn x₀))
        (∑ υ : Fin v, ϑ_fn x₀ υ • syn.Psi_eta (p 0) υ) x₀)
  | s + 1, p => by
    classical
    let ξ_s := algorithm2Prefix syn θ_fn ϑ_fn x₀ s (fun k => p k.castSucc)
    let x_s := ξ_s ∘ Sum.inl
    let i_s := p (Fin.last s).castSucc
    let u_s := algorithm2ControlInput syn.terminalP syn.σ syn.ctrl i_s
      (θ_fn x_s) (ϑ_fn x_s) x_s (ξ_s ∘ Sum.inr)
    let x_next := sys.stepState i_s (θ_fn x_s) x_s u_s
    let i_next := p (Fin.last (s + 1))
    exact augState x_next
      (if x_next ∈ terminalConstraintSet syn.terminalP syn.σ i_next (θ_fn x_next) then 0
      else selectOP5Eta (blendedCalP syn.calP i_next (ϑ_fn x_next))
        (∑ υ : Fin v, ϑ_fn x_next υ • syn.Psi_eta i_next υ) x_next)

/-- Closed-loop augmented trajectory $\xi_s(\zeta) = (x_s(\zeta), \eta_s(\zeta))$ generated by
Algorithm 2: at each step $s$, observe mode $\zeta_s$; if
$x_s \in \Sigma_{x,\zeta_s}$, set $\eta_s = 0$ and apply $u_s = K_{\zeta_s\vartheta} x_s$;
otherwise select $\eta_s$ via **OP5** and apply
$u_s = K_{\zeta_s\vartheta} x_s + \mathcal{C}_{\zeta_s\vartheta} \eta_s$. -/
noncomputable def algorithm2Trajectory {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) : AugVec n_x :=
  algorithm2Prefix syn θ_fn ϑ_fn x₀ s (fun k : Fin (s + 1) => ζ k)

theorem algorithm2Trajectory_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    algorithm2Trajectory syn θ_fn ϑ_fn x₀ ζ s =
      algorithm2Prefix syn θ_fn ϑ_fn x₀ s (fun k : Fin (s + 1) => ζ k) := by rfl

/-- Plant state trajectory $x_s(\zeta)$ generated by Algorithm 2. -/
noncomputable def algorithm2State {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) : Fin n_x → ℝ :=
  algorithm2Trajectory syn θ_fn ϑ_fn x₀ ζ s ∘ Sum.inl

theorem algorithm2State_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    algorithm2State syn θ_fn ϑ_fn x₀ ζ s =
      algorithm2Trajectory syn θ_fn ϑ_fn x₀ ζ s ∘ Sum.inl := by rfl

/-- Controller perturbation state trajectory $\eta_s(\zeta)$ generated by Algorithm 2. -/
noncomputable def algorithm2Eta {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) : Fin n_x → ℝ :=
  algorithm2Trajectory syn θ_fn ϑ_fn x₀ ζ s ∘ Sum.inr

theorem algorithm2Eta_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    algorithm2Eta syn θ_fn ϑ_fn x₀ ζ s =
      algorithm2Trajectory syn θ_fn ϑ_fn x₀ ζ s ∘ Sum.inr := by rfl

/-- Closed-loop switching control input trajectory $u_s(\zeta)$ generated by Algorithm 2. -/
noncomputable def algorithm2Control {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ)
    (ζ : ℕ → Fin N) (s : ℕ) : Fin n_u → ℝ :=
  let x_s := algorithm2State syn θ_fn ϑ_fn x₀ ζ s
  let η_s := algorithm2Eta syn θ_fn ϑ_fn x₀ ζ s
  algorithm2ControlInput syn.terminalP syn.σ syn.ctrl (ζ s) (θ_fn x_s) (ϑ_fn x_s) x_s η_s

theorem algorithm2Control_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    algorithm2Control syn θ_fn ϑ_fn x₀ ζ s =
      let x_s := algorithm2State syn θ_fn ϑ_fn x₀ ζ s
      let η_s := algorithm2Eta syn θ_fn ϑ_fn x₀ ζ s
      algorithm2ControlInput syn.terminalP syn.σ syn.ctrl (ζ s)
        (θ_fn x_s) (ϑ_fn x_s) x_s η_s := by rfl

theorem algorithm2Trajectory_eq_augState {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    algorithm2Trajectory syn θ_fn ϑ_fn x₀ ζ s =
      augState (algorithm2State syn θ_fn ϑ_fn x₀ ζ s)
        (algorithm2Eta syn θ_fn ϑ_fn x₀ ζ s) := by
  ext (r | r) <;> rfl

@[simp]
theorem algorithm2State_zero {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) :
    algorithm2State syn θ_fn ϑ_fn x₀ ζ 0 = x₀ := by rfl

theorem algorithm2State_succ {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ) :
    let x_s := algorithm2State syn θ_fn ϑ_fn x₀ ζ s
    let u_s := algorithm2Control syn θ_fn ϑ_fn x₀ ζ s
    algorithm2State syn θ_fn ϑ_fn x₀ ζ (s + 1) = sys.stepState (ζ s) (θ_fn x_s) x_s u_s := by rfl

private theorem algorithm2Eta_eq_of_not_mem {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (x₀ : Fin n_x → ℝ) (ζ : ℕ → Fin N) (s : ℕ)
    (h_nmem : algorithm2State syn θ_fn ϑ_fn x₀ ζ s ∉
      terminalConstraintSet syn.terminalP syn.σ (ζ s)
        (θ_fn (algorithm2State syn θ_fn ϑ_fn x₀ ζ s))) :
    algorithm2Eta syn θ_fn ϑ_fn x₀ ζ s =
      selectOP5Eta (blendedCalP syn.calP (ζ s) (ϑ_fn (algorithm2State syn θ_fn ϑ_fn x₀ ζ s)))
        (∑ υ : Fin v, ϑ_fn (algorithm2State syn θ_fn ϑ_fn x₀ ζ s) υ • syn.Psi_eta (ζ s) υ)
        (algorithm2State syn θ_fn ϑ_fn x₀ ζ s) := by
  classical cases s <;> exact ite_eq_right_iff.mpr fun h => (h_nmem h).elim

/-- Inductive recursive feasibility and hard constraint satisfaction (eqs. (4)–(5)) along every
reachable sample path $\zeta : \mathbb{N} \to \mathcal{I}_N$ of `algorithm2Trajectory`, under
`h_path_contract` and terminal-set invariance `h_term_inv`. -/
theorem algorithm2Trajectory_recursive_feasibility_and_hard_constraints
    {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (h_path_contract : ∀ i j ħ υ ω, 0 < sys.P i j →
      (-((augRuleXi sys syn.ctrl i ħ υ)ᵀ * syn.calP j ω * augRuleXi sys syn.ctrl i ħ υ -
        syn.calP i υ)).PosSemidef)
    (h_term_inv : ∀ i j θ θ_next ϑ x, 0 < sys.P i j →
      IsMembershipWeight θ → IsMembershipWeight θ_next → IsMembershipWeight ϑ →
      x ∈ terminalConstraintSet syn.terminalP syn.σ i θ →
      sys.stepState i θ x (terminalControlInput syn.ctrl.K i ϑ x) ∈
        terminalConstraintSet syn.terminalP syn.σ j θ_next)
    {ζ : ℕ → Fin N} (h_reach : ∀ s : ℕ, 0 < sys.P (ζ s) (ζ (s + 1)))
    {x₀ : Fin n_x → ℝ}
    (h_init : x₀ ∈ terminalConstraintSet syn.terminalP syn.σ (ζ 0) (θ_fn x₀) ∨
      OP5Feasible (blendedCalP syn.calP (ζ 0) (ϑ_fn x₀)) x₀)
    (s : ℕ) :
    let x_s := algorithm2State syn θ_fn ϑ_fn x₀ ζ s
    let η_s := algorithm2Eta syn θ_fn ϑ_fn x₀ ζ s
    let u_s := algorithm2Control syn θ_fn ϑ_fn x₀ ζ s
    let calP_s := blendedCalP syn.calP (ζ s) (ϑ_fn x_s)
    let Psi_eta_s := ∑ υ : Fin v, ϑ_fn x_s υ • syn.Psi_eta (ζ s) υ
    (x_s ∈ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn x_s) ∨
      OP5Feasible calP_s x_s) ∧
    (x_s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn x_s) →
      η_s ∈ op5FeasibleSet calP_s x_s ∧
      IsMinOn (fun η => quadNormSq Psi_eta_s η) (op5FeasibleSet calP_s x_s) η_s) ∧
    satisfiesInputConstraint syn.u_max u_s ∧
    satisfiesStateConstraint syn.Φ syn.x_max x_s := by
  classical
  have : NeZero t := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos_iff_nonempty.mpr (hθ x₀).nonempty)⟩
  have h_inv : ∀ k : ℕ, let x_k := algorithm2State syn θ_fn ϑ_fn x₀ ζ k
      x_k ∈ terminalConstraintSet syn.terminalP syn.σ (ζ k) (θ_fn x_k) ∨
        OP5Feasible (blendedCalP syn.calP (ζ k) (ϑ_fn x_k)) x_k := by
    intro k; induction k with
    | zero => exact h_init
    | succ k ih =>
      let x_k := algorithm2State syn θ_fn ϑ_fn x₀ ζ k
      let η_k := algorithm2Eta syn θ_fn ϑ_fn x₀ ζ k
      let x_next := algorithm2State syn θ_fn ϑ_fn x₀ ζ (k + 1)
      by_cases h_mem : x_k ∈ terminalConstraintSet syn.terminalP syn.σ (ζ k) (θ_fn x_k)
      · left
        change algorithm2State syn θ_fn ϑ_fn x₀ ζ (k + 1) ∈
          terminalConstraintSet syn.terminalP syn.σ (ζ (k + 1)) (θ_fn x_next)
        rw [algorithm2State_succ, algorithm2Control,
          algorithm2ControlInput_of_mem_terminalSet _ _ _ _ _ _ _ h_mem]
        exact h_term_inv (ζ k) (ζ (k + 1)) (θ_fn x_k) (θ_fn x_next) (ϑ_fn x_k) x_k
          (h_reach k) (hθ x_k) (hθ x_next) (hϑ x_k) h_mem
      · right
        have hη_mem : η_k ∈ op5FeasibleSet (blendedCalP syn.calP (ζ k) (ϑ_fn x_k)) x_k := by
          dsimp only [η_k]; rw [algorithm2Eta_eq_of_not_mem syn θ_fn ϑ_fn x₀ ζ k h_mem]
          exact selectOP5Eta_mem_of_posDef (syn.blendedCalP_posDef (ζ k) (hϑ x_k))
            (blendedP_posDef (hϑ x_k) (syn.h_op4.2.1 (ζ k))) x_k (ih.resolve_left h_mem)
        let ξ_pred := blendedAugXi sys syn.ctrl (ζ k) (θ_fn x_k) (ϑ_fn x_k) *ᵥ augState x_k η_k
        refine ⟨ξ_pred ∘ Sum.inr, (mem_op5FeasibleSet_iff_augQuadNormSq_le
          (syn.blendedCalP_posDef (ζ (k + 1)) (hϑ x_next)) _ _).mpr ?_⟩
        have hx_next_eq : sys.stepState (ζ k) (θ_fn x_k) x_k
            (syn.ctrl.controlInput (ζ k) (ϑ_fn x_k) x_k η_k) = x_next := by
          change sys.stepState (ζ k) (θ_fn x_k) x_k
            (syn.ctrl.controlInput (ζ k) (ϑ_fn x_k) x_k η_k) =
            algorithm2State syn θ_fn ϑ_fn x₀ ζ (k + 1)
          rw [algorithm2State_succ, algorithm2Control,
            algorithm2ControlInput_of_not_mem_terminalSet _ _ _ _ _ _ _ h_mem]
        rw [show augState x_next (ξ_pred ∘ Sum.inr) = ξ_pred from by
          dsimp only [ξ_pred]; rw [blendedAugXi_mulVec_augState sys syn.ctrl (ζ k) (hθ x_k)
            (hϑ x_k), hx_next_eq]
          rfl]
        exact blendedCalP_contract_of_path_contract syn h_path_contract (h_reach k) (hθ x_k)
          (hϑ x_k) (hϑ x_next) ((op5_lmi_iff_mem_augmentedEllipsoid
            (syn.blendedCalP_posDef (ζ k) (hϑ x_k)) _).mp hη_mem)
  have h_inv_s := h_inv s
  let x_s := algorithm2State syn θ_fn ϑ_fn x₀ ζ s; let η_s := algorithm2Eta syn θ_fn ϑ_fn x₀ ζ s
  have h_out : x_s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn x_s) →
      η_s ∈ op5FeasibleSet (blendedCalP syn.calP (ζ s) (ϑ_fn x_s)) x_s ∧
      IsMinOn (fun η => quadNormSq (∑ υ : Fin v, ϑ_fn x_s υ • syn.Psi_eta (ζ s) υ) η)
        (op5FeasibleSet (blendedCalP syn.calP (ζ s) (ϑ_fn x_s)) x_s) η_s := fun h_nmem => by
    dsimp only [η_s]; rw [algorithm2Eta_eq_of_not_mem syn θ_fn ϑ_fn x₀ ζ s h_nmem]
    exact selectOP5Eta_pair_mh syn (hϑ x_s) (ζ s) x_s (h_inv_s.resolve_left h_nmem)
  have h_hc := theorem1_algorithm2_hard_constraints syn (ζ s) (hθ x_s) (hϑ x_s) x_s η_s
    (by by_cases h_mem : x_s ∈ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn x_s)
        · exact Or.inl h_mem
        · exact Or.inr (h_out h_mem).1)
  exact ⟨h_inv_s, h_out, h_hc.1, h_hc.2⟩

/-- When `syn.W i ħ = W₀` is mode- and rule-independent, $(W_{\imath,\hbar}^{-1} -
L_{\imath,\upsilon}^{-1}) \ge 0$, and $(M, L, E, F)$ are rule-independent per mode, every step
$s \in \mathbb{N}$ along every reachable sample path $\zeta : \mathbb{N} \to \mathcal{I}_N$ of
`algorithm2Trajectory` satisfies `OP5Feasible` and both hard input and state constraints
(eqs. (4)–(5)). -/
theorem algorithm2Trajectory_op5_feasible_and_hard_constraints_of_common_W
    {N t v n_x n_u : ℕ} [NeZero v] {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {W₀ : SqMat n_x} (hW_const : ∀ i ħ, syn.W i ħ = W₀)
    (h_dom : ∀ i ħ υ, ((syn.W i ħ)⁻¹ - (syn.L i υ)⁻¹).PosSemidef)
    (hM_const : ∀ i υ, syn.M i υ = syn.M i 0) (hL_const : ∀ i υ, syn.L i υ = syn.L i 0)
    (hE_const : ∀ i υ, syn.E i υ = syn.E i 0) (hF_const : ∀ i υ, syn.F i υ = syn.F i 0)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (h_path_contract : ∀ i j ħ υ ω, 0 < sys.P i j →
      (-((augRuleXi sys syn.ctrl i ħ υ)ᵀ * syn.calP j ω * augRuleXi sys syn.ctrl i ħ υ -
        syn.calP i υ)).PosSemidef)
    {ζ : ℕ → Fin N} (h_reach : ∀ s : ℕ, 0 < sys.P (ζ s) (ζ (s + 1)))
    {x₀ : Fin n_x → ℝ}
    (h_init : x₀ ∈ terminalConstraintSet syn.terminalP syn.σ (ζ 0) (θ_fn x₀) ∨
      OP5Feasible (blendedCalP syn.calP (ζ 0) (ϑ_fn x₀)) x₀)
    (s : ℕ) :
    let x_s := algorithm2State syn θ_fn ϑ_fn x₀ ζ s
    let u_s := algorithm2Control syn θ_fn ϑ_fn x₀ ζ s
    OP5Feasible (blendedCalP syn.calP (ζ s) (ϑ_fn x_s)) x_s ∧
    satisfiesInputConstraint syn.u_max u_s ∧
    satisfiesStateConstraint syn.Φ syn.x_max x_s := by
  have : NeZero t := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos_iff_nonempty.mpr (hθ x₀).nonempty)⟩
  have hP_const : ∀ i ħ, syn.terminalP i ħ = syn.σ • W₀⁻¹ := fun i ħ => by
    rw [DPOMPCSynthesis.terminalP_def, hW_const i ħ]
  have h_res := algorithm2Trajectory_recursive_feasibility_and_hard_constraints syn hθ hϑ
    h_path_contract (fun i j θ θ_next ϑ x _ hθ' hθ_next' hϑ' hx => by
      rw [mem_terminalConstraintSet_iff, blendedP_eq_of_const hP_const j hθ_next']
      rw [mem_terminalConstraintSet_iff, blendedP_eq_of_const hP_const i hθ'] at hx
      have h_tc := theorem1_terminal_lyapunov_decrease syn i hθ' hθ_next' hϑ' x
      rw [expectedTerminalLyapunovDiff_def] at h_tc
      simp only [terminalLyapunov_def, blendedP_eq_of_const hP_const _ hθ_next',
        blendedP_eq_of_const hP_const i hθ', ← Finset.sum_mul, sys.row_sum_eq_one i, one_mul]
        at h_tc
      linarith [stageCost_nonneg syn.h_op2.hS.posSemidef syn.h_op2.hR.posSemidef x
        (terminalControlInput syn.ctrl.K i ϑ x)]) h_reach h_init s
  exact ⟨h_res.1.elim (fun h_term => ⟨_, (theorem1_initial_op5_feasibility_of_rule_const syn
    (ζ s) (hM_const _) (hL_const _) (hE_const _) (hF_const _) (hϑ _)
    (theorem1_terminal_subset_initial_feasible syn (ζ s) (hθ _) (hϑ _) h_dom h_term)).2⟩) id,
    h_res.2.2⟩

/-- Expected augmented Lyapunov value along the closed-loop Algorithm 2 trajectory. -/
noncomputable def algorithm2ExpectedLyapunov {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) : ℝ :=
  ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
    (ϑ_fn (algorithm2State syn θ_fn ϑ_fn x₀ ζ s))
    (algorithm2Trajectory syn θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀)

theorem algorithm2ExpectedLyapunov_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) :
    algorithm2ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ s =
      ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
        (ϑ_fn (algorithm2State syn θ_fn ϑ_fn x₀ ζ s))
        (algorithm2Trajectory syn θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀) := by rfl

/-- Expected quadratic stage cost along the closed-loop Algorithm 2 trajectory. -/
noncomputable def algorithm2ExpectedStageCost {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) : ℝ :=
  ∫ ζ, stageCost syn.S syn.R
    (algorithm2State syn θ_fn ϑ_fn x₀ ζ s)
    (algorithm2Control syn θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀)

theorem algorithm2ExpectedStageCost_def {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) :
    algorithm2ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ s =
      ∫ ζ, stageCost syn.S syn.R
        (algorithm2State syn θ_fn ϑ_fn x₀ ζ s)
        (algorithm2Control syn θ_fn ϑ_fn x₀ ζ s) ∂(sys.modeLaw i₀) := by rfl

theorem algorithm2ExpectedLyapunov_zero {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ)
    (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ) (i₀ : Fin N) (x₀ : Fin n_x → ℝ) :
    algorithm2ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ 0 =
      augLyapunov syn.Psi_xx syn.Psi_eta i₀ (ϑ_fn x₀)
        (augState x₀ (by
          classical
          exact if x₀ ∈ terminalConstraintSet syn.terminalP syn.σ i₀ (θ_fn x₀) then 0
          else selectOP5Eta (blendedCalP syn.calP i₀ (ϑ_fn x₀))
            (∑ υ : Fin v, ϑ_fn x₀ υ • syn.Psi_eta i₀ υ) x₀)) := by
  classical
  rw [algorithm2ExpectedLyapunov_def]
  exact sys.integral_modeLaw_zero i₀ (fun i => augLyapunov syn.Psi_xx syn.Psi_eta i (ϑ_fn x₀)
    (augState x₀ (if x₀ ∈ terminalConstraintSet syn.terminalP syn.σ i (θ_fn x₀) then 0
      else selectOP5Eta (blendedCalP syn.calP i (ϑ_fn x₀))
        (∑ υ : Fin v, ϑ_fn x₀ υ • syn.Psi_eta i υ) x₀)))

private theorem algorithm2Prefix_inr_eq_zero_of_mem {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) (s : ℕ) (p : Fin (s + 1) → Fin N)
    (h_mem : (algorithm2Prefix syn θ_fn ϑ_fn x₀ s p ∘ Sum.inl) ∈
      terminalConstraintSet syn.terminalP syn.σ (p (Fin.last s))
        (θ_fn (algorithm2Prefix syn θ_fn ϑ_fn x₀ s p ∘ Sum.inl))) :
    algorithm2Prefix syn θ_fn ϑ_fn x₀ s p ∘ Sum.inr = 0 := by
  classical
  cases s <;> exact ite_eq_left_iff.mpr fun h => (h h_mem).elim

private theorem algorithm2Prefix_inr_eq_of_not_mem {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) (s : ℕ) (p : Fin (s + 1) → Fin N)
    (h_nmem : (algorithm2Prefix syn θ_fn ϑ_fn x₀ s p ∘ Sum.inl) ∉
      terminalConstraintSet syn.terminalP syn.σ (p (Fin.last s))
        (θ_fn (algorithm2Prefix syn θ_fn ϑ_fn x₀ s p ∘ Sum.inl))) :
    let x := algorithm2Prefix syn θ_fn ϑ_fn x₀ s p ∘ Sum.inl
    let j := p (Fin.last s)
    algorithm2Prefix syn θ_fn ϑ_fn x₀ s p ∘ Sum.inr =
      selectOP5Eta (blendedCalP syn.calP j (ϑ_fn x))
        (∑ υ : Fin v, ϑ_fn x υ • syn.Psi_eta j υ) x := by
  classical
  cases s <;> exact ite_eq_right_iff.mpr fun h => (h_nmem h).elim

private theorem algorithm2ControlInput_prefix_eq_controlInput {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (x₀ : Fin n_x → ℝ) (s : ℕ) (p : Fin (s + 1) → Fin N) :
    let ξ := algorithm2Prefix syn θ_fn ϑ_fn x₀ s p
    let x := ξ ∘ Sum.inl; let η := ξ ∘ Sum.inr
    algorithm2ControlInput syn.terminalP syn.σ syn.ctrl (p (Fin.last s))
      (θ_fn x) (ϑ_fn x) x η =
      syn.ctrl.controlInput (p (Fin.last s)) (ϑ_fn x) x η := by
  classical
  intro ξ x η
  by_cases h_mem : x ∈ terminalConstraintSet syn.terminalP syn.σ (p (Fin.last s)) (θ_fn x)
  · rw [algorithm2ControlInput_of_mem_terminalSet _ _ _ _ _ _ _ h_mem,
      show η = 0 from algorithm2Prefix_inr_eq_zero_of_mem syn θ_fn ϑ_fn x₀ s p h_mem,
      syn.ctrl.controlInput_zero_eta_eq_terminalControlInput]
  · exact algorithm2ControlInput_of_not_mem_terminalSet _ _ _ _ _ _ _ h_mem

private theorem algorithm2Prefix_next_inl {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    (syn : DPOMPCSynthesis sys v) {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ}
    {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ} (hθ : ∀ x, IsMembershipWeight (θ_fn x))
    (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x)) (x₀ : Fin n_x → ℝ)
    (s : ℕ) (p : Fin (s + 2) → Fin N) :
    let q : Fin (s + 1) → Fin N := fun k => p k.castSucc
    let ξ_s := algorithm2Prefix syn θ_fn ϑ_fn x₀ s q
    let x_s := ξ_s ∘ Sum.inl
    let ξ_pred := blendedAugXi sys syn.ctrl (q (Fin.last s)) (θ_fn x_s) (ϑ_fn x_s) *ᵥ ξ_s
    algorithm2Prefix syn θ_fn ϑ_fn x₀ (s + 1) p ∘ Sum.inl = ξ_pred ∘ Sum.inl := by
  intro q ξ_s x_s ξ_pred
  have hξ_s : ξ_s = augState x_s (ξ_s ∘ Sum.inr) := by ext (r | r) <;> rfl
  have h_ctrl := algorithm2ControlInput_prefix_eq_controlInput syn θ_fn ϑ_fn x₀ s q
  dsimp only [ξ_pred]
  rw [hξ_s, blendedAugXi_mulVec_augState sys syn.ctrl (q (Fin.last s)) (hθ x_s) (hϑ x_s),
    augState_comp_inl]
  exact congrArg (sys.stepState (q (Fin.last s)) (θ_fn x_s) x_s) h_ctrl

private theorem algorithm2ExpectedStageCost_eq_prefix_integral {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    (θ_fn : (Fin n_x → ℝ) → Fin t → ℝ) (ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ)
    (i₀ : Fin N) (x₀ : Fin n_x → ℝ) (s : ℕ) :
    algorithm2ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ s =
      ∫ ζ, stageCost syn.S syn.R
        (algorithm2Prefix syn θ_fn ϑ_fn x₀ s (fun k => ζ k) ∘ Sum.inl)
        (let ξ := algorithm2Prefix syn θ_fn ϑ_fn x₀ s (fun k => ζ k)
         syn.ctrl.controlInput (ζ s) (ϑ_fn (ξ ∘ Sum.inl)) (ξ ∘ Sum.inl) (ξ ∘ Sum.inr))
        ∂(sys.modeLaw i₀) := by
  rw [algorithm2ExpectedStageCost_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  dsimp only
  rw [algorithm2Control_def, algorithm2State_def, algorithm2Eta_def, algorithm2Trajectory_def]
  exact congrArg (stageCost syn.S syn.R
      (algorithm2Prefix syn θ_fn ϑ_fn x₀ s (fun k => ζ k) ∘ Sum.inl))
    (algorithm2ControlInput_prefix_eq_controlInput syn θ_fn ϑ_fn x₀ s (fun k => ζ k))

private theorem algorithm2Trajectory_step_lyapunov_le {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (h_path_contract : ∀ i j ħ υ ω, 0 < sys.P i j →
      (-((augRuleXi sys syn.ctrl i ħ υ)ᵀ * syn.calP j ω * augRuleXi sys syn.ctrl i ħ υ -
        syn.calP i υ)).PosSemidef)
    (h_term_inv : ∀ i j θ θ_next ϑ x, 0 < sys.P i j →
      IsMembershipWeight θ → IsMembershipWeight θ_next → IsMembershipWeight ϑ →
      x ∈ terminalConstraintSet syn.terminalP syn.σ i θ →
      sys.stepState i θ x (terminalControlInput syn.ctrl.K i ϑ x) ∈
        terminalConstraintSet syn.terminalP syn.σ j θ_next)
    (i₀ : Fin N) {x₀ : Fin n_x → ℝ}
    (h_init : x₀ ∈ terminalConstraintSet syn.terminalP syn.σ i₀ (θ_fn x₀) ∨
      OP5Feasible (blendedCalP syn.calP i₀ (ϑ_fn x₀)) x₀)
    (s : ℕ) (q : Fin (s + 1) → Fin N) (hq_w : sys.prefixWeight i₀ s q ≠ 0)
    (j : Fin N) (hj : 0 < sys.P (q (Fin.last s)) j) :
    let ξ_s := algorithm2Prefix syn θ_fn ϑ_fn x₀ s q
    let x_s := ξ_s ∘ Sum.inl
    let ξ_pred := blendedAugXi sys syn.ctrl (q (Fin.last s)) (θ_fn x_s) (ϑ_fn x_s) *ᵥ ξ_s
    let x_n := ξ_pred ∘ Sum.inl
    augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn x_n)
        (algorithm2Prefix syn θ_fn ϑ_fn x₀ (s + 1) (Fin.snoc (α := fun _ => Fin N) q j)) ≤
      augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn x_n) ξ_pred := by
  classical
  have : NeZero t := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos_iff_nonempty.mpr (hθ x₀).nonempty)⟩
  intro ξ_s x_s ξ_pred x_n
  let p : Fin (s + 2) → Fin N := Fin.snoc (α := fun _ => Fin N) q j
  let ξ_n := algorithm2Prefix syn θ_fn ϑ_fn x₀ (s + 1) p
  let η_n := ξ_n ∘ Sum.inr
  let η_p := ξ_pred ∘ Sum.inr
  have hx_n_eq : ξ_n ∘ Sum.inl = x_n := by
    simpa [ξ_n, ξ_pred, ξ_s, x_s, x_n, p] using
      algorithm2Prefix_next_inl syn hθ hϑ x₀ s p
  have hξ_n_aug : ξ_n = augState x_n η_n := by
    rw [← hx_n_eq]; ext (r | r) <;> rfl
  have hξ_p_aug : ξ_pred = augState x_n η_p := by ext (r | r) <;> rfl
  change augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn x_n) ξ_n ≤
    augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn x_n) ξ_pred
  rw [hξ_n_aug, augLyapunov_eq_add, hξ_p_aug, augLyapunov_eq_add]
  refine add_le_add_right ?_ _
  by_cases hx_n_mem : x_n ∈ terminalConstraintSet syn.terminalP syn.σ j (θ_fn x_n)
  · have hη_n0 : η_n = 0 := algorithm2Prefix_inr_eq_zero_of_mem syn θ_fn ϑ_fn x₀ (s + 1) p (by
      rwa [show p (Fin.last (s + 1)) = j from by simp [p], hx_n_eq])
    rw [hη_n0, quadNormSq_zero]
    exact quadNormSq_nonneg (blendedP_posDef (hϑ x_n) (syn.h_op4.2.1 j)).posSemidef η_p
  · have hw_pos : 0 < (if q 0 = i₀ then (1 : ℝ) else 0) *
        ∏ k : Fin s, sys.P (q k.castSucc) (q k.succ) :=
      lt_of_le_of_ne (sys.prefixWeight_nonneg i₀ s q) (Ne.symm hq_w)
    have hq0 : q 0 = i₀ := by by_contra hne; simp [hne] at hw_pos
    have hq_edge : ∀ k : Fin s, 0 < sys.P (q k.castSucc) (q k.succ) := fun k => by
      by_contra hle
      have h0 : sys.P (q k.castSucc) (q k.succ) = 0 :=
        le_antisymm (not_lt.mp hle) (sys.entry_nonneg (q k.castSucc) (q k.succ))
      have h_prod0 : (∏ k' : Fin s, sys.P (q k'.castSucc) (q k'.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) h0
      simp [hq0, h_prod0] at hw_pos
    have hp0 : p 0 = i₀ := (Fin.snoc_castSucc (α := fun _ => Fin N) j q 0).trans hq0
    have hp_edge : ∀ k : Fin (s + 1), 0 < sys.P (p k.castSucc) (p k.succ) := fun k =>
      Fin.lastCases (by
        have h1 : p (Fin.last s).castSucc = q (Fin.last s) :=
          Fin.snoc_castSucc (α := fun _ => Fin N) j q (Fin.last s)
        have h2 : p (Fin.last s).succ = j := by
          rw [show (Fin.last s).succ = Fin.last (s + 1) from by ext; simp]
          simp [p]
        rw [h1, h2]; exact hj)
        (fun k' => by
          have h1 : p k'.castSucc.castSucc = q k'.castSucc :=
            Fin.snoc_castSucc (α := fun _ => Fin N) j q k'.castSucc
          have h2 : p k'.castSucc.succ = q k'.succ := by
            rw [show k'.castSucc.succ = k'.succ.castSucc from rfl]
            exact Fin.snoc_castSucc (α := fun _ => Fin N) j q k'.succ
          rw [h1, h2]; exact hq_edge k') k
    let ζ_p := extendPrefix sys (s + 1) p
    have hζ_0 : ζ_p 0 = i₀ := by
      change extendPrefix sys (s + 1) p (0 : Fin (s + 2)).1 = i₀
      rw [extendPrefix_cast, hp0]
    have hζ_q : (fun k : Fin (s + 1) => ζ_p k) = q := funext fun k => by
      change extendPrefix sys (s + 1) p k.castSucc.1 = q k
      rw [extendPrefix_cast]; exact Fin.snoc_castSucc (α := fun _ => Fin N) j q k
    have hx_s_nmem : x_s ∉ terminalConstraintSet syn.terminalP syn.σ (q (Fin.last s)) (θ_fn x_s)
      := by
      intro hx_s_mem
      have hη_s0 : ξ_s ∘ Sum.inr = 0 :=
        algorithm2Prefix_inr_eq_zero_of_mem syn θ_fn ϑ_fn x₀ s q hx_s_mem
      have hξ_s_aug : ξ_s = augState x_s 0 := by
        rw [← hη_s0]; ext (r | r) <;> rfl
      have hx_n_eq' : x_n = sys.stepState (q (Fin.last s)) (θ_fn x_s) x_s
          (terminalControlInput syn.ctrl.K (q (Fin.last s)) (ϑ_fn x_s) x_s) := by
        dsimp only [x_n, ξ_pred]
        rw [hξ_s_aug, blendedAugXi_mulVec_augState sys syn.ctrl (q (Fin.last s)) (hθ x_s) (hϑ x_s),
          augState_comp_inl, syn.ctrl.controlInput_zero_eta_eq_terminalControlInput]
      exact hx_n_mem (hx_n_eq' ▸ h_term_inv (q (Fin.last s)) j (θ_fn x_s) (θ_fn x_n) (ϑ_fn x_s)
        x_s hj (hθ x_s) (hθ x_n) (hϑ x_s) hx_s_mem)
    have h_rf := algorithm2Trajectory_recursive_feasibility_and_hard_constraints syn hθ hϑ
      h_path_contract h_term_inv (extendPrefix_reach sys (s + 1) p hp_edge) (x₀ := x₀)
      (by rwa [show extendPrefix sys (s + 1) p 0 = i₀ from hζ_0]) s
    have h_state_eq : algorithm2State syn θ_fn ϑ_fn x₀ ζ_p s = x_s := by
      rw [algorithm2State_def, algorithm2Trajectory_def, hζ_q]
    have h_eta_eq : algorithm2Eta syn θ_fn ϑ_fn x₀ ζ_p s = ξ_s ∘ Sum.inr := by
      rw [algorithm2Eta_def, algorithm2Trajectory_def, hζ_q]
    have hζ_s_eq : extendPrefix sys (s + 1) p s = q (Fin.last s) := by
      change extendPrefix sys (s + 1) p (Fin.last s).castSucc.1 = q (Fin.last s)
      rw [extendPrefix_cast]; exact Fin.snoc_castSucc (α := fun _ => Fin N) j q (Fin.last s)
    rw [h_state_eq, h_eta_eq, hζ_s_eq] at h_rf
    have hη_s_feas := (h_rf.2.1 hx_s_nmem).1
    have hξ_s_ell : ξ_s ∈ augmentedEllipsoid syn.calP (q (Fin.last s)) (ϑ_fn x_s) := by
      rw [show ξ_s = augState x_s (ξ_s ∘ Sum.inr) from by ext (r | r) <;> rfl]
      exact (op5_lmi_iff_mem_augmentedEllipsoid
        (syn.blendedCalP_posDef (q (Fin.last s)) (hϑ x_s)) _).mp hη_s_feas
    have hη_p_feas : η_p ∈ op5FeasibleSet (blendedCalP syn.calP j (ϑ_fn x_n)) x_n := by
      rw [mem_op5FeasibleSet_iff_augQuadNormSq_le (syn.blendedCalP_posDef j (hϑ x_n)),
        ← hξ_p_aug]
      exact blendedCalP_contract_of_path_contract syn h_path_contract hj (hθ x_s) (hϑ x_s)
        (hϑ x_n) hξ_s_ell
    have hη_n_eq : η_n = selectOP5Eta (blendedCalP syn.calP j (ϑ_fn x_n))
        (∑ υ : Fin v, ϑ_fn x_n υ • syn.Psi_eta j υ) x_n := by
      have hp_last : p (Fin.last (s + 1)) = j := by simp [p]
      have h_raw := algorithm2Prefix_inr_eq_of_not_mem syn θ_fn ϑ_fn x₀ (s + 1) p (by
        rwa [hp_last, show algorithm2Prefix syn θ_fn ϑ_fn x₀ (s + 1) p ∘ Sum.inl =
          x_n from hx_n_eq])
      dsimp only [η_n, ξ_n]
      rwa [hp_last, show algorithm2Prefix syn θ_fn ϑ_fn x₀ (s + 1) p ∘ Sum.inl = x_n from hx_n_eq]
        at h_raw
    rw [hη_n_eq]
    exact selectOP5Eta_quadNormSq_le_of_posDef (syn.blendedCalP_posDef j (hϑ x_n))
      (blendedP_posDef (hϑ x_n) (syn.h_op4.2.1 j)) x_n hη_p_feas

/-- Stochastic Lyapunov decrease (`SatisfiesLyapunovDecrease`) for the closed-loop Algorithm 2
trajectory under `h_path_contract`, `h_term_inv`, and initial feasibility at `(i₀, x₀)`. -/
theorem algorithm2Trajectory_satisfiesLyapunovDecrease {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (h_path_contract : ∀ i j ħ υ ω, 0 < sys.P i j →
      (-((augRuleXi sys syn.ctrl i ħ υ)ᵀ * syn.calP j ω * augRuleXi sys syn.ctrl i ħ υ -
        syn.calP i υ)).PosSemidef)
    (h_term_inv : ∀ i j θ θ_next ϑ x, 0 < sys.P i j →
      IsMembershipWeight θ → IsMembershipWeight θ_next → IsMembershipWeight ϑ →
      x ∈ terminalConstraintSet syn.terminalP syn.σ i θ →
      sys.stepState i θ x (terminalControlInput syn.ctrl.K i ϑ x) ∈
        terminalConstraintSet syn.terminalP syn.σ j θ_next)
    (i₀ : Fin N) {x₀ : Fin n_x → ℝ}
    (h_init : x₀ ∈ terminalConstraintSet syn.terminalP syn.σ i₀ (θ_fn x₀) ∨
      OP5Feasible (blendedCalP syn.calP i₀ (ϑ_fn x₀)) x₀) :
    SatisfiesLyapunovDecrease
      (algorithm2ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀)
      (algorithm2ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀) := by
  classical
  have : NeZero t := ⟨Nat.pos_iff_ne_zero.mp (Fin.pos_iff_nonempty.mpr (hθ x₀).nonempty)⟩
  intro s
  let ξ_pref := algorithm2Prefix syn θ_fn ϑ_fn x₀
  let u_pref : ∀ m : ℕ, (Fin (m + 1) → Fin N) → (Fin n_u → ℝ) := fun m q =>
    let ξ := ξ_pref m q
    syn.ctrl.controlInput (q (Fin.last m)) (ϑ_fn (ξ ∘ Sum.inl)) (ξ ∘ Sum.inl) (ξ ∘ Sum.inr)
  let ξ_pred : (Fin (s + 1) → Fin N) → AugVec n_x := fun q =>
    blendedAugXi sys syn.ctrl (q (Fin.last s))
      (θ_fn (ξ_pref s q ∘ Sum.inl)) (ϑ_fn (ξ_pref s q ∘ Sum.inl)) *ᵥ ξ_pref s q
  let H : (Fin (s + 1) → Fin N) → Fin N → ℝ := fun q j =>
    augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn (ξ_pred q ∘ Sum.inl))
      (ξ_pref (s + 1) (Fin.snoc (α := fun _ => Fin N) q j))
  have hV_next : algorithm2ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ (s + 1) =
      ∑ q : Fin (s + 1) → Fin N,
        sys.prefixWeight i₀ s q * ∑ j : Fin N, sys.P (q (Fin.last s)) j * H q j := by
    rw [algorithm2ExpectedLyapunov_def]
    have h_eq :
        (∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ (s + 1))
          (ϑ_fn (algorithm2State syn θ_fn ϑ_fn x₀ ζ (s + 1)))
          (algorithm2Trajectory syn θ_fn ϑ_fn x₀ ζ (s + 1)) ∂(sys.modeLaw i₀)) =
          ∫ ζ, H (fun k : Fin (s + 1) => ζ k) (ζ (s + 1)) ∂(sys.modeLaw i₀) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
      let q : Fin (s + 1) → Fin N := fun k => ζ k
      have hp_eq : Fin.snoc (α := fun _ => Fin N) q (ζ (s + 1)) =
          (fun k : Fin (s + 2) => ζ k) := by
        ext ⟨k, hk⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl <;> simp [Fin.snoc, hk, q]
      have h_inl := algorithm2Prefix_next_inl syn hθ hϑ x₀ s (fun k : Fin (s + 2) => ζ k)
      have hq_eq : (fun k : Fin (s + 1) => (fun k' : Fin (s + 2) => ζ k') k.castSucc) = q := rfl
      rw [hq_eq] at h_inl
      dsimp only [H]
      rw [hp_eq, algorithm2State_def, algorithm2Trajectory_def, h_inl]
    rw [h_eq, sys.integral_modeLaw_step i₀ s H]
    simpa [Fin.val_last] using sys.integral_modeLaw_prefix i₀ s
      (fun q => ∑ j : Fin N, sys.P (q (Fin.last s)) j * H q j)
  have hV_curr : algorithm2ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ s =
      ∑ q : Fin (s + 1) → Fin N, sys.prefixWeight i₀ s q *
        augLyapunov syn.Psi_xx syn.Psi_eta (q (Fin.last s))
          (ϑ_fn (ξ_pref s q ∘ Sum.inl)) (ξ_pref s q) := by
    rw [algorithm2ExpectedLyapunov_def]
    simpa [algorithm2State_def, algorithm2Trajectory_def, Fin.val_last] using
      sys.integral_modeLaw_prefix i₀ s (fun q =>
        augLyapunov syn.Psi_xx syn.Psi_eta (q (Fin.last s))
          (ϑ_fn (ξ_pref s q ∘ Sum.inl)) (ξ_pref s q))
  have h_cost : algorithm2ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ s =
      ∑ q : Fin (s + 1) → Fin N, sys.prefixWeight i₀ s q *
        stageCost syn.S syn.R (ξ_pref s q ∘ Sum.inl) (u_pref s q) := by
    rw [algorithm2ExpectedStageCost_eq_prefix_integral]
    have h_pref := sys.integral_modeLaw_prefix i₀ s (fun q =>
      stageCost syn.S syn.R (ξ_pref s q ∘ Sum.inl) (u_pref s q))
    dsimp only [u_pref] at h_pref
    simpa [Fin.val_last] using h_pref
  rw [hV_next, hV_curr, h_cost, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← mul_sub, ← mul_neg]
  by_cases hq_w : sys.prefixWeight i₀ s q = 0
  · rw [hq_w, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (sys.prefixWeight_nonneg i₀ s q)
    let x_c := ξ_pref s q ∘ Sum.inl
    let η_c := ξ_pref s q ∘ Sum.inr
    let ξ_p := ξ_pred q
    let x_n := ξ_p ∘ Sum.inl
    have h_aug_c : ξ_pref s q = augState x_c η_c := by ext (r | r) <;> rfl
    have h_H_le : ∀ j : Fin N,
        sys.P (q (Fin.last s)) j * H q j ≤
          sys.P (q (Fin.last s)) j * augLyapunov syn.Psi_xx syn.Psi_eta j (ϑ_fn x_n) ξ_p := by
      intro j
      by_cases hj : sys.P (q (Fin.last s)) j = 0
      · rw [hj, zero_mul, zero_mul]
      · have hj_pos : 0 < sys.P (q (Fin.last s)) j :=
          lt_of_le_of_ne (sys.entry_nonneg (q (Fin.last s)) j) (Ne.symm hj)
        exact mul_le_mul_of_nonneg_left
          (algorithm2Trajectory_step_lyapunov_le syn hθ hϑ h_path_contract h_term_inv i₀ h_init s
            q hq_w j hj_pos) (sys.entry_nonneg (q (Fin.last s)) j)
    have h_l5 := lemma5_augmented_lyapunov_decrease syn.h_op4.1 syn.h_op4.2.1
      syn.h_op2.hR.posSemidef syn.h_op4.2.2 (q (Fin.last s)) (hθ x_c) (hϑ x_c) (hϑ x_n) x_c η_c
    rw [show blendedAugXi sys syn.ctrl (q (Fin.last s)) (θ_fn x_c) (ϑ_fn x_c) *ᵥ augState x_c η_c =
        ξ_p from by dsimp [ξ_p, ξ_pred]; rw [← h_aug_c],
      ← h_aug_c,
      show syn.ctrl.controlInput (q (Fin.last s)) (ϑ_fn x_c) x_c η_c = u_pref s q from rfl]
      at h_l5
    exact (sub_le_sub_right (Finset.sum_le_sum fun j _ => h_H_le j) _).trans h_l5

/-- **Theorem 1 for Algorithm 2**: Under `h_path_contract`, terminal-set invariance `h_term_inv`,
and initial feasibility `h_init`, the closed-loop Algorithm 2 trajectory satisfies
`SatisfiesLyapunovDecrease`, infinite-horizon expected stage-cost summability and upper bound,
`IsMeanSquareStable` on the feasible initial region, Tonelli pathwise $\ell^2$ integrability,
$\mathbb{E}\{\|x_s\|^2\} \to 0$, finite-time steering into $\Sigma_{x,\zeta_s}$, and pathwise
recursive **OP5**/terminal feasibility and hard input/state constraint satisfaction along every
reachable path starting at `i₀`. -/
theorem algorithm2Trajectory_feasibility_and_stability {N t v n_x n_u : ℕ}
    {sys : FMJS N t n_x n_u} (syn : DPOMPCSynthesis sys v)
    {θ_fn : (Fin n_x → ℝ) → Fin t → ℝ} {ϑ_fn : (Fin n_x → ℝ) → Fin v → ℝ}
    (hθ : ∀ x, IsMembershipWeight (θ_fn x)) (hϑ : ∀ x, IsMembershipWeight (ϑ_fn x))
    (h_path_contract : ∀ i j ħ υ ω, 0 < sys.P i j →
      (-((augRuleXi sys syn.ctrl i ħ υ)ᵀ * syn.calP j ω * augRuleXi sys syn.ctrl i ħ υ -
        syn.calP i υ)).PosSemidef)
    (h_term_inv : ∀ i j θ θ_next ϑ x, 0 < sys.P i j →
      IsMembershipWeight θ → IsMembershipWeight θ_next → IsMembershipWeight ϑ →
      x ∈ terminalConstraintSet syn.terminalP syn.σ i θ →
      sys.stepState i θ x (terminalControlInput syn.ctrl.K i ϑ x) ∈
        terminalConstraintSet syn.terminalP syn.σ j θ_next)
    (i₀ : Fin N) {x₀ : Fin n_x → ℝ}
    (h_init : x₀ ∈ terminalConstraintSet syn.terminalP syn.σ i₀ (θ_fn x₀) ∨
      OP5Feasible (blendedCalP syn.calP i₀ (ϑ_fn x₀)) x₀) :
    let x_fam := algorithm2State syn θ_fn ϑ_fn
    let Sigma_init : Fin N → Set (Fin n_x → ℝ) := fun i =>
      {x | x ∈ terminalConstraintSet syn.terminalP syn.σ i (θ_fn x) ∨
        OP5Feasible (blendedCalP syn.calP i (ϑ_fn x)) x}
    let x_traj := x_fam x₀
    let expTermLyap : ℕ → ℝ := fun s =>
      ∫ ζ, terminalLyapunov syn.terminalP (ζ s) (θ_fn (x_traj ζ s)) (x_traj ζ s)
        ∂(sys.modeLaw i₀)
    SatisfiesLyapunovDecrease
      (algorithm2ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀)
      (algorithm2ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀) ∧
    Summable (algorithm2ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀) ∧
    ∑' s : ℕ, algorithm2ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ s ≤
      algorithm2ExpectedLyapunov syn θ_fn ϑ_fn i₀ x₀ 0 ∧
    IsMeanSquareStable sys Sigma_init x_fam ∧
    (∫⁻ ζ, ∑' s : ℕ, ENNReal.ofReal (x_traj ζ s ⬝ᵥ x_traj ζ s) ∂(sys.modeLaw i₀) < ⊤) ∧
    Filter.Tendsto (expectedStateNormSq sys x_fam x₀ i₀) Filter.atTop (nhds 0) ∧
    (Filter.Tendsto expTermLyap Filter.atTop (nhds 0) ∧
      (∃ s₀ : ℕ, ∀ s ≥ s₀, expTermLyap s ≤ syn.σ) ∧
      Filter.Tendsto (fun s => (sys.modeLaw i₀).real {ζ | x_traj ζ s ∉
        terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))})
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun s => (sys.modeLaw i₀).real {ζ | x_traj ζ s ∈
        terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn (x_traj ζ s))})
        Filter.atTop (nhds 1)) ∧
    (∀ (ζ : ℕ → Fin N), ζ 0 = i₀ → (∀ s : ℕ, 0 < sys.P (ζ s) (ζ (s + 1))) →
      ∀ s : ℕ,
        let x_s := x_traj ζ s
        let η_s := algorithm2Eta syn θ_fn ϑ_fn x₀ ζ s
        let u_s := algorithm2Control syn θ_fn ϑ_fn x₀ ζ s
        let calP_s := blendedCalP syn.calP (ζ s) (ϑ_fn x_s)
        let Psi_eta_s := ∑ υ : Fin v, ϑ_fn x_s υ • syn.Psi_eta (ζ s) υ
        (x_s ∈ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn x_s) ∨
          OP5Feasible calP_s x_s) ∧
        (x_s ∉ terminalConstraintSet syn.terminalP syn.σ (ζ s) (θ_fn x_s) →
          η_s ∈ op5FeasibleSet calP_s x_s ∧
          IsMinOn (fun η => quadNormSq Psi_eta_s η) (op5FeasibleSet calP_s x_s) η_s) ∧
        satisfiesInputConstraint syn.u_max u_s ∧
        satisfiesStateConstraint syn.Φ syn.x_max x_s) := by
  intro x_fam Sigma_init x_traj expTermLyap
  have h_dec : ∀ i, ∀ x ∈ Sigma_init i, SatisfiesLyapunovDecrease
      (fun s => ∫ ζ, augLyapunov syn.Psi_xx syn.Psi_eta (ζ s)
        (ϑ_fn (algorithm2Prefix syn θ_fn ϑ_fn x s (fun k => ζ k) ∘ Sum.inl))
        (algorithm2Prefix syn θ_fn ϑ_fn x s (fun k => ζ k)) ∂(sys.modeLaw i))
      (fun s => ∫ ζ, stageCost syn.S syn.R
        (algorithm2Prefix syn θ_fn ϑ_fn x s (fun k => ζ k) ∘ Sum.inl)
        (let ξ := algorithm2Prefix syn θ_fn ϑ_fn x s (fun k => ζ k)
         syn.ctrl.controlInput (ζ s) (ϑ_fn (ξ ∘ Sum.inl)) (ξ ∘ Sum.inl) (ξ ∘ Sum.inr))
        ∂(sys.modeLaw i)) := fun i x hx => by
    have h_raw := algorithm2Trajectory_satisfiesLyapunovDecrease syn hθ hϑ h_path_contract
      h_term_inv i hx
    rwa [show algorithm2ExpectedStageCost syn θ_fn ϑ_fn i x =
        fun s => ∫ ζ, stageCost syn.S syn.R
          (algorithm2Prefix syn θ_fn ϑ_fn x s (fun k => ζ k) ∘ Sum.inl)
          (let ξ := algorithm2Prefix syn θ_fn ϑ_fn x s (fun k => ζ k)
           syn.ctrl.controlInput (ζ s) (ϑ_fn (ξ ∘ Sum.inl)) (ξ ∘ Sum.inl) (ξ ∘ Sum.inr))
          ∂(sys.modeLaw i) from
      funext (algorithm2ExpectedStageCost_eq_prefix_integral syn θ_fn ϑ_fn i x)] at h_raw
  have h_core := mss_and_cost_of_lyapunovDecrease_on syn hϑ Sigma_init
    (algorithm2Prefix syn θ_fn ϑ_fn)
    (fun x s q => let ξ := algorithm2Prefix syn θ_fn ϑ_fn x s q
      syn.ctrl.controlInput (q (Fin.last s)) (ϑ_fn (ξ ∘ Sum.inl)) (ξ ∘ Sum.inl) (ξ ∘ Sum.inr))
    h_dec i₀ h_init
  have h_cost_eq : algorithm2ExpectedStageCost syn θ_fn ϑ_fn i₀ x₀ =
      fun s => ∫ ζ, stageCost syn.S syn.R
        (algorithm2Prefix syn θ_fn ϑ_fn x₀ s (fun k => ζ k) ∘ Sum.inl)
        (let ξ := algorithm2Prefix syn θ_fn ϑ_fn x₀ s (fun k => ζ k)
         syn.ctrl.controlInput (ζ s) (ϑ_fn (ξ ∘ Sum.inl)) (ξ ∘ Sum.inl) (ξ ∘ Sum.inr))
        ∂(sys.modeLaw i₀) :=
    funext (algorithm2ExpectedStageCost_eq_prefix_integral syn θ_fn ϑ_fn i₀ x₀)
  refine ⟨algorithm2Trajectory_satisfiesLyapunovDecrease syn hθ hϑ h_path_contract h_term_inv i₀
      h_init,
    h_cost_eq ▸ h_core.1, h_cost_eq ▸ h_core.2.1, h_core.2.2.1, h_core.2.2.2.1, h_core.2.2.2.2,
    terminalSteering_of_tendsto_expectedStateNormSq syn hθ
      (fun s q => algorithm2Prefix syn θ_fn ϑ_fn x₀ s q ∘ Sum.inl) i₀ h_core.2.2.2.2,
    fun ζ hζ0 h_reach s =>
      algorithm2Trajectory_recursive_feasibility_and_hard_constraints syn hθ hϑ h_path_contract
        h_term_inv h_reach (by rwa [hζ0]) s⟩

end Papers.arxiv_2408_14759

