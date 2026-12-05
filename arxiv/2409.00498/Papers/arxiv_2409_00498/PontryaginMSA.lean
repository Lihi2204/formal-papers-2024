module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian,
"An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers",
arXiv:2409.00498 (v1), https://arxiv.org/abs/2409.00498.
Original paper copyright (c) 2024 Wanyu Bian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/


public import Papers.arxiv_2409_00498.AdjointSensitivity

/-!
# Pontryagin's Maximum Principle and Continuous-Time Method of Successive Approximations

This module formalizes Sections 3 and 4.1–4.3 of Wanyu Bian, *An Optimal Control Approach for
Inverse Problems with Deep Learnable Regularizers* (`arXiv:2409.00498v1`), establishing
Pontryagin's first-order necessary optimality conditions for constant-parameter Bolza control
problems and the continuous-time Method of Successive Approximations (MSA) with reverse augmented
state and backward control flow. All results are proved under standard Lean axioms.

## Main declarations

* **Pontryagin's Maximum Principle (Section 3)**:
  `pontryagin_maximum_principle`, `pontryagin_maximum_principle_univ`,
  `pontryagin_integral_max_of_pointwise_max`, `erratum_pmp_pointwise_max_counterexample`.
* **Continuous-time MSA, reverse augmented state, and backward control flow (Sections 4.1–4.3)**:
  `gradientAscentMSAStep`, `gradientAscentMSAStep_eq_adjoint_directional`,
  `backwardParamTraj`, `backwardParamTraj_terminal`, `hasDerivWithinAt_backwardParamTraj`,
  `backwardParamTraj_zero`, `backwardParamTrajRev`,
  `backwardParamTrajRev_zero_eq_gradientAscentMSAStep`, `augmentedReverseTraj`,
  `augmentedReverseTraj_eq_pair`, `tripleReverseTraj_eq`, `backwardControlFlowTraj`,
  `backwardControlFlowMSAStep`, `backwardControlFlowTraj_terminal`,
  `hasDerivWithinAt_backwardControlFlowTraj`, `backwardControlFlowTraj_zero_snd_eq_integral`,
  `erratum_backward_control_flow_state_mismatch`.

## Source correspondence

Corresponds to `ref.tex` (`arXiv:2409.00498v1`):
* Section 3, `\label{theorem:pmp,eq:ode-p}` (lines 169–184): `pontryagin_maximum_principle`,
  `pontryagin_maximum_principle_univ`, `pontryagin_integral_max_of_pointwise_max`,
  `erratum_pmp_pointwise_max_counterexample`.
* Section 4.1, `\label{alg:msa}` and `\label{eq:gradient_ascend}` (lines 187–210):
  `gradientAscentMSAStep`, `gradientAscentMSAStep_eq_adjoint_directional`.
* Section 4.2,
  and `\label{eq:augmented_reverse_state_three}` (lines 212–255): `backwardParamTraj`,
  `backwardParamTraj_zero`, `backwardParamTrajRev`,
  `backwardParamTrajRev_zero_eq_gradientAscentMSAStep`, `augmentedReverseTraj`,
  `augmentedReverseTraj_eq_pair`, `tripleReverseTraj_eq`.
* Section 4.3, `\label{alg:msa_backward_state}` (lines 256–271): `backwardControlFlowTraj`,
  `backwardControlFlowMSAStep`, `backwardControlFlowTraj_zero_snd_eq_integral`,
  `erratum_backward_control_flow_state_mismatch`.

## Formalization Notes

* Section 3, `\label{theorem:pmp,eq:ode-p}` (line 180): the informal statement writes the
  pointwise maximization condition $H(\mathbf{x}^*(t); \mathbf{p}^*(t); \theta^*) = \max_{\theta}
  H(\mathbf{x}^*(t); \mathbf{p}^*(t); \theta)$ at every $t \in [0, T]$. Because $\theta \in \Theta$
  in problem `(P)` is a time-independent parameter rather than a time-varying control, a global
  minimizer $\theta^*$ satisfies the integral variational inequality
  $\langle \int_0^T \nabla_\theta H(\mathbf{x}^*(t); \mathbf{p}^*(t); \theta^*)\,dt, \theta -
  \theta^* \rangle \le 0$ (`pontryagin_maximum_principle`), which need not imply pointwise
  maximization at every instant (`erratum_pmp_pointwise_max_counterexample`).
* Section 4.2, `\label{eq:ode_backward}` (lines 217 and 232): integrating $d\overline{\theta}^k/dt =
  \eta_k \nabla_\theta H$ backward from $T$ to $0$ yields $\overline{\theta}^k(0) = \theta^{k-1} +
  \eta_k \int_T^0 \nabla_\theta H\,dt = \theta^{k-1} - \eta_k \int_0^T \nabla_\theta H\,dt$
  (`backwardParamTraj_zero`), whereas matching `\label{eq:gradient_ascend}` (line 206) and
  Algorithm 3 (line 290) uses $-\eta_k \nabla_\theta H$ (`backwardParamTrajRev`).
-/

public section

namespace Papers.arxiv_2409_00498

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff NNReal

section PontryaginMaximumPrinciple

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- **Pontryagin's Maximum Principle (First-Order Necessary Optimality Conditions)**:
if `θ_star ∈ Θ` minimizes `J(θ) = Φ(x_θ(T)) + ∫ t in 0..T, r(x_θ(t), θ)` over a convex admissible
parameter set `Θ : Set P` (`0 ≤ T`), then for `x_star = controlStateTraj f hLip x₀ θ_star` and
`p_star = adjointTraj Φ f r T x_star θ_star`:
1. `(ODE)`: `x_star(0) = x₀` and `x_star'(t) = ∇_p H(x_star(t); p_star(t); θ_star)` for all `t : ℝ`;
2. `(ADJ)`: `p_star(T) = -∇Φ(x_star(T))` and `p_star'(t) = -∇_x H(x_star(t); p_star(t); θ_star)`
   on `[0, T]`;
3. Integral variational optimality condition: for every `θ ∈ Θ`,
   `⟪∫ t in 0..T, ∇_θ H(x_star(t); p_star(t); θ_star), θ - θ_star⟫_ℝ ≤ 0`. -/
theorem pontryagin_maximum_principle {Φ : X → ℝ} {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hLip : ∀ θ : P, ∃ L : ℝ, ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) {Θ : Set P} (hΘ : Convex ℝ Θ) {θ_star : P} (hθ_mem : θ_star ∈ Θ)
    (hmin : IsMinOn
      (fun θ : P ↦ paramControlCost Φ r T (controlStateTraj f hLip x₀ θ) θ) Θ θ_star) :
    let x_star : ℝ → X := controlStateTraj f hLip x₀ θ_star
    let p_star : ℝ → X := adjointTraj Φ f r T x_star θ_star
    (x_star 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt x_star
        (gradient (fun q ↦ controlHamiltonian f r (x_star t) q θ_star) (p_star t)) t) ∧
    (p_star T = -gradient Φ (x_star T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt p_star
        (-gradient (fun y ↦ controlHamiltonian f r y (p_star t) θ_star) (x_star t)) (Icc 0 T) t) ∧
    ∀ θ ∈ Θ,
      inner ℝ (∫ t in (0 : ℝ)..T,
        gradient (fun ξ ↦ controlHamiltonian f r (x_star t) (p_star t) ξ) θ_star)
        (θ - θ_star) ≤ 0 := by
  intro x_star p_star
  refine ⟨⟨controlStateTraj_zero f hLip x₀ θ_star, fun t ↦ ?_⟩,
    ⟨adjointTraj_terminal Φ f r hT θ_star hf hr
      (continuous_controlStateTraj f hLip x₀ θ_star).continuousOn,
     fun t ht ↦ hasDerivWithinAt_adjointTraj Φ hT θ_star hf hr
      (continuous_controlStateTraj f hLip x₀ θ_star).continuousOn ht⟩,
    fun θ hθ ↦ ?_⟩
  · rw [gradient_controlHamiltonian_costate]
    exact hasDerivAt_controlStateTraj f hLip x₀ θ_star t
  · let u : P := θ - θ_star
    have hd := hasDerivAt_paramControlCost_ray hT hΦ hf hr hLip x₀ θ_star u
    -- Restrict directly to `Ioo 0 1 ∈ 𝓝[>] 0`:
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
        0 ≤ (s - 0)⁻¹ • (paramControlCost Φ r T (controlStateTraj f hLip x₀ (θ_star + s • u))
          (θ_star + s • u) - paramControlCost Φ r T x_star θ_star) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      have hseg : θ_star + s • u ∈ Θ := by
        have hc := hΘ hθ_mem hθ (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
        have heq : (1 - s) • θ_star + s • θ = θ_star + s • u := by
          dsimp only [u]; rw [sub_smul, one_smul, smul_sub]; abel
        rwa [heq] at hc
      have hle : paramControlCost Φ r T x_star θ_star ≤
          paramControlCost Φ r T (controlStateTraj f hLip x₀ (θ_star + s • u))
            (θ_star + s • u) := hmin hseg
      rw [sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hs.1.le) (sub_nonneg.mpr hle)
    have hlim : Tendsto
        (fun s : ℝ ↦ (s - 0)⁻¹ •
          (paramControlCost Φ r T (controlStateTraj f hLip x₀ (θ_star + s • u))
            (θ_star + s • u) - paramControlCost Φ r T x_star θ_star))
        (𝓝[>] 0)
        (𝓝 (-inner ℝ (∫ t in (0 : ℝ)..T,
          gradient (fun ξ ↦ controlHamiltonian f r (x_star t) (p_star t) ξ) θ_star) u)) := by
      have hd_within := hd.hasDerivWithinAt (s := Ioi (0 : ℝ))
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (lt_irrefl (0 : ℝ))]
        at hd_within
      dsimp only [x_star, p_star]
      refine hd_within.congr fun s ↦ ?_
      rw [slope_def_field, div_eq_inv_mul, zero_smul, add_zero, smul_eq_mul]
    have hlim_nonneg : 0 ≤ -inner ℝ (∫ t in (0 : ℝ)..T,
        gradient (fun ξ ↦ controlHamiltonian f r (x_star t) (p_star t) ξ) θ_star) u :=
      ge_of_tendsto hlim hev
    linarith

/-- **Unconstrained Pontryagin Stationarity Condition (`Θ = Set.univ`)**: at any unconstrained
global minimizer `θ_star : P` of Problem `(P)`, the integral Hamiltonian parameter gradient
vanishes: `∫ t in 0..T, ∇_θ H(x_star(t); p_star(t); θ_star) = 0`. -/
theorem pontryagin_maximum_principle_univ {Φ : X → ℝ} {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hLip : ∀ θ : P, ∃ L : ℝ, ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) {θ_star : P}
    (hmin : IsMinOn
      (fun θ : P ↦ paramControlCost Φ r T (controlStateTraj f hLip x₀ θ) θ) univ θ_star) :
    let x_star : ℝ → X := controlStateTraj f hLip x₀ θ_star
    let p_star : ℝ → X := adjointTraj Φ f r T x_star θ_star
    ∫ t in (0 : ℝ)..T,
      gradient (fun ξ ↦ controlHamiltonian f r (x_star t) (p_star t) ξ) θ_star = 0 := by
  intro x_star p_star
  obtain ⟨_, _, hvar⟩ :=
    pontryagin_maximum_principle hT hΦ hf hr hLip x₀ convex_univ (mem_univ θ_star) hmin
  let G : P := ∫ t in (0 : ℝ)..T,
    gradient (fun ξ ↦ controlHamiltonian f r (x_star t) (p_star t) ξ) θ_star
  have hG : inner ℝ G G ≤ 0 := by
    have h1 := hvar (θ_star + G) (mem_univ _)
    dsimp only [G, x_star, p_star] at h1 ⊢
    rwa [add_sub_cancel_left] at h1
  rw [real_inner_self_nonpos] at hG
  exact hG

omit [CompleteSpace X] [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] in
/-- Whenever the pointwise Hamiltonian maximization condition `(MAX)` holds on `[0, T]`,
`θ_star` maximizes the time-integrated Hamiltonian `θ ↦ ∫ t in 0..T, H(x_star(t); p_star(t); θ)`
over `Θ` (connecting `(MAX)` in Section 3 to Line 5 of Algorithm 1). -/
theorem pontryagin_integral_max_of_pointwise_max {f : X × P → X} {r : X × P → ℝ}
    {x_star p_star : ℝ → X} {Θ : Set P} {θ_star : P} {T : ℝ} (hT : 0 ≤ T)
    (hint : ∀ θ ∈ Θ, IntervalIntegrable
      (fun t ↦ controlHamiltonian f r (x_star t) (p_star t) θ) volume 0 T)
    (hint_star : IntervalIntegrable
      (fun t ↦ controlHamiltonian f r (x_star t) (p_star t) θ_star) volume 0 T)
    (hmax : ∀ t ∈ Icc 0 T, ∀ θ ∈ Θ,
      controlHamiltonian f r (x_star t) (p_star t) θ ≤
        controlHamiltonian f r (x_star t) (p_star t) θ_star) :
    ∀ θ ∈ Θ,
      ∫ t in (0 : ℝ)..T, controlHamiltonian f r (x_star t) (p_star t) θ ≤
        ∫ t in (0 : ℝ)..T, controlHamiltonian f r (x_star t) (p_star t) θ_star :=
  fun θ hθ ↦ intervalIntegral.integral_mono_on hT (hint θ hθ) hint_star
    (fun t ht ↦ hmax t ht θ hθ)

/-- Concrete witness on `EuclideanSpace ℝ (Fin 1)` with `T = 2` showing that at the unique global
minimizer `θ_star = 0` of a smooth quadratic constant-parameter Bolza control problem `(P)` where
`(ODE)`, `(ADJ)`, and `∫ t in 0..2, ∇_θ H(x*(t); p*(t); θ*) = 0` all hold, the pointwise
Hamiltonian maximum condition `H(x*(t); p*(t); θ*) = max_θ H(x*(t); p*(t); θ)` fails at `t = 0`. -/
theorem erratum_pmp_pointwise_max_counterexample :
    ∃ (Φ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (r : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1))
      (hLip : ∀ θ : EuclideanSpace ℝ (Fin 1), ∃ L : ℝ,
        ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1), ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖),
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ r ∧
      (∀ θ : EuclideanSpace ℝ (Fin 1),
        paramControlCost Φ r 2 (controlStateTraj f hLip x₀ 0) 0 ≤
          paramControlCost Φ r 2 (controlStateTraj f hLip x₀ θ) θ) ∧
      ∃ θ₁ : EuclideanSpace ℝ (Fin 1),
        let x_star := controlStateTraj f hLip x₀ 0
        let p_star := adjointTraj Φ f r 2 x_star 0
        controlHamiltonian f r (x_star 0) (p_star 0) 0 <
          controlHamiltonian f r (x_star 0) (p_star 0) θ₁ := by
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [PiLp.norm_single]
    simp
  have he₀_inner : inner ℝ e₀ e₀ = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let Φ : E → ℝ := fun y ↦ inner ℝ e₀ y
  let f : E × E → E := fun q ↦ q.2
  let r : E × E → ℝ := fun q ↦ (1 / 2 : ℝ) * ‖q.2‖ ^ 2 - inner ℝ e₀ q.1
  let x₀ : E := 0
  have hLip : ∀ θ : E, ∃ L : ℝ, ∀ x₁ x₂ : E, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖ :=
    fun _ ↦ ⟨0, fun x₁ x₂ ↦ by simp [f]⟩
  have hΦ_smooth : ContDiff ℝ ∞ Φ := (toDual ℝ E e₀).contDiff
  have hf_smooth : ContDiff ℝ ∞ f := contDiff_snd
  have hr_smooth : ContDiff ℝ ∞ r := by
    have hinner : ContDiff ℝ ∞ (fun q : E × E ↦ inner ℝ q.2 q.2) :=
      (innerSL ℝ).isBoundedBilinearMap.contDiff.comp (contDiff_snd.prodMk contDiff_snd)
    have hlin : ContDiff ℝ ∞ (fun q : E × E ↦ inner ℝ e₀ q.1) :=
      (toDual ℝ E e₀).contDiff.comp contDiff_fst
    simpa [r, real_inner_self_eq_norm_sq] using (contDiff_const.mul hinner).sub hlin
  have hx_eq : ∀ θ : E, ∀ t : ℝ, controlStateTraj f hLip x₀ θ t = t • θ := by
    intro θ t
    have hsol : (fun s : ℝ ↦ s • θ) = controlStateTraj f hLip x₀ θ := by
      refine eq_controlStateTraj hLip (by simp [x₀]) fun s ↦ ?_
      simpa [f] using (hasDerivAt_id s).smul_const θ
    exact congrFun hsol.symm t
  have hmin : ∀ θ : E,
      paramControlCost Φ r 2 (controlStateTraj f hLip x₀ 0) 0 ≤
        paramControlCost Φ r 2 (controlStateTraj f hLip x₀ θ) θ := by
    intro θ
    have hint_t : ∫ t in (0 : ℝ)..2, t * inner ℝ e₀ θ = 2 * inner ℝ e₀ θ := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
    have hint_c : ∫ _ in (0 : ℝ)..2, ((1 / 2 : ℝ) * ‖θ‖ ^ 2) = ‖θ‖ ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t * inner ℝ e₀ θ) volume 0 2 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 2
    have hint_sub :
        ∫ t in (0 : ℝ)..2, ((1 / 2 : ℝ) * ‖θ‖ ^ 2 - t * inner ℝ e₀ θ) =
          ‖θ‖ ^ 2 - 2 * inner ℝ e₀ θ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint2, hint_c, hint_t]
    simp only [paramControlCost_apply, hx_eq, smul_zero, Φ, r, inner_zero_right,
      sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      intervalIntegral.integral_const, smul_eq_mul, add_zero, inner_smul_right]
    rw [hint_sub]
    have hsq : 0 ≤ ‖θ‖ ^ 2 := sq_nonneg _
    linarith
  refine ⟨Φ, f, r, x₀, hLip, hΦ_smooth, hf_smooth, hr_smooth, hmin, e₀, ?_⟩
  dsimp only
  have hΦ_grad : gradient Φ (controlStateTraj f hLip x₀ 0 2) = e₀ := by
    have hd : HasFDerivAt Φ (toDual ℝ E e₀) (controlStateTraj f hLip x₀ 0 2) :=
      (toDual ℝ E e₀).hasFDerivAt
    rw [(hasFDerivAt_iff_hasGradientAt.mp hd).gradient, LinearIsometryEquiv.symm_apply_apply]
  have hp0 : adjointTraj Φ f r 2 (controlStateTraj f hLip x₀ 0) 0 0 = e₀ := by
    have hp_lin : EqOn (fun t : ℝ ↦ (1 - t) • e₀)
        (adjointTraj Φ f r 2 (controlStateTraj f hLip x₀ 0) 0) (Icc 0 2) := by
      refine eq_adjointTraj (by norm_num) (hf_smooth.of_le (by decide))
        (hr_smooth.of_le (by decide))
        (continuous_controlStateTraj f hLip x₀ 0).continuousOn
        (by rw [hΦ_grad]; norm_num) fun t _ ↦ ?_
      have hHx : gradient (fun y ↦ controlHamiltonian f r y ((1 - t) • e₀) 0)
          (controlStateTraj f hLip x₀ 0 t) = e₀ := by
        have hfun : (fun y : E ↦ controlHamiltonian f r y ((1 - t) • e₀) 0) =
            fun y ↦ inner ℝ e₀ y := by
          ext y
          simp [controlHamiltonian_apply, f, r]
        rw [hfun]
        have hd : HasFDerivAt (fun y : E ↦ inner ℝ e₀ y) (toDual ℝ E e₀)
            (controlStateTraj f hLip x₀ 0 t) := (toDual ℝ E e₀).hasFDerivAt
        rw [(hasFDerivAt_iff_hasGradientAt.mp hd).gradient, LinearIsometryEquiv.symm_apply_apply]
      rw [hHx]
      have hd_t : HasDerivAt (fun s : ℝ ↦ (1 - s) • e₀) (-e₀) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const e₀
      exact hd_t.hasDerivWithinAt
    have h0 := hp_lin (left_mem_Icc.mpr (by norm_num))
    simpa using h0.symm
  rw [hp0]
  simp only [controlHamiltonian_apply, hx_eq, smul_zero, f, r, inner_zero_right, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, he₀_inner,
    he₀_norm, one_pow, mul_one]
  norm_num

end PontryaginMaximumPrinciple

/-! ### 3. Continuous-Time Method of Successive Approximations and Reverse Augmented Flow -/

section ContinuousMSA

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Single continuous-time gradient-ascent MSA parameter update
`θ^k = θ^{k-1} + η • ∫ t in 0..T, ∇_θ H(x(t); p(t); θ^{k-1})`. -/
noncomputable def gradientAscentMSAStep (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T η : ℝ) (x : ℝ → X) (θ_prev : P) : P :=
  θ_prev + η • ∫ t in (0 : ℝ)..T,
    gradient (fun ξ ↦ controlHamiltonian f r (x t) (adjointTraj Φ f r T x θ_prev t) ξ) θ_prev

theorem gradientAscentMSAStep_def (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T η : ℝ) (x : ℝ → X) (θ_prev : P) :
    gradientAscentMSAStep Φ f r T η x θ_prev =
      θ_prev + η • ∫ t in (0 : ℝ)..T,
        gradient (fun ξ ↦ controlHamiltonian f r (x t) (adjointTraj Φ f r T x θ_prev t) ξ)
          θ_prev := by
  simp [gradientAscentMSAStep]

@[simp, grind =]
theorem gradientAscentMSAStep_zero_step (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T : ℝ) (x : ℝ → X) (θ_prev : P) :
    gradientAscentMSAStep Φ f r T 0 x θ_prev = θ_prev := by
  simp [gradientAscentMSAStep_def]

/-- Continuous-time gradient-ascent MSA step direction matches the negative directional
derivative of the Bolza control objective `J` (`\label{eq:gradient_ascend}` vs
back-propagation). -/
theorem gradientAscentMSAStep_eq_adjoint_directional {Φ : X → ℝ} {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hLip : ∀ θ : P, ∃ L : ℝ, ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) (η : ℝ) (θ_prev u : P) :
    let x := controlStateTraj f hLip x₀
    HasDerivAt (fun s : ℝ ↦ paramControlCost Φ r T (x (θ_prev + s • u)) (θ_prev + s • u))
      (-inner ℝ (∫ t in (0 : ℝ)..T,
        gradient (fun ξ ↦
          controlHamiltonian f r (x θ_prev t) (adjointTraj Φ f r T (x θ_prev) θ_prev t) ξ)
          θ_prev) u) 0 ∧
    gradientAscentMSAStep Φ f r T η (x θ_prev) θ_prev - θ_prev =
      η • ∫ t in (0 : ℝ)..T,
        gradient (fun ξ ↦
          controlHamiltonian f r (x θ_prev t) (adjointTraj Φ f r T (x θ_prev) θ_prev t) ξ)
          θ_prev :=
  ⟨hasDerivAt_paramControlCost_ray hT hΦ hf hr hLip x₀ θ_prev u,
   by simp [gradientAscentMSAStep_def]⟩

/-- Backward parameter trajectory `\overline{θ}^k(t) = θ^{k-1} + η • ∫ s in T..t,
∇_θ H(x(s); p(s); θ^{k-1})` solving `\label{eq:ode_backward}` and `\label{eq:prox}`. -/
noncomputable def backwardParamTraj (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T η : ℝ) (x : ℝ → X) (θ_prev : P) (t : ℝ) : P :=
  θ_prev + η • ∫ s in T..t,
    gradient (fun ξ ↦ controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev

@[simp, grind =]
theorem backwardParamTraj_terminal (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T η : ℝ) (x : ℝ → X) (θ_prev : P) :
    backwardParamTraj Φ f r T η x θ_prev T = θ_prev := by
  simp [backwardParamTraj]

/-- At `t = 0`, `backwardParamTraj` equals `θ_prev - η • ∫ t in 0..T, ∇_θ H(x(t); p(t); θ_prev)`
because `∫ s in T..0 = -∫ s in 0..T`. -/
theorem backwardParamTraj_zero (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T η : ℝ) (x : ℝ → X) (θ_prev : P) :
    backwardParamTraj Φ f r T η x θ_prev 0 =
      θ_prev - η • ∫ t in (0 : ℝ)..T,
        gradient (fun ξ ↦ controlHamiltonian f r (x t) (adjointTraj Φ f r T x θ_prev t) ξ)
          θ_prev := by
  rw [backwardParamTraj, intervalIntegral.integral_symm, smul_neg, ← sub_eq_add_neg]

private lemma continuousOn_hamiltonian_param_grad {Φ : X → ℝ} {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → X} (θ : P) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hx : ContinuousOn x (Icc 0 T)) :
    ContinuousOn (fun t ↦
      gradient (fun ξ ↦ controlHamiltonian f r (x t) (adjointTraj Φ f r T x θ t) ξ) θ)
      (Icc 0 T) := by
  let p := adjointTraj Φ f r T x θ
  have hp_cont : ContinuousOn p (Icc 0 T) := fun t ht ↦
    (hasDerivWithinAt_adjointTraj Φ hT θ hf hr hx ht).continuousWithinAt
  have hfθ_adj_cont :
      ContinuousOn (fun t ↦ (fderiv ℝ (fun ξ ↦ f (x t, ξ)) θ).adjoint) (Icc 0 T) := by
    have hf_prod : Continuous (fun q : X × P ↦ fderiv ℝ f q) :=
      (contDiff_one_iff_fderiv.mp hf).2
    have hcomp : ContinuousOn (fun t ↦
        (fderiv ℝ f (x t, θ)).comp (ContinuousLinearMap.inr ℝ X P)) (Icc 0 T) :=
      ((ContinuousLinearMap.compL ℝ P (X × P) X).flip
          (ContinuousLinearMap.inr ℝ X P)).continuous.comp_continuousOn
        (hf_prod.comp_continuousOn (hx.prodMk continuousOn_const))
    have heq : (fun t ↦ fderiv ℝ (fun ξ ↦ f (x t, ξ)) θ) =
        fun t ↦ (fderiv ℝ f (x t, θ)).comp (ContinuousLinearMap.inr ℝ X P) :=
      funext fun t ↦ (((hf.differentiable (by decide)) (x t, θ)).hasFDerivAt.comp θ
        (hasFDerivAt_prodMk_right (x t) θ) :
        HasFDerivAt (fun ξ ↦ f (x t, ξ)) _ θ).fderiv
    have hadj : (fun t ↦ ContinuousLinearMap.adjoint (fderiv ℝ (fun ξ ↦ f (x t, ξ)) θ)) =
        fun t ↦ ContinuousLinearMap.adjoint
          ((fderiv ℝ f (x t, θ)).comp (ContinuousLinearMap.inr ℝ X P)) :=
      funext fun t ↦ congrArg ContinuousLinearMap.adjoint (congrFun heq t)
    rw [hadj]
    exact (ContinuousLinearMap.adjoint :
      (P →L[ℝ] X) ≃ₗᵢ[ℝ] (X →L[ℝ] P)).continuous.comp_continuousOn
      hcomp
  have hrθ_cont : ContinuousOn (fun t ↦ gradient (fun ξ ↦ r (x t, ξ)) θ) (Icc 0 T) := by
    have hr_prod : Continuous (fun q : X × P ↦ fderiv ℝ r q) :=
      (contDiff_one_iff_fderiv.mp hr).2
    have hcomp : ContinuousOn (fun t ↦
        (fderiv ℝ r (x t, θ)).comp (ContinuousLinearMap.inr ℝ X P)) (Icc 0 T) :=
      ((ContinuousLinearMap.compL ℝ P (X × P) ℝ).flip
          (ContinuousLinearMap.inr ℝ X P)).continuous.comp_continuousOn
        (hr_prod.comp_continuousOn (hx.prodMk continuousOn_const))
    have heq : (fun t ↦ gradient (fun ξ ↦ r (x t, ξ)) θ) =
        fun t ↦ (toDual ℝ P).symm
          ((fderiv ℝ r (x t, θ)).comp (ContinuousLinearMap.inr ℝ X P)) := by
      ext t
      have hd : fderiv ℝ (fun ξ ↦ r (x t, ξ)) θ =
          (fderiv ℝ r (x t, θ)).comp (ContinuousLinearMap.inr ℝ X P) :=
        (((hr.differentiable (by decide)) (x t, θ)).hasFDerivAt.comp θ
          (hasFDerivAt_prodMk_right (x t) θ)).fderiv
      rw [gradient, hd]
    rw [heq]
    exact (toDual ℝ P).symm.continuous.comp_continuousOn hcomp
  have hfun : (fun t ↦ gradient (fun ξ ↦ controlHamiltonian f r (x t) (p t) ξ) θ) =
      fun t ↦ (fderiv ℝ (fun ξ ↦ f (x t, ξ)) θ).adjoint (p t) -
        gradient (fun ξ ↦ r (x t, ξ)) θ := by
    ext t
    have hfθ_diff : DifferentiableAt ℝ (fun ξ ↦ f (x t, ξ)) θ :=
      (((hf.differentiable (by decide)) (x t, θ)).hasFDerivAt.comp θ
        (hasFDerivAt_prodMk_right (x t) θ)).differentiableAt
    have hrθ_diff : DifferentiableAt ℝ (fun ξ ↦ r (x t, ξ)) θ :=
      (((hr.differentiable (by decide)) (x t, θ)).hasFDerivAt.comp θ
        (hasFDerivAt_prodMk_right (x t) θ)).differentiableAt
    exact gradient_controlHamiltonian_param (p t) hfθ_diff hrθ_diff
  rw [hfun]
  exact (hfθ_adj_cont.clm_apply hp_cont).sub hrθ_cont

/-- On `[0, T]`, `backwardParamTraj` satisfies the backward parameter ODE
`d\overline{θ}^k(t)/dt = η • ∇_θ H(x(t); p(t); θ_prev)`. -/
theorem hasDerivWithinAt_backwardParamTraj (Φ : X → ℝ) {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (η : ℝ) {x : ℝ → X} (θ_prev : P)
    (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r) (hx : ContinuousOn x (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (backwardParamTraj Φ f r T η x θ_prev)
      (η • gradient (fun ξ ↦
        controlHamiltonian f r (x t) (adjointTraj Φ f r T x θ_prev t) ξ) θ_prev)
      (Icc 0 T) t := by
  have hcont := continuousOn_hamiltonian_param_grad (Φ := Φ) hT θ_prev hf hr hx
  by_cases hT0 : T = 0
  · subst hT0
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    simp only [Icc_self, hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty,
      tendsto_bot]
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    have hint_0T : IntervalIntegrable
        (fun s ↦ gradient (fun ξ ↦
          controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le hT]
    have hcont_u0 : ContinuousOn
        (fun s ↦ gradient (fun ξ ↦
          controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev) (uIcc 0 T) := by
      rwa [uIcc_of_le hT]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have hcont_uT : ContinuousOn
          (fun s ↦ gradient (fun ξ ↦
            controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev)
          (uIcc T 0) := by
        rwa [uIcc_of_ge hT]
      have hmeas0 : StronglyMeasurableAtFilter
          (fun s ↦ gradient (fun ξ ↦
            controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev)
          (𝓝[>] 0) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hTpos]
        exact (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          measurableSet_Ioo 0
      have hc0 : ContinuousWithinAt
          (fun s ↦ gradient (fun ξ ↦
            controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev)
          (Ici 0) 0 :=
        (hcont_uT 0 (by rw [uIcc_of_ge hT]; exact ⟨le_rfl, hT⟩)).mono_of_mem_nhdsWithin
          (by rw [uIcc_of_ge hT]; exact Icc_mem_nhdsGE hTpos)
      have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) hint_0T.symm
        hmeas0 (hc0.mono Ioi_subset_Ici_self)
      exact ((hd.mono Icc_subset_Ici_self).const_smul η).const_add θ_prev
    · have hd_0t : HasDerivWithinAt
          (fun u ↦ ∫ s in (0 : ℝ)..u, gradient (fun ξ ↦
            controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev)
          (gradient (fun ξ ↦
            controlHamiltonian f r (x t) (adjointTraj Φ f r T x θ_prev t) ξ) θ_prev)
          (Icc 0 T) t := by
        rcases eq_or_lt_of_le ht.2 with ht_eq | htT
        · have hmeasT : StronglyMeasurableAtFilter
              (fun s ↦ gradient (fun ξ ↦
                controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev)
              (𝓝[≤] T) := by
            rw [← nhdsWithin_Icc_eq_nhdsLE hTpos]
            exact hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc T
          have hcT : ContinuousWithinAt
              (fun s ↦ gradient (fun ξ ↦
                controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev)
              (Iic T) T :=
            (hcont_u0 T (by rw [uIcc_of_le hT]; exact ⟨hT, le_rfl⟩)).mono_of_mem_nhdsWithin
              (by rw [uIcc_of_le hT]; exact Icc_mem_nhdsLE hTpos)
          have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Iic T) hint_0T
            hmeasT hcT
          have hdT : HasDerivWithinAt
              (fun u ↦ ∫ s in (0 : ℝ)..u, gradient (fun ξ ↦
                controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev)
              (gradient (fun ξ ↦
                controlHamiltonian f r (x T) (adjointTraj Φ f r T x θ_prev T) ξ) θ_prev)
              (Icc 0 T) T := hd.mono Icc_subset_Iic_self
          rwa [ht_eq]
        · have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht0 htT
          have hint_0t : IntervalIntegrable
              (fun s ↦ gradient (fun ξ ↦
                controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev)
              volume 0 t :=
            hint_0T.mono_set (by
              rw [uIcc_of_le hT, uIcc_of_le ht.1]
              exact Icc_subset_Icc_right ht.2)
          exact (intervalIntegral.integral_hasDerivAt_right hint_0t
            ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t
              (And.intro ht0 htT))
            (hcont.continuousAt hnhds)).hasDerivWithinAt
      have hd_all : HasDerivWithinAt
          (fun u ↦ ∫ s in T..u, gradient (fun ξ ↦
            controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev)
          (gradient (fun ξ ↦
            controlHamiltonian f r (x t) (adjointTraj Φ f r T x θ_prev t) ξ) θ_prev)
          (Icc 0 T) t := by
        refine (hd_0t.const_add (∫ s in T..0, gradient (fun ξ ↦
          controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev)).congr
          (fun u hu ↦ (intervalIntegral.integral_add_adjacent_intervals hint_0T.symm
            (hint_0T.mono_set (by
              rw [uIcc_of_le hT, uIcc_of_le hu.1]
              exact Icc_subset_Icc_right hu.2))).symm)
          (intervalIntegral.integral_add_adjacent_intervals hint_0T.symm
            (hint_0T.mono_set (by
              rw [uIcc_of_le hT, uIcc_of_le ht.1]
              exact Icc_subset_Icc_right ht.2))).symm
      exact ((hd_all.const_smul η).const_add θ_prev)

/-- Reverse-time signed backward parameter trajectory
`\overline{θ}^k_{\mathrm{rev}}(t) = θ^{k-1} - η • ∫ s in T..t, ∇_θ H(x(s); p(s); θ^{k-1})`
solving `d\overline{θ}/dt = -η • ∇_θ H` with `\overline{θ}(T) = θ^{k-1}`. -/
noncomputable def backwardParamTrajRev (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T η : ℝ) (x : ℝ → X) (θ_prev : P) (t : ℝ) : P :=
  θ_prev - η • ∫ s in T..t,
    gradient (fun ξ ↦ controlHamiltonian f r (x s) (adjointTraj Φ f r T x θ_prev s) ξ) θ_prev

/-- At `t = 0`, `backwardParamTrajRev` coincides identically with `gradientAscentMSAStep`. -/
theorem backwardParamTrajRev_zero_eq_gradientAscentMSAStep (Φ : X → ℝ) (f : X × P → X)
    (r : X × P → ℝ) (T η : ℝ) (x : ℝ → X) (θ_prev : P) :
    backwardParamTrajRev Φ f r T η x θ_prev 0 =
      gradientAscentMSAStep Φ f r T η x θ_prev := by
  rw [backwardParamTrajRev, intervalIntegral.integral_symm, smul_neg, sub_neg_eq_add,
    gradientAscentMSAStep_def]

/-- Coupled 2-component reverse augmented state trajectory
`t ↦ (p(t), \overline{θ}(t))`. -/
noncomputable def augmentedReverseTraj (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T η : ℝ) (x : ℝ → X) (θ_prev : P) (t : ℝ) : X × P :=
  (adjointTraj Φ f r T x θ_prev t, backwardParamTraj Φ f r T η x θ_prev t)

/-- `augmentedReverseTraj` satisfies the coupled backward ODE system
`\label{eq:augmented_reverse_state}` on `[0, T]` with terminal state `(-∇Φ(x(T)), θ_prev)`, and any
other solution on `[0, T]` coincides with it (`\label{eq:augmented_reverse_state}`, line 254). -/
theorem augmentedReverseTraj_eq_pair (Φ : X → ℝ) {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (η : ℝ) {x : ℝ → X} (θ_prev : P)
    (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r) (hx : ContinuousOn x (Icc 0 T)) :
    let aug := augmentedReverseTraj Φ f r T η x θ_prev
    aug T = (-gradient Φ (x T), θ_prev) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt aug
      (-gradient (fun y ↦ controlHamiltonian f r y (aug t).1 θ_prev) (x t),
       η • gradient (fun ξ ↦ controlHamiltonian f r (x t) (aug t).1 ξ) θ_prev)
      (Icc 0 T) t) ∧
    ∀ aug₂ : ℝ → X × P,
      aug₂ T = (-gradient Φ (x T), θ_prev) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt aug₂
        (-gradient (fun y ↦ controlHamiltonian f r y (aug₂ t).1 θ_prev) (x t),
         η • gradient (fun ξ ↦ controlHamiltonian f r (x t) (aug₂ t).1 ξ) θ_prev)
        (Icc 0 T) t) →
      EqOn aug₂ aug (Icc 0 T) := by
  intro aug
  refine ⟨by simp [aug, augmentedReverseTraj, adjointTraj_terminal Φ f r hT θ_prev hf hr hx],
    fun t ht ↦ (hasDerivWithinAt_adjointTraj Φ hT θ_prev hf hr hx ht).prodMk
      (hasDerivWithinAt_backwardParamTraj Φ hT η θ_prev hf hr hx ht),
    fun aug₂ hT₂ hd₂ t ht ↦ ?_⟩
  have hp_eq : EqOn (fun s ↦ (aug₂ s).1) (adjointTraj Φ f r T x θ_prev) (Icc 0 T) :=
    eq_adjointTraj hT hf hr hx (congrArg Prod.fst hT₂)
      (fun s hs ↦ (hd₂ s hs).fst)
  have hθ_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun q ↦ (aug₂ q).2 - backwardParamTraj Φ f r T η x θ_prev q) 0
        (Icc 0 T) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun q ↦ (aug₂ q).2)
        (η • gradient (fun ξ ↦ controlHamiltonian f r (x s) (aug₂ s).1 ξ) θ_prev)
        (Icc 0 T) s := by
      have h1' := HasFDerivWithinAt.snd (hd₂ s hs)
      have hclm : ContinuousLinearMap.snd ℝ X P ∘SL
          ContinuousLinearMap.toSpanSingleton ℝ
            (-gradient (fun y ↦ controlHamiltonian f r y (aug₂ s).1 θ_prev) (x s),
             η • gradient (fun ξ ↦ controlHamiltonian f r (x s) (aug₂ s).1 ξ) θ_prev) =
          ContinuousLinearMap.toSpanSingleton ℝ
            (η • gradient (fun ξ ↦ controlHamiltonian f r (x s) (aug₂ s).1 ξ) θ_prev) := by
        ext
        simp
      rwa [hclm] at h1'
    have h2 := hasDerivWithinAt_backwardParamTraj Φ hT η θ_prev hf hr hx hs
    have hp_s : (aug₂ s).1 = adjointTraj Φ f r T x θ_prev s := hp_eq hs
    rw [hp_s] at h1
    have hsub := h1.sub h2
    rwa [sub_self] at hsub
  have hθ_const : (aug₂ t).2 - backwardParamTraj Φ f r T η x θ_prev t = 0 := by
    have hcont : ContinuousOn (fun q ↦ (aug₂ q).2 - backwardParamTraj Φ f r T η x θ_prev q)
        (Icc 0 T) := fun s hs ↦ (hθ_deriv s hs).continuousWithinAt
    have h0 : (aug₂ T).2 - backwardParamTraj Φ f r T η x θ_prev T = 0 := by
      rw [congrArg Prod.snd hT₂, backwardParamTraj_terminal, sub_self]
    exact ODE_solution_unique_of_mem_Icc_left (K := 0) (v := fun _ _ ↦ (0 : P)) (s := fun _ ↦ univ)
      (fun _ _ ↦ (LipschitzWith.const 0).lipschitzOnWith)
      hcont (fun s hs ↦ by
        have hd_icc := (hθ_deriv s (Ioc_subset_Icc_self hs)).mono (Icc_subset_Icc_right hs.2)
        have hnhds : 𝓝[Icc 0 s] s = 𝓝[≤] s := by
          rw [← Ici_inter_Iic]
          exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hs.1))
        dsimp only [HasDerivWithinAt, HasFDerivWithinAt] at hd_icc ⊢
        rwa [hnhds] at hd_icc)
      (fun _ _ ↦ mem_univ _)
      continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Iic s) (0 : P))
      (fun _ _ ↦ mem_univ _) h0 ht
  exact Prod.ext (hp_eq ht) (sub_eq_zero.mp hθ_const)

/-- **Exact equivalence of the 3-component reverse augmented state ODE
(`\label{eq:augmented_reverse_state_three}`, line 254)**: for a `C^1` globally state-Lipschitz
drift `f` and `C^1` running cost `r`, any solution `(x_rev, p_rev, \overline{θ}_rev)` on `[0, T]`
of the backward triple system initialized at `(x(T), -∇Φ(x(T)), θ_prev)` recovers the forward
trajectory `x(t) = controlStateTraj f hLip x₀ θ_prev` and the reverse augmented pair
`(p(t), \overline{θ}(t))` identically at every `t ∈ [0, T]`. -/
theorem tripleReverseTraj_eq (Φ : X → ℝ) {f : X × P → X} {r : X × P → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (η : ℝ) (hf : ContDiff ℝ 1 f) (hr : ContDiff ℝ 1 r)
    (hLip : ∀ θ : P, ∃ L : ℝ, ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) (θ_prev : P) {triple : ℝ → X × (X × P)}
    (htriple_T :
      let x := controlStateTraj f hLip x₀ θ_prev
      triple T = (x T, (-gradient Φ (x T), θ_prev)))
    (htriple_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt triple
      (gradient (fun q ↦ controlHamiltonian f r (triple t).1 q θ_prev) (triple t).2.1,
       (-gradient (fun y ↦ controlHamiltonian f r y (triple t).2.1 θ_prev) (triple t).1,
        η • gradient (fun ξ ↦ controlHamiltonian f r (triple t).1 (triple t).2.1 ξ) θ_prev))
      (Icc 0 T) t) :
    let x := controlStateTraj f hLip x₀ θ_prev
    ∀ t ∈ Icc 0 T,
      (triple t).1 = x t ∧
      (triple t).2 = augmentedReverseTraj Φ f r T η x θ_prev t := by
  intro x
  let L : ℝ := (hLip θ_prev).choose
  let K : ℝ≥0 := Real.toNNReal (max L 1)
  have hK_lip : LipschitzWith K (fun y ↦ f (y, θ_prev)) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm,
        Real.coe_toNNReal _ (le_trans zero_le_one (le_max_right _ _))]
      exact ((hLip θ_prev).choose_spec x₁ x₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hx_eq : EqOn (fun t ↦ (triple t).1) x (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_left (K := K) (v := fun _ y ↦ f (y, θ_prev))
      (s := fun _ ↦ univ) (fun _ _ ↦ hK_lip.lipschitzOnWith)
      (fun t ht ↦ by
        have hd : HasDerivWithinAt (fun s ↦ (triple s).1)
            (gradient (fun q ↦ controlHamiltonian f r (triple t).1 q θ_prev) (triple t).2.1)
            (Icc 0 T) t := (htriple_deriv t ht).fst
        exact hd.continuousWithinAt)
      (fun t ht ↦ ?_) (fun _ _ ↦ mem_univ _)
      (continuous_controlStateTraj f hLip x₀ θ_prev).continuousOn
      (fun t _ ↦ (hasDerivAt_controlStateTraj f hLip x₀ θ_prev t).hasDerivWithinAt)
      (fun _ _ ↦ mem_univ _) (congrArg Prod.fst htriple_T)
    have hd_orig : HasDerivWithinAt (fun s ↦ (triple s).1)
        (gradient (fun q ↦ controlHamiltonian f r (triple t).1 q θ_prev) (triple t).2.1)
        (Icc 0 T) t := (htriple_deriv t (Ioc_subset_Icc_self ht)).fst
    have hd_icc : HasDerivWithinAt (fun s ↦ (triple s).1)
        (gradient (fun q ↦ controlHamiltonian f r (triple t).1 q θ_prev) (triple t).2.1)
        (Icc 0 t) t := hd_orig.mono (Icc_subset_Icc_right ht.2)
    have hd : HasDerivWithinAt (fun s ↦ (triple s).1)
        (gradient (fun q ↦ controlHamiltonian f r (triple t).1 q θ_prev) (triple t).2.1)
        (Iic t) t := by
      have hnhds : 𝓝[Icc 0 t] t = 𝓝[≤] t := by
        rw [← Ici_inter_Iic]
        exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht.1))
      dsimp only [HasDerivWithinAt, HasFDerivWithinAt] at hd_icc ⊢
      rwa [hnhds] at hd_icc
    rwa [gradient_controlHamiltonian_costate] at hd
  obtain ⟨_, _, haug_uniq⟩ := augmentedReverseTraj_eq_pair Φ hT η θ_prev hf hr
    (continuous_controlStateTraj f hLip x₀ θ_prev).continuousOn
  have haug_eq :
      EqOn (fun t ↦ (triple t).2) (augmentedReverseTraj Φ f r T η x θ_prev) (Icc 0 T) := by
    refine haug_uniq (fun t ↦ (triple t).2) (congrArg Prod.snd htriple_T) fun t ht ↦ ?_
    have hd := (htriple_deriv t ht).snd
    have hx_t : (triple t).1 = x t := hx_eq ht
    rw [hx_t] at hd
    exact hd
  exact fun t ht ↦ ⟨hx_eq ht, haug_eq ht⟩

/-- Coupled backward vector field for Algorithm 2 (`\label{alg:msa_backward_state}`, line 266),
evaluating the Hamiltonian partial derivatives at the evolving intermediate parameter
`\overline{θ}^k(t)` along a fixed forward trajectory `x : ℝ → X`. -/
noncomputable def backwardControlFlowField (f : X × P → X) (r : X × P → ℝ)
    (η : ℝ) (x : ℝ → X) (t : ℝ) (s : X × P) : X × P :=
  (-gradient (fun y ↦ controlHamiltonian f r y s.1 s.2) (x t),
   η • gradient (fun ξ ↦ controlHamiltonian f r (x t) s.1 ξ) s.2)

/-- Coupled backward trajectory `t ↦ (p^k(t), \overline{θ}^k(t))` on `[0, T]` solving
Algorithm 2 (`\label{alg:msa_backward_state}`, line 266) from terminal condition
`(-∇Φ(x(T)), θ_prev)`. -/
noncomputable def backwardControlFlowTraj (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T η : ℝ) (K : ℝ≥0) (x : ℝ → X) (θ_prev : P) : ℝ → X × P := by
  classical
  exact if h : 0 ≤ T ∧
      (∀ s : X × P, ContinuousOn (fun t ↦ backwardControlFlowField f r η x t s) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, LipschitzWith K (backwardControlFlowField f r η x t)) then
    (existsUnique_timeDepODE_backward h.1 h.2.1 h.2.2 (-gradient Φ (x T), θ_prev)).choose
  else
    fun _ ↦ (-gradient Φ (x T), θ_prev)

/-- Single continuous-time outer parameter update `θ^k = \overline{θ}^k(0)` of Algorithm 2
(`\label{alg:msa_backward_state}`, line 267). -/
noncomputable def backwardControlFlowMSAStep (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (T η : ℝ) (K : ℝ≥0) (x : ℝ → X) (θ_prev : P) : P :=
  (backwardControlFlowTraj Φ f r T η K x θ_prev 0).2

@[simp, grind =]
theorem backwardControlFlowTraj_terminal (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (η : ℝ) {K : ℝ≥0} (x : ℝ → X) (θ_prev : P)
    (hcont : ∀ s : X × P, ContinuousOn (fun t ↦ backwardControlFlowField f r η x t s) (Icc 0 T))
    (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (backwardControlFlowField f r η x t)) :
    backwardControlFlowTraj Φ f r T η K x θ_prev T = (-gradient Φ (x T), θ_prev) := by
  have _hcond : 0 ≤ T ∧
      (∀ s : X × P, ContinuousOn (fun t ↦ backwardControlFlowField f r η x t s) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, LipschitzWith K (backwardControlFlowField f r η x t)) := ⟨hT, hcont, hlip⟩
  rw [backwardControlFlowTraj]
  split_ifs
  exact (existsUnique_timeDepODE_backward hT hcont hlip (-gradient Φ (x T), θ_prev)).choose_spec.1.1

/-- On `[0, T]`, `backwardControlFlowTraj` solves the coupled backward ODE system of Algorithm 2
(`\label{alg:msa_backward_state}`, line 266). -/
theorem hasDerivWithinAt_backwardControlFlowTraj (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (η : ℝ) {K : ℝ≥0} (x : ℝ → X) (θ_prev : P)
    (hcont : ∀ s : X × P, ContinuousOn (fun t ↦ backwardControlFlowField f r η x t s) (Icc 0 T))
    (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (backwardControlFlowField f r η x t))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (backwardControlFlowTraj Φ f r T η K x θ_prev)
      (backwardControlFlowField f r η x t (backwardControlFlowTraj Φ f r T η K x θ_prev t))
      (Icc 0 T) t := by
  have _hcond : 0 ≤ T ∧
      (∀ s : X × P, ContinuousOn (fun t ↦ backwardControlFlowField f r η x t s) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, LipschitzWith K (backwardControlFlowField f r η x t)) := ⟨hT, hcont, hlip⟩
  rw [backwardControlFlowTraj]
  split_ifs
  exact (existsUnique_timeDepODE_backward hT hcont hlip (-gradient Φ (x T), θ_prev)).choose_spec.1.2
    t ht

/-- At `t = 0`, the updated parameter `backwardControlFlowMSAStep` satisfies the integral identity
`θ^k = θ_prev - η • ∫ t in 0..T, ∇_θ H(x(t); p^k(t); \overline{θ}^k(t))`. -/
theorem backwardControlFlowTraj_zero_snd_eq_integral (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (η : ℝ) {K : ℝ≥0} (x : ℝ → X) (θ_prev : P)
    (hcont : ∀ s : X × P, ContinuousOn (fun t ↦ backwardControlFlowField f r η x t s) (Icc 0 T))
    (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (backwardControlFlowField f r η x t)) :
    backwardControlFlowMSAStep Φ f r T η K x θ_prev =
      θ_prev - η • ∫ t in (0 : ℝ)..T,
        gradient (fun ξ ↦
          controlHamiltonian f r (x t) (backwardControlFlowTraj Φ f r T η K x θ_prev t).1 ξ)
          (backwardControlFlowTraj Φ f r T η K x θ_prev t).2 := by
  let traj := backwardControlFlowTraj Φ f r T η K x θ_prev
  let g : ℝ → P := fun t ↦
    η • gradient (fun ξ ↦ controlHamiltonian f r (x t) (traj t).1 ξ) (traj t).2
  have hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s ↦ (traj s).2) (g t) (Icc 0 T) t :=
    fun t ht ↦ (hasDerivWithinAt_backwardControlFlowTraj Φ f r hT η x θ_prev hcont hlip ht).snd
  have hcont_snd : ContinuousOn (fun s ↦ (traj s).2) (Icc 0 T) :=
    fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hderiv_Ioo : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ (traj s).2) (g t) t :=
    fun t ht ↦ (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    intro t₀ ht₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have htraj_c : ContinuousWithinAt traj (Icc 0 T) t₀ :=
      (hasDerivWithinAt_backwardControlFlowTraj Φ f r hT η x θ_prev hcont hlip
        ht₀).continuousWithinAt
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp htraj_c
      ((ε / 2) / ((K : ℝ) + 1)) (div_pos (half_pos hε) hK1)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hcont (traj t₀) t₀ ht₀)
      (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht hdist ↦ ?_⟩
    have h1 : dist (traj t) (traj t₀) < (ε / 2) / ((K : ℝ) + 1) :=
      hδ₁ ht (hdist.trans_le (min_le_left _ _))
    have h2 : dist (backwardControlFlowField f r η x t (traj t₀))
        (backwardControlFlowField f r η x t₀ (traj t₀)) < ε / 2 :=
      hδ₂ ht (hdist.trans_le (min_le_right _ _))
    have hlip_t : dist (backwardControlFlowField f r η x t (traj t))
        (backwardControlFlowField f r η x t (traj t₀)) ≤
          (K : ℝ) * dist (traj t) (traj t₀) := by
      rw [dist_edist, dist_edist, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _))
        (hlip t ht (traj t) (traj t₀))
    have hprod_dist : dist (g t) (g t₀) ≤
        dist (backwardControlFlowField f r η x t (traj t))
          (backwardControlFlowField f r η x t₀ (traj t₀)) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    have htri := dist_triangle (backwardControlFlowField f r η x t (traj t))
      (backwardControlFlowField f r η x t (traj t₀))
      (backwardControlFlowField f r η x t₀ (traj t₀))
    have hK_mul : (K : ℝ) * dist (traj t) (traj t₀) ≤ ε / 2 := by
      calc
        (K : ℝ) * dist (traj t) (traj t₀) ≤ (K : ℝ) * ((ε / 2) / ((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1.le K.coe_nonneg
        _ ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_iff₀ hK1]
          nlinarith [half_pos hε, K.coe_nonneg]
    linarith
  have hint : IntervalIntegrable g volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hT]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont_snd hderiv_Ioo hint
  have hT_val : (traj T).2 = θ_prev :=
    congrArg Prod.snd (backwardControlFlowTraj_terminal Φ f r hT η x θ_prev hcont hlip)
  have hg_int : ∫ t in (0 : ℝ)..T, g t = η • ∫ t in (0 : ℝ)..T,
      gradient (fun ξ ↦ controlHamiltonian f r (x t) (traj t).1 ξ) (traj t).2 :=
    intervalIntegral.integral_smul η _
  dsimp only [backwardControlFlowMSAStep]
  change (traj 0).2 =
    θ_prev - η • ∫ t in (0 : ℝ)..T,
      gradient (fun ξ ↦ controlHamiltonian f r (x t) (traj t).1 ξ) (traj t).2
  rw [hT_val, hg_int] at hftc
  rw [hftc, sub_sub_cancel]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 1)` confirming the remark in Section 4.3 (lines
269–271): when `\overline{θ}(t)` varies in time during the backward pass, integrating the state
ODE `x_rev'(t) = f(x_rev(t), \overline{θ}(t))` backward from `x_rev(T) = x(T)` fails to recover
the initial condition `x_rev(0) = x₀`. -/
theorem erratum_backward_control_flow_state_mismatch :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x₀ θ_prev : EuclideanSpace ℝ (Fin 1))
      (x x_rev θ_bar : ℝ → EuclideanSpace ℝ (Fin 1)),
      x 0 = x₀ ∧ (∀ t : ℝ, HasDerivAt x (f (x t, θ_prev)) t) ∧
      θ_bar 1 = θ_prev ∧
      x_rev 1 = x 1 ∧ (∀ t : ℝ, HasDerivAt x_rev (f (x_rev t, θ_bar t)) t) ∧
      x_rev 0 ≠ x₀ := by
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h1 : (e₀ : Fin 1 → ℝ) 0 = 1 := by simp [e₀]
    have h0 : (e₀ : Fin 1 → ℝ) 0 = 0 := by simp [h]
    linarith
  let f : E × E → E := fun q ↦ q.2
  let x₀ : E := 0
  let θ_prev : E := 0
  let x : ℝ → E := fun _ ↦ 0
  let θ_bar : ℝ → E := fun t ↦ (1 - t) • e₀
  let x_rev : ℝ → E := fun t ↦ (t - (1 / 2 : ℝ) * t ^ 2 - (1 / 2 : ℝ)) • e₀
  refine ⟨f, x₀, θ_prev, x, x_rev, θ_bar, rfl, fun t ↦ ?_, ?_, ?_, fun t ↦ ?_, ?_⟩
  · simpa [x, f, θ_prev] using hasDerivAt_const t (0 : E)
  · simp [θ_bar, θ_prev]
  · norm_num [x_rev, x]
  · have hd : HasDerivAt (fun s : ℝ ↦ s - (1 / 2 : ℝ) * s ^ 2 - (1 / 2 : ℝ)) (1 - t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - (1 / 2 : ℝ) * s ^ 2 - (1 / 2 : ℝ))
          (1 - (1 / 2 : ℝ) * ((2 : ℝ) * t ^ (2 - 1)) - 0) t := by
        simpa using
          ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).sub_const (1 / 2 : ℝ)
      refine h1.congr_deriv ?_
      ring
    simpa [x_rev, f, θ_bar] using hd.smul_const e₀
  · simp only [x_rev, x₀, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero]
    intro h
    have he₀_norm : ‖e₀‖ = 1 := by
      dsimp only [e₀]
      rw [PiLp.norm_single]
      simp
    have h0 := congrArg (inner ℝ e₀) h
    rw [inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, inner_zero_right] at h0
    norm_num at h0

end ContinuousMSA

end Papers.arxiv_2409_00498

