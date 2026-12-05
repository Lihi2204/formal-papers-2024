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

public import Papers.arxiv_2409_00498.VariationalFlow

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# Time Discretization, Back-Propagation Adjoint Identity, and Symplectic Backward Verlet Sweep

This module formalizes Section 4.4 (Algorithm 3: time discretization of the Method of Successive
Approximations with reverse augmented state and control flow) of Wanyu Bian, *An Optimal Control
Approach for Inverse Problems with Deep Learnable Regularizers* (`arXiv:2409.00498v1`). All
theorems are proved under standard Lean axioms on general real normed and Hilbert spaces,
without finite-dimensionality restrictions.

## Main declarations

* **Explicit forward Euler discretization and $O(\tau)$ global convergence**:
  `eulerForwardStep`, `eulerForwardTraj`,
  `eulerForwardTraj_eq_sum`, `discrete_gronwall_geom`,
  `discrete_gronwall_exp`, `norm_eulerForwardTraj_sub_le_of_step`,
  `norm_eulerForwardTraj_sub_le`,
  `tendsto_eulerForwardTraj_gradientFlowTraj`.
* **Discrete Bolza cost and exact discrete back-propagation gradient**:
  `discreteControlCost`, `discreteAdjointTraj`,
  `eulerForwardSensitivity`, `hasFDerivAt_eulerForwardTraj`,
  `hasGradientAt_discreteControlCost`,
  `gradient_discreteControlCost`.
* **Consistent symplectic/semi-implicit backward Verlet sweep and frozen-control reduction**:
  `verletBackwardStep`, `verletBackwardSweep`,
  `discretizedMSAStep`, `discretizedMSAIter`,
  `verletBackwardSweep_zero_snd_eq_sum`,
  `verletBackwardSweep_zero_control_step`,
  `frozenBackwardStep`, `frozenBackwardSweep`,
  `frozenBackwardSweep_eq_gradient_descent`.
* **Literal co-state sign sweep and standing-assumption discrepancy analysis**:
  `verletBackwardStepLiteral`, `verletBackwardSweepLiteral`,
  `verletBackwardSweepLiteral_zero_snd_eq_sum`,
  `verletBackwardSweepLiteral_one_step_eq_gradient_descent`,
  `erratum_discretized_costate_sign_counterexample`.

## Source correspondence

Corresponds to `ref.tex` (`arXiv:2409.00498v1`):
* Section 4.4, `\label{alg:discretized}` (Algorithm 3, lines 283–287): `eulerForwardStep`,
  `eulerForwardTraj`, `eulerForwardTraj_eq_sum`, `norm_eulerForwardTraj_sub_le`,
  `tendsto_eulerForwardTraj_gradientFlowTraj`.
* Section 2, problem `(P)` (lines 150–160), Section 4.1, `\label{eq:gradient_ascend}` (lines
  204–209), and Section 4.2, `\label{eq:augmented_reverse_state}` (lines 239–245):
  `discreteControlCost`, `discreteAdjointTraj`, `hasFDerivAt_eulerForwardTraj`,
  `hasGradientAt_discreteControlCost`, `gradient_discreteControlCost`, `frozenBackwardStep`,
  `frozenBackwardSweep`, `frozenBackwardSweep_eq_gradient_descent`.
* Section 4.4, `\label{alg:discretized}` (Algorithm 3, lines 288–296): `verletBackwardStep`,
  `verletBackwardSweep`, `discretizedMSAStep`, `discretizedMSAIter`,
  `verletBackwardSweep_zero_snd_eq_sum`, `verletBackwardSweep_zero_control_step`,
  `verletBackwardStepLiteral`, `verletBackwardSweepLiteral`,
  `verletBackwardSweepLiteral_one_step_eq_gradient_descent`,
  `erratum_discretized_costate_sign_counterexample`.

## Formalization Notes

* Section 4.4, Algorithm 3 (`\label{alg:discretized}`, lines 291 and 293 of `arXiv:2409.00498v1`):
  1. In the backward loop from $t = T - 1$ down to $0$, line 291 writes the co-state update as
     $\mathbf{p}^k_t = \mathbf{p}^k_{t+1} - \nabla_{\mathbf{x}} H(\mathbf{x}^k_t,
     \mathbf{p}^k_{t+1}, \overline{\theta}^k_t)$. Because the continuous co-state equation in
     Algorithm 2 (`\label{alg:msa_backward_state}`, line 266) is $\dot{\mathbf{p}}^k(t) =
     -\nabla_{\mathbf{x}} H(\mathbf{x}^k(t), \mathbf{p}^k(t), \overline{\theta}^k(t))$ integrated
     backward across step $-\tau_k$, backward Euler / symplectic Verlet discretization gives
     $\mathbf{p}^k_t = \mathbf{p}^k_{t+1} + \tau_k \nabla_{\mathbf{x}} H(\mathbf{x}^k_t,
     \mathbf{p}^k_{t+1}, \overline{\theta}^k_t)$ (`verletBackwardStep`, matching
     `discreteAdjointTraj` and exact back-propagation in `gradient_discreteControlCost`). At
     $N = 1$ with unit step $\tau = 1$, the parameter output is unaffected because only the
     terminal co-state $\mathbf{p}_1 = -\nabla \Phi(\mathbf{x}_1)$ enters the single control update
     (`verletBackwardSweepLiteral_one_step_eq_gradient_descent`). For $N = 2$ and $\tau = 1$,
     however, the minus sign produces an intermediate co-state $\mathbf{p}_1$ strictly distinct
     from the discrete adjoint and causes the accumulated Hamiltonian parameter-gradient sum to
     disagree strictly with $-\nabla_\theta J_2(\theta)$ on smooth quadratic variational instances
     satisfying all standing assumptions (`erratum_discretized_costate_sign_counterexample`).
  2. On line 293, inside the outer loop `for k = 1, 2, ..., K` initialized from $\theta^0$ and
     reading $\theta^{k-1}$ at lines 286 and 288 to compute $\overline{\theta}^k_0$, the assignment
     is printed as $\theta^{k+1} = \overline{\theta}^{k+1}_0$; consistent with Algorithm 2 line 267
     ($\theta^k = \overline{\theta}^k(0)$) and the final output $\theta^K$, the $k$-th outer update
     is $\theta^k = \overline{\theta}^k_0$ (`discretizedMSAStep`, `discretizedMSAIter`).
-/

@[expose] public section

namespace Papers.arxiv_2409_00498

open Filter InnerProductSpace Set Topology
open scoped ContDiff NNReal

/-! ### 1. Explicit Forward Euler Discretization and $O(\tau)$ Global Convergence -/

section EulerAlgebraic

variable {X P : Type*} [AddCommMonoid X] [Module ℝ X]

/-- Single explicit forward Euler step `x ↦ x + τ • f(x, θ)` for autonomous state drift `f` at
step size `τ` and fixed control parameter `θ`. -/
def eulerForwardStep (f : X × P → X) (τ : ℝ) (θ : P) (x : X) : X := x + τ • f (x, θ)

theorem eulerForwardStep_def (f : X × P → X) (τ : ℝ) (θ : P) :
    eulerForwardStep f τ θ = fun x ↦ x + τ • f (x, θ) := rfl

@[simp, grind =]
theorem eulerForwardStep_apply (f : X × P → X) (τ : ℝ) (θ : P) (x : X) :
    eulerForwardStep f τ θ x = x + τ • f (x, θ) := rfl

/-- At zero step size `τ = 0`, `eulerForwardStep` is the identity on `X`. -/
theorem eulerForwardStep_zero_step (f : X × P → X) (θ : P) (x : X) :
    eulerForwardStep f 0 θ x = x := by simp

/-- Explicit forward Euler state trajectory starting at `x₀` under drift `f`, step size `τ`, and
control parameter `θ`. -/
def eulerForwardTraj (f : X × P → X) (τ : ℝ) (θ : P) (x₀ : X) : ℕ → X
  | 0 => x₀
  | t + 1 => eulerForwardStep f τ θ (eulerForwardTraj f τ θ x₀ t)

theorem eulerForwardTraj_def (f : X × P → X) (τ : ℝ) (θ : P) (x₀ : X) (t : ℕ) :
    eulerForwardTraj f τ θ x₀ t = Nat.rec x₀ (fun _ xt ↦ eulerForwardStep f τ θ xt) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [eulerForwardTraj, ih]

@[simp, grind =]
theorem eulerForwardTraj_zero (f : X × P → X) (τ : ℝ) (θ : P) (x₀ : X) :
    eulerForwardTraj f τ θ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem eulerForwardTraj_succ (f : X × P → X) (τ : ℝ) (θ : P) (x₀ : X) (t : ℕ) :
    eulerForwardTraj f τ θ x₀ (t + 1) = eulerForwardStep f τ θ (eulerForwardTraj f τ θ x₀ t) := rfl

/-- At zero step size `τ = 0`, the explicit Euler trajectory remains constant at `x₀`. -/
theorem eulerForwardTraj_zero_step (f : X × P → X) (θ : P) (x₀ : X) (t : ℕ) :
    eulerForwardTraj f 0 θ x₀ t = x₀ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Telescoping sum representation of the explicit Euler state trajectory after `t` steps:
`x_t = x₀ + τ • ∑ j < t, f(x_j, θ)`. -/
theorem eulerForwardTraj_eq_sum (f : X × P → X) (τ : ℝ) (θ : P) (x₀ : X) (t : ℕ) :
    eulerForwardTraj f τ θ x₀ t =
      x₀ + τ • ∑ j ∈ Finset.range t, f (eulerForwardTraj f τ θ x₀ j, θ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [eulerForwardTraj_succ, eulerForwardStep_apply, Finset.sum_range_succ, smul_add, ← add_assoc,
      ← ih]

end EulerAlgebraic

section DiscreteGronwall

/-- Sharp geometric discrete Grönwall inequality: if `0 ≤ a` and `u (k + 1) ≤ (1 + a) * u k + b`
for every `k < n`, then `u n ≤ (1 + a) ^ n * u 0 + b * ∑ k < n, (1 + a) ^ k`. -/
theorem discrete_gronwall_geom {u : ℕ → ℝ} {a b : ℝ} {n : ℕ} (ha : 0 ≤ a)
    (hstep : ∀ k < n, u (k + 1) ≤ (1 + a) * u k + b) :
    u n ≤ (1 + a) ^ n * u 0 + b * ∑ k ∈ Finset.range n, (1 + a) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    have hmul := mul_le_mul_of_nonneg_left hprev (by linarith : 0 ≤ 1 + a)
    have hsum : (1 + a) * ∑ k ∈ Finset.range n, (1 + a) ^ k + 1 =
        ∑ k ∈ Finset.range (n + 1), (1 + a) ^ k := by
      rw [Finset.sum_range_succ' (fun k ↦ (1 + a) ^ k) n, pow_zero, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ (pow_succ' (1 + a) k).symm
    calc
      u (n + 1) ≤ (1 + a) * u n + b := hstep n (Nat.lt_succ_self n)
      _ ≤ (1 + a) * ((1 + a) ^ n * u 0 + b * ∑ k ∈ Finset.range n, (1 + a) ^ k) + b := by linarith
      _ = (1 + a) ^ (n + 1) * u 0 + b * ((1 + a) * ∑ k ∈ Finset.range n, (1 + a) ^ k + 1) := by
        rw [pow_succ']; ring
      _ = (1 + a) ^ (n + 1) * u 0 + b * ∑ k ∈ Finset.range (n + 1), (1 + a) ^ k := by rw [hsum]

/-- Exponential discrete Grönwall inequality: if `0 ≤ a`, `0 ≤ b`, `0 ≤ u 0`, and
`u (k + 1) ≤ (1 + a) * u k + b` for every `k < n`, then
`u n ≤ Real.exp (n * a) * u 0 + n * b * Real.exp (n * a)`. -/
theorem discrete_gronwall_exp {u : ℕ → ℝ} {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu0 : 0 ≤ u 0) (hstep : ∀ k < n, u (k + 1) ≤ (1 + a) * u k + b) :
    u n ≤ Real.exp (n * a) * u 0 + n * b * Real.exp (n * a) := by
  have hgeom := discrete_gronwall_geom ha hstep
  have hpow : ∀ k ≤ n, (1 + a) ^ k ≤ Real.exp (n * a) := fun k hk ↦ by
    calc
      (1 + a) ^ k ≤ (Real.exp a) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) k
      _ = Real.exp (k * a) := (Real.exp_nat_mul a k).symm
      _ ≤ Real.exp (n * a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) ha)
  have hsum : ∑ k ∈ Finset.range n, (1 + a) ^ k ≤ n * Real.exp (n * a) := by
    calc
      ∑ k ∈ Finset.range n, (1 + a) ^ k ≤ ∑ _ ∈ Finset.range n, Real.exp (n * a) :=
        Finset.sum_le_sum fun k hk ↦ hpow k (Nat.le_of_lt (Finset.mem_range.mp hk))
      _ = n * Real.exp (n * a) := by simp
  have hterm1 := mul_le_mul_of_nonneg_right (hpow n le_rfl) hu0
  have hterm2 := mul_le_mul_of_nonneg_left hsum hb
  linarith

private lemma discrete_gronwall_mul_exp {u : ℕ → ℝ} {a c : ℝ} {n : ℕ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu0 : u 0 = 0) (hstep : ∀ k < n, u (k + 1) ≤ (1 + a) * u k + a * c) :
    u n ≤ (Real.exp (n * a) - 1) * c := by
  have hshift : u n + c ≤ (1 + a) ^ n * c := by
    induction n with
    | zero => simp [hu0]
    | succ n ih =>
      have hprev := ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
      calc
        u (n + 1) + c ≤ (1 + a) * u n + a * c + c := by linarith [hstep n (Nat.lt_succ_self n)]
        _ = (1 + a) * (u n + c) := by ring
        _ ≤ (1 + a) * ((1 + a) ^ n * c) := mul_le_mul_of_nonneg_left hprev (by linarith)
        _ = (1 + a) ^ (n + 1) * c := by rw [pow_succ']; ring
  have hpow : (1 + a) ^ n ≤ Real.exp (n * a) := by
    calc
      (1 + a) ^ n ≤ (Real.exp a) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) n
      _ = Real.exp (n * a) := (Real.exp_nat_mul a n).symm
  linarith [mul_le_mul_of_nonneg_right hpow hc]

end DiscreteGronwall

section EulerConvergence

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_drift_le_of_hasDerivAt_on_Icc {f : X × P → X} {θ : P} {x : ℝ → X} {x₀ : X}
    {T L : ℝ} (hL : 0 ≤ L) (hx₀ : x 0 = x₀)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (f (x t, θ)) t)
    (hLip : ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f (x t, θ)‖ ≤ ‖f (x₀, θ)‖ * Real.exp (L * T) := by
  let g : ℝ → X := fun s ↦ x s - x₀
  have hcontx : ContinuousOn x (Icc 0 T) := fun s hs ↦ (hx s hs).continuousAt.continuousWithinAt
  have hcont : ContinuousOn g (Icc 0 T) := hcontx.sub continuousOn_const
  have hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt g (f (x s, θ)) (Ici s) s := fun s hs ↦ by
    simpa [g] using (hx s (Ico_subset_Icc_self hs)).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico 0 T, ‖f (x s, θ)‖ ≤ L * ‖g s‖ + ‖f (x₀, θ)‖ := fun s _ ↦ by
    calc
      ‖f (x s, θ)‖ ≤ ‖f (x s, θ) - f (x₀, θ)‖ + ‖f (x₀, θ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (f (x s, θ) - f (x₀, θ)) (f (x₀, θ))
      _ ≤ L * ‖g s‖ + ‖f (x₀, θ)‖ := by gcongr; exact hLip (x s) x₀
  have hgron : ‖g t‖ ≤ gronwallBound 0 L ‖f (x₀, θ)‖ t := by
    simpa using norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv (by simp [g, hx₀])
      hbound t ht
  have hft : ‖f (x t, θ)‖ ≤ L * gronwallBound 0 L ‖f (x₀, θ)‖ t + ‖f (x₀, θ)‖ := by
    calc
      ‖f (x t, θ)‖ ≤ ‖f (x t, θ) - f (x₀, θ)‖ + ‖f (x₀, θ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (f (x t, θ) - f (x₀, θ)) (f (x₀, θ))
      _ ≤ L * ‖g t‖ + ‖f (x₀, θ)‖ := by gcongr; exact hLip (x t) x₀
      _ ≤ L * gronwallBound 0 L ‖f (x₀, θ)‖ t + ‖f (x₀, θ)‖ := by gcongr
  have hgb_eq : L * gronwallBound 0 L ‖f (x₀, θ)‖ t + ‖f (x₀, θ)‖ =
      ‖f (x₀, θ)‖ * Real.exp (L * t) := by
    rcases eq_or_lt_of_le hL with rfl | hLpos
    · simp [gronwallBound_K0]
    · rw [gronwallBound_of_K_ne_0 hLpos.ne']; field_simp [hLpos.ne']; ring
  rw [hgb_eq] at hft
  exact hft.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)) (norm_nonneg _))

private lemma norm_local_truncation_euler_le {f : X × P → X} {θ : P} {x : ℝ → X} {x₀ : X}
    {T L a b : ℝ} (hL : 0 ≤ L) (hx₀ : x 0 = x₀)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (f (x t, θ)) t)
    (hLip : ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖x b - eulerForwardStep f (b - a) θ (x a)‖ ≤
      (1 / 2 : ℝ) * L * (‖f (x₀, θ)‖ * Real.exp (L * T)) * (b - a) ^ 2 := by
  let M : ℝ := ‖f (x₀, θ)‖ * Real.exp (L * T)
  have hsub : Icc a b ⊆ Icc 0 T := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hb⟩
  have hcont_x : ContinuousOn x (Icc a b) :=
    fun s hs ↦ (hx s (hsub hs)).continuousAt.continuousWithinAt
  have hderiv_x : ∀ s ∈ Ico a b, HasDerivWithinAt x (f (x s, θ)) (Ici s) s :=
    fun s hs ↦ (hx s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt
  have hstep_x : ∀ s ∈ Icc a b, ‖x s - x a‖ ≤ M * (s - a) :=
    norm_image_sub_le_of_norm_deriv_right_le_segment hcont_x hderiv_x
      (fun s hs ↦ norm_drift_le_of_hasDerivAt_on_Icc hL hx₀ hx hLip
        (hsub (Ico_subset_Icc_self hs)))
  let ψ : ℝ → X := fun s ↦ x s - x a - (s - a) • f (x a, θ)
  let B : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * L * M * (s - a) ^ 2
  let B' : ℝ → ℝ := fun s ↦ L * M * (s - a)
  have hcont_ψ : ContinuousOn ψ (Icc a b) :=
    (hcont_x.sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)
  have hderiv_ψ : ∀ s ∈ Ico a b, HasDerivWithinAt ψ (f (x s, θ) - f (x a, θ)) (Ici s) s := by
    intro s hs
    have hd1 := (hx s (hsub (Ico_subset_Icc_self hs))).sub_const (x a)
    have hd2 : HasDerivAt (fun r : ℝ ↦ (r - a) • f (x a, θ)) (f (x a, θ)) s := by
      simpa using ((hasDerivAt_id s).sub_const a).smul_const (f (x a, θ))
    exact (hd1.sub hd2).hasDerivWithinAt
  have hderiv_B : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s ↦ by
    have hd := (((hasDerivAt_id s).sub_const a).fun_pow 2).const_mul ((1 / 2 : ℝ) * L * M)
    refine hd.congr_deriv ?_
    simp only [B', id_eq, Nat.cast_ofNat]; ring
  have hbound_ψ : ∀ s ∈ Ico a b, ‖f (x s, θ) - f (x a, θ)‖ ≤ B' s := fun s hs ↦ by
    calc
      ‖f (x s, θ) - f (x a, θ)‖ ≤ L * ‖x s - x a‖ := hLip (x s) (x a)
      _ ≤ L * (M * (s - a)) := mul_le_mul_of_nonneg_left (hstep_x s (Ico_subset_Icc_self hs)) hL
      _ = B' s := by simp only [B']; ring
  have hψb : ‖ψ b‖ ≤ B b :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary hcont_ψ hderiv_ψ
      (by simp [ψ, B]) hderiv_B hbound_ψ (right_mem_Icc.mpr hab)
  have hrew : x b - eulerForwardStep f (b - a) θ (x a) = ψ b := by
    simp only [ψ, eulerForwardStep_apply]; abel
  rwa [hrew]

/-- Quantitative $O(\tau)$ global node-error bound for explicit forward Euler with arbitrary step
size `0 ≤ τ` satisfying `N * τ ≤ T`, along any solution `x : ℝ → X` of `x'(t) = f(x(t), θ)` on
`[0, T]` with `L`-Lipschitz state drift (`0 ≤ L`). -/
theorem norm_eulerForwardTraj_sub_le_of_step {f : X × P → X} {θ : P} {x : ℝ → X} {x₀ : X}
    {T L τ : ℝ} {N : ℕ} (hτ : 0 ≤ τ) (hNτ : (N : ℝ) * τ ≤ T) (hL : 0 ≤ L) (hx₀ : x 0 = x₀)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (f (x t, θ)) t)
    (hLip : ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    {n : ℕ} (hn : n ≤ N) :
    ‖eulerForwardTraj f τ θ x₀ n - x (n * τ)‖ ≤
      ((1 / 2 : ℝ) * ‖f (x₀, θ)‖ * Real.exp (L * T) * (Real.exp (L * T) - 1)) * τ := by
  let M : ℝ := ‖f (x₀, θ)‖ * Real.exp (L * T)
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  let u : ℕ → ℝ := fun k ↦ ‖eulerForwardTraj f τ θ x₀ k - x (k * τ)‖
  have hu0 : u 0 = 0 := by simp [u, hx₀]
  have hrec : ∀ k < n, u (k + 1) ≤ (1 + L * τ) * u k + (L * τ) * ((1 / 2 : ℝ) * M * τ) := by
    intro k hk
    have hkN : k + 1 ≤ N := Nat.succ_le_of_lt (lt_of_lt_of_le hk hn)
    let ak : ℝ := (k : ℝ) * τ
    let bk : ℝ := ((k + 1 : ℕ) : ℝ) * τ
    have hdiff : bk - ak = τ := by simp only [ak, bk, Nat.cast_add, Nat.cast_one]; ring
    have hloc := norm_local_truncation_euler_le hL hx₀ hx hLip
      (mul_nonneg (Nat.cast_nonneg k) hτ) (by linarith)
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) hτ).trans hNτ)
    rw [hdiff] at hloc
    have hsplit : eulerForwardTraj f τ θ x₀ (k + 1) - x bk =
        (eulerForwardTraj f τ θ x₀ k - x ak) +
          τ • (f (eulerForwardTraj f τ θ x₀ k, θ) - f (x ak, θ)) -
          (x bk - eulerForwardStep f τ θ (x ak)) := by
      simp only [eulerForwardTraj_succ, eulerForwardStep_apply, smul_sub]; abel
    calc
      u (k + 1) ≤ ‖(eulerForwardTraj f τ θ x₀ k - x ak) +
            τ • (f (eulerForwardTraj f τ θ x₀ k, θ) - f (x ak, θ))‖ +
          ‖x bk - eulerForwardStep f τ θ (x ak)‖ := by
        simpa only [u, bk, ← hsplit] using norm_sub_le
          ((eulerForwardTraj f τ θ x₀ k - x ak) +
            τ • (f (eulerForwardTraj f τ θ x₀ k, θ) - f (x ak, θ)))
          (x bk - eulerForwardStep f τ θ (x ak))
      _ ≤ ‖eulerForwardTraj f τ θ x₀ k - x ak‖ +
          ‖τ • (f (eulerForwardTraj f τ θ x₀ k, θ) - f (x ak, θ))‖ +
          ‖x bk - eulerForwardStep f τ θ (x ak)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ u k + τ * (L * u k) + (1 / 2 : ℝ) * L * M * τ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hτ]; gcongr; exact hLip _ _
      _ = (1 + L * τ) * u k + (L * τ) * ((1 / 2 : ℝ) * M * τ) := by ring
  have hgron := discrete_gronwall_mul_exp (mul_nonneg hL hτ) (by positivity) hu0 hrec
  have hexp_le : Real.exp (n * (L * τ)) - 1 ≤ Real.exp (L * T) - 1 := by
    have hnL : (n : ℝ) * (L * τ) ≤ L * T := by
      calc
        (n : ℝ) * (L * τ) = L * ((n : ℝ) * τ) := by ring
        _ ≤ L * ((N : ℝ) * τ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hτ) hL
        _ ≤ L * T := mul_le_mul_of_nonneg_left hNτ hL
    exact sub_le_sub_right (Real.exp_le_exp.mpr hnL) 1
  calc
    u n ≤ (Real.exp (n * (L * τ)) - 1) * ((1 / 2 : ℝ) * M * τ) := hgron
    _ ≤ (Real.exp (L * T) - 1) * ((1 / 2 : ℝ) * M * τ) :=
      mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ = ((1 / 2 : ℝ) * ‖f (x₀, θ)‖ * Real.exp (L * T) * (Real.exp (L * T) - 1)) * τ := by
      simp only [M]; ring

/-- Global $O(T / N)$ convergence bound at every mesh node `n ≤ N` (`0 < N`) for explicit forward
Euler with uniform step size `T / N` (`0 ≤ T`) on a real normed space `X`. -/
theorem norm_eulerForwardTraj_sub_le {f : X × P → X} {θ : P} {x : ℝ → X} {x₀ : X}
    {T L : ℝ} {N : ℕ} (hN : 0 < N) (hT : 0 ≤ T) (hL : 0 ≤ L) (hx₀ : x 0 = x₀)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (f (x t, θ)) t)
    (hLip : ∀ x₁ x₂ : X, ‖f (x₁, θ) - f (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    {n : ℕ} (hn : n ≤ N) :
    ‖eulerForwardTraj f (T / N) θ x₀ n - x (n * (T / N))‖ ≤
      ((1 / 2 : ℝ) * ‖f (x₀, θ)‖ * Real.exp (L * T) * (Real.exp (L * T) - 1)) * (T / N) :=
  norm_eulerForwardTraj_sub_le_of_step (div_nonneg hT (Nat.cast_nonneg N))
    (by rw [mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')]) hL hx₀ hx hLip hn

end EulerConvergence

section EulerGradientFlow

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- As the step count `N + 1` tends to infinity, the terminal explicit forward Euler state with
step size `T / (N + 1)` (`0 ≤ T`) converges in norm on any complete real Hilbert space `X` to the
continuous gradient-flow state `gradientFlowTraj E_fn θ hLip x₀ T`. -/
theorem tendsto_eulerForwardTraj_gradientFlowTraj (E_fn : X → P → ℝ) (θ : P)
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ ↦
      eulerForwardTraj (gradientFlowField E_fn) (T / (N + 1 : ℝ)) θ x₀ (N + 1))
      atTop (𝓝 (gradientFlowTraj E_fn θ hLip x₀ T)) := by
  let L : ℝ := gradientFlowLipschitzConst hLip
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  have hLipL : ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖ :=
    fun x₁ x₂ ↦ by
      simpa [L, dist_eq_norm] using (lipschitzWith_gradientFlowField hLip).dist_le_mul x₁ x₂
  let C : ℝ := (1 / 2 : ℝ) * ‖gradientFlowField E_fn (x₀, θ)‖ * Real.exp (L * T) *
    (Real.exp (L * T) - 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun N : ℕ ↦ C * (T / (N + 1 : ℝ))) (fun N ↦ ?_) ?_
  · have hpos : 0 < N + 1 := Nat.succ_pos N
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by simp
    have hmul : ((N + 1 : ℕ) : ℝ) * (T / ((N + 1 : ℕ) : ℝ)) = T :=
      mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hpos.ne')
    have hbound := norm_eulerForwardTraj_sub_le (N := N + 1) hpos hT hL
      (gradientFlowTraj_zero E_fn θ hLip x₀)
      (fun t _ ↦ hasDerivAt_gradientFlowTraj E_fn θ hLip x₀ t) hLipL le_rfl
    rwa [hmul, hcast] at hbound
  · have hdiv : Tendsto (fun N : ℕ ↦ T / (N + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [mul_zero] using hdiv.const_mul C

end EulerGradientFlow

/-! ### 2. Discrete Bolza Control Cost and Exact Back-Propagation Adjoint Identity -/

section DiscreteCostBasic

variable {X P : Type*} [AddCommMonoid X] [Module ℝ X]

/-- Discretized Bolza parameter-learning objective
`J_N(θ) = Φ(x_N) + τ * ∑ t < N, r(x_t, θ)` along the `N`-step explicit forward Euler trajectory
starting at `x₀`. -/
noncomputable def discreteControlCost (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (N : ℕ) (x₀ : X) (θ : P) : ℝ :=
  Φ (eulerForwardTraj f τ θ x₀ N) + τ * ∑ t ∈ Finset.range N, r (eulerForwardTraj f τ θ x₀ t, θ)

theorem discreteControlCost_def (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (N : ℕ) (x₀ : X) :
    discreteControlCost Φ f r τ N x₀ = fun θ ↦
      Φ (eulerForwardTraj f τ θ x₀ N) +
        τ * ∑ t ∈ Finset.range N, r (eulerForwardTraj f τ θ x₀ t, θ) := rfl

@[simp, grind =]
theorem discreteControlCost_apply (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (N : ℕ) (x₀ : X) (θ : P) :
    discreteControlCost Φ f r τ N x₀ θ =
      Φ (eulerForwardTraj f τ θ x₀ N) +
        τ * ∑ t ∈ Finset.range N, r (eulerForwardTraj f τ θ x₀ t, θ) := rfl

/-- With `N = 0` Euler steps, the discrete Bolza control cost reduces to `Φ x₀`. -/
theorem discreteControlCost_zero_steps (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (x₀ : X) (θ : P) :
    discreteControlCost Φ f r τ 0 x₀ θ = Φ x₀ := by simp

/-- At zero step size `τ = 0`, the discrete Bolza control cost reduces to `Φ x₀`. -/
theorem discreteControlCost_zero_step_size (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (N : ℕ) (x₀ : X) (θ : P) :
    discreteControlCost Φ f r 0 N x₀ θ = Φ x₀ := by simp [eulerForwardTraj_zero_step]

end DiscreteCostBasic

section ForwardSensitivity

variable {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma hasFDerivAt_comp_param_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X × P → E} {γ : P → X} {Dγ : P →L[ℝ] X} {θ : P}
    (hg : Differentiable ℝ g) (hγ : HasFDerivAt γ Dγ θ) :
    HasFDerivAt (fun η ↦ g (γ η, η))
      ((fderiv ℝ (fun y ↦ g (y, θ)) (γ θ)).comp Dγ + fderiv ℝ (fun η ↦ g (γ θ, η)) θ) θ := by
  have hgx : HasFDerivAt (fun y ↦ g (y, θ))
      ((fderiv ℝ g (γ θ, θ)).comp (ContinuousLinearMap.inl ℝ X P)) (γ θ) :=
    (hg (γ θ, θ)).hasFDerivAt.comp (γ θ) (hasFDerivAt_prodMk_left (γ θ) θ)
  have hgθ : HasFDerivAt (fun η ↦ g (γ θ, η))
      ((fderiv ℝ g (γ θ, θ)).comp (ContinuousLinearMap.inr ℝ X P)) θ :=
    (hg (γ θ, θ)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_right (γ θ) θ)
  have hpair : HasFDerivAt (fun η ↦ (γ η, η)) (Dγ.prod (ContinuousLinearMap.id ℝ P)) θ :=
    hγ.prodMk (hasFDerivAt_id θ)
  have hcomp : HasFDerivAt (fun η ↦ g (γ η, η))
      ((fderiv ℝ g (γ θ, θ)).comp (Dγ.prod (ContinuousLinearMap.id ℝ P))) θ :=
    HasFDerivAt.comp (g := g) (f := fun η ↦ (γ η, η)) θ (hg (γ θ, θ)).hasFDerivAt hpair
  refine hcomp.congr_fderiv ?_
  ext u
  rw [hgx.fderiv, hgθ.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add]
  congr 1
  ext <;> simp

/-- Linearized forward parameter-sensitivity operator `D_θ x_t : P →L[ℝ] X` of the explicit Euler
state trajectory `η ↦ eulerForwardTraj f τ η x₀ t` at `θ`. -/
noncomputable def eulerForwardSensitivity (f : X × P → X) (τ : ℝ) (θ : P) (x₀ : X) :
    ℕ → (P →L[ℝ] X)
  | 0 => 0
  | t + 1 =>
    let xt := eulerForwardTraj f τ θ x₀ t
    let Dt := eulerForwardSensitivity f τ θ x₀ t
    Dt + τ • ((fderiv ℝ (fun y ↦ f (y, θ)) xt).comp Dt + fderiv ℝ (fun η ↦ f (xt, η)) θ)

theorem eulerForwardSensitivity_def (f : X × P → X) (τ : ℝ) (θ : P) (x₀ : X) (t : ℕ) :
    eulerForwardSensitivity f τ θ x₀ t =
      Nat.rec 0 (fun j Dj ↦
        let xj := eulerForwardTraj f τ θ x₀ j
        Dj + τ • ((fderiv ℝ (fun y ↦ f (y, θ)) xj).comp Dj +
          fderiv ℝ (fun η ↦ f (xj, η)) θ)) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [eulerForwardSensitivity, ih]

@[simp, grind =]
theorem eulerForwardSensitivity_zero (f : X × P → X) (τ : ℝ) (θ : P) (x₀ : X) :
    eulerForwardSensitivity f τ θ x₀ 0 = 0 := rfl

@[simp, grind =]
theorem eulerForwardSensitivity_succ (f : X × P → X) (τ : ℝ) (θ : P) (x₀ : X) (t : ℕ) :
    eulerForwardSensitivity f τ θ x₀ (t + 1) =
      eulerForwardSensitivity f τ θ x₀ t +
        τ • ((fderiv ℝ (fun y ↦ f (y, θ)) (eulerForwardTraj f τ θ x₀ t)).comp
          (eulerForwardSensitivity f τ θ x₀ t) +
          fderiv ℝ (fun η ↦ f (eulerForwardTraj f τ θ x₀ t, η)) θ) := rfl

/-- Fréchet differentiability of the explicit forward Euler trajectory `η ↦ x_t(η)` with respect to
the control parameter `θ` on arbitrary real normed spaces `X` and `P`. -/
theorem hasFDerivAt_eulerForwardTraj {f : X × P → X} (τ : ℝ) (θ : P) (x₀ : X)
    (hf : Differentiable ℝ f) (t : ℕ) :
    HasFDerivAt (fun η ↦ eulerForwardTraj f τ η x₀ t)
      (eulerForwardSensitivity f τ θ x₀ t) θ := by
  induction t with
  | zero => simpa using hasFDerivAt_const x₀ θ
  | succ t ih =>
    exact ih.fun_add ((hasFDerivAt_comp_param_prod hf ih).fun_const_smul τ)

end ForwardSensitivity

section DiscreteBackprop

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Exact discrete Pontryagin adjoint (co-state) trajectory `p_t` defined backward from terminal
horizon `N` by `p_N = -∇Φ(x_N)` and `p_t = p_{t+1} + τ • ∇_x H(x_t; p_{t+1}; θ)` for `t < N`. -/
noncomputable def discreteAdjointTraj (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (N : ℕ) (x : ℕ → X) (θ : P) (t : ℕ) : X :=
  if t < N then
    let p_next := discreteAdjointTraj Φ f r τ N x θ (t + 1)
    p_next + τ • gradient (fun y ↦ controlHamiltonian f r y p_next θ) (x t)
  else
    -gradient Φ (x N)
termination_by N - t

theorem discreteAdjointTraj_def (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (N : ℕ) (x : ℕ → X) (θ : P) (t : ℕ) :
    discreteAdjointTraj Φ f r τ N x θ t =
      if t < N then
        let p_next := discreteAdjointTraj Φ f r τ N x θ (t + 1)
        p_next + τ • gradient (fun y ↦ controlHamiltonian f r y p_next θ) (x t)
      else -gradient Φ (x N) := by
  rw [discreteAdjointTraj]

@[simp, grind =]
theorem discreteAdjointTraj_terminal (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (N : ℕ) (x : ℕ → X) (θ : P) :
    discreteAdjointTraj Φ f r τ N x θ N = -gradient Φ (x N) := by
  rw [discreteAdjointTraj_def, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl N h).elim]

/-- For any index `t ≥ N`, `discreteAdjointTraj` equals the terminal co-state `-∇Φ(x_N)`. -/
theorem discreteAdjointTraj_of_ge (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (N : ℕ) (x : ℕ → X) (θ : P) {t : ℕ} (ht : N ≤ t) :
    discreteAdjointTraj Φ f r τ N x θ t = -gradient Φ (x N) := by
  rw [discreteAdjointTraj_def, ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr ht) h).elim]

/-- Backward co-state recurrence `p_t = p_{t+1} + τ • ∇_x H(x_t; p_{t+1}; θ)` for `t < N`. -/
theorem discreteAdjointTraj_of_lt (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (N : ℕ) (x : ℕ → X) (θ : P) {t : ℕ} (ht : t < N) :
    discreteAdjointTraj Φ f r τ N x θ t =
      discreteAdjointTraj Φ f r τ N x θ (t + 1) +
        τ • gradient (fun y ↦
          controlHamiltonian f r y (discreteAdjointTraj Φ f r τ N x θ (t + 1)) θ) (x t) := by
  rw [discreteAdjointTraj_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- At zero step size `τ = 0`, the discrete adjoint trajectory is constant at `-∇Φ(x_N)`. -/
theorem discreteAdjointTraj_zero_step (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (N : ℕ) (x : ℕ → X) (θ : P) (t : ℕ) :
    discreteAdjointTraj Φ f r 0 N x θ t = -gradient Φ (x N) := by
  by_cases ht : t < N
  · rw [discreteAdjointTraj_of_lt Φ f r 0 N x θ ht, zero_smul, add_zero]
    exact discreteAdjointTraj_zero_step Φ f r N x θ (t + 1)
  · exact discreteAdjointTraj_of_ge Φ f r 0 N x θ (le_of_not_gt ht)
termination_by N - t

end DiscreteBackprop

section DiscreteBackpropHilbert

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Exact discrete back-propagation `HasGradientAt` theorem on complete real Hilbert spaces `X`
and `P`: the parameter gradient of the `N`-step discrete Bolza cost equals `-τ` times the sum of
Hamiltonian parameter gradients along the forward Euler states `x_t` and shifted discrete adjoints
`p_{t+1}`. -/
theorem hasGradientAt_discreteControlCost {Φ : X → ℝ} {f : X × P → X} {r : X × P → ℝ}
    (τ : ℝ) (N : ℕ) (x₀ : X) {θ : P}
    (hf : Differentiable ℝ f) (hr : Differentiable ℝ r)
    (hΦ : DifferentiableAt ℝ Φ (eulerForwardTraj f τ θ x₀ N)) :
    HasGradientAt (discreteControlCost Φ f r τ N x₀)
      (-τ • ∑ t ∈ Finset.range N,
        gradient (fun η ↦ controlHamiltonian f r (eulerForwardTraj f τ θ x₀ t)
          (discreteAdjointTraj Φ f r τ N (eulerForwardTraj f τ θ x₀) θ (t + 1)) η) θ) θ := by
  let x : ℕ → X := eulerForwardTraj f τ θ x₀
  let p : ℕ → X := discreteAdjointTraj Φ f r τ N x θ
  let DX : ℕ → (P →L[ℝ] X) := eulerForwardSensitivity f τ θ x₀
  have hfx : ∀ z : X, DifferentiableAt ℝ (fun y ↦ f (y, θ)) z := fun z ↦
    ((hf (z, θ)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z θ)).differentiableAt
  have hfθ : ∀ z : X, DifferentiableAt ℝ (fun η ↦ f (z, η)) θ := fun z ↦
    ((hf (z, θ)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_right z θ)).differentiableAt
  have hrx : ∀ z : X, DifferentiableAt ℝ (fun y ↦ r (y, θ)) z := fun z ↦
    ((hr (z, θ)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z θ)).differentiableAt
  have hrθ : ∀ z : X, DifferentiableAt ℝ (fun η ↦ r (z, η)) θ := fun z ↦
    ((hr (z, θ)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_right z θ)).differentiableAt
  have hdΦ : HasFDerivAt (fun η ↦ Φ (eulerForwardTraj f τ η x₀ N))
      ((toDual ℝ X (gradient Φ (x N))).comp (DX N)) θ :=
    hΦ.hasGradientAt.hasFDerivAt.comp θ (hasFDerivAt_eulerForwardTraj τ θ x₀ hf N)
  have hdsum : HasFDerivAt (fun η ↦ ∑ t ∈ Finset.range N, r (eulerForwardTraj f τ η x₀ t, η))
      (∑ t ∈ Finset.range N,
        ((fderiv ℝ (fun y ↦ r (y, θ)) (x t)).comp (DX t) + fderiv ℝ (fun η ↦ r (x t, η)) θ)) θ :=
    HasFDerivAt.fun_sum fun t _ ↦
      hasFDerivAt_comp_param_prod hr (hasFDerivAt_eulerForwardTraj τ θ x₀ hf t)
  have hdJ : HasFDerivAt (discreteControlCost Φ f r τ N x₀)
      ((toDual ℝ X (gradient Φ (x N))).comp (DX N) +
        τ • ∑ t ∈ Finset.range N,
          ((fderiv ℝ (fun y ↦ r (y, θ)) (x t)).comp (DX t) +
            fderiv ℝ (fun η ↦ r (x t, η)) θ)) θ :=
    hdΦ.fun_add (hdsum.fun_const_smul τ)
  have hpair : ∀ k ≤ N, ∀ u : P,
      inner ℝ (p k) (DX k u) -
        ∑ t ∈ Finset.range k, τ * inner ℝ (gradient (fun y ↦ r (y, θ)) (x t)) (DX t u) =
      ∑ t ∈ Finset.range k,
        τ * inner ℝ ((fderiv ℝ (fun η ↦ f (x t, η)) θ).adjoint (p (t + 1))) u := by
    intro k hk u
    induction k with
    | zero => simp [DX]
    | succ k ih =>
      have hk_lt : k < N := hk
      have ihk := ih (Nat.le_of_lt hk_lt)
      have hpk : p k = p (k + 1) + τ •
          ((fderiv ℝ (fun y ↦ f (y, θ)) (x k)).adjoint (p (k + 1)) -
            gradient (fun y ↦ r (y, θ)) (x k)) := by
        simp only [p, discreteAdjointTraj_of_lt Φ f r τ N x θ hk_lt,
          gradient_controlHamiltonian_state (p (k + 1)) (hfx (x k)) (hrx (x k))]
      have hDXk : DX (k + 1) u = DX k u + τ •
          (fderiv ℝ (fun y ↦ f (y, θ)) (x k) (DX k u) + fderiv ℝ (fun η ↦ f (x k, η)) θ u) := by
        simp [DX, x]
      have hstep : inner ℝ (p (k + 1)) (DX (k + 1) u) - inner ℝ (p k) (DX k u) =
          τ * inner ℝ ((fderiv ℝ (fun η ↦ f (x k, η)) θ).adjoint (p (k + 1))) u +
            τ * inner ℝ (gradient (fun y ↦ r (y, θ)) (x k)) (DX k u) := by
        rw [hDXk, hpk]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          inner_sub_left, RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left]
        ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hdJ.congr_fderiv ?_
  ext u
  have hpairN := hpair N le_rfl u
  have hpN : gradient Φ (x N) = -p N := by simp [p]
  have hrx_app : ∀ t : ℕ, (fderiv ℝ (fun y ↦ r (y, θ)) (x t)) (DX t u) =
      inner ℝ (gradient (fun y ↦ r (y, θ)) (x t)) (DX t u) := fun t ↦ by
    rw [(hrx (x t)).hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply]
  have hrθ_app : ∀ t : ℕ, (fderiv ℝ (fun η ↦ r (x t, η)) θ) u =
      inner ℝ (gradient (fun η ↦ r (x t, η)) θ) u := fun t ↦ by
    rw [(hrθ (x t)).hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
    toDual_apply_apply, hpN, inner_neg_left, inner_smul_left, sum_inner, RCLike.conj_to_real,
    smul_eq_mul, Finset.mul_sum, hrx_app, hrθ_app]
  have hgradH : ∀ t ∈ Finset.range N,
      -τ * inner ℝ (gradient (fun η ↦ controlHamiltonian f r (x t) (p (t + 1)) η) θ) u =
        -τ * (inner ℝ ((fderiv ℝ (fun η ↦ f (x t, η)) θ).adjoint (p (t + 1))) u -
          inner ℝ (gradient (fun η ↦ r (x t, η)) θ) u) := fun t _ ↦ by
    rw [gradient_controlHamiltonian_param (p (t + 1)) (hfθ (x t)) (hrθ (x t)), inner_sub_left]
  change -inner ℝ (p N) (DX N u) +
      ∑ i ∈ Finset.range N,
        τ * (inner ℝ (gradient (fun y ↦ r (y, θ)) (x i)) (DX i u) +
          inner ℝ (gradient (fun η ↦ r (x i, η)) θ) u) =
    ∑ t ∈ Finset.range N,
      -τ * inner ℝ (gradient (fun η ↦ controlHamiltonian f r (x t) (p (t + 1)) η) θ) u
  rw [Finset.sum_congr rfl hgradH]
  have hlin : ∀ a b : ℝ, -τ * (a - b) = -(τ * a) + τ * b := fun a b ↦ by ring
  simp only [mul_add, hlin, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

/-- Exact discrete back-propagation gradient formula on complete real Hilbert spaces `X` and `P`:
`∇_θ J_N(θ) = -τ • ∑ t < N, ∇_θ H(x_t; p_{t+1}; θ)`. -/
theorem gradient_discreteControlCost {Φ : X → ℝ} {f : X × P → X} {r : X × P → ℝ}
    (τ : ℝ) (N : ℕ) (x₀ : X) {θ : P}
    (hf : Differentiable ℝ f) (hr : Differentiable ℝ r)
    (hΦ : DifferentiableAt ℝ Φ (eulerForwardTraj f τ θ x₀ N)) :
    gradient (discreteControlCost Φ f r τ N x₀) θ =
      -τ • ∑ t ∈ Finset.range N,
        gradient (fun η ↦ controlHamiltonian f r (eulerForwardTraj f τ θ x₀ t)
          (discreteAdjointTraj Φ f r τ N (eulerForwardTraj f τ θ x₀) θ (t + 1)) η) θ :=
  (hasGradientAt_discreteControlCost τ N x₀ hf hr hΦ).gradient

end DiscreteBackpropHilbert

/-! ### 3. Symplectic Backward Verlet Sweep, Frozen-Control Reduction, and Literal Discrepancy -/

section BackwardTelescopingHelper

private lemma backward_param_eq_sum_Ico {P : Type*} [AddCommGroup P] [Module ℝ P]
    (θ_seq g : ℕ → P) (θ_prev : P) (η : ℝ) (N : ℕ)
    (hge : ∀ j, N ≤ j → θ_seq j = θ_prev)
    (hlt : ∀ j < N, θ_seq j = θ_seq (j + 1) + η • g j) (t : ℕ) :
    θ_seq t = θ_prev + η • ∑ j ∈ Finset.Ico t N, g j := by
  by_cases ht : t < N
  · have ih := backward_param_eq_sum_Ico θ_seq g θ_prev η N hge hlt (t + 1)
    rw [hlt t ht, ih, Finset.sum_eq_sum_Ico_succ_bot ht, smul_add]
    abel
  · have hN : N ≤ t := le_of_not_gt ht
    rw [hge t hN, Finset.Ico_eq_empty_of_le hN]
    simp
termination_by N - t

end BackwardTelescopingHelper

section VerletBackwardConsistent

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Single consistent symplectic / semi-implicit backward Euler–Verlet step updating the reverse
augmented state `(p_{t+1}, θ̄_{t+1})` at forward state `x_t` with time step `τ` and control step
`η`: first `θ̄_t = θ̄_{t+1} + η • ∇_θ H(x_t; p_{t+1}; θ̄_{t+1})`, then
`p_t = p_{t+1} + τ • ∇_x H(x_t; p_{t+1}; θ̄_t)`. -/
noncomputable def verletBackwardStep (f : X × P → X) (r : X × P → ℝ) (τ η : ℝ) (x_t : X)
    (s : X × P) : X × P :=
  let θ_curr := s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) s.2
  let p_curr := s.1 + τ • gradient (fun y ↦ controlHamiltonian f r y s.1 θ_curr) x_t
  (p_curr, θ_curr)

theorem verletBackwardStep_def (f : X × P → X) (r : X × P → ℝ) (τ η : ℝ) (x_t : X) :
    verletBackwardStep f r τ η x_t = fun s ↦
      let θ_curr := s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) s.2
      let p_curr := s.1 + τ • gradient (fun y ↦ controlHamiltonian f r y s.1 θ_curr) x_t
      (p_curr, θ_curr) := rfl

@[simp, grind =]
theorem verletBackwardStep_apply (f : X × P → X) (r : X × P → ℝ) (τ η : ℝ) (x_t : X)
    (s : X × P) :
    verletBackwardStep f r τ η x_t s =
      (s.1 + τ • gradient (fun y ↦
        controlHamiltonian f r y s.1
          (s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) s.2)) x_t,
       s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) s.2) := rfl

/-- Consistent backward Verlet sweep `(p_t, θ̄_t)` from terminal horizon `N` (`(-∇Φ(x_N), θ_prev)`)
down to `0` along a discrete state trajectory `x : ℕ → X`. -/
noncomputable def verletBackwardSweep (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) (t : ℕ) : X × P :=
  if t < N then
    verletBackwardStep f r τ η (x t) (verletBackwardSweep Φ f r τ η N x θ_prev (t + 1))
  else
    (-gradient Φ (x N), θ_prev)
termination_by N - t

theorem verletBackwardSweep_def (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) (t : ℕ) :
    verletBackwardSweep Φ f r τ η N x θ_prev t =
      if t < N then
        verletBackwardStep f r τ η (x t) (verletBackwardSweep Φ f r τ η N x θ_prev (t + 1))
      else (-gradient Φ (x N), θ_prev) := by
  rw [verletBackwardSweep]

@[simp, grind =]
theorem verletBackwardSweep_terminal (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) :
    verletBackwardSweep Φ f r τ η N x θ_prev N = (-gradient Φ (x N), θ_prev) := by
  rw [verletBackwardSweep_def, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl N h).elim]

/-- For any index `t ≥ N`, `verletBackwardSweep` equals the terminal pair `(-∇Φ(x_N), θ_prev)`. -/
theorem verletBackwardSweep_of_ge (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) {t : ℕ} (ht : N ≤ t) :
    verletBackwardSweep Φ f r τ η N x θ_prev t = (-gradient Φ (x N), θ_prev) := by
  rw [verletBackwardSweep_def, ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr ht) h).elim]

/-- Single backward Verlet recurrence step of `verletBackwardSweep` for `t < N`. -/
theorem verletBackwardSweep_of_lt (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) {t : ℕ} (ht : t < N) :
    verletBackwardSweep Φ f r τ η N x θ_prev t =
      verletBackwardStep f r τ η (x t) (verletBackwardSweep Φ f r τ η N x θ_prev (t + 1)) := by
  rw [verletBackwardSweep_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- Single outer training update `θ_{k-1} ↦ θ_k = θ̄^k_0` of the discretized Method of Successive
Approximations with backward control flow (combining the `N`-step explicit Euler forward pass with
the consistent backward Verlet sweep). -/
noncomputable def discretizedMSAStep (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x₀ : X) (θ_prev : P) : P :=
  (verletBackwardSweep Φ f r τ η N (eulerForwardTraj f τ θ_prev x₀) θ_prev 0).2

theorem discretizedMSAStep_def (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x₀ : X) :
    discretizedMSAStep Φ f r τ η N x₀ = fun θ_prev ↦
      (verletBackwardSweep Φ f r τ η N (eulerForwardTraj f τ θ_prev x₀) θ_prev 0).2 := rfl

@[simp, grind =]
theorem discretizedMSAStep_apply (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x₀ : X) (θ_prev : P) :
    discretizedMSAStep Φ f r τ η N x₀ θ_prev =
      (verletBackwardSweep Φ f r τ η N (eulerForwardTraj f τ θ_prev x₀) θ_prev 0).2 := rfl

/-- Multi-iteration outer parameter sequence `θ^0, θ^1, …, θ^k, …` of the discretized MSA scheme
with iteration-dependent time-step schedule `τ : ℕ → ℝ` and control-step schedule `η : ℕ → ℝ`. -/
noncomputable def discretizedMSAIter (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℕ → ℝ) (N : ℕ) (x₀ : X) (θ₀ : P) : ℕ → P
  | 0 => θ₀
  | k + 1 => discretizedMSAStep Φ f r (τ k) (η k) N x₀ (discretizedMSAIter Φ f r τ η N x₀ θ₀ k)

theorem discretizedMSAIter_def (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℕ → ℝ) (N : ℕ) (x₀ : X) (θ₀ : P) (k : ℕ) :
    discretizedMSAIter Φ f r τ η N x₀ θ₀ k =
      Nat.rec θ₀ (fun j θj ↦ discretizedMSAStep Φ f r (τ j) (η j) N x₀ θj) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [discretizedMSAIter, ih]

@[simp, grind =]
theorem discretizedMSAIter_zero (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℕ → ℝ) (N : ℕ) (x₀ : X) (θ₀ : P) :
    discretizedMSAIter Φ f r τ η N x₀ θ₀ 0 = θ₀ := rfl

@[simp, grind =]
theorem discretizedMSAIter_succ (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℕ → ℝ) (N : ℕ) (x₀ : X) (θ₀ : P) (k : ℕ) :
    discretizedMSAIter Φ f r τ η N x₀ θ₀ (k + 1) =
      discretizedMSAStep Φ f r (τ k) (η k) N x₀ (discretizedMSAIter Φ f r τ η N x₀ θ₀ k) := rfl

/-- Under constant step sizes `τ` and `η`, `k` outer iterations of `discretizedMSAIter` coincide
with the `k`-fold iterate `(discretizedMSAStep Φ f r τ η N x₀)^[k] θ₀`. -/
theorem discretizedMSAIter_const_eq_iterate (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x₀ : X) (θ₀ : P) (k : ℕ) :
    discretizedMSAIter Φ f r (fun _ ↦ τ) (fun _ ↦ η) N x₀ θ₀ k =
      (discretizedMSAStep Φ f r τ η N x₀)^[k] θ₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [discretizedMSAIter_succ, ih, Function.iterate_succ_apply']

/-- Partial telescoping sum representation of the intermediate control parameter `θ̄_t` on
`Finset.Ico t N` along `verletBackwardSweep`. -/
theorem verletBackwardSweep_snd_eq_sum_Ico (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) (t : ℕ) :
    (verletBackwardSweep Φ f r τ η N x θ_prev t).2 =
      θ_prev + η • ∑ j ∈ Finset.Ico t N,
        gradient (fun ξ ↦ controlHamiltonian f r (x j)
          (verletBackwardSweep Φ f r τ η N x θ_prev (j + 1)).1 ξ)
          (verletBackwardSweep Φ f r τ η N x θ_prev (j + 1)).2 :=
  backward_param_eq_sum_Ico
    (fun j ↦ (verletBackwardSweep Φ f r τ η N x θ_prev j).2)
    (fun j ↦ gradient (fun ξ ↦ controlHamiltonian f r (x j)
      (verletBackwardSweep Φ f r τ η N x θ_prev (j + 1)).1 ξ)
      (verletBackwardSweep Φ f r τ η N x θ_prev (j + 1)).2)
    θ_prev η N
    (fun j hj ↦ by rw [verletBackwardSweep_of_ge Φ f r τ η N x θ_prev hj])
    (fun j hj ↦ by rw [verletBackwardSweep_of_lt Φ f r τ η N x θ_prev hj, verletBackwardStep_apply])
    t

/-- Telescoping control-sum identity at `t = 0` for `verletBackwardSweep`: the output parameter
equals `θ_prev` plus `η` times the sum of Hamiltonian parameter gradients evaluated along the
evolving reverse augmented trajectory `(p_{t+1}, θ̄_{t+1})`. -/
theorem verletBackwardSweep_zero_snd_eq_sum (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) :
    (verletBackwardSweep Φ f r τ η N x θ_prev 0).2 =
      θ_prev + η • ∑ t ∈ Finset.range N,
        gradient (fun ξ ↦ controlHamiltonian f r (x t)
          (verletBackwardSweep Φ f r τ η N x θ_prev (t + 1)).1 ξ)
          (verletBackwardSweep Φ f r τ η N x θ_prev (t + 1)).2 := by
  rw [verletBackwardSweep_snd_eq_sum_Ico, Nat.Ico_zero_eq_range]

/-- At zero control step size `η = 0`, `verletBackwardSweep` keeps the parameter fixed at `θ_prev`
and reproduces `discreteAdjointTraj` exactly at every index `t` (in particular for all `t ≤ N`). -/
@[simp, grind =]
theorem verletBackwardSweep_zero_control_step (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) (t : ℕ) :
    verletBackwardSweep Φ f r τ 0 N x θ_prev t =
      (discreteAdjointTraj Φ f r τ N x θ_prev t, θ_prev) := by
  by_cases ht : t < N
  · have ih := verletBackwardSweep_zero_control_step Φ f r τ N x θ_prev (t + 1)
    rw [verletBackwardSweep_of_lt Φ f r τ 0 N x θ_prev ht,
      discreteAdjointTraj_of_lt Φ f r τ N x θ_prev ht, ih]
    simp
  · have hge : N ≤ t := le_of_not_gt ht
    rw [verletBackwardSweep_of_ge Φ f r τ 0 N x θ_prev hge,
      discreteAdjointTraj_of_ge Φ f r τ N x θ_prev hge]
termination_by N - t

/-- At zero control step size `η = 0`, `discretizedMSAStep` leaves `θ_prev` unchanged. -/
theorem discretizedMSAStep_zero_control_step (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ : ℝ) (N : ℕ) (x₀ : X) (θ_prev : P) :
    discretizedMSAStep Φ f r τ 0 N x₀ θ_prev = θ_prev := by simp

end VerletBackwardConsistent

section FrozenControlReduction

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Single backward step of the frozen-control reverse augmented system (evaluating both `∇_θ H`
and `∇_x H` at the frozen initial guess `θ_prev` rather than the evolving `θ̄_t`). -/
noncomputable def frozenBackwardStep (f : X × P → X) (r : X × P → ℝ) (τ η : ℝ) (θ_prev : P)
    (x_t : X) (s : X × P) : X × P :=
  (s.1 + τ • gradient (fun y ↦ controlHamiltonian f r y s.1 θ_prev) x_t,
   s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) θ_prev)

theorem frozenBackwardStep_def (f : X × P → X) (r : X × P → ℝ) (τ η : ℝ) (θ_prev : P) (x_t : X) :
    frozenBackwardStep f r τ η θ_prev x_t = fun s ↦
      (s.1 + τ • gradient (fun y ↦ controlHamiltonian f r y s.1 θ_prev) x_t,
       s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) θ_prev) := rfl

@[simp, grind =]
theorem frozenBackwardStep_apply (f : X × P → X) (r : X × P → ℝ) (τ η : ℝ) (θ_prev : P)
    (x_t : X) (s : X × P) :
    frozenBackwardStep f r τ η θ_prev x_t s =
      (s.1 + τ • gradient (fun y ↦ controlHamiltonian f r y s.1 θ_prev) x_t,
       s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) θ_prev) := rfl

/-- Backward sweep of the frozen-control reverse augmented system from terminal state
`(-∇Φ(x_N), θ_prev)` down to `0`. -/
noncomputable def frozenBackwardSweep (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) (t : ℕ) : X × P :=
  if t < N then
    frozenBackwardStep f r τ η θ_prev (x t) (frozenBackwardSweep Φ f r τ η N x θ_prev (t + 1))
  else
    (-gradient Φ (x N), θ_prev)
termination_by N - t

theorem frozenBackwardSweep_def (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) (t : ℕ) :
    frozenBackwardSweep Φ f r τ η N x θ_prev t =
      if t < N then
        frozenBackwardStep f r τ η θ_prev (x t)
          (frozenBackwardSweep Φ f r τ η N x θ_prev (t + 1))
      else (-gradient Φ (x N), θ_prev) := by
  rw [frozenBackwardSweep]

@[simp, grind =]
theorem frozenBackwardSweep_terminal (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) :
    frozenBackwardSweep Φ f r τ η N x θ_prev N = (-gradient Φ (x N), θ_prev) := by
  rw [frozenBackwardSweep_def, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl N h).elim]

/-- For any index `t ≥ N`, `frozenBackwardSweep` equals `(-∇Φ(x_N), θ_prev)`. -/
theorem frozenBackwardSweep_of_ge (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) {t : ℕ} (ht : N ≤ t) :
    frozenBackwardSweep Φ f r τ η N x θ_prev t = (-gradient Φ (x N), θ_prev) := by
  rw [frozenBackwardSweep_def, ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr ht) h).elim]

/-- Single backward recurrence step of `frozenBackwardSweep` for `t < N`. -/
theorem frozenBackwardSweep_of_lt (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) {t : ℕ} (ht : t < N) :
    frozenBackwardSweep Φ f r τ η N x θ_prev t =
      frozenBackwardStep f r τ η θ_prev (x t)
        (frozenBackwardSweep Φ f r τ η N x θ_prev (t + 1)) := by
  rw [frozenBackwardSweep_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- In the frozen-control backward sweep, the co-state component equals `discreteAdjointTraj` for
every control step size `η` and every index `t`. -/
@[simp, grind =]
theorem frozenBackwardSweep_fst_eq_discreteAdjointTraj (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) (t : ℕ) :
    (frozenBackwardSweep Φ f r τ η N x θ_prev t).1 =
      discreteAdjointTraj Φ f r τ N x θ_prev t := by
  by_cases ht : t < N
  · have ih := frozenBackwardSweep_fst_eq_discreteAdjointTraj Φ f r τ η N x θ_prev (t + 1)
    rw [frozenBackwardSweep_of_lt Φ f r τ η N x θ_prev ht,
      discreteAdjointTraj_of_lt Φ f r τ N x θ_prev ht, frozenBackwardStep_apply, ih]
  · have hge : N ≤ t := le_of_not_gt ht
    rw [frozenBackwardSweep_of_ge Φ f r τ η N x θ_prev hge,
      discreteAdjointTraj_of_ge Φ f r τ N x θ_prev hge]
termination_by N - t

/-- Telescoping control-sum formula for `frozenBackwardSweep` at `t = 0`. -/
theorem frozenBackwardSweep_zero_snd_eq_sum (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) :
    (frozenBackwardSweep Φ f r τ η N x θ_prev 0).2 =
      θ_prev + η • ∑ t ∈ Finset.range N,
        gradient (fun ξ ↦ controlHamiltonian f r (x t)
          (discreteAdjointTraj Φ f r τ N x θ_prev (t + 1)) ξ) θ_prev := by
  rw [← Nat.Ico_zero_eq_range]
  exact backward_param_eq_sum_Ico
    (fun j ↦ (frozenBackwardSweep Φ f r τ η N x θ_prev j).2)
    (fun j ↦ gradient (fun ξ ↦ controlHamiltonian f r (x j)
      (discreteAdjointTraj Φ f r τ N x θ_prev (j + 1)) ξ) θ_prev)
    θ_prev η N
    (fun j hj ↦ by rw [frozenBackwardSweep_of_ge Φ f r τ η N x θ_prev hj])
    (fun j hj ↦ by
      rw [frozenBackwardSweep_of_lt Φ f r τ η N x θ_prev hj, frozenBackwardStep_apply,
        frozenBackwardSweep_fst_eq_discreteAdjointTraj]) 0

/-- Frozen-control discrete gradient-descent equivalence: when `θ_prev` is held frozen in the
reverse augmented sweep and `η = α * τ`, the output parameter at `t = 0` equals exact gradient
descent `θ_prev - α • ∇_θ J_N(θ_prev)` on `discreteControlCost`. -/
theorem frozenBackwardSweep_eq_gradient_descent {Φ : X → ℝ} {f : X × P → X} {r : X × P → ℝ}
    (τ α : ℝ) (N : ℕ) (x₀ : X) {θ_prev : P}
    (hf : Differentiable ℝ f) (hr : Differentiable ℝ r)
    (hΦ : DifferentiableAt ℝ Φ (eulerForwardTraj f τ θ_prev x₀ N)) :
    (frozenBackwardSweep Φ f r τ (α * τ) N (eulerForwardTraj f τ θ_prev x₀) θ_prev 0).2 =
      θ_prev - α • gradient (discreteControlCost Φ f r τ N x₀) θ_prev := by
  rw [frozenBackwardSweep_zero_snd_eq_sum, gradient_discreteControlCost τ N x₀ hf hr hΦ,
    mul_smul, neg_smul, smul_neg, sub_neg_eq_add]

end FrozenControlReduction

section VerletBackwardLiteral

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Literal single backward step printed in Section 4.4, Algorithm 3, lines 290–291:
`θ̄_t = θ̄_{t+1} + η • ∇_θ H(x_t; p_{t+1}; θ̄_{t+1})` followed by
`p_t = p_{t+1} - ∇_x H(x_t; p_{t+1}; θ̄_t)` with a minus sign instead of `+ τ •`. -/
noncomputable def verletBackwardStepLiteral (f : X × P → X) (r : X × P → ℝ) (η : ℝ) (x_t : X)
    (s : X × P) : X × P :=
  let θ_curr := s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) s.2
  let p_curr := s.1 - gradient (fun y ↦ controlHamiltonian f r y s.1 θ_curr) x_t
  (p_curr, θ_curr)

theorem verletBackwardStepLiteral_def (f : X × P → X) (r : X × P → ℝ) (η : ℝ) (x_t : X) :
    verletBackwardStepLiteral f r η x_t = fun s ↦
      let θ_curr := s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) s.2
      let p_curr := s.1 - gradient (fun y ↦ controlHamiltonian f r y s.1 θ_curr) x_t
      (p_curr, θ_curr) := rfl

@[simp, grind =]
theorem verletBackwardStepLiteral_apply (f : X × P → X) (r : X × P → ℝ) (η : ℝ) (x_t : X)
    (s : X × P) :
    verletBackwardStepLiteral f r η x_t s =
      (s.1 - gradient (fun y ↦
        controlHamiltonian f r y s.1
          (s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) s.2)) x_t,
       s.2 + η • gradient (fun ξ ↦ controlHamiltonian f r x_t s.1 ξ) s.2) := rfl

/-- Backward sweep from `N` down to `0` iterating `verletBackwardStepLiteral` from terminal pair
`(-∇Φ(x_N), θ_prev)`. -/
noncomputable def verletBackwardSweepLiteral (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) (t : ℕ) : X × P :=
  if t < N then
    verletBackwardStepLiteral f r η (x t) (verletBackwardSweepLiteral Φ f r η N x θ_prev (t + 1))
  else
    (-gradient Φ (x N), θ_prev)
termination_by N - t

theorem verletBackwardSweepLiteral_def (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) (t : ℕ) :
    verletBackwardSweepLiteral Φ f r η N x θ_prev t =
      if t < N then
        verletBackwardStepLiteral f r η (x t)
          (verletBackwardSweepLiteral Φ f r η N x θ_prev (t + 1))
      else (-gradient Φ (x N), θ_prev) := by
  rw [verletBackwardSweepLiteral]

@[simp, grind =]
theorem verletBackwardSweepLiteral_terminal (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) :
    verletBackwardSweepLiteral Φ f r η N x θ_prev N = (-gradient Φ (x N), θ_prev) := by
  rw [verletBackwardSweepLiteral_def, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl N h).elim]

/-- For any index `t ≥ N`, `verletBackwardSweepLiteral` equals `(-∇Φ(x_N), θ_prev)`. -/
theorem verletBackwardSweepLiteral_of_ge (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) {t : ℕ} (ht : N ≤ t) :
    verletBackwardSweepLiteral Φ f r η N x θ_prev t = (-gradient Φ (x N), θ_prev) := by
  rw [verletBackwardSweepLiteral_def, ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr ht) h).elim]

/-- Single backward recurrence step of `verletBackwardSweepLiteral` for `t < N`. -/
theorem verletBackwardSweepLiteral_of_lt (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) {t : ℕ} (ht : t < N) :
    verletBackwardSweepLiteral Φ f r η N x θ_prev t =
      verletBackwardStepLiteral f r η (x t)
        (verletBackwardSweepLiteral Φ f r η N x θ_prev (t + 1)) := by
  rw [verletBackwardSweepLiteral_def, ite_eq_left_iff.mpr fun h ↦ (h ht).elim]

/-- Telescoping control-sum formula for `verletBackwardSweepLiteral` at `t = 0`. -/
theorem verletBackwardSweepLiteral_zero_snd_eq_sum (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (η : ℝ) (N : ℕ) (x : ℕ → X) (θ_prev : P) :
    (verletBackwardSweepLiteral Φ f r η N x θ_prev 0).2 =
      θ_prev + η • ∑ t ∈ Finset.range N,
        gradient (fun ξ ↦ controlHamiltonian f r (x t)
          (verletBackwardSweepLiteral Φ f r η N x θ_prev (t + 1)).1 ξ)
          (verletBackwardSweepLiteral Φ f r η N x θ_prev (t + 1)).2 := by
  rw [← Nat.Ico_zero_eq_range]
  exact backward_param_eq_sum_Ico
    (fun j ↦ (verletBackwardSweepLiteral Φ f r η N x θ_prev j).2)
    (fun j ↦ gradient (fun ξ ↦ controlHamiltonian f r (x j)
      (verletBackwardSweepLiteral Φ f r η N x θ_prev (j + 1)).1 ξ)
      (verletBackwardSweepLiteral Φ f r η N x θ_prev (j + 1)).2)
    θ_prev η N
    (fun j hj ↦ by rw [verletBackwardSweepLiteral_of_ge Φ f r η N x θ_prev hj])
    (fun j hj ↦ by
      rw [verletBackwardSweepLiteral_of_lt Φ f r η N x θ_prev hj, verletBackwardStepLiteral_apply])
    0

/-- For a single time step `N = 1`, the parameter output of `verletBackwardSweepLiteral` coincides
with that of `verletBackwardSweep` for any `τ`, because only the terminal co-state `p_1 = -∇Φ(x_1)`
is used in the parameter update. -/
theorem verletBackwardSweepLiteral_one_step_snd (Φ : X → ℝ) (f : X × P → X) (r : X × P → ℝ)
    (τ η : ℝ) (x : ℕ → X) (θ_prev : P) :
    (verletBackwardSweepLiteral Φ f r η 1 x θ_prev 0).2 =
      (verletBackwardSweep Φ f r τ η 1 x θ_prev 0).2 := by
  rw [verletBackwardSweepLiteral_of_lt Φ f r η 1 x θ_prev Nat.zero_lt_one,
    verletBackwardSweep_of_lt Φ f r τ η 1 x θ_prev Nat.zero_lt_one]
  simp

/-- At `N = 1` with unit step `τ = 1`, the parameter update of `verletBackwardSweepLiteral` agrees
with exact single-step discrete gradient descent `θ_prev - η • ∇_θ J_1(θ_prev)`. -/
theorem verletBackwardSweepLiteral_one_step_eq_gradient_descent {Φ : X → ℝ} {f : X × P → X}
    {r : X × P → ℝ} (η : ℝ) (x₀ : X) {θ_prev : P}
    (hf : Differentiable ℝ f) (hr : Differentiable ℝ r)
    (hΦ : DifferentiableAt ℝ Φ (eulerForwardTraj f 1 θ_prev x₀ 1)) :
    (verletBackwardSweepLiteral Φ f r η 1 (eulerForwardTraj f 1 θ_prev x₀) θ_prev 0).2 =
      θ_prev - η • gradient (discreteControlCost Φ f r 1 1 x₀) θ_prev := by
  rw [verletBackwardSweepLiteral_zero_snd_eq_sum, gradient_discreteControlCost 1 1 x₀ hf hr hΦ]
  simp [sub_eq_add_neg]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 1)` with `N = 2`, `τ = 1`, `η > 0`, identity
forward operator `A = id`, smooth nonnegative quadratic regularizer
`R(y, ξ) = (1 / 2) ‖y - ξ‖ ^ 2`, positive regularization weight `lam > 0`, variational
gradient-flow drift `f = gradientFlowField (variationalEnergy (quadraticFidelity A) R b lam)`,
smooth nonnegative terminal cost `Φ`, and `r = 0`, showing that the literal co-state minus sign
`p_1 = p_2 - ∇_x H` yields an intermediate co-state `p_1` strictly distinct from
`discreteAdjointTraj` and causes both the frozen-control parameter sum
`∑_{t=0}^1 ∇_θ H(x_t, p_{t+1}, θ_prev)` and the literal parameter update to disagree strictly with
exact discrete gradient descent. -/
theorem erratum_discretized_costate_sign_counterexample :
    ∃ (b : EuclideanSpace ℝ (Fin 1)) (lam η : ℝ)
      (Φ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x₀ θ_prev : EuclideanSpace ℝ (Fin 1)),
      let E := EuclideanSpace ℝ (Fin 1)
      let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
      let R : E → E → ℝ := fun y ξ ↦ (1 / 2 : ℝ) * ‖y - ξ‖ ^ 2
      let f : E × E → E := gradientFlowField (variationalEnergy (quadraticFidelity A) R b lam)
      let r : E × E → ℝ := fun _ ↦ 0
      let x : ℕ → E := eulerForwardTraj f 1 θ_prev x₀
      0 < lam ∧ 0 < η ∧
      (∀ y ξ, 0 ≤ R y ξ) ∧ ContDiff ℝ ∞ (fun q : E × E ↦ R q.1 q.2) ∧
      (∀ y, 0 ≤ Φ y) ∧ ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ r ∧
      (verletBackwardSweepLiteral Φ f r η 2 x θ_prev 1).1 ≠
        discreteAdjointTraj Φ f r 1 2 x θ_prev 1 ∧
      (∑ t ∈ Finset.range 2,
        gradient (fun ξ ↦ controlHamiltonian f r (x t)
          (verletBackwardSweepLiteral Φ f r η 2 x θ_prev (t + 1)).1 ξ) θ_prev) ≠
        -gradient (discreteControlCost Φ f r 1 2 x₀) θ_prev ∧
      (verletBackwardSweepLiteral Φ f r η 2 x θ_prev 0).2 ≠
        θ_prev - η • gradient (discreteControlCost Φ f r 1 2 x₀) θ_prev := by
  let E := EuclideanSpace ℝ (Fin 1)
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
  let R : E → E → ℝ := fun y ξ ↦ (1 / 2 : ℝ) * ‖y - ξ‖ ^ 2
  let b : E := 0
  let lam : ℝ := 2
  let η : ℝ := 1
  let Φ : E → ℝ := fun y ↦ quadraticFidelity A y 0
  let f : E × E → E := gradientFlowField (variationalEnergy (quadraticFidelity A) R b lam)
  let r : E × E → ℝ := fun _ ↦ 0
  let x₀ : E := 0
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h1 : (e₀ : Fin 1 → ℝ) 0 = 1 := by simp [e₀]
    have h0 : (e₀ : Fin 1 → ℝ) 0 = 0 := by simp [h]
    linarith
  have hR_smooth : ContDiff ℝ ∞ (fun q : E × E ↦ R q.1 q.2) :=
    contDiff_const.mul ((contDiff_fst.sub contDiff_snd).norm_sq ℝ)
  have hE_smooth : ContDiff ℝ (∞ + 1)
      (fun q : E × E ↦ variationalEnergy (quadraticFidelity A) R b lam q.1 q.2) := by
    change ContDiff ℝ ∞ _
    exact contDiff_variationalEnergy (contDiff_quadraticFidelity A b) hR_smooth
  have hf_smooth : ContDiff ℝ ∞ f := contDiff_gradientFlowField hE_smooth
  have hΦ_smooth : ContDiff ℝ ∞ Φ := contDiff_quadraticFidelity A 0
  have hr_smooth : ContDiff ℝ ∞ r := contDiff_const
  have hf_eq : ∀ y ξ : E, f (y, ξ) = (2 : ℝ) • ξ - (3 : ℝ) • y := fun y ξ ↦ by
    have hR_eq : (fun z : E ↦ R z ξ) = fun z ↦ quadraticFidelity A z ξ := by
      funext z; simp [R, A]
    have hR_diff : DifferentiableAt ℝ (fun z : E ↦ R z ξ) y := by
      rw [hR_eq]; exact (hasGradientAt_quadraticFidelity A ξ y).differentiableAt
    have hR_grad : gradient (fun z : E ↦ R z ξ) y = y - ξ := by
      rw [hR_eq, gradient_quadraticFidelity]; simp [A, ContinuousLinearMap.adjoint_id]
    have hE_grad := gradient_variationalEnergy_quadraticFidelity A b lam hR_diff
    simp only [f, gradientFlowField_apply, hE_grad, hR_grad, A, b, lam,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, sub_zero]
    module
  have hfx_hd : ∀ y ξ : E,
      HasFDerivAt (fun z ↦ f (z, ξ)) ((-3 : ℝ) • ContinuousLinearMap.id ℝ E) y := fun y ξ ↦ by
    have hd : HasFDerivAt (fun z : E ↦ (2 : ℝ) • ξ - (3 : ℝ) • z)
        ((0 : E →L[ℝ] E) - (3 : ℝ) • ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_const ((2 : ℝ) • ξ) y).fun_sub ((hasFDerivAt_id y).fun_const_smul (3 : ℝ))
    have hfun : (fun z : E ↦ f (z, ξ)) = fun z ↦ (2 : ℝ) • ξ - (3 : ℝ) • z :=
      funext fun z ↦ hf_eq z ξ
    rw [hfun]
    refine hd.congr_fderiv ?_
    rw [zero_sub, ← neg_smul]
  have hfθ_hd : ∀ y ξ : E,
      HasFDerivAt (fun ζ ↦ f (y, ζ)) ((2 : ℝ) • ContinuousLinearMap.id ℝ E) ξ := fun y ξ ↦ by
    have hd : HasFDerivAt (fun ζ : E ↦ (2 : ℝ) • ζ - (3 : ℝ) • y)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ E - (0 : E →L[ℝ] E)) ξ :=
      ((hasFDerivAt_id ξ).fun_const_smul (2 : ℝ)).fun_sub (hasFDerivAt_const ((3 : ℝ) • y) ξ)
    have hfun : (fun ζ : E ↦ f (y, ζ)) = fun ζ ↦ (2 : ℝ) • ζ - (3 : ℝ) • y :=
      funext fun ζ ↦ hf_eq y ζ
    rw [hfun]
    simpa [sub_zero] using hd
  have hHx_grad : ∀ y p ξ : E,
      gradient (fun z ↦ controlHamiltonian f r z p ξ) y = (-3 : ℝ) • p := fun y p ξ ↦ by
    rw [gradient_controlHamiltonian_state p (hfx_hd y ξ).differentiableAt
      (differentiableAt_const 0), (hfx_hd y ξ).fderiv, (hasGradientAt_const y (0 : ℝ)).gradient]
    simp [map_smul, ContinuousLinearMap.adjoint_id]
  have hHθ_grad : ∀ y p ξ : E,
      gradient (fun ζ ↦ controlHamiltonian f r y p ζ) ξ = (2 : ℝ) • p := fun y p ξ ↦ by
    rw [gradient_controlHamiltonian_param p (hfθ_hd y ξ).differentiableAt
      (differentiableAt_const 0), (hfθ_hd y ξ).fderiv, (hasGradientAt_const ξ (0 : ℝ)).gradient]
    simp [map_smul, ContinuousLinearMap.adjoint_id]
  let x : ℕ → E := eulerForwardTraj f 1 e₀ x₀
  have hx2 : x 2 = (-2 : ℝ) • e₀ := by
    simp only [x, x₀, eulerForwardTraj_succ, eulerForwardTraj_zero, eulerForwardStep_apply,
      one_smul, hf_eq]
    module
  have hp2 : -gradient Φ (x 2) = (2 : ℝ) • e₀ := by
    rw [hx2]
    have hg := gradient_quadraticFidelity A 0 ((-2 : ℝ) • e₀)
    simp only [Φ, hg, A, ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, sub_zero]
    module
  have hp1_true : discreteAdjointTraj Φ f r 1 2 x e₀ 1 = (-4 : ℝ) • e₀ := by
    rw [discreteAdjointTraj_of_lt Φ f r 1 2 x e₀ (by omega),
      discreteAdjointTraj_terminal, hp2, hHx_grad, one_smul]
    module
  have hs1_lit : verletBackwardSweepLiteral Φ f r η 2 x e₀ 1 = ((8 : ℝ) • e₀, (5 : ℝ) • e₀) := by
    rw [verletBackwardSweepLiteral_of_lt Φ f r η 2 x e₀ (by omega),
      verletBackwardSweepLiteral_terminal, verletBackwardStepLiteral_apply, hp2, hHθ_grad,
      hHx_grad]
    apply Prod.ext
    · dsimp only [η]; module
    · dsimp only [η]; module
  have hne_smul : ∀ {c₁ c₂ : ℝ}, c₁ ≠ c₂ → c₁ • e₀ ≠ c₂ • e₀ := by
    intro c₁ c₂ hc h
    have hsub : (c₁ - c₂) • e₀ = 0 := by rw [sub_smul, sub_eq_zero]; exact h
    rcases smul_eq_zero.mp hsub with hc0 | he0
    · exact hc (sub_eq_zero.mp hc0)
    · exact he₀ he0
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by decide)
  have hr_diff : Differentiable ℝ r := hr_smooth.differentiable (by decide)
  have hΦ_diff : DifferentiableAt ℝ Φ (x 2) := (hΦ_smooth.differentiable (by decide)) (x 2)
  have hgradJ : gradient (discreteControlCost Φ f r 1 2 x₀) e₀ = (4 : ℝ) • e₀ := by
    rw [gradient_discreteControlCost 1 2 x₀ hf_diff hr_diff hΦ_diff]
    change -(1 : ℝ) • ∑ t ∈ Finset.range 2,
      gradient (fun η ↦ controlHamiltonian f r (x t) (discreteAdjointTraj Φ f r 1 2 x e₀ (t + 1)) η)
        e₀ = (4 : ℝ) • e₀
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      discreteAdjointTraj_terminal, hp1_true, hp2, hHθ_grad]
    module
  refine ⟨b, lam, η, Φ, x₀, e₀, by norm_num [lam], by norm_num [η],
    fun y ξ ↦ by positivity, hR_smooth, fun y ↦ quadraticFidelity_nonneg A y 0, hΦ_smooth,
    hf_smooth, hr_smooth, ?_, ?_, ?_⟩
  · change (verletBackwardSweepLiteral Φ f r η 2 x e₀ 1).1 ≠
      discreteAdjointTraj Φ f r 1 2 x e₀ 1
    rw [hs1_lit, hp1_true]
    exact hne_smul (by norm_num)
  · change (∑ t ∈ Finset.range 2,
        gradient (fun ξ ↦ controlHamiltonian f r (x t)
          (verletBackwardSweepLiteral Φ f r η 2 x e₀ (t + 1)).1 ξ) e₀) ≠
      -gradient (discreteControlCost Φ f r 1 2 x₀) e₀
    rw [hgradJ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      verletBackwardSweepLiteral_terminal, hs1_lit, hp2, hHθ_grad]
    have h1 : (2 : ℝ) • (8 : ℝ) • e₀ + (2 : ℝ) • (2 : ℝ) • e₀ = (20 : ℝ) • e₀ := by module
    have h2 : -((4 : ℝ) • e₀) = (-4 : ℝ) • e₀ := by module
    rw [h1, h2]
    exact hne_smul (by norm_num)
  · change (verletBackwardSweepLiteral Φ f r η 2 x e₀ 0).2 ≠
      e₀ - η • gradient (discreteControlCost Φ f r 1 2 x₀) e₀
    rw [verletBackwardSweepLiteral_zero_snd_eq_sum, hgradJ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      verletBackwardSweepLiteral_terminal, hs1_lit, hp2, hHθ_grad, η, one_smul]
    have h1 : e₀ + ((2 : ℝ) • (8 : ℝ) • e₀ + (2 : ℝ) • (2 : ℝ) • e₀) = (21 : ℝ) • e₀ := by
      module
    have h2 : e₀ - (4 : ℝ) • e₀ = (-3 : ℝ) • e₀ := by module
    rw [h1, h2]
    exact hne_smul (by norm_num)

end VerletBackwardLiteral

end Papers.arxiv_2409_00498
