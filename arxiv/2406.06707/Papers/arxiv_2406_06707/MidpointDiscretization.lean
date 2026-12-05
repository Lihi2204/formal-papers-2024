module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teddy Meissner, Karl Glasner, "Simultaneous
   model discovery and state estimation under high data corruption", arXiv:2406.06707,
   https://arxiv.org/abs/2406.06707, DOI: https://doi.org/10.1137/24m1681008. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06707.HybridRegression
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Implicit Midpoint Discretization and Discrete Hybrid Loss

Lean 4 formalization of the continuous ODE residual, general one-step numerical integrator
residuals, implicit midpoint discretization, sharp second-order $O(\Delta t^2)$ local consistency,
discrete penalized hybrid loss, and Hadamard matrix library evaluation from Section 3.4
(*Implementation*) of Teddy Meissner and Karl Glasner, *Simultaneous model discovery and state
estimation under high data corruption* (`arXiv:2406.06707`,
`Manuscript.tex`).

## Main declarations

* `Papers.arxiv_2406_06707.odeResidual`, `Papers.arxiv_2406_06707.odeLinearLibraryResidual`:
  continuous ODE residual $N(u; \theta)(t) = u'(t) - f(u(t); \theta)$ and its linear candidate
  library specialization, with exact solution characterizations.
* `Papers.arxiv_2406_06707.integratorStepResidual`,
  `Papers.arxiv_2406_06707.midpointStepResidual`,
  `Papers.arxiv_2406_06707.midpointTrajectoryResidual`: one-step integrator and implicit
  midpoint residuals, time-reversal symmetry, affine-trajectory exactness, and sharp quadratic
  truncation bounds `norm_midpoint_avg_sub_le`, `norm_centered_diff_sub_deriv_midpoint_le`,
  `norm_midpointStepResidual_le`, `norm_midpointStepResidual_le_of_ode`,
  `norm_midpointTrajectoryResidual_le`, and `exists_cubic_ode_midpoint_quadratic_truncation`.
* `Papers.arxiv_2406_06707.discreteSparseHybridLoss`,
  `Papers.arxiv_2406_06707.unflattenTrajectory`,
  `Papers.arxiv_2406_06707.scalarMidpointResidualOp`,
  `Papers.arxiv_2406_06707.vecMidpointResidualOp`: discrete penalized hybrid loss and its exact
  algebraic rescaling equivalences (`mul_discreteSparseHybridLoss_scalar_eq`,
  `mul_discreteSparseHybridLoss_vec_eq`) to `sparseHybridLoss`.
* `Papers.arxiv_2406_06707.hadamardRowSum`, `Papers.arxiv_2406_06707.hadamardRowSumLM`,
  `Papers.arxiv_2406_06707.odeHadamardResidual`: Hadamard product row-sum operator
  $(M \odot \theta)\mathbf{1}$, linearity in $\theta$, shared-row matrix-vector identity
  `hadamardRowSum_replicateRow_eq_mulVec`, and continuous ODE Hadamard residual.

## Source correspondence

*  (lines 574–585): `odeResidual`, `odeResidual_eq_zero_of_hasDerivAt`,
  `hasDerivAt_iff_odeResidual_eq_zero`, `odeLinearLibraryResidual`,
  `odeLinearLibraryResidual_eq_odeResidual`, `odeLinearLibraryResidual_eq_zero_of_hasDerivAt`.
*  (lines 600–610): `integratorStepResidual`,
  `integratorStepResidual_eq_zero_iff`, `midpointStepResidual`, `midpointStepResidual_swap`,
  `midpointStepResidual_affine_eq_zero`, `midpointTrajectoryResidual`, `norm_midpoint_avg_sub_le`,
  `norm_centered_diff_sub_deriv_midpoint_le`, `norm_midpointStepResidual_le`,
  `norm_midpointStepResidual_le_of_ode`, `norm_midpointTrajectoryResidual_le`,
  `exists_cubic_ode_midpoint_quadratic_truncation`.
*  (lines 619–624): `discreteSparseHybridLoss`,
  `discreteSparseHybridLoss_nonneg`, `scalarMidpointResidualOp`, `unflattenTrajectory`,
  `vecMidpointResidualOp`, `mul_discreteSparseHybridLoss_scalar_eq`,
  `mul_discreteSparseHybridLoss_vec_eq`, `isMinOn_discreteSparseHybridLoss_scalar_iff`.
*  (lines 625–645): `hadamardRowSum`, `hadamardRowSumLM`,
  `hadamardRowSum_replicateRow_eq_mulVec`, `odeHadamardResidual`,
  `odeHadamardResidual_replicateRow_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06707

open Set
open scoped ContDiff Matrix NNReal

noncomputable section

/-! ### 1. Continuous ODE residual and linear library specialization -/

section ContinuousODE

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous ODE residual $N(u; \theta)(t) = u'(t) - f(u(t); \theta)$. -/
def odeResidual (f : E → P → E) (u : ℝ → E) (θ : P) (t : ℝ) : E :=
  deriv u t - f (u t) θ
theorem odeResidual_def (f : E → P → E) (u : ℝ → E) (θ : P) (t : ℝ) :
    odeResidual f u θ t = deriv u t - f (u t) θ := by rfl

/-- If $u$ has derivative $f(u(t); \theta)$ at $t$, then the ODE residual vanishes at $t$. -/
theorem odeResidual_eq_zero_of_hasDerivAt {f : E → P → E} {u : ℝ → E} {θ : P} {t : ℝ}
    (hu : HasDerivAt u (f (u t) θ) t) : odeResidual f u θ t = 0 := by
  rw [odeResidual_def, hu.deriv, sub_self]

/-- At any point where $u$ is differentiable, $u$ solves $u'(t) = f(u(t); \theta)$ if and only if
`odeResidual f u θ t = 0`. -/
theorem hasDerivAt_iff_odeResidual_eq_zero {f : E → P → E} {u : ℝ → E} {θ : P} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    HasDerivAt u (f (u t) θ) t ↔ odeResidual f u θ t = 0 := by
  rw [odeResidual_def, sub_eq_zero]
  exact ⟨fun h ↦ h.deriv, fun h ↦ h ▸ hu.hasDerivAt⟩

/-- Continuous ODE residual $N(u; \theta)(t) = u'(t) - \sum_k \theta_k N_k(u(t))$ for a finite
linear candidate library $\{N_k\}_{k=1}^p$. -/
def odeLinearLibraryResidual {p : ℕ} (lib : Fin p → E → E) (u : ℝ → E)
    (θ : EuclideanSpace ℝ (Fin p)) (t : ℝ) : E :=
  deriv u t - ∑ k : Fin p, θ k • lib k (u t)
theorem odeLinearLibraryResidual_def {p : ℕ} (lib : Fin p → E → E) (u : ℝ → E)
    (θ : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    odeLinearLibraryResidual lib u θ t = deriv u t - ∑ k : Fin p, θ k • lib k (u t) := by rfl

/-- Identification of the linear-library ODE residual with `odeResidual` for the synthesized
vector field $f(x; \theta) = \sum_k \theta_k N_k(x)$. -/
theorem odeLinearLibraryResidual_eq_odeResidual {p : ℕ} (lib : Fin p → E → E) (u : ℝ → E)
    (θ : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    odeLinearLibraryResidual lib u θ t =
      odeResidual (fun x θ' ↦ ∑ k : Fin p, θ' k • lib k x) u θ t := by rfl

@[simp]
theorem odeLinearLibraryResidual_zero_param {p : ℕ} (lib : Fin p → E → E) (u : ℝ → E) (t : ℝ) :
    odeLinearLibraryResidual lib u 0 t = deriv u t := by simp [odeLinearLibraryResidual_def]

/-- Exact trajectories of $u'(t) = \sum_k \theta_k N_k(u(t))$ have zero linear-library ODE
residual. -/
theorem odeLinearLibraryResidual_eq_zero_of_hasDerivAt {p : ℕ} {lib : Fin p → E → E} {u : ℝ → E}
    {θ : EuclideanSpace ℝ (Fin p)} {t : ℝ}
    (hu : HasDerivAt u (∑ k : Fin p, θ k • lib k (u t)) t) :
    odeLinearLibraryResidual lib u θ t = 0 := by
  rw [odeLinearLibraryResidual_eq_odeResidual]; exact odeResidual_eq_zero_of_hasDerivAt hu

end ContinuousODE

/-! ### 2. One-step integrator residual, implicit midpoint rule, and $O(\Delta t^2)$ consistency -/

section MidpointDiscretization

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Divided-difference residual $(t_1 - t_0)^{-1}(u_1 - I(u_0, \theta, t_1 - t_0))$ associated
with a general one-step numerical integrator $I$. -/
def integratorStepResidual (I : E → P → ℝ → E) (t₀ t₁ : ℝ) (u₀ u₁ : E) (θ : P) : E :=
  (t₁ - t₀)⁻¹ • (u₁ - I u₀ θ (t₁ - t₀))
theorem integratorStepResidual_def (I : E → P → ℝ → E) (t₀ t₁ : ℝ) (u₀ u₁ : E) (θ : P) :
    integratorStepResidual I t₀ t₁ u₀ u₁ θ = (t₁ - t₀)⁻¹ • (u₁ - I u₀ θ (t₁ - t₀)) := by rfl

/-- For distinct grid times $t_0 \ne t_1$, the general integrator residual vanishes if and only if
$u_1 = I(u_0, \theta, t_1 - t_0)$. -/
theorem integratorStepResidual_eq_zero_iff (I : E → P → ℝ → E) {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁)
    (u₀ u₁ : E) (θ : P) :
    integratorStepResidual I t₀ t₁ u₀ u₁ θ = 0 ↔ u₁ = I u₀ θ (t₁ - t₀) := by
  have hsub : (t₁ - t₀)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr ht.symm)
  rw [integratorStepResidual_def, smul_eq_zero, or_iff_right hsub, sub_eq_zero]

/-- Implicit midpoint step residual
$(t_1 - t_0)^{-1}(u_1 - u_0) - f(\tfrac{1}{2}(u_1 + u_0), \theta)$. -/
def midpointStepResidual (f : E → P → E) (t₀ t₁ : ℝ) (u₀ u₁ : E) (θ : P) : E :=
  (t₁ - t₀)⁻¹ • (u₁ - u₀) - f ((2 : ℝ)⁻¹ • (u₁ + u₀)) θ
theorem midpointStepResidual_def (f : E → P → E) (t₀ t₁ : ℝ) (u₀ u₁ : E) (θ : P) :
    midpointStepResidual f t₀ t₁ u₀ u₁ θ =
      (t₁ - t₀)⁻¹ • (u₁ - u₀) - f ((2 : ℝ)⁻¹ • (u₁ + u₀)) θ := by rfl

/-- When $t_0 \ne t_1$, the implicit midpoint residual equals `integratorStepResidual` for any
one-step map $I$ satisfying $I(u_0, \theta, \Delta t) = u_0 + \Delta t \cdot f(\tfrac{1}{2}(u_1 +
u_0), \theta)$. -/
theorem midpointStepResidual_eq_integratorStepResidual (f : E → P → E) {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁)
    (u₀ u₁ : E) (θ : P) :
    midpointStepResidual f t₀ t₁ u₀ u₁ θ =
      integratorStepResidual (fun x θ' Δt ↦ x + Δt • f ((2 : ℝ)⁻¹ • (u₁ + x)) θ')
        t₀ t₁ u₀ u₁ θ := by
  have hdt : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [midpointStepResidual_def, integratorStepResidual_def, sub_add_eq_sub_sub,
    smul_sub (t₁ - t₀)⁻¹ (u₁ - u₀), inv_smul_smul₀ hdt]

/-- For $t_0 \ne t_1$, the implicit midpoint residual vanishes if and only if
$u_1 - u_0 = (t_1 - t_0) f(\tfrac{1}{2}(u_1 + u_0), \theta)$. -/
theorem midpointStepResidual_eq_zero_iff (f : E → P → E) {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁)
    (u₀ u₁ : E) (θ : P) :
    midpointStepResidual f t₀ t₁ u₀ u₁ θ = 0 ↔
      u₁ - u₀ = (t₁ - t₀) • f ((2 : ℝ)⁻¹ • (u₁ + u₀)) θ := by
  have hdt : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [midpointStepResidual_def, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← h, smul_inv_smul₀ hdt], fun h ↦ by rw [h, inv_smul_smul₀ hdt]⟩

/-- Time-reversal symmetry of the implicit midpoint residual under simultaneous swap of
$(t_0, u_0)$ and $(t_1, u_1)$. -/
theorem midpointStepResidual_swap (f : E → P → E) (t₀ t₁ : ℝ) (u₀ u₁ : E) (θ : P) :
    midpointStepResidual f t₁ t₀ u₁ u₀ θ = midpointStepResidual f t₀ t₁ u₀ u₁ θ := by
  rw [midpointStepResidual_def, midpointStepResidual_def]
  have hdiff : (t₀ - t₁)⁻¹ • (u₀ - u₁) = (t₁ - t₀)⁻¹ • (u₁ - u₀) := by
    rw [show t₀ - t₁ = -(t₁ - t₀) by ring, show u₀ - u₁ = -(u₁ - u₀) by abel, inv_neg,
      smul_neg, neg_smul, neg_neg]
  rw [hdiff, add_comm u₀ u₁]

/-- Exactness of the implicit midpoint step residual on affine trajectories $u(t) = a + t b$
satisfying $f(u(\tfrac{t_0 + t_1}{2}), \theta) = b$ for $t_0 \ne t_1$. -/
theorem midpointStepResidual_affine_eq_zero (f : E → P → E) {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁)
    (a b : E) (θ : P) (hf : f (a + ((t₀ + t₁) / 2) • b) θ = b) :
    midpointStepResidual f t₀ t₁ (a + t₀ • b) (a + t₁ • b) θ = 0 := by
  have hdt : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  have hsub : a + t₁ • b - (a + t₀ • b) = (t₁ - t₀) • b := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
  have hmid : (2 : ℝ)⁻¹ • (a + t₁ • b + (a + t₀ • b)) = a + ((t₀ + t₁) / 2) • b := by
    have hsum : a + t₁ • b + (a + t₀ • b) = (2 : ℝ) • a + (t₁ + t₀) • b := by
      rw [two_smul, add_smul]; abel
    rw [hsum, smul_add, inv_smul_smul₀ two_ne_zero, smul_smul]; congr 2; ring
  rw [midpointStepResidual_def, hsub, inv_smul_smul₀ hdt, hmid, hf, sub_self]

/-- Trajectory-level implicit midpoint residual on a computational grid
$t_0, \ldots, t_n \in \mathbb{R}$ across intervals $[t_i, t_{i+1}]$ for $i \in \mathrm{Fin}\, n$. -/
def midpointTrajectoryResidual {n : ℕ} (f : E → P → E) (t : Fin (n + 1) → ℝ)
    (u : Fin (n + 1) → E) (θ : P) (i : Fin n) : E :=
  midpointStepResidual f (t i.castSucc) (t i.succ) (u i.castSucc) (u i.succ) θ
theorem midpointTrajectoryResidual_def {n : ℕ} (f : E → P → E) (t : Fin (n + 1) → ℝ)
    (u : Fin (n + 1) → E) (θ : P) (i : Fin n) :
    midpointTrajectoryResidual f t u θ i =
      midpointStepResidual f (t i.castSucc) (t i.succ) (u i.castSucc) (u i.succ) θ := by rfl

/-- Exactness of `midpointTrajectoryResidual` on affine trajectories across every grid interval. -/
theorem midpointTrajectoryResidual_affine_eq_zero {n : ℕ} (f : E → P → E)
    {t : Fin (n + 1) → ℝ} (a b : E) (θ : P) {i : Fin n} (ht : t i.castSucc ≠ t i.succ)
    (hf : f (a + ((t i.castSucc + t i.succ) / 2) • b) θ = b) :
    midpointTrajectoryResidual f t (fun j ↦ a + t j • b) θ i = 0 :=
  midpointStepResidual_affine_eq_zero f ht a b θ hf

private lemma hasDerivAt_comp_add_right_one (φ : ℝ → E) {m s : ℝ}
    (h : DifferentiableAt ℝ φ (m + s)) :
    HasDerivAt (fun τ ↦ φ (m + τ)) (deriv φ (m + s)) s := by
  have hd := h.hasDerivAt.scomp s ((hasDerivAt_id s).const_add m)
  rwa [one_smul] at hd

private lemma hasDerivAt_comp_sub_right_one (φ : ℝ → E) {m s : ℝ}
    (h : DifferentiableAt ℝ φ (m - s)) :
    HasDerivAt (fun τ ↦ φ (m - τ)) (-deriv φ (m - s)) s := by
  have hd := h.hasDerivAt.scomp s ((hasDerivAt_const s m).sub (hasDerivAt_id s))
  rwa [zero_sub, neg_one_smul] at hd

/-- Symmetric second-order Taylor remainder bound: if $\varphi$ and $\varphi'$ are differentiable
and $\|\varphi''(\tau)\| \le M$ on $[t_0, t_1]$ with $m = (t_0 + t_1)/2$ and
$\delta = (t_1 - t_0)/2$, then $\|\varphi(m + s) + \varphi(m - s) - 2\varphi(m)\| \le M s^2$ for
every $s \in [0, \delta]$. -/
private lemma norm_symm_add_sub_two_smul_le {φ : ℝ → E} {t₀ t₁ M : ℝ}
    (hφ1 : Differentiable ℝ φ) (hφ2 : Differentiable ℝ (deriv φ))
    (hM : ∀ τ ∈ Icc t₀ t₁, ‖deriv (deriv φ) τ‖ ≤ M) {s : ℝ}
    (hs : s ∈ Icc 0 ((t₁ - t₀) / 2)) :
    ‖φ ((t₀ + t₁) / 2 + s) + φ ((t₀ + t₁) / 2 - s) - (2 : ℝ) • φ ((t₀ + t₁) / 2)‖ ≤
      M * s ^ 2 := by
  set m := (t₀ + t₁) / 2
  set δ := (t₁ - t₀) / 2
  have hm_mem : ∀ τ ∈ Ico 0 δ, m + τ ∈ Icc t₀ t₁ ∧ m - τ ∈ Icc t₀ t₁ := by
    rintro τ ⟨h0, hτ⟩
    dsimp only [m, δ] at hτ ⊢
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let h₁ : ℝ → E := fun τ ↦ deriv φ (m + τ) - deriv φ (m - τ)
  have hh₁_deriv : ∀ τ, HasDerivAt h₁
      (deriv (deriv φ) (m + τ) + deriv (deriv φ) (m - τ)) τ := fun τ ↦ by
    have hd := (hasDerivAt_comp_add_right_one (deriv φ) (hφ2 (m + τ))).sub
      (hasDerivAt_comp_sub_right_one (deriv φ) (hφ2 (m - τ)))
    rwa [sub_neg_eq_add] at hd
  have hh₁_bound : ∀ ⦃τ⦄, τ ∈ Icc 0 δ → ‖h₁ τ‖ ≤ 2 * M * τ := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (B := fun τ ↦ 2 * M * τ)
      (fun τ _ ↦ (hh₁_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hh₁_deriv τ).hasDerivWithinAt) (by simp [h₁])
      (fun τ ↦ by simpa only [mul_one, id_eq] using (hasDerivAt_id τ).const_mul (2 * M))
      (fun τ hτ ↦ ?_)
    obtain ⟨hplus, hminus⟩ := hm_mem τ hτ
    calc ‖deriv (deriv φ) (m + τ) + deriv (deriv φ) (m - τ)‖
      _ ≤ ‖deriv (deriv φ) (m + τ)‖ + ‖deriv (deriv φ) (m - τ)‖ := norm_add_le _ _
      _ ≤ M + M := add_le_add (hM _ hplus) (hM _ hminus)
      _ = 2 * M := by ring
  let h₀ : ℝ → E := fun τ ↦ φ (m + τ) + φ (m - τ) - (2 : ℝ) • φ m
  have hh₀_deriv : ∀ τ, HasDerivAt h₀ (h₁ τ) τ := fun τ ↦ by
    have hd := ((hasDerivAt_comp_add_right_one φ (hφ1 (m + τ))).add
      (hasDerivAt_comp_sub_right_one φ (hφ1 (m - τ)))).sub_const ((2 : ℝ) • φ m)
    rwa [← sub_eq_add_neg] at hd
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (B := fun τ ↦ M * τ ^ 2)
    (fun τ _ ↦ (hh₀_deriv τ).continuousAt.continuousWithinAt)
    (fun τ _ ↦ (hh₀_deriv τ).hasDerivWithinAt) (by simp [h₀, two_smul]) (fun τ ↦ ?_)
    (fun τ hτ ↦ hh₁_bound (Ico_subset_Icc_self hτ)) hs
  convert (hasDerivAt_pow 2 τ).const_mul M using 1
  ring

/-- **Midpoint average interpolation bound**: for any $C^2$ trajectory $u : \mathbb{R} \to E$ on
$[t_0, t_1]$ with $\|u''(s)\| \le M_2$, the endpoint average approximates the midpoint state to
order $\frac{M_2}{8}(t_1 - t_0)^2$. -/
theorem norm_midpoint_avg_sub_le {u : ℝ → E} {t₀ t₁ M₂ : ℝ} (hu : ContDiff ℝ (2 : ℕ) u)
    (ht : t₀ ≤ t₁) (hM₂ : ∀ s ∈ Icc t₀ t₁, ‖iteratedDeriv 2 u s‖ ≤ M₂) :
    ‖(2 : ℝ)⁻¹ • (u t₁ + u t₀) - u ((t₀ + t₁) / 2)‖ ≤ (M₂ / 8) * (t₁ - t₀) ^ 2 := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu2 : Differentiable ℝ (deriv u) := by
    rw [← iteratedDeriv_one]; exact hu.differentiable_iteratedDeriv 1 (by norm_num)
  have hderiv2 : deriv (deriv u) = iteratedDeriv 2 u := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hsymm := norm_symm_add_sub_two_smul_le hu1 hu2 (hderiv2 ▸ hM₂)
    ⟨div_nonneg (sub_nonneg.mpr ht) zero_le_two, le_rfl⟩
  have heq1 : (t₀ + t₁) / 2 + (t₁ - t₀) / 2 = t₁ := by ring
  have heq0 : (t₀ + t₁) / 2 - (t₁ - t₀) / 2 = t₀ := by ring
  rw [heq1, heq0] at hsymm
  have hrew : (2 : ℝ)⁻¹ • (u t₁ + u t₀) - u ((t₀ + t₁) / 2) =
      (2 : ℝ)⁻¹ • (u t₁ + u t₀ - (2 : ℝ) • u ((t₀ + t₁) / 2)) := by
    rw [smul_sub, inv_smul_smul₀ two_ne_zero]
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (2 : ℝ)⁻¹ * ‖u t₁ + u t₀ - (2 : ℝ) • u ((t₀ + t₁) / 2)‖
    _ ≤ (2 : ℝ)⁻¹ * (M₂ * ((t₁ - t₀) / 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hsymm (by positivity)
    _ = (M₂ / 8) * (t₁ - t₀) ^ 2 := by ring

/-- **Centered finite-difference derivative bound**: for any $C^3$ trajectory
$u : \mathbb{R} \to E$ on $[t_0, t_1]$ ($t_0 < t_1$) with $\|u'''(s)\| \le M_3$, the divided
difference approximates $u'(\tfrac{t_0 + t_1}{2})$ to sharp order $\frac{M_3}{24}(t_1 - t_0)^2$. -/
theorem norm_centered_diff_sub_deriv_midpoint_le {u : ℝ → E} {t₀ t₁ M₃ : ℝ}
    (hu : ContDiff ℝ (3 : ℕ) u) (ht : t₀ < t₁)
    (hM₃ : ∀ s ∈ Icc t₀ t₁, ‖iteratedDeriv 3 u s‖ ≤ M₃) :
    ‖(t₁ - t₀)⁻¹ • (u t₁ - u t₀) - deriv u ((t₀ + t₁) / 2)‖ ≤ (M₃ / 24) * (t₁ - t₀) ^ 2 := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu2 : Differentiable ℝ (deriv u) := by
    rw [← iteratedDeriv_one]; exact hu.differentiable_iteratedDeriv 1 (by norm_num)
  have hderiv2 : deriv (deriv u) = iteratedDeriv 2 u := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hu3 : Differentiable ℝ (deriv (deriv u)) := by
    rw [hderiv2]; exact hu.differentiable_iteratedDeriv 2 (by norm_num)
  have hderiv3 : deriv (deriv (deriv u)) = iteratedDeriv 3 u := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, ← hderiv2]
  set m := (t₀ + t₁) / 2
  set δ := (t₁ - t₀) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr ht)
  let g : ℝ → E := fun s ↦ u (m + s) - u (m - s) - (2 * s) • deriv u m
  have hg_deriv : ∀ s, HasDerivAt g
      (deriv u (m + s) + deriv u (m - s) - (2 : ℝ) • deriv u m) s := fun s ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (2 * τ) • deriv u m) ((2 : ℝ) • deriv u m) s := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id s).const_mul (2 : ℝ)).smul_const (deriv u m)
    have hd := ((hasDerivAt_comp_add_right_one u (hu1 (m + s))).sub
      (hasDerivAt_comp_sub_right_one u (hu1 (m - s)))).sub hlin
    rwa [sub_neg_eq_add] at hd
  have hg_bound : ‖g δ‖ ≤ (M₃ / 3) * δ ^ 3 := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (B := fun s ↦ (M₃ / 3) * s ^ 3)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) (by simp [g]) (fun s ↦ ?_)
      (fun s hs ↦ norm_symm_add_sub_two_smul_le hu2 hu3 (hderiv3 ▸ hM₃)
        (Ico_subset_Icc_self hs)) ⟨hδ_pos.le, le_rfl⟩
    convert (hasDerivAt_pow 3 s).const_mul (M₃ / 3) using 1; ring
  have hdt_pos : 0 < t₁ - t₀ := sub_pos.mpr ht
  have hgδ : (t₁ - t₀)⁻¹ • g δ = (t₁ - t₀)⁻¹ • (u t₁ - u t₀) - deriv u m := by
    have heq1 : m + δ = t₁ := by dsimp only [m, δ]; ring
    have heq0 : m - δ = t₀ := by dsimp only [m, δ]; ring
    have heq2 : 2 * δ = t₁ - t₀ := by dsimp only [δ]; ring
    simp only [g, heq1, heq0, heq2, smul_sub, inv_smul_smul₀ hdt_pos.ne']
  rw [← hgδ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hdt_pos.le)]
  calc (t₁ - t₀)⁻¹ * ‖g δ‖
    _ ≤ (t₁ - t₀)⁻¹ * ((M₃ / 3) * δ ^ 3) :=
        mul_le_mul_of_nonneg_left hg_bound (inv_nonneg.mpr hdt_pos.le)
    _ = (M₃ / 24) * (t₁ - t₀) ^ 2 := by
        simp only [δ]; field_simp [hdt_pos.ne']; ring

/-- **Second-order $O(\Delta t^2)$ local consistency of the implicit midpoint rule**: for any $C^3$
curve $u : \mathbb{R} \to E$ satisfying the ODE $u'(m) = f(u(m), \theta)$ at the interval midpoint
$m = (t_0 + t_1)/2$ ($t_0 < t_1$), with $L$-Lipschitz vector field $x \mapsto f(x, \theta)$ and
bounds $\|u''(s)\| \le M_2$ and $\|u'''(s)\| \le M_3$ on $[t_0, t_1]$, the implicit midpoint step
residual is bounded by $(\tfrac{M_3}{24} + \tfrac{L M_2}{8})(t_1 - t_0)^2$. -/
theorem norm_midpointStepResidual_le {f : E → P → E} {u : ℝ → E} {θ : P} {t₀ t₁ M₂ M₃ : ℝ}
    {L : ℝ≥0} (hu : ContDiff ℝ (3 : ℕ) u) (ht : t₀ < t₁)
    (hode : HasDerivAt u (f (u ((t₀ + t₁) / 2)) θ) ((t₀ + t₁) / 2))
    (hf : LipschitzWith L (fun x ↦ f x θ))
    (hM₂ : ∀ s ∈ Icc t₀ t₁, ‖iteratedDeriv 2 u s‖ ≤ M₂)
    (hM₃ : ∀ s ∈ Icc t₀ t₁, ‖iteratedDeriv 3 u s‖ ≤ M₃) :
    ‖midpointStepResidual f t₀ t₁ (u t₀) (u t₁) θ‖ ≤
      (M₃ / 24 + (L : ℝ) * M₂ / 8) * (t₁ - t₀) ^ 2 := by
  set m := (t₀ + t₁) / 2
  have hdecomp : midpointStepResidual f t₀ t₁ (u t₀) (u t₁) θ =
      ((t₁ - t₀)⁻¹ • (u t₁ - u t₀) - deriv u m) +
        (f (u m) θ - f ((2 : ℝ)⁻¹ • (u t₁ + u t₀)) θ) := by
    rw [midpointStepResidual_def, hode.deriv]; abel
  have hdiff_bound := norm_centered_diff_sub_deriv_midpoint_le hu ht hM₃
  have havg_bound := norm_midpoint_avg_sub_le (hu.of_le (by norm_num)) ht.le hM₂
  have hlip_bound :
      ‖f (u m) θ - f ((2 : ℝ)⁻¹ • (u t₁ + u t₀)) θ‖ ≤ ((L : ℝ) * M₂ / 8) * (t₁ - t₀) ^ 2 := by
    calc ‖f (u m) θ - f ((2 : ℝ)⁻¹ • (u t₁ + u t₀)) θ‖
      _ ≤ (L : ℝ) * ‖u m - (2 : ℝ)⁻¹ • (u t₁ + u t₀)‖ := hf.norm_sub_le _ _
      _ = (L : ℝ) * ‖(2 : ℝ)⁻¹ • (u t₁ + u t₀) - u m‖ := by rw [norm_sub_rev]
      _ ≤ (L : ℝ) * ((M₂ / 8) * (t₁ - t₀) ^ 2) :=
          mul_le_mul_of_nonneg_left havg_bound L.coe_nonneg
      _ = ((L : ℝ) * M₂ / 8) * (t₁ - t₀) ^ 2 := by ring
  rw [hdecomp]
  calc ‖((t₁ - t₀)⁻¹ • (u t₁ - u t₀) - deriv u m) +
      (f (u m) θ - f ((2 : ℝ)⁻¹ • (u t₁ + u t₀)) θ)‖
    _ ≤ ‖(t₁ - t₀)⁻¹ • (u t₁ - u t₀) - deriv u m‖ +
          ‖f (u m) θ - f ((2 : ℝ)⁻¹ • (u t₁ + u t₀)) θ‖ := norm_add_le _ _
    _ ≤ (M₃ / 24) * (t₁ - t₀) ^ 2 + ((L : ℝ) * M₂ / 8) * (t₁ - t₀) ^ 2 :=
          add_le_add hdiff_bound hlip_bound
    _ = (M₃ / 24 + (L : ℝ) * M₂ / 8) * (t₁ - t₀) ^ 2 := by ring

/-- Second-order $O(\Delta t^2)$ local consistency for exact $C^3$ ODE solutions satisfying
$u'(s) = f(u(s), \theta)$ throughout $[t_0, t_1]$. -/
theorem norm_midpointStepResidual_le_of_ode {f : E → P → E} {u : ℝ → E} {θ : P}
    {t₀ t₁ M₂ M₃ : ℝ} {L : ℝ≥0} (hu : ContDiff ℝ (3 : ℕ) u) (ht : t₀ < t₁)
    (hode : ∀ s ∈ Icc t₀ t₁, HasDerivAt u (f (u s) θ) s)
    (hf : LipschitzWith L (fun x ↦ f x θ))
    (hM₂ : ∀ s ∈ Icc t₀ t₁, ‖iteratedDeriv 2 u s‖ ≤ M₂)
    (hM₃ : ∀ s ∈ Icc t₀ t₁, ‖iteratedDeriv 3 u s‖ ≤ M₃) :
    ‖midpointStepResidual f t₀ t₁ (u t₀) (u t₁) θ‖ ≤
      (M₃ / 24 + (L : ℝ) * M₂ / 8) * (t₁ - t₀) ^ 2 :=
  norm_midpointStepResidual_le hu ht (hode ((t₀ + t₁) / 2) ⟨by linarith, by linarith⟩) hf hM₂ hM₃

/-- Uniform $O(\Delta t^2)$ trajectory consistency across a strictly increasing grid
$t_0 < t_1 < \cdots < t_n$ of mesh width at most $\Delta t$. -/
theorem norm_midpointTrajectoryResidual_le {n : ℕ} {f : E → P → E} {u : ℝ → E} {θ : P}
    {t : Fin (n + 1) → ℝ} {Δt M₂ M₃ : ℝ} {L : ℝ≥0}
    (hu : ContDiff ℝ (3 : ℕ) u) (hmono : StrictMono t)
    (hmesh : ∀ j : Fin n, t j.succ - t j.castSucc ≤ Δt)
    (hode : ∀ s ∈ Icc (t 0) (t (Fin.last n)), HasDerivAt u (f (u s) θ) s)
    (hf : LipschitzWith L (fun x ↦ f x θ))
    (hM₂ : ∀ s ∈ Icc (t 0) (t (Fin.last n)), ‖iteratedDeriv 2 u s‖ ≤ M₂)
    (hM₃ : ∀ s ∈ Icc (t 0) (t (Fin.last n)), ‖iteratedDeriv 3 u s‖ ≤ M₃)
    (i : Fin n) :
    ‖midpointTrajectoryResidual f t (fun j ↦ u (t j)) θ i‖ ≤
      (M₃ / 24 + (L : ℝ) * M₂ / 8) * Δt ^ 2 := by
  have hlt : t i.castSucc < t i.succ := hmono i.castSucc_lt_succ
  have hsub : Icc (t i.castSucc) (t i.succ) ⊆ Icc (t 0) (t (Fin.last n)) :=
    Icc_subset_Icc (hmono.monotone (Fin.zero_le _)) (hmono.monotone (Fin.le_last _))
  have hstep := norm_midpointStepResidual_le_of_ode hu hlt
    (fun s hs ↦ hode s (hsub hs)) hf (fun s hs ↦ hM₂ s (hsub hs)) (fun s hs ↦ hM₃ s (hsub hs))
  have hC_nonneg : 0 ≤ M₃ / 24 + (L : ℝ) * M₂ / 8 := by
    have ht0 : t i.castSucc ∈ Icc (t 0) (t (Fin.last n)) := hsub ⟨le_rfl, hlt.le⟩
    have hM2_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ ht0)
    have hM3_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ _ ht0)
    have hL_nn : 0 ≤ (L : ℝ) := L.coe_nonneg
    positivity
  have hdt_nn : 0 ≤ t i.succ - t i.castSucc := sub_nonneg.mpr hlt.le
  exact hstep.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hdt_nn (hmesh i) 2) hC_nonneg)

end MidpointDiscretization

section SharpnessWitness

/-- **Non-vacuity and order-sharpness witness**: on $\mathbb{R}^3$, there exist a Lipschitz
autonomous vector field $f$ and an exact $C^3$ trajectory $u(t) = (t, t^2, t^3)$ solving
$u'(s) = f(u(s))$ everywhere such that for all $t_0 \ne t_1$, the implicit midpoint residual has
exact Euclidean norm $\tfrac{1}{2}(t_1 - t_0)^2$, confirming that the $O((t_1 - t_0)^2)$ consistency
exponent cannot be improved to $O((t_1 - t_0)^3)$. -/
theorem exists_cubic_ode_midpoint_quadratic_truncation :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → Unit → EuclideanSpace ℝ (Fin 3))
      (u : ℝ → EuclideanSpace ℝ (Fin 3)) (L : ℝ≥0),
      ContDiff ℝ (3 : ℕ) u ∧
      LipschitzWith L (fun x ↦ f x ()) ∧
      (∀ s : ℝ, HasDerivAt u (f (u s) ()) s) ∧
      ∀ t₀ t₁ : ℝ, t₀ ≠ t₁ →
        ‖midpointStepResidual f t₀ t₁ (u t₀) (u t₁) ()‖ = (1 / 2 : ℝ) * (t₁ - t₀) ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let f : EuclideanSpace ℝ (Fin 3) → Unit → EuclideanSpace ℝ (Fin 3) :=
    fun x _ ↦ e₀ + (2 * x 0) • e₁ + (3 * x 1) • e₂
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ t • e₀ + (t ^ 2) • e₁ + (t ^ 3) • e₂
  refine ⟨f, u, 3, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.smul contDiff_const).add
      ((contDiff_id.pow 2).smul contDiff_const)).add ((contDiff_id.pow 3).smul contDiff_const)
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    have hnn : 0 ≤ (3 : ℝ) * ‖x - y‖ := mul_nonneg (by norm_num) (norm_nonneg (x - y))
    rw [← sq_le_sq₀ (norm_nonneg _) hnn, mul_pow, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.isValue, PiLp.sub_apply, PiLp.add_apply, PiLp.single_eq_same, PiLp.smul_apply,
      ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, add_zero,
      Fin.reduceEq, sub_self, OfNat.ofNat_ne_zero, zero_pow, one_ne_zero, mul_one, zero_add, f, e₀,
      e₁, e₂]
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), sq_nonneg (x 2 - y 2)]
  · intro s
    have hd₀ : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ s := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id s).smul_const e₀
    have hd₁ : HasDerivAt (fun t : ℝ ↦ (t ^ 2) • e₁) ((2 * s) • e₁) s := by
      convert (hasDerivAt_pow 2 s).smul_const e₁ using 1; simp
    have hd₂ : HasDerivAt (fun t : ℝ ↦ (t ^ 3) • e₂) (((3 : ℝ) * s ^ 2) • e₂) s :=
      (hasDerivAt_pow 3 s).smul_const e₂
    convert (hd₀.add hd₁).add hd₂ using 1
    simp [u, f, e₀, e₁, e₂]
  · intro t₀ t₁ ht
    have hdt : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
    have hvec : midpointStepResidual f t₀ t₁ (u t₀) (u t₁) () =
        -(((1 / 2 : ℝ) * (t₁ - t₀) ^ 2) • e₂) := by
      ext i; fin_cases i <;>
        · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            midpointStepResidual_def, smul_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, zero_ne_one, not_false_eq_true,
            PiLp.single_eq_of_ne, mul_zero, add_zero, Fin.reduceEq, one_ne_zero, zero_add,
            PiLp.sub_apply, one_div, PiLp.neg_apply, neg_zero, f, e₀, e₁, e₂, u]
          field_simp [hdt]; ring
    have he₂ : ‖e₂‖ = 1 := by simp [e₂]
    rw [hvec, norm_neg, norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

end SharpnessWitness

/-! ### 3. Discrete penalized hybrid loss and equivalence to `sparseHybridLoss` -/

section DiscreteHybridLoss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete sample-averaged penalized hybrid loss combining the implicit midpoint model residual,
observed data misfit over $D$, and Mohimani smoothed-$\ell_0$ parameter penalty. -/
def discreteSparseHybridLoss {n p : ℕ} (f : E → EuclideanSpace ℝ (Fin p) → E)
    (t : Fin (n + 1) → ℝ) (D : Finset (Fin (n + 1))) (uhat : Fin (n + 1) → E)
    (lam r ε : ℝ) (θ : EuclideanSpace ℝ (Fin p)) (u : Fin (n + 1) → E) : ℝ :=
  (1 / (n + 1 : ℝ)) * (∑ i : Fin n, ‖midpointTrajectoryResidual f t u θ i‖ ^ 2) +
    (lam / (D.card : ℝ)) * (∑ i ∈ D, ‖uhat i - u i‖ ^ 2) +
    (r / (p : ℝ)) * ∑ j : Fin p, (1 - Real.exp (-(θ j) ^ 2 / (2 * ε ^ 2)))

theorem discreteSparseHybridLoss_def {n p : ℕ} (f : E → EuclideanSpace ℝ (Fin p) → E)
    (t : Fin (n + 1) → ℝ) (D : Finset (Fin (n + 1))) (uhat : Fin (n + 1) → E)
    (lam r ε : ℝ) (θ : EuclideanSpace ℝ (Fin p)) (u : Fin (n + 1) → E) :
    discreteSparseHybridLoss f t D uhat lam r ε θ u =
      (1 / (n + 1 : ℝ)) * (∑ i : Fin n, ‖midpointTrajectoryResidual f t u θ i‖ ^ 2) +
        (lam / (D.card : ℝ)) * (∑ i ∈ D, ‖uhat i - u i‖ ^ 2) +
        (r / (p : ℝ)) * ∑ j : Fin p, (1 - Real.exp (-(θ j) ^ 2 / (2 * ε ^ 2))) := by rfl

/-- Nonnegativity of `discreteSparseHybridLoss` for nonnegative weights $\lambda, r \ge 0$. -/
theorem discreteSparseHybridLoss_nonneg {n p : ℕ} (f : E → EuclideanSpace ℝ (Fin p) → E)
    (t : Fin (n + 1) → ℝ) (D : Finset (Fin (n + 1))) (uhat : Fin (n + 1) → E)
    {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (u : Fin (n + 1) → E) :
    0 ≤ discreteSparseHybridLoss f t D uhat lam r ε θ u := by
  rw [discreteSparseHybridLoss_def]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact mul_nonneg (div_nonneg hlam (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · refine mul_nonneg (div_nonneg hr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hexp : Real.exp (-(θ j) ^ 2 / (2 * ε ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    linarith

/-- Scalar trajectory implicit midpoint residual bundled as an operator into
`EuclideanSpace ℝ (Fin n)`. -/
def scalarMidpointResidualOp {n : ℕ} {P : Type*} (f : ℝ → P → ℝ) (t : Fin (n + 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) (θ : P) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (midpointTrajectoryResidual f t u.ofLp θ)
theorem scalarMidpointResidualOp_def {n : ℕ} {P : Type*} (f : ℝ → P → ℝ) (t : Fin (n + 1) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) (θ : P) :
    scalarMidpointResidualOp f t u θ =
      WithLp.toLp 2 (midpointTrajectoryResidual f t u.ofLp θ) := by rfl
@[simp, grind =] theorem scalarMidpointResidualOp_apply {n : ℕ} {P : Type*} (f : ℝ → P → ℝ)
    (t : Fin (n + 1) → ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) (θ : P) (i : Fin n) :
    scalarMidpointResidualOp f t u θ i = midpointTrajectoryResidual f t u.ofLp θ i := by rfl

/-- Unflattening a joint grid-component vector `U : EuclideanSpace ℝ (Fin (n + 1) × Fin d)` into a
discrete trajectory `Fin (n + 1) → EuclideanSpace ℝ (Fin d)`. -/
def unflattenTrajectory {n d : ℕ} (U : EuclideanSpace ℝ (Fin (n + 1) × Fin d))
    (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun c ↦ U (i, c))
theorem unflattenTrajectory_def {n d : ℕ} (U : EuclideanSpace ℝ (Fin (n + 1) × Fin d))
    (i : Fin (n + 1)) :
    unflattenTrajectory U i = WithLp.toLp 2 (fun c ↦ U (i, c)) := by rfl
@[simp, grind =] theorem unflattenTrajectory_apply {n d : ℕ}
    (U : EuclideanSpace ℝ (Fin (n + 1) × Fin d)) (i : Fin (n + 1)) (c : Fin d) :
    unflattenTrajectory U i c = U (i, c) := by rfl

/-- Multi-component trajectory implicit midpoint residual bundled on the flattened state carrier
`EuclideanSpace ℝ (Fin (n + 1) × Fin d)`. -/
def vecMidpointResidualOp {n d : ℕ} {P : Type*}
    (f : EuclideanSpace ℝ (Fin d) → P → EuclideanSpace ℝ (Fin d))
    (t : Fin (n + 1) → ℝ) (U : EuclideanSpace ℝ (Fin (n + 1) × Fin d)) (θ : P) :
    EuclideanSpace ℝ (Fin n × Fin d) :=
  WithLp.toLp 2 (fun ic ↦ midpointTrajectoryResidual f t (unflattenTrajectory U) θ ic.1 ic.2)
theorem vecMidpointResidualOp_def {n d : ℕ} {P : Type*}
    (f : EuclideanSpace ℝ (Fin d) → P → EuclideanSpace ℝ (Fin d))
    (t : Fin (n + 1) → ℝ) (U : EuclideanSpace ℝ (Fin (n + 1) × Fin d)) (θ : P) :
    vecMidpointResidualOp f t U θ =
      WithLp.toLp 2
        (fun ic ↦ midpointTrajectoryResidual f t (unflattenTrajectory U) θ ic.1 ic.2) := by rfl
@[simp, grind =] theorem vecMidpointResidualOp_apply {n d : ℕ} {P : Type*}
    (f : EuclideanSpace ℝ (Fin d) → P → EuclideanSpace ℝ (Fin d))
    (t : Fin (n + 1) → ℝ) (U : EuclideanSpace ℝ (Fin (n + 1) × Fin d)) (θ : P)
    (ic : Fin n × Fin d) :
    vecMidpointResidualOp f t U θ ic =
      midpointTrajectoryResidual f t (unflattenTrajectory U) θ ic.1 ic.2 := by rfl

/-- **Exact rescaling equivalence (scalar trajectory)**: multiplying `discreteSparseHybridLoss` by
the grid size $n + 1$ recovers `sparseHybridLoss` with rescaled weights
$\lambda' = \frac{(n + 1)\lambda}{|D|}$ and $r' = \frac{(n + 1)r}{p}$. -/
theorem mul_discreteSparseHybridLoss_scalar_eq {n p : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (t : Fin (n + 1) → ℝ)
    (D : Finset (Fin (n + 1))) (uhat : EuclideanSpace ℝ (Fin (n + 1)))
    (lam r ε : ℝ) (θ : EuclideanSpace ℝ (Fin p)) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    (n + 1 : ℝ) * discreteSparseHybridLoss f t D uhat.ofLp lam r ε θ u.ofLp =
      sparseHybridLoss (scalarMidpointResidualOp f t) D (obsRestrict D uhat)
        ((n + 1 : ℝ) * lam / (D.card : ℝ))
        (fun θ' ↦ ((n + 1 : ℝ) * r / (p : ℝ)) *
          ∑ j : Fin p, (1 - Real.exp (-(θ' j) ^ 2 / (2 * ε ^ 2)))) θ u := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hmod : ‖scalarMidpointResidualOp f t u θ‖ ^ 2 =
      ∑ i : Fin n, ‖midpointTrajectoryResidual f t u.ofLp θ i‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [scalarMidpointResidualOp_apply, Real.norm_eq_abs, sq_abs]
  have hmis : ‖obsRestrict D uhat - obsRestrict D u‖ ^ 2 =
      ∑ i ∈ D, ‖uhat.ofLp i - u.ofLp i‖ ^ 2 := by
    rw [← obsRestrict_sub, norm_obsRestrict_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [discreteSparseHybridLoss_def, sparseHybridLoss_def, hybridLoss_def, hmod, hmis]
  field_simp [hn]

/-- **Exact rescaling equivalence ($d$-component trajectory)**: multiplying
`discreteSparseHybridLoss` on $d$-dimensional states by $n + 1$ recovers `sparseHybridLoss` on
`EuclideanSpace ℝ (Fin (n + 1) × Fin d)` with observation index set $D \times \mathrm{univ}$. -/
theorem mul_discreteSparseHybridLoss_vec_eq {n d p : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (t : Fin (n + 1) → ℝ) (D : Finset (Fin (n + 1)))
    (Uhat U : EuclideanSpace ℝ (Fin (n + 1) × Fin d))
    (lam r ε : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    (n + 1 : ℝ) * discreteSparseHybridLoss f t D (unflattenTrajectory Uhat) lam r ε θ
        (unflattenTrajectory U) =
      sparseHybridLoss (vecMidpointResidualOp f t) (D ×ˢ Finset.univ)
        (obsRestrict (D ×ˢ Finset.univ) Uhat) ((n + 1 : ℝ) * lam / (D.card : ℝ))
        (fun θ' ↦ ((n + 1 : ℝ) * r / (p : ℝ)) *
          ∑ j : Fin p, (1 - Real.exp (-(θ' j) ^ 2 / (2 * ε ^ 2)))) θ U := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hmod : ‖vecMidpointResidualOp f t U θ‖ ^ 2 =
      ∑ i : Fin n, ‖midpointTrajectoryResidual f t (unflattenTrajectory U) θ i‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hmis : ‖obsRestrict (D ×ˢ Finset.univ) Uhat - obsRestrict (D ×ˢ Finset.univ) U‖ ^ 2 =
      ∑ i ∈ D, ‖unflattenTrajectory Uhat i - unflattenTrajectory U i‖ ^ 2 := by
    rw [← obsRestrict_sub, norm_obsRestrict_sq, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [discreteSparseHybridLoss_def, sparseHybridLoss_def, hybridLoss_def, hmod, hmis]
  field_simp [hn]

/-- Joint minimization of `discreteSparseHybridLoss` on scalar trajectories is equivalent to joint
minimization of `sparseHybridLoss` with rescaled regularization weights. -/
theorem isMinOn_discreteSparseHybridLoss_scalar_iff {n p : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin p) → ℝ) (t : Fin (n + 1) → ℝ)
    (D : Finset (Fin (n + 1))) (uhat : EuclideanSpace ℝ (Fin (n + 1)))
    (lam r ε : ℝ) (S : Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (n + 1))))
    (q₀ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (n + 1))) :
    IsMinOn (fun q ↦ discreteSparseHybridLoss f t D uhat.ofLp lam r ε q.1 q.2.ofLp) S q₀ ↔
      IsMinOn (fun q ↦ sparseHybridLoss (scalarMidpointResidualOp f t) D (obsRestrict D uhat)
        ((n + 1 : ℝ) * lam / (D.card : ℝ))
        (fun θ' ↦ ((n + 1 : ℝ) * r / (p : ℝ)) *
          ∑ j : Fin p, (1 - Real.exp (-(θ' j) ^ 2 / (2 * ε ^ 2)))) q.1 q.2) S q₀ := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  rw [isMinOn_iff, isMinOn_iff]
  refine forall₂_congr fun q _ ↦ ?_
  rw [← mul_le_mul_iff_right₀ hn, mul_discreteSparseHybridLoss_scalar_eq,
    mul_discreteSparseHybridLoss_scalar_eq]

end DiscreteHybridLoss

/-! ### 4. Hadamard matrix library operator -/

section HadamardLibrary

variable {ι κ : Type*} [Fintype κ]

/-- Elementwise Hadamard product of a candidate feature matrix $M$ and parameter matrix $\theta$
followed by row-wise summation into `EuclideanSpace ℝ ι`. -/
def hadamardRowSum (M θ : Matrix ι κ ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun r ↦ ∑ c : κ, (M ⊙ θ) r c)
theorem hadamardRowSum_def (M θ : Matrix ι κ ℝ) :
    hadamardRowSum M θ = WithLp.toLp 2 (fun r ↦ ∑ c : κ, (M ⊙ θ) r c) := by rfl
@[simp, grind =] theorem hadamardRowSum_apply (M θ : Matrix ι κ ℝ) (r : ι) :
    hadamardRowSum M θ r = ∑ c : κ, M r c * θ r c := by rfl

@[simp] theorem hadamardRowSum_zero_right (M : Matrix ι κ ℝ) : hadamardRowSum M 0 = 0 := by
  ext r; simp
@[simp] theorem hadamardRowSum_zero_left (θ : Matrix ι κ ℝ) : hadamardRowSum 0 θ = 0 := by
  ext r; simp

theorem hadamardRowSum_comm (M θ : Matrix ι κ ℝ) :
    hadamardRowSum M θ = hadamardRowSum θ M := by
  ext r; simp [mul_comm]

theorem hadamardRowSum_add_right (M θ₁ θ₂ : Matrix ι κ ℝ) :
    hadamardRowSum M (θ₁ + θ₂) = hadamardRowSum M θ₁ + hadamardRowSum M θ₂ := by
  ext r; simp [mul_add, Finset.sum_add_distrib]

theorem hadamardRowSum_smul_right (M : Matrix ι κ ℝ) (a : ℝ) (θ : Matrix ι κ ℝ) :
    hadamardRowSum M (a • θ) = a • hadamardRowSum M θ := by
  ext r; simp [mul_left_comm, Finset.mul_sum]

/-- Linear map bundling $\theta \mapsto \mathrm{hadamardRowSum}(M, \theta)$ for a fixed feature
matrix $M$. -/
def hadamardRowSumLM (M : Matrix ι κ ℝ) : Matrix ι κ ℝ →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun := hadamardRowSum M
  map_add' := hadamardRowSum_add_right M
  map_smul' := hadamardRowSum_smul_right M
theorem hadamardRowSumLM_def (M : Matrix ι κ ℝ) :
    (hadamardRowSumLM M : Matrix ι κ ℝ → EuclideanSpace ℝ ι) = hadamardRowSum M := by rfl
@[simp, grind =] theorem hadamardRowSumLM_apply (M θ : Matrix ι κ ℝ) :
    hadamardRowSumLM M θ = hadamardRowSum M θ := by rfl

/-- When every row of $M$ repeats a shared candidate feature vector $b : \kappa \to \mathbb{R}$,
the Hadamard row-sum coincides componentwise with the matrix-vector product $\theta b$. -/
theorem hadamardRowSum_replicateRow_eq_mulVec (b : κ → ℝ) (θ : Matrix ι κ ℝ) (r : ι) :
    hadamardRowSum (Matrix.of fun _ c ↦ b c) θ r = (θ *ᵥ b) r := by
  rw [hadamardRowSum_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [mul_comm]

/-- Continuous ODE residual $N(x; \theta)(t) = \dot{x}(t) - (M(x(t)) \odot \theta)\mathbf{1}$
expressed via `hadamardRowSum`. -/
def odeHadamardResidual (M : EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (x : ℝ → EuclideanSpace ℝ ι) (θ : Matrix ι κ ℝ) (t : ℝ) : EuclideanSpace ℝ ι :=
  deriv x t - hadamardRowSum (M (x t)) θ
theorem odeHadamardResidual_def (M : EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (x : ℝ → EuclideanSpace ℝ ι) (θ : Matrix ι κ ℝ) (t : ℝ) :
    odeHadamardResidual M x θ t = deriv x t - hadamardRowSum (M (x t)) θ := by rfl

/-- Identification of `odeHadamardResidual` with `odeResidual` for $f(z, \theta) =
\mathrm{hadamardRowSum}(M(z), \theta)$. -/
theorem odeHadamardResidual_eq_odeResidual [Fintype ι] (M : EuclideanSpace ℝ ι → Matrix ι κ ℝ)
    (x : ℝ → EuclideanSpace ℝ ι) (θ : Matrix ι κ ℝ) (t : ℝ) :
    odeHadamardResidual M x θ t = odeResidual (fun z θ' ↦ hadamardRowSum (M z) θ') x θ t := by rfl

/-- Componentwise evaluation of `odeHadamardResidual` for a shared-row feature library $b$. -/
theorem odeHadamardResidual_replicateRow_apply (b : EuclideanSpace ℝ ι → κ → ℝ)
    (x : ℝ → EuclideanSpace ℝ ι) (θ : Matrix ι κ ℝ) (t : ℝ) (r : ι) :
    odeHadamardResidual (fun z ↦ Matrix.of fun _ c ↦ b z c) x θ t r =
      deriv x t r - (θ *ᵥ b (x t)) r := by
  rw [odeHadamardResidual_def, PiLp.sub_apply, hadamardRowSum_replicateRow_eq_mulVec]

end HadamardLibrary

end

end Papers.arxiv_2406_06707
