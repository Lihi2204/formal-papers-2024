module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Garcia-Sanchez, Ana Maria Mancho,
   Makrina Agaoglou, Stephen Wiggins, "New links between invariant dynamical structures and
   uncertainty quantification", arXiv:2401.14760 (v1), https://arxiv.org/abs/2401.14760v1, DOI:
   https://doi.org/10.1016/j.physd.2023.133826. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14760/README.md.
-/

public import Papers.arxiv_2401_14760.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Properties of Forward/Backward UQ, Spherical Surface Flow, and Lagrangian Descriptors

This module establishes the general properties of the forward and backward Lagrangian uncertainty
measures $L_{UQ}$, $L_{BUQ}$, and $L_{BUQ}^{\mathrm{Eucl}}$, the spherical ocean surface ODE,
and the backward/forward additive splitting of Lagrangian descriptors $M = M^{(b)} + M^{(f)}$ from
Sections 2 and 3 of García-Sánchez, Mancho, Agaoglou, and Wiggins (`arXiv:2401.14760v1`,
`P25.tex`).

## Main declarations

- `Papers.arxiv_2401_14760.forwardUQ_nonneg`, `Papers.arxiv_2401_14760.backwardUQ_nonneg`,
  `Papers.arxiv_2401_14760.backwardUQEucl_nonneg`: non-negativity of $L_{UQ}$, $L_{BUQ}$, and
  $L_{BUQ}^{\mathrm{Eucl}}$.
- `Papers.arxiv_2401_14760.forwardUQ_eq_zero_iff`,
  `Papers.arxiv_2401_14760.backwardUQ_eq_zero_iff`,
  `Papers.arxiv_2401_14760.backwardUQEucl_eq_zero_iff`: vanishing iff the trajectory reaches
  the target state $\mathbf{x}^*$.
- `Papers.arxiv_2401_14760.backwardUQEucl_eq_norm`: identification of $L_{BUQ}^{\mathrm{Eucl}}$
  with the Euclidean norm on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2401_14760.backwardUQ_eq_forwardUQ_timeRev`: exact time-reversal duality
  between backward UQ and forward UQ.
- `Papers.arxiv_2401_14760.isIntegralCurve_sphericalSurfaceVelocity_iff`: componentwise ODE
  characterization of spherical ocean surface trajectories.
- `Papers.arxiv_2401_14760.lagrangianDescriptor_eq_add`: additive decomposition
  $M(\mathbf{x}, t_0, \tau) = M^{(b)}(\mathbf{x}, t_0, \tau) + M^{(f)}(\mathbf{x}, t_0, \tau)$.

## Source correspondence

- `P25.tex` Section 2 Eqs. `\eqref{eq:UQ1}`–`\eqref{eq:BUQ}` and Section 3 Eqs.
  `\eqref{eq:BUQ2}`, `\eqref{v(t)s}`, `\eqref{eq:Mp_function}`, and `\eqref{eq:split}`.
-/

public section

namespace Papers.arxiv_2401_14760

/-- Forward uncertainty $L_{UQ}$ is always non-negative. -/
theorem forwardUQ_nonneg {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ) (t₀ τ p : ℝ) :
    0 ≤ forwardUQ x xStar t₀ τ p := by
  rw [forwardUQ_def]
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _

/-- Backward uncertainty $L_{BUQ}$ is always non-negative. -/
theorem backwardUQ_nonneg {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ) (t₁ τ p : ℝ) :
    0 ≤ backwardUQ x xStar t₁ τ p := by
  rw [backwardUQ_def]
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _

/-- Euclidean backward uncertainty $L_{BUQ}^{\mathrm{Eucl}}$ is always non-negative. -/
theorem backwardUQEucl_nonneg {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ) (t₁ τ : ℝ) :
    0 ≤ backwardUQEucl x xStar t₁ τ := by
  rw [backwardUQEucl_def]
  exact Real.sqrt_nonneg _

/-- For $p > 0$, $L_{UQ}(\mathbf{x}, \mathbf{x}^*, t_0, \tau, p) = 0$ if and only if
$\mathbf{x}(t_0 + \tau) = \mathbf{x}^*$. -/
theorem forwardUQ_eq_zero_iff {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ)
    {t₀ τ p : ℝ} (hp : 0 < p) :
    forwardUQ x xStar t₀ τ p = 0 ↔ x (t₀ + τ) = xStar := by
  rw [forwardUQ_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rw [Real.rpow_eq_zero (abs_nonneg _) hp.ne', abs_eq_zero, sub_eq_zero] at hi
    exact hi
  · intro h i _
    rw [h, sub_self, abs_zero, Real.zero_rpow hp.ne']

/-- For $p > 0$, $L_{BUQ}(\mathbf{x}, \mathbf{x}^*, t_1, \tau, p) = 0$ if and only if
$\mathbf{x}(t_1 - \tau) = \mathbf{x}^*$. -/
theorem backwardUQ_eq_zero_iff {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ)
    {t₁ τ p : ℝ} (hp : 0 < p) :
    backwardUQ x xStar t₁ τ p = 0 ↔ x (t₁ - τ) = xStar := by
  rw [backwardUQ_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rw [Real.rpow_eq_zero (abs_nonneg _) hp.ne', abs_eq_zero, sub_eq_zero] at hi
    exact hi
  · intro h i _
    rw [h, sub_self, abs_zero, Real.zero_rpow hp.ne']

/-- Euclidean backward uncertainty vanishes if and only if
$\mathbf{x}(t_1 - \tau) = \mathbf{x}^*$. -/
theorem backwardUQEucl_eq_zero_iff {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ)
    (t₁ τ : ℝ) :
    backwardUQEucl x xStar t₁ τ = 0 ↔ x (t₁ - τ) = xStar := by
  rw [backwardUQEucl_def,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    rw [sq_eq_zero_iff, abs_eq_zero, sub_eq_zero] at hi
    exact hi
  · intro h i _
    rw [h, sub_self, abs_zero, sq, mul_zero]

/-- On `EuclideanSpace ℝ (Fin n)`, $L_{BUQ}^{\mathrm{Eucl}}$ equals the Euclidean norm
$\|\mathbf{x}(t_1 - \tau) - \mathbf{x}^*\|$. -/
theorem backwardUQEucl_eq_norm {n : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (t₁ τ : ℝ) :
    backwardUQEucl (fun t i => x t i) (fun i => xStar i) t₁ τ = ‖x (t₁ - τ) - xStar‖ := by
  rw [backwardUQEucl_def, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [Real.norm_eq_abs, PiLp.sub_apply]

/-- Backward-time uncertainty $L_{BUQ}$ from time $t_1$ over horizon $\tau$ coincides with
forward-time uncertainty $L_{UQ}$ of the time-reversed trajectory $s \mapsto \mathbf{x}(-s)$
starting at $-t_1$ over the same horizon $\tau$. -/
theorem backwardUQ_eq_forwardUQ_timeRev {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ)
    (t₁ τ p : ℝ) :
    backwardUQ x xStar t₁ τ p = forwardUQ (fun s => x (-s)) xStar (-t₁) τ p := by
  rw [backwardUQ_def, forwardUQ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : -(-t₁ + τ) = t₁ - τ := by ring
  rw [ht]

/-- A curve $\gamma(t) = (\lambda(t), \phi(t))$ is an integral curve of the ocean surface
spherical velocity field if and only if its longitude and latitude components satisfy the
coupled ODE system
$$\frac{d\lambda}{dt} = \frac{u(\lambda, \phi, t)}{R \cos\phi}, \qquad
\frac{d\phi}{dt} = \frac{v(\lambda, \phi, t)}{R}.$$ -/
theorem isIntegralCurve_sphericalSurfaceVelocity_iff (R : ℝ) (u v : ℝ → ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ) :
    IsIntegralCurve γ (sphericalSurfaceVelocity R u v) ↔
      ∀ t : ℝ,
        HasDerivAt (fun s => (γ s).1) (u (γ t).1 (γ t).2 t / (R * Real.cos (γ t).2)) t ∧
        HasDerivAt (fun s => (γ s).2) (v (γ t).1 (γ t).2 t / R) t := by
  constructor
  · intro h t
    have hd : HasDerivAt γ (sphericalSurfaceVelocity R u v t (γ t)) t :=
      (h.isIntegralCurveAt t).hasDerivAt
    rw [sphericalSurfaceVelocity_apply] at hd
    exact ⟨HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)) hd,
      HasFDerivAt.comp_hasDerivAt t (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)) hd⟩
  · intro h
    rw [← isIntegralCurveOn_univ]
    intro t _
    rcases h t with ⟨h1, h2⟩
    have hprod := h1.prodMk h2
    rw [← sphericalSurfaceVelocity_apply] at hprod
    exact hprod.hasDerivWithinAt

/-- Backward-time Lagrangian descriptor $M^{(b)}(\mathbf{x}, t_0, \tau)$ is non-negative
whenever $\tau \ge 0$. -/
theorem backwardLagrangianDescriptor_nonneg {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    {t₀ τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ backwardLagrangianDescriptor x v t₀ τ := by
  rw [backwardLagrangianDescriptor_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _

/-- Forward-time Lagrangian descriptor $M^{(f)}(\mathbf{x}, t_0, \tau)$ is non-negative
whenever $\tau \ge 0$. -/
theorem forwardLagrangianDescriptor_nonneg {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    {t₀ τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ forwardLagrangianDescriptor x v t₀ τ := by
  rw [forwardLagrangianDescriptor_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _

/-- Total Lagrangian descriptor $M(\mathbf{x}, t_0, \tau)$ is non-negative whenever $\tau \ge 0$. -/
theorem lagrangianDescriptor_nonneg {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    {t₀ τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ lagrangianDescriptor x v t₀ τ := by
  rw [lagrangianDescriptor_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _

/-- Additive decomposition of the total Lagrangian descriptor into backward and forward terms:
$$M(\mathbf{x}, t_0, \tau) = M^{(b)}(\mathbf{x}, t_0, \tau) + M^{(f)}(\mathbf{x}, t_0, \tau).$$ -/
theorem lagrangianDescriptor_eq_add {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ τ : ℝ)
    (hb : IntervalIntegrable (fun t => ‖v (x t) t‖) MeasureTheory.volume (t₀ - τ) t₀)
    (hf : IntervalIntegrable (fun t => ‖v (x t) t‖) MeasureTheory.volume t₀ (t₀ + τ)) :
    lagrangianDescriptor x v t₀ τ =
      backwardLagrangianDescriptor x v t₀ τ + forwardLagrangianDescriptor x v t₀ τ := by
  rw [lagrangianDescriptor_def, backwardLagrangianDescriptor_def, forwardLagrangianDescriptor_def]
  exact (intervalIntegral.integral_add_adjacent_intervals hb hf).symm

end Papers.arxiv_2401_14760
